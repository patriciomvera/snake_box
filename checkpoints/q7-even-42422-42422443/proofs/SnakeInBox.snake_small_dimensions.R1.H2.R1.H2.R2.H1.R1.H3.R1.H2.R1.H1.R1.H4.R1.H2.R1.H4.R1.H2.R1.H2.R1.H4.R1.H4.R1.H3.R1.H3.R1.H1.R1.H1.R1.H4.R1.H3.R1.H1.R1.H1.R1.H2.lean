import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s39107 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244315) (lf 1153022671488221232) (lf 155655)) (node (lf 2751782949) (lf 117656804655190) (lf 2751782949) (lf 2751782949)) (node (lf 1597507) (lf 7822347327737772490804) (lf 1597507) (lf 1597507)) (node (lf 193520556769360) (lf 1022421581634715708) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 10403029131) (lf 3260753) (lf 1153049061915164752) (lf 10403029131)) (node (lf 26941189349415) (lf 113261777895476) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663171) (lf 7822347340931912024140) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 7305586271203111387150) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 15435874404) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 1022399588180606988) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 792721505414152214) (lf 974947) (lf 974947))) (node (node (lf 34636696870935) (lf 95666437537838) (lf 34636696870935) (lf 34636696870935)) (node (lf 855787295844221082) (lf 918828888426643500) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804250415255) (lf 124805711134758) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664395965) (lf 882806692772347960) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1204363) (lf 3391789) (lf 8117414170323392626744) (lf 1204363)) (node (lf 15637749925) (lf 1135039056419192944) (lf 15637749925) (lf 15637749925)) (node (lf 7822338331541218279556) (lf 1144016568389681206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221927) (lf 16107044918) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849485) (lf 1144026463994642508) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 1153011674090078222) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136316053) (lf 1105974) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 810734797969588254) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728707) (lf 1022398488803180558) (lf 1728707) (lf 1728707)) (node (lf 1108019663920054450) (lf 1153024868766679062) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 87421577519247) (lf 918833288956182580) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021045) (lf 810743594062610478) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288981) (lf 1022420480512458788) (lf 6510288981) (lf 6510288981)) (node (lf 141304358887615) (lf 140750240350270) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 122887) (lf 3359035) (lf 8560262128882793775160) (lf 122887)) (node (lf 12550758539) (lf 138549069316126) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 1135024762163740726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498665) (lf 140752723869788) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96217938927759) (lf 3375473) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365801) (lf 13690994764) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 1153049057485979662) (lf 17114734831) (lf 17114734831))) (node (node (lf 963857191810515078) (lf 1089636) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 7822347315643144585246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400518164) (lf 1022399588717477908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1040503) (lf 990879889287249946) (lf 1040503) (lf 1040503))) (node (node (lf 1335331) (lf 8926265398) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 7822347324439237607470) (lf 4228243487) (lf 4228243487)) (node (lf 14832787611) (lf 936839988602601510) (lf 14832787611) (lf 14832787611)) (node (lf 3547567) (lf 1044956070567280732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3162439) (lf 1153049060572987452) (lf 1187973)) (node (lf 103915728511141) (lf 98967723868206) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 8855364999165921312826) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 8560081960708442816524) (lf 1007725) (lf 1007725))) (node (node (lf 10805715087) (lf 3473785) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328720) (lf 14227898452) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040714383) (lf 1135024762163822678) (lf 16040714383) (lf 16040714383)) (node (lf 132507057856721) (lf 7010591491709087449108) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563942553) (lf 810742499852582956) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399003) (lf 9297942734051098345516) (lf 34638710399003) (lf 34638710399003)) (node (lf 9003002018649834406036) (lf 1022413882503069718) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862825528) (lf 792724804620124198) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99517413531813) (lf 112159112331340) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551768223) (lf 954862082686631988) (lf 140200551768223) (lf 140200551768223)) (node (lf 1761487) (lf 1022420481854636088) (lf 1761487) (lf 1761487)) (node (lf 3260687) (lf 7674701308757696561188) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3522847) (lf 7969849220534656024624) (lf 548875)) (node (lf 3288670245) (lf 9060515936) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 954862083760619572) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 140752723607612) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3473749) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 12080414772) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 9371873843126332932172) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7969687072256372719630) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 10604290078) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 131956831289446) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360118928) (lf 1022408384273760268) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 679987) (lf 891800697216483350) (lf 679987) (lf 679987))) (node (node (lf 1288063580369010702) (lf 927837189676056622) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1548349) (lf 954857685445673004) (lf 1548349) (lf 1548349)) (node (lf 16577650887) (lf 124807321747518) (lf 16577650887) (lf 16577650887)) (node (lf 1153060609204125884) (lf 140749837697080) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1597587) (lf 3457327) (lf 8117423177522647384120) (lf 1597587)) (node (lf 1400875) (lf 95668115193886) (lf 1400875) (lf 1400875)) (node (lf 954875284611965060) (lf 954876376337989686) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 135805324288167) (lf 1022435876628267088) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105904807) (lf 113262180548666) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510062301325) (lf 9371981929517390020684) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 7010591488410552565774) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 13691314252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759956) (lf 954849988058726430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 1022408384407977998) (lf 48933972369477) (lf 48933972369477)) (node (lf 958549) (lf 1153025968278323222) (lf 958549) (lf 958549))) (node (node (lf 12819095707) (lf 98964972798004) (lf 12819095707) (lf 12819095707)) (node (lf 138551150198964) (lf 954858784151748654) (lf 138551150198964) (lf 138551150198964)) (node (lf 103971162662587912732344344) (lf 1022431475628900388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153061708850118846) (lf 140750643003460) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1171591) (lf 3506491) (lf 7231979464182001549372) (lf 1171591)) (node (lf 33538393350181) (lf 11543167020) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 139646433230902) (lf 5436416071) (lf 5436416071)) (node (lf 7047258185) (lf 7674512144379207122956) (lf 7047258185) (lf 7047258185))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703087) (lf 138552156323916) (lf 7583703087) (lf 7583703087)) (node (lf 12322920481182758551566) (lf 9298122900026426048596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 828750302298963988) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893719) (lf 16107217008) (lf 5972893719) (lf 5972893719)) (node (lf 3825655849) (lf 954849989132714014) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785941) (lf 1022418280415428628) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800679) (lf 7674674281662374150170) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013838499) (lf 131950321729590) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148511) (lf 9298086850338686091310) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 140752723427366) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 6789194542823244169252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253521) (lf 3342663) (lf 1153042463637340222) (lf 1253521)) (node (lf 130304812916909) (lf 113261375242286) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564335817) (lf 954865382027067450) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 1153022669072302092) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 9372026971011221946454) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419314385) (lf 1153022669609173012) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1270031589404983306) (lf 927836090164428844) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 94905178115550791936065562) (lf 7822230229749414133804) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1761367) (lf 1022424877619511318) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 972868789715271718) (lf 1040507) (lf 1040507))) (node (node (lf 810742502202318980) (lf 1080977169192976462) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1144019321196232862) (lf 1144013269854765108) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1695903) (lf 1022424879901212728) (lf 1695903) (lf 1695903)) (node (lf 3195157) (lf 6789194543922755797030) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1153035865627951152) (lf 1138821)) (node (lf 7046832169) (lf 131950321729636) (lf 7046832169) (lf 7046832169)) (node (lf 55531042054213) (lf 1144013269855109172) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 972881979761164350) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 139650057355316) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 8486457149184428113996) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 846764700405825550) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220629) (lf 11678031918) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 139654083887216) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 1022421578413490188) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 1044923084547358742) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282395) (lf 95666437914670) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 8855401020266358947884) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076770979996205891734) (lf 118757994029144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832141422) (lf 972880884343177276) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 106501) (lf 3391797) (lf 7969876246530466807864) (lf 106501)) (node (lf 11745468587) (lf 112160789856286) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 116554675683382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 140751447810128) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 25840603766799) (lf 3359079) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458745999) (lf 12483067962) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 9298113889528636407886) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 8560145012202737745934) (lf 7584210991) (lf 7584210991))) (node (node (lf 84022336846697872777953286) (lf 14228168788) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 7822257243650597011486) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076869) (lf 1022424877082640398) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566517) (lf 8560262110191096102934) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095695) (lf 1135006071070359604) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 1144009971319881774) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 1044959919126413348) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249059068) (lf 140750777221190) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 139271) (lf 3408193) (lf 1153029269363392572) (lf 139271)) (node (lf 90673421238059478307651620) (lf 116559775957036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 1135039055815114806) (lf 5973286981) (lf 5973286981)) (node (lf 131957033582792) (lf 855771899526365196) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 13825212494) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448519) (lf 1135023662652227668) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 972865490375082004) (lf 1974385) (lf 1974385))) (node (node (lf 10268893333) (lf 17046741118) (lf 10268893333) (lf 10268893333)) (node (lf 466969) (lf 1134993975838244894) (lf 466969) (lf 466969)) (node (lf 134704738771141) (lf 1022435872601735188) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 1153035864151556122) (lf 7986798647) (lf 7986798647))) (node (node (lf 1351717) (lf 927843786745823290) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 8855401021365870575662) (lf 69823216705567) (lf 69823216705567)) (node (lf 68725987057749) (lf 1022424879364341808) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178765) (lf 1153018272636338212) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646745) (lf 3359055) (lf 1153040265016705092) (lf 1646745)) (node (lf 130304812884109) (lf 11677761582) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 9298122885732774887482) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 8117540246923703418892) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 131955757547606) (lf 3691405347) (lf 3691405347)) (node (lf 53331750395921) (lf 1144046255204073568) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445818464107210014928) (lf 7674728321559367811092) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 102815008776331) (lf 94566926254124) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648939) (lf 954857684640120876) (lf 103916399648939) (lf 103916399648939)) (node (lf 12618104419557713788950) (lf 1022438071759241238) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020088513050675347516) (lf 855780696961564720) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811084653856798556166) (lf 116557158809684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358193) (lf 7896044232040197341236) (lf 4228358193) (lf 4228358193)) (node (lf 17114521759) (lf 1022435875017654328) (lf 17114521759) (lf 17114521759)) (node (lf 3326229) (lf 8560118003799113007142) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1153049059767681072) (lf 1138823)) (node (lf 12416524455) (lf 139647037456484) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115941660810297348) (lf 954865381221548086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1022435875822960708) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 14227767350) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 112156897706060) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 972865489972428814) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645284720644) (lf 12080701492) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447573) (lf 9371720695450234617886) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 1022435872064864268) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1153018271696814102) (lf 2023603) (lf 2023603))) (node (node (lf 10805829783) (lf 1144009971790233646) (lf 10805829783) (lf 10805829783)) (node (lf 8389107765) (lf 8855473077860397006892) (lf 8389107765) (lf 8389107765)) (node (lf 53332287348809) (lf 17181728928) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529086) (lf 891817190561988670) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1155205) (lf 3359031) (lf 7969930289725995352120) (lf 1155205)) (node (lf 11745452195) (lf 10603986974) (lf 11745452195) (lf 11745452195)) (node (lf 127008023109831) (lf 1135023662652096566) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1044959922616074328) (lf 1908841) (lf 1908841))) (node (node (lf 81605370651179753903570950) (lf 3391851) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 139650460008506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1144027563506270286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 1153030365788028942) (lf 8523735119) (lf 8523735119))) (node (node (lf 711652314142883974) (lf 1089632) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855654) (lf 9371783745845017919518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 1022435872199081998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 846764701211131930) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805821592) (lf 112159112134710) (lf 10805821592) (lf 10805821592)) (node (lf 8523341883) (lf 9371783754641110941742) (lf 8523341883) (lf 8523341883)) (node (lf 119311240331416) (lf 1022420480646676518) (lf 119311240331416) (lf 119311240331416)) (node (lf 3195139) (lf 140751448309840) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3195205) (lf 8117540273311982485564) (lf 1187975)) (node (lf 103915728511147) (lf 126455380754476) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047159881) (lf 8855355991966666555450) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 990879888347725836) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 138552290541646) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893198023) (lf 9372026969911710318676) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510795824) (lf 1153011674492731412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780629) (lf 1080950780913909790) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 1144001175227236382) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705007206549) (lf 1022401787874983958) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 846766900637040676) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 1135009369605242938) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216607263) (lf 1144009971320258606) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353237) (lf 1022438073504071728) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 7674674287159932289060) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006739467) (lf 3490127) (lf 8560262136579375169606) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 139649654702126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1144016568389992506) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 1153049057351761932) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 15435874400) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 9372026979807314968678) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464106941382832) (lf 1153042460818767892) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550627467) (lf 1135001673023848492) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 7822257251347178405932) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384967) (lf 1022418280818081818) (lf 14564384967) (lf 14564384967)) (node (lf 141304224719037) (lf 1044931881311469616) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1035920284480454790) (lf 1135023662652096517) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926021685304) (lf 7822338320538517733428) (lf 175926021685304) (lf 175926021685304)) (node (lf 1585320401323098192) (lf 1044959920468590648) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277079) (lf 6936804530807277813808) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286727) (lf 3277083) (lf 7969840213335401267248) (lf 286727)) (node (lf 3288670247) (lf 117656670470230) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 7896134304032744914996) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098192) (lf 1022424880169648188) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476770955) (lf 3342673) (lf 8560280160873489334360) (lf 11476770955)) (node (lf 34637904994347) (lf 116560312827956) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663115) (lf 7896134317226884448332) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 7969669057857863204878) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 16107044964) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360118984) (lf 1022401787203895308) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 974931) (lf 828750302433181718) (lf 974931) (lf 974931))) (node (node (lf 34636696870927) (lf 95666571755566) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295844155546) (lf 7822347323339725979692) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14430134471) (lf 124806382223408) (lf 14430134471) (lf 14430134471)) (node (lf 139104127525053) (lf 936849888300892216) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335435) (lf 3440941) (lf 1153024871048380472) (lf 1335435)) (node (lf 12416589993) (lf 1144046255673950320) (lf 12416589993) (lf 12416589993)) (node (lf 918844288368394372) (lf 954875276826345526) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 1022438074980466758) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835723) (lf 3490145) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 16912449590) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301381) (lf 1035940071327170636) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 7674593210272011567118) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 12483338298) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 7896017198347805163550) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728659) (lf 1022399588314824718) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 7305766419586253045782) (lf 2007157) (lf 2007157))) (node (node (lf 10671579287) (lf 927840488210939956) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021037) (lf 9371756733043346669614) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332287332377) (lf 1022424878559035428) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067199) (lf 936856485370658884) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 188423) (lf 3391803) (lf 1153040264211398712) (lf 188423)) (node (lf 6862972516324592599178) (lf 139648580960286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489704943750) (lf 6711672886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161895) (lf 140753059471464) (lf 7584161895) (lf 7584161895))) (node (node (lf 96217938911371) (lf 3408241) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719405) (lf 13691027532) (lf 3288719405) (lf 3288719405)) (node (lf 44535523106831) (lf 9372026966613175435342) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 720658413683654676) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 1106020) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 927828391100006430) (lf 1515577) (lf 1515577)) (node (lf 121510599237843) (lf 124805308383252) (lf 121510599237843) (lf 121510599237843)) (node (lf 974951) (lf 140748227035162) (lf 974951) (lf 974951))) (node (node (lf 2617548835) (lf 9060483126) (lf 2617548835) (lf 2617548835)) (node (lf 8523341871) (lf 7896134300734210031662) (lf 8523341871) (lf 8523341871)) (node (lf 14832722075) (lf 1022431475763118118) (lf 14832722075) (lf 14832722075)) (node (lf 3383707) (lf 140752253616220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3211591) (lf 1153030369009254462) (lf 1253509)) (node (lf 97318390243469) (lf 11677384750) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 9298086856935755857978) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 1153018271025725452) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3506553) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026295952) (lf 126458065109076) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8781587041621250719886) (lf 1144031961552781398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419347153) (lf 7231952420594004721684) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14564139161) (lf 94566925910060) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 9371729710346070769708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9002984002601856041108) (lf 1022418280549646358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338862694456) (lf 846768000148668454) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 774711505958748292) (lf 1080976069681348684) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015844126878) (lf 963869282075590708) (lf 105015844126878) (lf 105015844126878)) (node (lf 2089175) (lf 846777893270290488) (lf 2089175) (lf 2089175)) (node (lf 3293455) (lf 7674728330355460833316) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 1153025970023153712) (lf 286739)) (node (lf 3825541157) (lf 131950321729632) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 963869282746941492) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 1022424880303865918) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3490133) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 126455917625396) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 7896161338824648720460) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 747685508603494414) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 10604306462) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 138553901154406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823360086160) (lf 1022413881831981068) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 111830139851395718072385586) (lf 936836693490270230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1288063580368977934) (lf 954858787440328750) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094124085) (lf 9298113870836938735660) (lf 4094124085) (lf 4094124085)) (node (lf 14430036119) (lf 124807724400708) (lf 14430036119) (lf 14430036119)) (node (lf 1153060608667254972) (lf 855787294031331388) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1597603) (lf 3244337) (lf 8560145035292481929272) (lf 1597603)) (node (lf 3154485291) (lf 98966650126366) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 113256140750902) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 972891876976427088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891447050372) (lf 3424613) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105904783) (lf 116560715481146) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323533) (lf 9372026965513663807564) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 1153022669206519822) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 13825064965) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 86867861487646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369429) (lf 1022413881966198798) (lf 48933972369429) (lf 48933972369429)) (node (lf 958517) (lf 8560181045397803286550) (lf 958517) (lf 958517))) (node (node (lf 105014031999119) (lf 98962757812231) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 95663954509870) (lf 138551150198956) (lf 138551150198956)) (node (lf 119311441764553) (lf 936838890701586468) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304359002353) (lf 936857584882286662) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1237127) (lf 3522875) (lf 7969849227131725791292) (lf 1237127)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 126450683117622) (lf 5973286983) (lf 5973286983)) (node (lf 7047258153) (lf 792721504743063564) (lf 7047258153) (lf 7047258153))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288703017) (lf 139651667968076) (lf 3288703017) (lf 3288703017)) (node (lf 12322920481182758518798) (lf 9371909876321398472788) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040911023) (lf 846764700808478740) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 16107233392) (lf 3825410069) (lf 3825410069)) (node (lf 466999) (lf 8486457123895660675102) (lf 466999) (lf 466999)) (node (lf 121510599237829) (lf 1022420479438716948) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800663) (lf 1153022670011826202) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476983971) (lf 138547391594550) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 9298113871936450363438) (lf 69823216705591) (lf 69823216705591)) (node (lf 120960373571738) (lf 1022418282294476848) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260681) (lf 6936768495413189017636) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384593) (lf 3375437) (lf 1153035866970128452) (lf 1384593)) (node (lf 130304007577741) (lf 116559910174766) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 9298113878533520130106) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 1153024868095590412) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 14362083414) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 131948912345184) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314353) (lf 7010609506107596963860) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10404224882845061103626) (lf 954857687928700972) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124557991190806554) (lf 810742497637990444) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48934106587159) (lf 1022425977131155478) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007675) (lf 140748629737510) (lf 1007675) (lf 1007675))) (node (node (lf 1368103) (lf 1080977169327194190) (lf 1368103) (lf 1368103)) (node (lf 139650795946142) (lf 7527109350565335220276) (lf 139650795946142) (lf 139650795946142)) (node (lf 2089119) (lf 1022425979412856888) (lf 2089119) (lf 2089119)) (node (lf 3227925) (lf 8560081975002093977638) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8117540266714912718896) (lf 1204357)) (node (lf 7046897705) (lf 131948912345095) (lf 7046897705) (lf 7046897705)) (node (lf 55531042086981) (lf 1144013269855141940) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 1044959920871243838) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 12482723894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 9298113888429124780108) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 855771899660582926) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 11678048302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 139654889193596) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430150867) (lf 1022424876948422668) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 140748227002390) (lf 2007219) (lf 2007219))) (node (node (lf 10805829787) (lf 1035923580733145134) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860085) (lf 1080958476085887020) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 124809066578008) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 990895282852692028) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3424565) (lf 8117450199120411656248) (lf 172037)) (node (lf 11611234467) (lf 113260301500446) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821732469624815622) (lf 116554944118838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 140752723771472) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 43433863553039) (lf 3424615) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 126456320278586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 8855401038958056620110) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 1153025967741452302) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517438318590189256710) (lf 14228185172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 7896044219945569435678) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133264076821) (lf 1022425976594284558) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564565) (lf 1153040261929697302) (lf 7852564565) (lf 7852564565))) (node (node (lf 7010483411371519295630) (lf 1144013270325116980) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341815) (lf 7527109347266800336942) (lf 4228341815) (lf 4228341815)) (node (lf 119311374647448) (lf 140752723410980) (lf 119311374647448) (lf 119311374647448)) (node (lf 141304291885296) (lf 972891879459455056) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 204817) (lf 3440961) (lf 1153030368875036732) (lf 204817)) (node (lf 90673421238059478307651596) (lf 117659287601196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 7600977394952135344186) (lf 7047028805) (lf 7047028805)) (node (lf 131957033582760) (lf 882793497290637324) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1140973581) (lf 3424627) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526761) (lf 13825245262) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858267791) (lf 9298194957620464107604) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 1044923084413141012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780631) (lf 17046757502) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 1144001175227203614) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311307415701) (lf 1022438071625023508) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 747687708834709540) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528894308389) (lf 954865384510095418) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638307647519) (lf 1080959575597514798) (lf 34638307647519) (lf 34638307647519)) (node (lf 68725987057741) (lf 1022425978875985968) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195149) (lf 6936804524210208047140) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646761) (lf 3408207) (lf 1153042464039993412) (lf 1646761)) (node (lf 6936768500368374268044) (lf 126455514972206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 102261293056058) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 8560262104693537964044) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 1144052852273938528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445818464107210014896) (lf 1153035863748902932) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671579275) (lf 94566926286892) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648923) (lf 94564442882092) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511405016791359471638) (lf 1044959918186889238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020088513050675216444) (lf 936845490254381104) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005338427555) (lf 116557158842452) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228325425) (lf 837768493180338228) (lf 4228325425) (lf 4228325425)) (node (lf 17114456223) (lf 972878682836893752) (lf 17114456223) (lf 17114456223)) (node (lf 3162391) (lf 1153024869840420902) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 7010609525898806263864) (lf 1204359)) (node (lf 15637749927) (lf 1080990363332509798) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943860034904068) (lf 963872580610506806) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 1022438074846249028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 14362001462) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082885) (lf 1035940071327137868) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 990879888481943566) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190675) (lf 442373) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859493557) (lf 783713203023888414) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761491) (lf 1022438071088152588) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 7674674279463350894614) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 1144009971924451374) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389107757) (lf 9298194935630231552044) (lf 8389107757) (lf 8389107757)) (node (lf 6510288983) (lf 1022408385884373028) (lf 6510288983) (lf 6510288983)) (node (lf 17249067255) (lf 936853186835775550) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1220741) (lf 3408183) (lf 8117504242315940200504) (lf 1220741)) (node (lf 12550791339) (lf 10604019742) (lf 12550791339) (lf 12550791339)) (node (lf 7896134315035445444742) (lf 1144030862041055286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 140751984681048) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 113263388508236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 1080977167783592014) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 8117504219226196017166) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 786439) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 7600977379558972555294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 1022438071222370318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 855771900465889306) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805821584) (lf 113258623778870) (lf 10805821584) (lf 10805821584)) (node (lf 4228309039) (lf 7600977388355065577518) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 1022421580158320678) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 990910676015480920) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253511) (lf 3227973) (lf 8560262131081817030716) (lf 1253511)) (node (lf 97318390292621) (lf 131952938975276) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 7822347331036307374138) (lf 13490512069) (lf 13490512069)) (node (lf 131957033337000) (lf 140748226920460) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 139651802185806) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893197967) (lf 117654455844950) (lf 13893197967) (lf 13893197967)) (node (lf 13577312604388730732592) (lf 7674638249566820237332) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393365) (lf 1134993976442454046) (lf 12416393365) (lf 12416393365)) (node (lf 12416516248) (lf 7822203208151649861676) (lf 12416516248) (lf 12416516248)) (node (lf 134704470204565) (lf 124805308399638) (lf 134704470204565) (lf 134704470204565)) (node (lf 139654554501334) (lf 855774099891798052) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 88255274414891845003001860) (lf 1144016568860000314) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911243935) (lf 9298194936729743179822) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353229) (lf 1044959919931719728) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 8117396144929766834212) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1812045835) (lf 3178833) (lf 8117540284307098763344) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 12080037940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 1080966172667314234) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 1153002877996924942) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 16107044960) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595529) (lf 124807724097604) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818463007429755056) (lf 1153049057888632852) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 837756402512576650) (lf 1144008872278605868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911211163) (lf 837764095133827116) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577667287) (lf 1022424877887946778) (lf 16577667287) (lf 16577667287)) (node (lf 141304224653533) (lf 140749300826160) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1035923583082487942) (lf 1135023663256404052) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 175926021685296) (lf 7896125296833490157620) (lf 175926021685296) (lf 175926021685296)) (node (lf 1585320401323098192) (lf 140749837197368) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326231) (lf 7231952435987167510576) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155659) (lf 3359007) (lf 8560136023695180660784) (lf 155659)) (node (lf 3825541159) (lf 1080981567239487574) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 927840485727911988) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 1022431477239513148) (lf 827491) (lf 827491))) (node (node (lf 13624254603) (lf 3391829) (lf 1153042465382170712) (lf 13624254603)) (node (lf 26941189349391) (lf 117659824472116) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 927853679867445324) (lf 1679437) (lf 1679437)) (node (lf 1071986468854513834) (lf 1153003977508569102) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 16912449636) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 124805308317708) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974899) (lf 846764700942696470) (lf 974899) (lf 974899))) (node (node (lf 34636696838159) (lf 837765197128482862) (lf 34636696838159) (lf 34636696838159)) (node (lf 846779546229620890) (lf 927836087681400876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14430134423) (lf 124806919094328) (lf 14430134423) (lf 14430134423)) (node (lf 1153060609204256988) (lf 972878685319921720) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597579) (lf 3457325) (lf 7674701319752812838968) (lf 1597579)) (node (lf 15637815465) (lf 1144052852743716988) (lf 15637815465) (lf 15637815465)) (node (lf 954873085387358340) (lf 112156629106742) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 774698310208405636) (lf 3514795) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 17046683702) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323589) (lf 1080976068271964236) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 1153012773601722382) (lf 16980484269) (lf 16980484269))) (node (node (lf 954846693886673028) (lf 12483354682) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 9371756724247253647390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 124805308334094) (lf 1744981) (lf 1744981)) (node (lf 1024117) (lf 7674701301061115166742) (lf 1024117) (lf 1024117))) (node (node (lf 105014032031887) (lf 954862085975212084) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 837765192095285294) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288969) (lf 1022425978070679588) (lf 6510288969) (lf 6510288969)) (node (lf 17114783935) (lf 972885282389688388) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 319495) (lf 3440955) (lf 1153042463234687032) (lf 319495)) (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 131948912312374) (lf 1646665) (lf 1646665)) (node (lf 7047274537) (lf 720654015100207116) (lf 7047274537) (lf 7047274537))) (node (node (lf 113811198828687) (lf 3441009) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688749) (lf 126457528238156) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920481182758551622) (lf 963886875201421396) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194287) (lf 738678309751390228) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 15436128358) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 7896161313535881281566) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 1022407285298987028) (lf 119311307530437) (lf 119311307530437)) (node (lf 974935) (lf 1153018271965249562) (lf 974935) (lf 974935))) (node (node (lf 11208532131) (lf 8926298166) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 927837187193028654) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 1022435873809694758) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 140753058922600) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3227975) (lf 7969930293024530235454) (lf 1384581)) (node (lf 130304007577765) (lf 102266258800686) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270277) (lf 9371873833230728282170) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 7231952416195958210572) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3539321) (lf 14026940559) (lf 14026940559)) (node (lf 1080961228892078224) (lf 131955623329876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712209) (lf 1080981565830103126) (lf 1712209) (lf 1712209)) (node (lf 141303419347121) (lf 7969822183543728963604) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269787) (lf 837764097616855084) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 7527082324569524437036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002017000365523092) (lf 1022420479572934678) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693417238545760312) (lf 855775199403425830) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 810740302977712260) (lf 1135019265209892940) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 139650796044462) (lf 98962489393204) (lf 139650796044462) (lf 139650796044462)) (node (lf 1761439) (lf 855785090914435128) (lf 1761439) (lf 1761439)) (node (lf 3326223) (lf 1153035864822644772) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 1153029268558086192) (lf 548899)) (node (lf 7046766629) (lf 126452763508836) (lf 7046766629) (lf 7046766629)) (node (lf 8338874188302428700867) (lf 98962758172724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 1022425979815510078) (lf 1859747) (lf 1859747))) (node (node (lf 11476885643) (lf 3359063) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 131953475846196) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140421) (lf 954875277631717452) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 792721504877281294) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 11543814188) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 139653412798566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823225868432) (lf 1022418279878557708) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023669) (lf 972865490509299734) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615255) (lf 954858787574546478) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094124077) (lf 9371900847131911159852) (lf 4094124077) (lf 4094124077)) (node (lf 16577650839) (lf 124807858618438) (lf 16577650839) (lf 16577650839)) (node (lf 1139544861982818492) (lf 891816091050360892) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 1153025970560024632) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 10603642910) (lf 3959791659) (lf 3959791659)) (node (lf 56630687948871) (lf 1135020364117164086) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 1022438075651555408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401540) (lf 3457381) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 117660227125306) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 7896161339924160348238) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523751535) (lf 1153024868229808142) (lf 8523751535) (lf 8523751535))) (node (node (lf 47830836387863) (lf 13825515598) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 1134993975837900830) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995624981) (lf 1022418280012775438) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566565) (lf 1153030366324899862) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546511) (lf 1035926879268028468) (lf 10671546511) (lf 10671546511)) (node (lf 1135011022429913260) (lf 95664222945326) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 119311441764505) (lf 1022435873675477028) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304291885296) (lf 990900780410830918) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1368199) (lf 3350935) (lf 1153025970828460092) (lf 1368199)) (node (lf 33538393350157) (lf 112161729380396) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 131948912345142) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 828750301762093068) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842271574581174406) (lf 3539313) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288702993) (lf 116562057658446) (lf 3288702993) (lf 3288702993)) (node (lf 14027448523) (lf 116554944217172) (lf 14027448523) (lf 14027448523)) (node (lf 17114718383) (lf 855771900063236116) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893717) (lf 16912523388) (lf 5972893717) (lf 5972893717)) (node (lf 466997) (lf 8855392005370522796062) (lf 466997) (lf 466997)) (node (lf 134705007239381) (lf 1022424877485293588) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523800631) (lf 1153024869035114522) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013854883) (lf 139646903238710) (lf 12013854883) (lf 12013854883)) (node (lf 34638576082975) (lf 9371900848231422787630) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 1022420481317765168) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 7674638258362913259556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646737) (lf 3457357) (lf 8117540277710028996676) (lf 1646737)) (node (lf 103915460010125) (lf 117659421818926) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 963872581281824826) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 1153029266142167052) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 14362116182) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412305) (lf 138546787418208) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506789224625) (lf 1153024868632461332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102815008776339) (lf 954857688062918700) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 8855247897879028072492) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106488855) (lf 1022431474689376278) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 828759099197292592) (lf 2072701) (lf 2072701))) (node (node (lf 56628540203047) (lf 1135020364721520718) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196232862) (lf 7600896326860307644468) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114521807) (lf 1022431476971077688) (lf 17114521807) (lf 17114521807)) (node (lf 3277077) (lf 1153018272770555942) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1153040263674527792) (lf 1335429)) (node (lf 11342766245) (lf 138547391594596) (lf 11342766245) (lf 11342766245)) (node (lf 97926090784102505085681668) (lf 9372080995515052818484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 1022425980218163268) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 42334217707533) (lf 3178841) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 13690830902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 963882476886474828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 891800696679612430) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981044251920580612) (lf 12080685108) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517816152213) (lf 7822194193255813709854) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745107) (lf 1022425976460066828) (lf 1745107) (lf 1745107)) (node (lf 2023651) (lf 6789140491931134230550) (lf 2023651) (lf 2023651))) (node (node (lf 88521357582479) (lf 1080959577006932014) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 1135001672419639340) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287348821) (lf 124809335013468) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884832141374) (lf 1044938478381236284) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 303109) (lf 3473717) (lf 1153029269094957112) (lf 303109)) (node (lf 12550774955) (lf 116558836432926) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821735768226848774) (lf 1035944469373550646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 140751448006736) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 43433863667727) (lf 3457383) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 113256409333838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 7674728318260832927758) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546404981246148614) (lf 14362402902) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 837756398552432670) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 936826794463068174) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 1153049058022850582) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521290481808) (lf 102263507337270) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228341807) (lf 837765194645454894) (lf 4228341807) (lf 4228341807)) (node (lf 977398781112287384) (lf 1022413883576811558) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249059056) (lf 990906277968969808) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 335889) (lf 3522881) (lf 7969930291925018607676) (lf 335889)) (node (lf 90673421238057828838834188) (lf 11543511084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 7896125300132025040954) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110232232) (lf 936836692819181580) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3288473615) (lf 3539315) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 126457662455886) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040730831) (lf 9371981933915436531796) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510992464) (lf 140748226986004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393367) (lf 86870344892446) (lf 12416393367) (lf 12416393367)) (node (lf 12416614568) (lf 1035914782559731742) (lf 12416614568) (lf 12416614568)) (node (lf 134704738771093) (lf 1044959918052671508) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 792723705108496420) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894341157) (lf 102263507681338) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672815) (lf 1135002771931267118) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718556749) (lf 1022431476434206768) (lf 68725718556749) (lf 68725718556749)) (node (lf 3244301) (lf 7010591500505180471332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454317793767374980) (lf 3440975) (lf 1153049061109858372) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 131953073193006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 1080966172667281466) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 1153040261258608652) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 139652339056726) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1144040757645852772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 8560262109091584475156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550660251) (lf 1035922481221517356) (lf 12550660251) (lf 12550660251)) (node (lf 103916399583387) (lf 1135001672419295276) (lf 103916399583387) (lf 103916399583387)) (node (lf 12618104419007622332438) (lf 124805308432410) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020088513050138345532) (lf 972874287273410608) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 783718705347707014) (lf 116554944118791) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4094107697) (lf 8855274923874838855732) (lf 4094107697) (lf 4094107697)) (node (lf 139652339712158) (lf 990893079735795768) (lf 139652339712158) (lf 139652339712158)) (node (lf 3211543) (lf 1153025969352065062) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 7231970454783723536440) (lf 1335431)) (node (lf 11879653541) (lf 1080990361923141639) (lf 11879653541) (lf 11879653541)) (node (lf 117111747289283) (lf 102261024309302) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270128132100) (lf 3408225) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318524510351) (lf 786486) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301387) (lf 1080976068271931468) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980517101) (lf 140748226936846) (lf 16980517101) (lf 16980517101))) (node (node (lf 117108257235091) (lf 1089590) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 9297942726354516951070) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 1044959917515800588) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 7969822184643240591382) (lf 1859763) (lf 1859763))) (node (node (lf 10805829775) (lf 98964972421172) (lf 10805829775) (lf 10805829775)) (node (lf 68723570810925) (lf 9371981911925203976236) (lf 68723570810925) (lf 68723570810925)) (node (lf 5973401673) (lf 1022413883442593828) (lf 5973401673) (lf 5973401673)) (node (lf 141304358953151) (lf 972881983854805054) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1351813) (lf 3424567) (lf 1153035866164822072) (lf 1351813)) (node (lf 11745452171) (lf 126454441230366) (lf 11745452171) (lf 11745452171)) (node (lf 8486430125394151096454) (lf 117654187327542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274597) (lf 140752723837016) (lf 7047274597) (lf 7047274597))) (node (node (lf 81605370723245044590043142) (lf 3506539) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959233624260750) (lf 116561923440716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 9298194954321929224270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 1153035863346249742) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 1106016) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104703966975552176150) (lf 7822338308443889827870) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974708232082422267924) (lf 1044959917650018318) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 138554908508340) (lf 936836693758705690) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 88521290481808) (lf 116557158711350) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228309023) (lf 918829987938271278) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 1022424878693253158) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 1044953871544025176) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 3293509) (lf 1153040264479834172) (lf 1384583)) (node (lf 95119232770189) (lf 138550008840236) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 7896134307331279798330) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 6789140486433576091660) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3424633) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 117661971955796) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16040714439) (lf 1035945568885276758) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363537) (lf 1153018271562596372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563877013) (lf 1144001175697211422) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 7895990184446622285868) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002018649834406084) (lf 1022407285433204758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7047159865) (lf 972867690203643940) (lf 7047159865) (lf 7047159865))) (node (node (lf 88255274414894044227608580) (lf 927853682350473292) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551866543) (lf 9298239972726016966702) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103053717709) (lf 140752723509296) (lf 139103053717709) (lf 139103053717709)) (node (lf 3211535) (lf 1153022670682914852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1812062219) (lf 3211601) (lf 1153040265822011472) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 102266661453876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695947) (lf 1144016568390025274) (lf 1695947) (lf 1695947)) (node (lf 1958059) (lf 720658413281001486) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 16912449632) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595473) (lf 1022395190134030348) (lf 132505178595473) (lf 132505178595473)) (node (lf 974965) (lf 720660612841160726) (lf 974965) (lf 974965))) (node (node (lf 1302559) (lf 1144008872412823596) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 9371783753541599313964) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384919) (lf 1044959918455324698) (lf 14564384919) (lf 14564384919)) (node (lf 141304224653501) (lf 846777895753318456) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1035923583015338118) (lf 1135023662652096519) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 175926021652528) (lf 918833286741590068) (lf 175926021652528) (lf 175926021652528)) (node (lf 193520556802136) (lf 140752723574840) (lf 193520556802136) (lf 193520556802136)) (node (lf 3162395) (lf 7674674293757002055728) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286731) (lf 3490079) (lf 1153024870511509552) (lf 286731)) (node (lf 7046766631) (lf 8926298208) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 7896161325630509187124) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1044959920737026108) (lf 843875) (lf 843875))) (node (node (lf 10403045515) (lf 3424597) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 12080382004) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388921925) (lf 927853680135880780) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 720660612304289806) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 98964972404743) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 17046683748) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 1022407284762116108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811059) (lf 855771900197453846) (lf 811059) (lf 811059))) (node (node (lf 1288063580369010710) (lf 918829990421299246) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 855786745484361882) (lf 7896161321232462676012) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 118211661586583) (lf 124807187529788) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609204256956) (lf 990893083829436472) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1335443) (lf 3408175) (lf 7969849224932702535736) (lf 1335443)) (node (lf 15637881001) (lf 94568603549726) (lf 15637881001) (lf 15637881001)) (node (lf 954875284410613892) (lf 1135019264605519926) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805324288199) (lf 972891875365814352) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918813498284261508) (lf 3375461) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 112162668904506) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 9298194953222417596492) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 1153018271159943182) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087049461892) (lf 13691297868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 837756396002263070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133264076883) (lf 1022407284896333838) (lf 51133264076883) (lf 51133264076883)) (node (lf 958565) (lf 7969849206241004863510) (lf 958565) (lf 958565))) (node (node (lf 10671579279) (lf 963869285229969460) (lf 10671579279) (lf 10671579279)) (node (lf 103916332548268) (lf 918829986595913774) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288921) (lf 936838889090973732) (lf 6510288921) (lf 6510288921)) (node (lf 17114718399) (lf 990899680899203140) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 581639) (lf 3473723) (lf 1153049060304551992) (lf 581639)) (node (lf 26941055131661) (lf 98967589650476) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528773) (lf 138546787385398) (lf 4899528773) (lf 4899528773)) (node (lf 7584161893) (lf 1152999579327774732) (lf 7584161893) (lf 7584161893))) (node (node (lf 6420178585566483398790) (lf 3457393) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 131955086458956) (lf 3288719377) (lf 3288719377)) (node (lf 100949364581849158054887438) (lf 8486466160781729382484) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 792721505279934484) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410071) (lf 15436144742) (lf 3825410071) (lf 3825410071)) (node (lf 3825655861) (lf 954849988864278558) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530389) (lf 1022413882368851988) (lf 119311307530389) (lf 119311307530389)) (node (lf 974903) (lf 7010591495007622332442) (lf 974903) (lf 974903))) (node (node (lf 11476967587) (lf 126452763508790) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 8486430111093989425198) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 1044959919260631078) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 7674593222366639472676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3260743) (lf 1153040264614051902) (lf 1646725)) (node (lf 103915728511117) (lf 112161863598126) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 7896161328929044070458) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 7674674273965792755724) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 9371981935014948159574) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057660081) (lf 8117396136133673811988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404224882845061103626) (lf 918828890909671468) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124558541550600218) (lf 7600869300864496861228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834291348) (lf 1022421579084578838) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1024123) (lf 936839992696242214) (lf 1024123) (lf 1024123))) (node (node (lf 810742502000967812) (lf 113258623959118) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 139650796044446) (lf 98962757828660) (lf 139650796044446) (lf 139650796044446)) (node (lf 2089167) (lf 1022421581366280248) (lf 2089167) (lf 2089167)) (node (lf 3178773) (lf 8560262117887677497380) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 1153030368069730352) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 126452897726564) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 1035926877187604532) (lf 1613893) (lf 1613893)) (node (lf 64328477483045) (lf 1022431477373730878) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 34637770743823) (lf 138550545711156) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 954875277900152908) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 828750301896310798) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 11543830572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 138554572243056) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1022420478901846028) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 990879889018814486) (lf 2007267) (lf 2007267))) (node (node (lf 88521357615247) (lf 95666572099630) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389107771) (lf 963864884700430380) (lf 8389107771) (lf 8389107771)) (node (lf 135804116066455) (lf 124808529707088) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 936852087324147772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3375413) (lf 7674728341350577111096) (lf 1089541)) (node (lf 3959808043) (lf 102265185058846) (lf 3959808043) (lf 3959808043)) (node (lf 98530627489893313900199942) (lf 963886874261880886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1044959922079203408) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1171471) (lf 3506533) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 12483035194) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 954876377143345230) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 7969849201842958352398) (lf 7584211023) (lf 7584211023))) (node (node (lf 47832447049751) (lf 13825531982) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 1144001175226859550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 1022421578547707918) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 1153035863883120662) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819095703) (lf 1080962875541815348) (lf 12819095703) (lf 12819095703)) (node (lf 138551150149804) (lf 1135002771930923054) (lf 138551150149804) (lf 138551150149804)) (node (lf 119311374647496) (lf 1022438072698765348) (lf 119311374647496) (lf 119311374647496)) (node (lf 141304291885296) (lf 1044943975939375174) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1630343) (lf 3375425) (lf 7969876248729490063420) (lf 1630343)) (node (lf 33538124849165) (lf 113261241024556) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 1135033558256894006) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 846764700271607820) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842271574514024582) (lf 3359091) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703085) (lf 117661569302606) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 1035944469373648980) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 936836693356052500) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 16912539772) (lf 5973155865) (lf 5973155865)) (node (lf 466985) (lf 9298113863140357341214) (lf 466985) (lf 466985)) (node (lf 121510599237781) (lf 1022431474555158548) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 7969849208440028119066) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013887651) (lf 918836587491065914) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705583) (lf 963865984212058158) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555767885) (lf 1022421580829409328) (lf 53332555767885) (lf 53332555767885)) (node (lf 3326217) (lf 8560081973902582349860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384601) (lf 3490125) (lf 8560262135479863541828) (lf 1384601)) (node (lf 130303739076749) (lf 11677728814) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 963872581550260282) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 1153035863212032012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 1144040757645852768) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419117745) (lf 7674701299961603538964) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671579283) (lf 963864887183458348) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559963) (lf 9371756731943835041836) (lf 105016045559963) (lf 105016045559963)) (node (lf 12618104419557713788998) (lf 1022435872735952918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088513050675347548) (lf 846773497706807344) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88858040197222780681601030) (lf 963886877416013908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358201) (lf 7822257255745224917044) (lf 4228358201) (lf 4228358201)) (node (lf 14430101663) (lf 972878681226281016) (lf 14430101663) (lf 14430101663)) (node (lf 3293461) (lf 7969822193439333613606) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1153042462697816112) (lf 1597573)) (node (lf 11879653543) (lf 139646903238756) (lf 11879653543) (lf 11879653543)) (node (lf 97926681079912863791333380) (lf 927843783054671926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 1022431477776384068) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887652990688889487364) (lf 3277145) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 13825065014) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 8855401037858544992332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 936836692953399310) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 12080021511) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 9297933719155262193694) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916739) (lf 1022431474018287628) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 7969786155846221561878) (lf 2023635) (lf 2023635))) (node (node (lf 105014166282391) (lf 1135002772535476270) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094074925) (lf 1144008871808598060) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 127558583844968) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884832075838) (lf 140750106132540) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 565253) (lf 3522869) (lf 7969885253729721565240) (lf 565253)) (node (lf 11611234443) (lf 117658348077086) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 1080980466318344246) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 1022438076188426328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81604190059559036492267526) (lf 3359083) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 138550948364346) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 1035941170838765646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 1153029266276384782) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171548823) (lf 786437) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 9297996769550045495326) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 1022431474152505358) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549845) (lf 828750302701617178) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521290481808) (lf 102263641554998) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228341791) (lf 9297996778346138517550) (lf 4228341791) (lf 4228341791)) (node (lf 119311374549144) (lf 1022418281623388198) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249042672) (lf 1044949473497514064) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 79791760605869320014184452) (lf 3547567) (lf 1153035866433257532) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 11543543852) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 918836585008037946) (lf 7047094345) (lf 7047094345)) (node (lf 128108541313192) (lf 972865489838211084) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5435957263) (lf 3252619) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849709) (lf 131955220676686) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448463) (lf 9298239993616737894484) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510992432) (lf 6789140490831622602772) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877015) (lf 1035914784774340638) (lf 14563877015) (lf 14563877015)) (node (lf 12416614552) (lf 1080950779504525342) (lf 12416614552) (lf 12416614552)) (node (lf 121510330671253) (lf 140752723279892) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 828752502127525924) (lf 17114783959) (lf 17114783959))) (node (node (lf 88253503491431971867082756) (lf 1080966174076698682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672799) (lf 1080959575597547566) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 1022435874480783408) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 7231952429390097743908) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138699) (lf 3457359) (lf 1153035867104346182) (lf 1138699)) (node (lf 8707655931444491223180) (lf 138550143057966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 1135009369001033786) (lf 1679563) (lf 1679563)) (node (lf 1941675) (lf 1153042460281896972) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 819296) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461164236816) (lf 1144046255204073572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464107209818288) (lf 1153040261795479572) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627475) (lf 1080958477495304236) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 1144008871808253996) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384979) (lf 1022408385213284378) (lf 14564384979) (lf 14564384979)) (node (lf 114852565098911132447113276) (lf 990888685782925360) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486285992611741450374) (lf 1080980467727859796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441185969646010416) (lf 9371783757939645825076) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332555800657) (lf 1022438074040942648) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 8117504232420335550502) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 7969840217733447778360) (lf 1597575)) (node (lf 12416524453) (lf 1135033558861054054) (lf 12416524453) (lf 12416524453)) (node (lf 117111747322053) (lf 1135009369000722486) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797121270329483268) (lf 3440993) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318524477583) (lf 819254) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 1135019264605683788) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 7674584203072756809742) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 442375) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 9371729702649489375262) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 140752723214348) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1153022669743390742) (lf 1728691) (lf 1728691))) (node (node (lf 12819112095) (lf 837768495663366196) (lf 12819112095) (lf 12819112095)) (node (lf 103916399665325) (lf 9298239971626505338924) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287332425) (lf 1022418281489170468) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067247) (lf 990896382364319806) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1613957) (lf 3473719) (lf 8117540271112959230008) (lf 1613957)) (node (lf 12550758563) (lf 131951999451166) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 1035945568885194806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 1044959922884509788) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 117661435084876) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 9371981930616901648462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 1153040261392826382) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191877664902) (lf 819205) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407757334) (lf 918821191845249054) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 140752723230734) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 972865490777735194) (lf 2023543) (lf 2023543))) (node (node (lf 10805772432) (lf 117656670355510) (lf 10805772432) (lf 10805772432)) (node (lf 8523341879) (lf 8855355985369596788782) (lf 8523341879) (lf 8523341879)) (node (lf 1810587) (lf 1022425978204897318) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 140751985180760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3342661) (lf 1153042463503122492) (lf 1646727)) (node (lf 103915460059277) (lf 139649520484396) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270279) (lf 927843784262795322) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 7674584201973245181964) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328744) (lf 14227865684) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 13893165199) (lf 1080981565830070358) (lf 13893165199) (lf 13893165199)) (node (lf 132507191877809) (lf 6936804515414115024916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458905) (lf 783720902088310828) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 783720899605282860) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 1022408384944848918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693418338862825560) (lf 140748495519780) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 99517413499043) (lf 112159112298572) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866527) (lf 927840484519755828) (lf 140200551866527) (lf 140200551866527)) (node (lf 138553297895628) (lf 846777891659677752) (lf 138553297895628) (lf 138553297895628)) (node (lf 3244303) (lf 1153024869706203172) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597722763) (lf 3244369) (lf 1153042464845299792) (lf 9597722763)) (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 9372080998813587701818) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 7010438366023221690382) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 17046683744) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178579145) (lf 1022398488668962828) (lf 132505178579145) (lf 132505178579145)) (node (lf 958515) (lf 7969687076654419230742) (lf 958515) (lf 958515))) (node (node (lf 17044242358287) (lf 810743599364210734) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844221098) (lf 7822338316140471222316) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 119311441649815) (lf 124805576917028) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224522429) (lf 855785095008075832) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1384489) (lf 1144030862511161428) (lf 1384489) (lf 1384489)) (node (lf 175925887434800) (lf 8486421107193269551156) (lf 175925887434800) (lf 175925887434800)) (node (lf 193520556802128) (lf 140749837393976) (lf 193520556802128) (lf 193520556802128)) (node (lf 3195163) (lf 8560118009296671146032) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p39107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c469870a906323bc41851f991ce1f6a8fbc3b9077e307a89ac74f0ade44d430e487d90fa1f4e47487d2a3eb03b403a51f381de01d28f8c7d311d21fd2504ca07141201d244bc80d0f8d1f2e02b87cb112d47be3e488d710fd47b61808352a3d7012415e480f91ae203a50cca17143201d28f4d09307ed479e0b18074a3cb08b41ca8366a3c70b5c8f0c6c50571159e0a3814f0ae1157e2af87110acd477e8d885cb0d0a148c2908237046600b28eec409080a15728edc69907361dd28ecc2fd05f611e28afc6cd22bd475e3aa86c70f5147563b583cb11450d063a98340a25f176489751d381da06f28cdd19b0f51223e46f888ea3a3229443c51cf90ae212a8e6c83f116b232445a51338ed60f2c899429585860a528e5c76b05de0f241b148f991f221043c9c7690f261c141b151c991d6471e47d88f90f21471686588eaa3871dac1d99132a38303c428691bf80e60b928dec193037146ee8a68684a3731a3c89d51b791de22728a8c3dd0d9a1a142e48483090245441c3487191d623ec43846218c0e18828c9c3c5232546d63a486b30f2146ce07180c8a2a30bec8a851b18cfe1c6c2e54341825e0d028d7c42d0c3946b638982fb0aba107401651ab84460d728d4c6bb0f2d469e27c84e2a34b0e6c16183faa34711cc25a51a188ce01d28abc4770a2a175c2e5508b83760e1484582fb22ad467e34e87b48ffb239c3fe48b98f96015a0ddc683047e09040dd4873917223bc43947c38f86207a8cec69f0de1466e38c837ea3331ab43c848bb917619ba8cbc6a122db11f48b651958d8a0ad28c9c7670e961e523dec7bd11d9464627486d8a31f1f0c4758770a31b08ec342518b8e320e1a3cbc7690f2d462612081790709461e036918580e206da8c1c6b90f2d46063b3869907360b0c3ba917f87f645f647688ef10a145ee361910a91471d343ca47bf8f7e228a8bcc105028145de35691758e9a1e428b9c175070916ce39b85608b5f16542b845178b5e01c42d942e18a2e146401642df85c201ac16f51718d420eba8b7c6bb0ed21d341ea8792a2db1b0c342447f88fe11ec016516b8ed21dbc8b4d13922cf1da43a486b30f2545961128656a2c7182436484390eb218da8b0c7ab0f51457e1ee87a8a2bb182430681f6916f1f0c45b866ea2b719bc47588fb116d455e17e848322ad4566047817722af1204016447988f211d401651558e42102e047840b021a00b28a9c3a30d4a09d28a8c2fd0059453e16786d6a26f44dc47f514d8c161834016514b8e961e42436c8c910d945260b681710059451e36b914591da23bc4615143a12223028a0c6a7221544fe356913d8ed21e4a89dc2cf0db144e689688f8a2571da4115912aa26f237c4594621885a188289ac8b511922242895c3c305861e648958292a2670bbc1b15131852e19b426447918ed21e42897c7370f0921ae47c88fb10d544b647d88ea90532324414512b90522324480512983ea1b2c0fc5127809a07d436590de8f9722fc3e54625880a10f2150c04d0c4a0a840fb432f807a08540e281e4864b0c94389832ea24b03b40df40a58072099c052410382060404390512385ea0dfa2bbc5770af61c82890c06d00d215442da511fa23e3ef422b8fb2a23f116422a8fb6a23b00ec0ad8074a1f318ac23090f88c5b18243168684a23707140f14407809e101c239843aa233182c2115117842e085413a51159b1a11246c744d989b2101c21d511385520dec0e58242a22342248878441087e134420284b4a21f116c22e84b4a1131364844510d842208347b682631ead442e11a8684a2131b242398684a1e708c48794f53840608247a950f9809a43e2883c04d043201d2882c0ff0245440e0bd837b2203172434250ff81fe056c09150fd84621a9c87dc4770d0943e60fc802b087d43de2c485830e4143d622e84d10a1543ce36582b6a1e33f143698fb8a1df1e8c7bd50ed8c121d5439050eb84da438a874c6a704e9439e1b7817aa1cb11ac3748658a1c700e4052480d91d2203286ec04d21b9437e10a90dea1c3057c0de50df809a07140fc50dd83f2005403a486191ce218286dc7690e9a0f5c3cc50d988d601d286bc65f0eee435647587c31082233c1b1866b0e15197e32f86630e160d8c869c8d311be2112868c0690b61433e28885950add43360b781730059432e47d88408a131da4177874d06d642c43c945038a0601b428450c989ce17fa853c6050e6a1a5485350c7868a0fe2862c2f50659430e2ca85f8a18319dc3c650bf8fee235c3ef50bd88ee172a85dc6a308ee1e3442ac7110b951f063e08854a173424444d50b7825e061a85ac2f5216716fc1c250ad8e621a641ce8770a14714542e548438ed242b43e188eb2146210c3de88fd0f2a1e5c37e865d0ee1428e1b286ff214542c647e90af91de210a856c769108223e41b287050f2942ae2e685fca1530bac1b150a783aa185a852c4e70bf1428e1b386630ee142861a3876286af1da435d822b0f2619bc47e88ef11710d561ab806f06a9427e39286970ee1427617d81f8a137166c3a290998e56425e1a68762a12b0b0c35d83c307ee1e4c849c84f212323ec47c508f8e6e1e32846c7bf1205422e2e5871f070906ee2e585210a4600b20dcc1b900d206ea844c4070885421e238842d0989194e034806f05c9194632880730ca5) (ReplayFast.packedGroup 6 0x49362bc85b6a4271efc2fc50c38ba2430a901c5dd084947f60828138a3eb1ca42d0875ea3cb038403a51db8d2e174c8b551af8826184a8d6c6a505bd45462cd875ea26b089432c512b81c6033281bc22b11553fbe7f7861b206d4446202843ea21b18f43af51038b2e1d7a86bc2fd235942a60d49102a12b00c490950878476454247dc76721ad23be024925c8cc3181c89a465f8cc2197a474c7692129239e3a791ae91bf1aec89548dd809e444246bc213221914261e5850891ab1ad484348cf8ed24932266c49d099921e6303887891931dac85448c7808647f245fc607240522f611191f491771dac8f248b18ece476a454c15506a5228e3b488a286cf1dac1b346138c0a184a089c03302251876303861c83b300d40ec41db806a076a0ebc03503ad105e01b8416882b00dc20a4419806e106204dc03101350276018809c812f00c404b40998062026204fc031013d04d602181348267010c0994131808604c208bc033022d02de02080b68177010405d40b9808202e205fc041017d02f602080bc83e301140f841ef808a07ba08cc0330231106e01b841a83bb00d40ee411580660452218c047086110ce0238432885f011c2174435808e10d23cac7690f29187e303861e904323bc410488591de2212452c8ef11511f3647d87cc911b23ec458488191f6223241cc8fb1071201647d8804903722fc40d4811917e20423ebc8bf0fad1f8645f87e090cf22fc4404865917e219a42dc8d710b5206646b88188fef235c3fb47eb91ae1faa42bc8d710c920de42b88369013215c404488b914a222a437c8a510dd201e45288069157232445d48999192231a443c8df11b920ce46f88329107237c443485f91be22aa426c84d10bd21a6426888290b32134434482d913220b240ec8991039204e44c88128f7323a43dc481591d221623ffc8e90ffd1f3e47388148e17235438547cd919e1c2a337c8bd0cdd015e3e780568f8f1f3402b47c58f8e015a3ddc7c500ad003e3dd800e8f731ee4007526588261a4c3998499012609ec0e886169097212c42b9263920a44f28c1c76923050d8e3b5836286d71dac1b543658ed60d921b4c76b06d11dbe3b3876e8eef1d9c3bb47758ece1dd284fc767213d185630286148c2f181430b52538092494a8fdc04b23f546ce02491b2a41b1824906523f8d3e48fa8f1c23123c50a8610b82a0a24f08548935129809a44a2052c0e9014918960278624a2a708d48a95179809645e2930c6b922954226027908889b3013c26c511b842a446a889c08d222543fe01d90fea1f3086c87c510580764412872c22721c943ae04090ea83eb01340fa41f7809a07da0fcc04d03f107f602681fc887f013c21f4443809e110a21ec04f087910ee027843a8883013c22041fb809a07ea0f1c03d03c54276026909ca177176c85d40ab807202aa053c039014d1036305840c824f00ec093412580760492091c03b0245032e02480ca819f012406746378c1218da09dc04b027504f6025813c8283012c0a0413f809604fa066c0490199031e02480c68193012406440a9807202a2056c039015904e60258138825300ec09446358c1218d2319c6090c6518c6304863083d300f40f441e5807a07920f3c03d03cd108e01f8422884300fc2104427807e109a212c03f084910a601f8428a15b1d9c85644cf8092133a921c03d24854876350921ca2bb01348ae5119807e4462439c8730cdd49361ec924ca4bf03747c1525d818e022492dc08b0d092e7e02b81130fd21f1a5b0cb9f05920b3c5b04b9f97ba0b0c5cf5259887e182c2048720a4af1c84087908ca4ab1a04120823f0e42147e28e851f00594236340867f01224532266c4cd0a0921e6359861e8f331da435c84c90f32423443c44cf81ca133c929c08b01914946024804d056d493e34a81d504a1493635b87490f31492e306868103ca09da924c47109ce13227faceb305123fd2923c5130ac549160b081bea487017400e81e4a4833e6474984c31f3548fe36184f90ded488e1e591331096215c911518f8ece463a91dc6070d6e1d4491d523d8e5a46de11788f9879e23e2476d1b711d948ee0f6861e91f31aec420c76711f11f0e3e18840a4731cb434887718ece1dc291bc23504ed20964648824a46b3f7c7768307204548ce41e88f0a4630efc1e18980a45f17ac1f15093a1260fe2916c22f23851dce3b38772a15308bc854522b84b21a12896c6bf0de523e63b8912d11f121de4648876a4530f0c1dc8984a31f463c420522791ee1f041fb51698ece45a43b8482383aa208a912c2eb0615488e4829166a443473490d48ad861620d645688c91069487e116838d2385487601c803d05ae08c413b48238e6a181434a82c304560e5c30a82511156237c41148b3858622ca90dc2e9068a0ce290cc67d0ded434e869870aa42f08046e351ffa3fe015a90ac29d05460e1a909c05723fe027a908c6c10f51483e01c803d0de619f413b520d8d7e18ca905cfdd0c2240d2904d0cb109d481e2e790c2916708ac14948759166237c43a5205919222b23edc04111ce1f6c05c52038d6618723e4c8d70f92015a8f7d1ef00ad225e02b889703ad480645588df11e1225644a87f391ce1fca8fac15f23e9234647788d10e151fa647487e8a3ff1f4c3e351fd81ee04ca8fdc157027120f646f883c91a7)) (q (ReplayFast.packedGroup 6 0x1fc06f80c88f2742448658792a7e71dac38393f19156211c48087928e0f1c0438393efa27a4fb68588362a7d708740f25147a28e1dba9f4c21f03c54f9e174834506154f9639785d10ee54f8e07690e0a34300fc8d053e18a72221446d53df910e1d829eecb7b073631da9edc73b05c2158a9ecc65d22794f5e3e688d891f70bbc47d482190420fda9eac15b06320d729e9c07d01714f4635d822f10814f3e0ad832c9c4338846e2861b1c714f362998114a797038c15188eea79301c4039835aa77f01ac9df53c782aa0d6a9e2c6990e5e1dc29e1d2950ee522fe3a49167226e22fa9e0c10f00594efe034835aa2d71c948b553bd80e20d6a888c45b22214eee44388fea773070c0eb53b784c6078a9dacd55061236c29d9c38b072e292a9d8c2a301c60b729d7c72d22d54eb601f80390971419e833904307e640529d5c74d267d4e9685c85fea6f70e643b945fb8bf617349bd85d90bb62bec588936112061efc2ff8ac7274a139c2f08ad6a7530bd49ccc38525ba0e029bdd37b0bf61eca9bdcafb273217ec9bd85cd0bb24e929d3c23527364dda9d2cb1115e22b941e292eca6f74e642f08afb0bb6140c0be81b926f54e8e0ae8128a74308d41c1537b95ae4dec563539b8e260e1281bc471206d4e669cc8b0f0b9a4e6c1c48aa126ae4e7e47e87bd27114e6e2df85fb27354e7617e8384a73705f40dc8f9715420f5c7d083eb04760e1417a839915194e662fd8b10a72f0ef47d051e5a3ca0ae29cac0e701594e4e0a9813ea7230384066538f82264e363f487f4a6e31b243424bbf81be02b2449c6bb227917ee0be93710bb2176c2df85bd0bce178c0dc8aa1077a17ec3bf87a307064c8479d824104763c1c067880982fe3a4a2fdc17d15420ef40dc85cd0bf61b341ee823b233636243c186848bf7140c57d938d15ae1d4c09783bd15ca16542d78893111e202444f818b0bf602d42738bbea71b4e347dc4821904221429b6c3bd26d94dc63db8afb161e05f455083bd0372178c2f385bd1f421e9c1ee93710bae140c7dc938d025e3c4c09f815506963e229b8c17d037236642e685df22824dc29c6ccb3192f139c64b48818b2a22042d7538b841a22e28c5c3dd0476462c8af53898e4a1dca9c3c5950bf94e163499344a7071f5c3f6436585d60e2c1b2538180d20b8a9bfc23b070d4df63a08794a6db04bc3a9936ca3370f748cd537b89ce3ee29bcc3551efd4dde35283a30f0d21f643e809aa6eb1a5c3ba5373820a04ea440c5fd1102226a9b8ca5b14ea4dbe1e09180a6db0d14174833aa6d7240c47a87970f2a197437e876e98b331842738c58a6d30e843c353678d4a1e1a9b2c741267d4d8e39d8720a6c34d5c550535f83a218529aec6c90eb210e4318535b88da196a9acc1d50e6a18529abc3d711454d5617488d2a6a70f648d45351872623229a7c7390f0d1dde3318776a69b08c413c534b84620ae29a4c2310d094d1e0ea830aa68b104c30b50c78732431a9a1c34b0ec54d061b98720868307b41a0533f8ede44e43ca533d814609e299dc60926731d64390532b8e621a64995533780fe00b299ac6990edd436e35c90daa66704bc2cb8570a663054409c532f83da0a4a996c75103da48ec8e6d1cd06714cae1ce8776a6530bd41c050378d7a40da993c24107054c9631c8632a647221c3b15321828245e40838380a63f01cc03785b8a63b02d435e92488b5f14442d7531b8e4a49ba98cc68304f14c5e1778364a62b055c09f531381ce12e2988c21903f54c3e035806f036d466e366823b233546ee0bc817706f646ea8aac7a10f3a4554885530d80da06f2985c4230abd4c2616183f6a60f144c2b0530582be0d6a981c7bf11c54c06034850ca5ff0bd419452fd82a604e297dc7e90f894be603485b8a5ef0e843c652f5871a08b41b352f38d9e1a12978c88710894bbe2888538a5db1d2c2ca92eb8f2a42e42fe52e986de0f9a86bc51522ae175c0bc90d6a5cf08d41bf52e585ea1c82971c72f0b2a4b863b992df91da17f296ec23b07d547be8f784f4a5b723f43de876ea5b31a44396876ea5af022406752d5846a448a969c08321c54b1e3a092c6a5a3077c13a52cf8e5e1d2c2ca92cd913a17f2965c69907361dc2964c3d1045a0d9c8588794a58f0f143ca52c58b3617f244ec89d11361ef4848876f0cba1e42961c1b91f414b0631c842b0c61425e2d09096a57f14542ae52bda2721dc2445c88b11e94aee0f5842b0c6d4ae60dc8fbea56f101421d52138ba649bc273921311e94ad63b891c506c9222634985950e6614442e784130a7212544368888a56702d475552b18d8e1d5422f846d0c614abe36387550c6e18c4956c21b0cb54aae289855ca55304e42c852a7843607d2952c415109a015a951c7270c254a86473875f253f223446c529d8a2a107c2eb855ca5373efc7d8856d1e254a661a18326a52f021c06352958f7a236a949c21f06b54a460aa8138a51f058c2dc528d844e1952945c7270c7a1d82944c2b9057608e40fc528782b6048a942c23b06fd4a0e1758364a503021c067527f8206048a93ec63d235f1a4c8d7527b8f721f7293cc1350fe61eea93bc6a30f0949d604391b2a4e7021c06452718a72222c457526f8ba649b634b876ea4d71a8c2ed878491ab139c46a526981ca0332933c6a30bba1e1292ec0ef036d) (q (ReplayFast.packedGroup 6 0x1bc0a9843b03ea0ef4a8287a50c6e29cc2168fb0aa0b475c7cc842d14e5540e531812f02fa539aa80c71f0b76171c0dd8386a9ff226445754fb8f7a5082a7cd2cb228a22baa77d2950ebd4ac62f18a6ca347468c53c92b10bc6298c3a98a6ca56353bca7c8a6f234629e42f38a6909d629b436894c50b364a8453986092562140c23b9141148a53ec30054fda9b21b52a7dc68f09d61abc450889922754ac65378a6d0b36468c53c85e714d213ac2f594fb0f464ac49c0c1b91f654ac68d18a7914de13ac36892b1286216dc0b193811ee63e6c1f98f82a9f729bc536859b20fa4ac4a188fb8a9f3468c53c94ef0bd6179c5378a6909d61b1c3cf8a6d14d229cc21681b91f623ee422e8440a5431abc3038643254153de0aa813ea9eb223447554efa34653baa79c1df118553c62e3908aa347468c53754e58c8e1d7aa42c3030c29468ea4291a2a9831a8ca48c5db0f19468e356879111fa1ef4a488a77120a1f0447f8887120222648d1838907460e845228a61059e0d341ff51a38d5a29c432388af23461a9452251a38d5a1d0453794c529ca1d7c2d08a6b29da299c8d194c0a9db177484751a38d0e1a3c8d18a44a9d353b4a7494ef8bc629e2a74c78f0e7253a2a76c7590c12146c39082f50bc653a2a75c5d9211d53a653c8a6314c20d1c1df83550bca53a41f5902ca9d329e43a687590c1229bca6287b50f2a23fc41e8887212e1d842d0863914d64834289873703d61c841738338a213182488454e783723c4aa5bc7ab0f0d52c631d86ab115d52be10e82dca91b53141cf92cb1489425ea6287628ccf29bca6291a314ea1eac53c8741296e1e5447f88870cce423ca0e8a6b212e2982333d1a314ea1eac53c948d0cce1a4c53846678b9a52dc3a08a6f0cce139c534879512061efc2f092c514d9199e3a094b10cce1e542e6890110da12545388413295d52c63a08a6f296e44f448187bf2961539646094e3a12252b2a70d4930ebd526e3af929f0c39468e8d18a70a91b176c53351a3a346173453794c50c8e1a242ed8a6709de526c90288990c2a1b540e886672919526ea62949aa91b21b444c84970db6024ca4651a394de5314847941d14d6298453885a1069a191c344876511c2236c4719205113220c43df86130c2a103c20981d114ce538415f86d70db61abc27291a314d15386538908f14d6104c533840f283a298453794c522a6507c53284b505d60e2c272830d0a6e180aa6fd13d0cd20d8aa6ec833110e234c186852b0ec5536e3b094d9910e2312128c2cf04a148961a69224a29f1d6431848af8d1e453a437d3bb2279126624c886f115d535e11081e8a9ab119c21447cd85d21f32a69c467084553461dc822d27dd533e2169261120221dc26254cd8bce140aa65c34b0766487ca64d20907ed531e16783f6a98b1c9c53854c38d5a1a34a60c4ef0da952fe1dc8794a97b08b41b154bb845a2912a5cc3a10bb21e32a5bc3bf14c552d61b191cf120a4df2a4dc8e12935529e2cd94b30ec5526ea5994a729361d82a59c34b14c552c62e686030b4252be2ec8a6aa95b1ab4a55c7410f2152a6113835aa94f1d1c531547b8d5a1d04323947b2279529623b94a38902108aa50c3d7216d4a6648088ff240a221c30a876103a24a62a4fc719064d5276a43890091870bd4862832702b60492452c8a511854f7e9ef88fea9231a2c35687410e4a1dbc3c8890111fe226444394912937191c53854998c8e1854a498760a92f144c2db54958c8e184aa49c8a511b5524636a85f70ebd4d7e902935ea91f058492e548d857e09f2a45c38f2471522631d8612a90f226436b54858e9a298aa41ca45046a448c5d9c38502ea0faa5d3cbb307962e9aa40c73107261dc2a3fc17522ad51f68a18790a8f7450c36a54798ba21cbc3b7547782fe4ffaa3ac30703ad51ce09e94718212041c390546f80fe037c87180a727ea031ca1ac4730d9e50d23f2c8590fc951b6070818f036951aea2e87ba897f19c433d84b8896f12fc33a84b6896712cc2508684a8d30bec11f8384a8cf111c201811528661052a32c15902492176409885ca8c7186c0f8546182aa517e10c8358a8bb1fcc3e7813103de05f413f80c6a8b71f14a2cc7e90229515e33b86830975515623686568ff721643fd545382220c1c29a856306563022416c7c7105a0b42a28c3c3076a0eec610544f882a21343ec46598cb2513603785b6a89701a42db544989521432a23c0eb0a154e060379380a88b04c4a21c00b03dd51060af81bea87f1184220543d82c250c4a1dc06d037d50e6338867b097550de2d0859b170d50d63539348a86721343f8543182c216da3fec0f90ff950be865942d909e0fe2a15c07300d6142a3edc07d0fb547ee08291faa85303b4171942780de06faa12c0e72489451e3459146a84711343e454218d161cc41cc8770a83f19d43418274a83b1a9439c878ca837127c2558684a833082c01a8043028e22e22a2c5450aa21c82a0bc477097550560858720a82703dc08a41c983920792a08c3150245503e10a81f4a81b154c092540b8226001404b54098afe04f2a03c0ff0249501607c8114a80713442c5843aa803020405353ff80f202e404c93fd8fa61f729fdc113271a04ca9fcc54f024905a607d816902661fdc40053f78af210ea3fec07b012e05a43fe87d0a7eb) (ReplayFast.packedGroup 6 0x1834038807308da11941ae81e51b2e12d46c58d851afe1844246834d17f9552e6cc877f2a4b3654a928d92aa931834aa3c22103c955161108276aa87387c29a8e3caa830b6c37b553f8c1610949339118aa7b182c2a58424a497018403580eb01e2492aa9dc61b0da62c22a9cc6090c1615e421f5537851220b2910c751077648ec0f69220aa6b245448c8074aa6724444898074aa6301ac037952f837e3662a96c4a32a57118c211552985b2089c3795527866a356aa92c5f71b1d548e33f871b0b963b0601d8ec0aa4336c46aa83071bf1547e0308063037d54760ad8128aa371824a8b8ae4aa33015c426841aaa2f2b8c31d8ae0aa2b18245468a8b0c762a22a89c12301fe172aa88c46301d6129c286550f8d0209dc925806b00de08840df8d96aa1b367c3088de8a8c351840af8061037d51260759448aa17058c03a95098446087c13b550581d61412a81c7cf0f7553a610f81e4a98b1cd4308830aa97336146bf83071a85518675b9440a8130b5c3794ec181fe02048a64eb98c1201c403786549d6f01ac07680e724953a8603581be9cf7153c9d149f582ca172a4d5c0f10a151f2e3568796863f010c18f8e848c5f1f2c2d445198ce219dc15c431f8a32011475294611d56011c75c89f50c563b0418f875d1d7d0c7e0228ea51a7e011c75c89f50c5e0c7ca389408863f011c75c80451d4a27d43158ec10c5e146418f8d3f0e2651841978eab1d421d7475f85450aaa3adc4d58e7a93eb011c75c80451d4a27d40fc802728123afc28c94611d561d7476084610cad50260ab940893eb011c75c807300de27d475f857f087e00a409e49f5808a3a9410c8eab043652e22c3c0fd024514660238eb90b16161c28c831f0e76011475280471d7234fca81458782a63a7228cc587008e3ae422f845b00e20c7c39d85630a26146409e458780e20c7c39d80471d7234fc07e89f51d560c3c2c349f5863e011c75c845f00e601c439d94e88b1f1014212431f808e3ae42c580451d4a011c75c90f91d82541475f831f00e201cc3ae835b1d550c7ea828ebf008e3ae40228ea521f23b0418f813d02aa531218fc58f005203f473d9509084a3adc29a89f50eba1844755831f1d4154260228ea528c25312a82c0471d72055c22f85b493570c1c30889aa8b1f011475280471d7234fc2c781570afe117ca81c13d005251c4317843ea9d3011475280471d7234fca7481f9004e07342c3c587027953a675f80451d4a011c75c862b29731d74760458f9d3a054c75f80451d4a011c75c8d3f297218ac3178ec128e204e40cb8eb30b1e4c14a62c75d1d5552e60228ea5008e3ae469f94b90052009c08381f90b0e01cc21f54b982a6011475280471d7234fc09e81390b0e065c0e68eb303f2163e10b82191d4e0fcc75545878b0e163c39054b3843207e2933c73724cd529e07490e2a92b0bec11f837ea91b056409152a78c6e4a9c31854838272179409e4bbb89de13ac5dd50d7a2ae175c86b53798d4e09ea86bc01705ea1c7c38990d7083a15949b4c15d22094c8e3939494a62703bc98951c98d3e14048e3c0e70975468e37386df0d0944860769244a12f0efc451834b264623fa539c74d227929c68e388d894cf0e649f2412ba34629d40958a6d14ce29e4539912114e2425c53b869d26d1425e0958a6d14ce29e4890874105ea472447f88fd110e1ef4a46909726f229aa84bc74114de168484b51c9825629b4533948314f129c63a087390e7629dc5358a710d2217845378a6928f21ae48e4548da2420e84a468a76a9071d049be8791078a1ae451485ef14d129ce5398a670f6129cea418a6b025629b453785a1294e53a453954a794ce29e43a091b511fe221c84bd4b3212d520e8d18a7522421ceca418a770d3a52e2a41ca6714f204ac536912105ea4bb453991b511fa1ef4a62948d2596520a9bcd2ed14e61ceca628a7126c71a4431e9298a5db18243ac86faa563158c2578560a243299c95883eb22414ac609585e514d94486530834d14ce29e451481b9078a4de2533c12b2561291634e83a1269d1bee2899362825704ac51486fb0bd629e2473d2bd0f211bee3a586fb0f2223fc4438a6f0e965314a5346fb825628a42f58a790d7217a453446f98df619c437c48818c0e239a095c17d0ad204ac2fa847d234629d43618a790e9629bc4888913078a06e43ca88fd12061ef43df8881148a299c34f91bb22ae29ac97685cd037646c43424a45a34629d4a628911122649bc53b869d23764b142e685cf0b961454535488188fa468c53a86c3298a244448995011b122204533926f14ee1a74342910b048202ac2cd92c51ca2124430048819b1211f48d18a750d8615a4a62869f09f245043428a4504824b2c53b85db0b9612ec25a859b06ea438c7ce91210f1904ae537817d234629d4a62891112261b042f38a692a061eac3d18a77037254043a2859b2426299c23b869f0256541444085cb02f24a048a691410d0a29141ba839b2a0f3c147c581851d212206537859b0e8a15a42e685bf0bae29ac28b88811f3a060479f550588ee05dc17e838122ae172c1c48a6b0b9a4b8a095c4770ad204aca82813b02ee455c2e58a6b0b9a2202a82c06f00d205540ab8d931f3a3e148a083f305ba3dd2a81c5e714d2468c53a86c102fa15a45319503028204fc014802700e2)))) (q (q (ReplayFast.packedGroup 6 0x3682ac7cd851b261d746cb556b84c61a94163868104f255ac9de958d82b2562e07381beaaf701bc0f08128aad71a9434082c704ea098c387871d0c1a0ca40f2806b00de06fc9decd851b0e0fd46c1426384c647fe3048227277a195a131c6a50d020b1c304860d2ad6098a333c4a9014d098e3528681058e1c3c3c687872af647fca9c86791b02098c37784a901d6360c053807f1a4a0adc144866684c71a9434082c70e1e55ec8ff95390cf21c7437a822304c64f3aab1c6092ac54f3e1aa93cf06b5562610682071b35561e22b84531c2d225e0e18896ab0b03fca0085dd024956069dd9166a3ff1a9438782c70f0e1a04abd95390cfe09e437791ff097255fa8ffc60d0d4a0b1c340827b043e1824387878d0f0e55eca9c827905ae07dca7483010dde0c7430582452b0212142ee8425088a11946cb8d051a86363c6c08d930062036c04f8045040e05348ff55818c164464213844508ca14946cb8d051a86363c6c08d930062036c0228207029a56043e255838f921f143ea940b8fd2502aac0c7e9023155fe3048d971a0a363c6c5848f2afb2b1431e8ac2aaf7057c0df80ed01ce09e2abcc557095e109aabbc5e70f6955d600c8059014d55ce18e94e8aae3056cab7c22306b555b603f80caaad7445c0fc554ba9b21b5aa9cd54f1b2d54de3699536aa6354c46ed82031b8d54c610882071b69543e22f9538a8f701c4039835ca8c31a24a3d4eb782a6065c0da4c9180c23ada647c15902512256648863d191d16a609988950b51303e30d8db697eb03fc09348bf81a622e22c3c1510b0d0b1e1d2867f0e36182438786a517ea5184aa5951f1b2e0b1c32b846d08d6119c6c98d8f1b1636643bf8d950aba12d4246853119190b1eaa586a5074a2fd4a30951f1b2e0174032806b00de0894a8782c71d8204a4091802122ae029a163c6a5074a2fd4a30954b2a3e365caa48d7f043636040e18045044a360c6c2820b006a18243288c0f048a350ca5c814b28ea202c406834b07e654c43e786e90f5607bc6c78c11058e22fc22487c4aa3f1824306951f1d6e06fc038806f02b2079432b95211bf20d2c5f2554ba8c22fd41d2871b0c1a182c38786a50c72552c6c2951f1d6e49140df94551be201c403781590efe07942b08d491bee1094299950d1999552e3048c0f0c7a0d346064c0f869a303aa30cbf5074a1a94a3095692a96365aa9fc4632a7d55a630482270cae01c41ae54e98c1a53a2aa5c6092a95559e6fb875d1c6d55861a68a86aabb432c417554b95ee18f457c4cc78042029a5fac60917ea331c23495612aba0e946cb83552a955596269843caa971824aa59563951618f4544554b869a3612a94c6111b15544e0b1835c9ad7011c0218d6aaa13029c04091b0998f55745fa83a50c1a331c038807308d6118c1ae81e52ac65154094877f2a96492e6cb8e3d8eba3612663d55d0d4a0e945fa924b0cf21c6c3878cc71c7a544c6cb875d2aca54242ae877f0bba5154a94850caa131a043529119094e54246c255659b2e1d7438d870f2ac644642ee856127aa3612ab1c71b0e1e15742b1877f27aa5152a89cbf5198e38f41d2871b0c1a1c3c71c954f2a260794ab186ef2a7e51549ea8562aac719e438d86810e1e1a9437982770efe15742539118aa272fd46638e3d1c72553c1d286790cfe1c6c38786a500de0b64379877f2a26158271ec6a5074a492c38d86810c121c3c32886e92a92195c112953f24ce01bc13b8563014e00840914cc797ea18243058425198e168470c8e3d2ac3194437495310cad38f62d083a50c1a38e4aa7956103ca558c3778e3caac738e46d686110cf21a0435286f304ee1dfc71b85371286548c6a85561874a19e4352806f05b204a43798d510efe14dc71b4cc7aaba0e945fa8cc72ac655846cb875d074a0d546c2556197ea1824ab0556397ea1824aaf8e392ac319443749530aabf1824571863d15c1331e30584250c1218340f28657198e38646d68e390c222b82663c59b0c12195c6cb875d1b0a33141ae81552ab533163048cc70c7a3312aaec6a5074a2fd4925871b0c121834305870f28c249140df807100de054c0ac81e50cae51543bf8561084a556caa5859b0b42331c6038cc50c7a5482aa5d54b1c71556e38a871b0c12182c2c8955989a210f2aa5c71b0e1e158470c8dad1be2354471b8611060e14dc6044bf5874a182430686a517ea5184a8f8eb7248a06fc038806f02b2079432b954b2aaf1dfca2a554b8cfe1c6c305870f0ac2109425a954b2aae38646d68e291aa238dc24686110a6e323aaabc75d1bee17dc6f6554b9c7e38bc2fb8e38a8ab390c71e875d1bf92fd6352954b17ea5154aaac6090ca2554eaa78e42a8ab19e430486f10dee0b64a2a4bf5aa960e8c1d286a50efe2fd2aa7d54f0c125546584863d1605553e304954d8c86191c5804bfd8c1218340fc4bf58c1209146c7954d2a7244546c6804717ea194437595490cae360c6bf806f03fe089c10d80dd006a16dc6c28d810afa070c6ad81470f8e0d3440981d697eb5534a9c8d8d008e44546c786790cfe182c1228d9706aa36145fe8213084a44642a984bb1a8609b41338033029652e437a8d830f6a1b4c06e882d0f462fd41da8d8897fb363c6ca867f096a362c246834d17f92ffe3d187b497fb18245ff863d17f955366c78d950cfe) (q (ReplayFast.packedGroup 6 0x5349e6568b84265a260a787c8ad0f1a8437a568581d258fab41c30702315a0607781beacff1f4cb16567d81d612a4a00567ba55e1942b3cc6710cfa09d2b3bc0ef2489436611290d8aceb023c0468684ace703bc286567185ee00b2b37c02b03c5503e0e2940eacdb135c0728504acd71b0c23996698d3e1a12b33c177005947ce0a991f2accb1d5c90856638d9a0f843d4566187320d3491c92952515532e1c694caacbf0bdc17c847eacbb0a7407188eea5df1754977449588e21252b2dc2cf259659668a286d8acaf0b2436b565588ba10f2b29c1590369586e2af855d0e764412a25d3d301f6586a15dc06d28950ace15d867d0565594689187392181593e2e5851b0be9593625580812362578ab1bd6370969592e3058424ac8b59140c456498d125222b23c153021304249b985caa9434d5ca509645900e240ab21c025005214840bd85caac83039cb1fc08121c558f639288e6ac772b7c2ea8ac0ac7308bc28456378d4e438c25b56358d7e18c2b19c1930b9558c684892609f9707547e54661885a18f4330557f81ee55faa09c145282558be09292ed0245579e2c5813aa82b10ecaf3843e821b0434a0a562d80f258b2750c06f1d4158b60698098ac5709743425629a836029ab13c45f00e9589603e95dcac47060caee540388ba500ab10c199036d587e26f819d27e95876180835480af216402b466781d6199a13ed45b0faa149404c8485084109ce139867704f94f6e010801b0026009c9ed561ba17e04c2b0cc1612ba1585e2df85608c3318640fc56158042438ab09c1f9225218c2b08c62b03f1583e0b1835aac1b118421f560b81ce438ab04c40508b61082b03c4a70a09581623285b0ac07036c2478098ac0301ec04c55ff889210baad7c22700e955fe0a295af2afd57f622f843aabf701fc06f80a6abf34fd41ed956cabef089c1ae55f588d216daaf9c0ff27f1508e0239422abe3004c00d8074abdf040c09251fb834647eaa05c7d3281557b623480ef0a094fde23484d127ed57ae0238403254957a61138656abcf1b2431955e5863243faaf1c083010a1a12af0c4670849577e14880b6abbb130c05c55db82fe0a2405b53d382fe4f4aa2dc03328b557665588a8907262c12aebc4030c3610c294bc1a5252d503607f940c813701e4247809aaa831a84aa055d58e6e1e22ae9c0df21c5574601c80e700e921f622780d7091e01e443e84f4ab9f11a428655cd902a218a464c38b076a2322ae5c3e103e957263928770ab8f0ee41168792ab8b1d341df834523d244f2a0ec3a528390a7614e82a70d09570e07c95c18a6e519a9b9c1a326e556fe2b68132ab7b03e41838112ab77092c04d55b98386207440981d7058607ba9c5c02b03c9161601a8149008611649c541098b0a042409d55b789b6494aadac77f0f614fe60ae93f8a1a301b4868530d82c24c34a1855b38bea11f42e555b189be49caad7d38d022956b628585052b571a7c25e55a981120a7406555a788b6137c95b50d981e24362ad2c07d016d568e0d888eeab43290c51783cf1451567e39c81e4ab3b09d413d80e9014d566e2df810eab3315b46b95597810e4532ac9c6812b25565662483b318f1352e6a58d9f1bc20c246a4559384f64fac13c55898da6363aac3cd43029a364aac2c3050296044aabfc0f7026155aeac38e1d089e38ba90bd589242e36c2ab1c309277145963758650981f037c03f80c697cf176409248d7807a00e413d42c780f6025a131c60911ae55ac8b282630d4a1c3c1638be70f1a55ac340871d11ae50a419493eb04f603a49228c0f1b2d4fae30693eaa85305742a785b891af182c352870f058e1e345f3942904c61a0438e860d00da01c403988d72ac609e413a80a703ca00849fc8328aac711a423680730c1a50ec6cb8c0f276e55fa607cd871b0a1c7438783271afe0c0cab148d797ce11a422f846d088a01cc30586a50e1e0b1c3c6942904c619fc38e860d090a12e4607832903ca50ec6c58d8d297235fc2018d97048a235c30881dd10ba105aa1dc0712875303e30586a50e1e0b1c3c68be7285219fc23484b90f0e117c236807300e201b413186790e3a18243068e7b2b0a0c9c9db86f52b26372c6f68df91bd61b4c58481f9181d564e33c86810c1218345ff81f9056a35f40df8d891b06363c6c083310da62a82a8fc0dd01aa34daa14c46524052f9e13186a50e1e0b1c3c6860b17ce480c233807100da06fcac75203a406108a6bec71d0d020dfc7038ddb1c26371c6be828706620d845d24c9182a203f40924be78d4a1c3c163878d0bb2098c352870f058e1e1cab58be72852364c6c5871d0e1e3244194951f2b2303b4abdc159037d547e30486512a7132463068c91285236146c383050606350c6bf957b03c950a633c8681285206e43da82d307c22ff4a13c19d05793246ac8951f1922509aa8fd591191e1a0430681e504f603a45fe951eab231824328924aaa3f182432895910eba365c0df81532a3d56466a48df90a6a54346044be7aad6098c352870f058e1e1c38e86090c1a1bac16c82db05ae07dcac781bf02a6056419481e517ce37846f88de91a9237e46cf85352a1a0c246044be78e3a1c3c1948d4b2a3e36b471c8e191b8a35bc308833517cd547e3ae951f0b42371c6b9833517c1352eac88d4b06063512ac8c305060e) (ReplayFast.packedGroup 6 0x59c401681df064d4bc690f92f12d5941e62169078a62f0ecc98b4df58e5220cc4438ee7061a1d8c2998df4a2071ca4881570f8e525c3abb5c6af2eb95da6367847d0d095d9e2099322aecb00840924e71a0f6123c73851038e8a440abb1c0712ec301bc32d48ad8d1e075432394990c2a1c14456575f8d12191c36a575d89d21b52badc6af0c8e1a2420984e92eb34c8c452c8a50da95c26329956eadfb0e2c548512784625c24b83912704e9591635586432df953761a6838b29ba0ecc1fc554b8d12191caa59644a64b20a444c82930dae07ac9925757845e0b24a648362ae631b1c3aa86328a77165c29d54dd8e8e0e2c175834d0ed6214c4288ee7215e19ac8e14ee78e525372772d7311dca3b9abaac6750d0609eaba9c2cf29955d4616783faae9f00f401c8272ae9b1ca420996e129264c8ab93c6050ed60bbcb93574b83d618caba4c8872d595d1e1c68a5cae8b0094014817aae8711cc25d4b1dae862cdc1da8b1cae870edc1e08bb6ae83104cb90573f918a221c3b250fb8d3e43ea9aac74726a95cf63ac920cae4701bc03482dca2b35c8c0ef915923755cee1119739a77e0b72b9bc69b11555cd611182dcae67077c13d57319dce14cc29b90309dcb3b8c2988ee4a043407c2999020ae5f0ba4186572d846a0bd41cf8384a5ab0e7c96a51918d5e464230fc1ed0c3d3fe61cb834d1ff14dfe1ee937e9e5710b4795572b85fa049c1aa8edea9331a24a4c5729abc6029ab93c74727ae5b82b92c83911b15c8eace808104f55c86344864726465c7e45286d6ae3b03a4056571b8ce219ec25a571983a2230ab8bc7c111c943068608384ae2b1ac436b571387b65bc2b88ca91072e297ab87c7450b2e1d8a7e5c3971f955c3627284b6ae17194c8e9503f844a0b92819cf8507e63dd267ac64319e9023e047808109753b9e81f8ee70a6a40cab84c2792bf60aca5f4c34d06962fa2b83c2792bf64d2ab82c0f105c95c0e38f83730b9546ce15a91b305795c06b8083c1077a2ec2b80cb1f07762cbab7fd6ff07760ef458e461f8e861aac321861f253e1d82b7fcb2d07822ebab7ec8af29b25ab2b7dc35b06555be611d83db070d1b6e04080aa84a7191c3449205104a22649918253091e1b6a9afc6470e4e1a24a4e87cb057e24049af8274adef0e3452856f585ea5bd407f90c527d20ca2b7ac2f51186078c037821f024a0ca2b79c6a10ded527e386949ea5a308cc96856f18476448ab77c2c9293904ee07e813aaddb53dc09f815106515bae39696e929b25b82b74c6472cad5b9e3a69091219644f433491c2adcb11dc34f91baa56b48e447590cb21221cb434892b506ce1c14334913cadc71a443968614adc3191cb5656df8e821c94428884f0f7a42449ec8770acaf1ac4b2b56ad8e8e5ab2b6ec47722815b6e01e80650076018c1ad8324adb34f3c19356d78d12191c90288992646123436a51cb8ee247148e556d5a93a1d041fa96ceada71a84b68c23504e95b3e32396cda7be1f2aaaec69d22c21c343c3549d8d5a1a243e58647293948961c581d50722557491256cb8d5a0e5c16795c4ad930e5c161822b249d5b1e1cb8a50a39b07b48e6923b8c7a48eab62c38f0ee223ac86583b90e9a470c33492bcad5323ac33496a8ad8708c43508684ad83118421d56bf8ee25af689c9356ac8b1cd432396baa2f71a8423e917aa9b71aec05a964522792dfe349869516fd52f6a6d86d6a57b4af489e5351a90247149a8439185d60e44a5e56bb868e1d1c3b052db8d164b6aadcc20b2b7157ae22395eaa12f1d0484b52a18e9e4a82971c5d125c54cce3a99332a4b3013c92c484b8e9a212ab55c38b2d555a2e22c968aa5df1cbc977565b8d16596ab2bc68b2cad512e0bf944aab8f0e34ae3562381ae588ab1ec7412c79576e03e95daa9e3067c0dc547781a651da998c0fd2661533e35c94ce8cb311b432c47078b7653c2332c6650e0d5ace17796b294e71ab4539568382965a0a8f9c04b23e556f60a595bcac9b12a4b26562581ae5892addc0d92b75577606b95dcabaf114caeb55bf829256fa04dc0d70135590e2409642ad73064c0db55638402558a9ffc0d327fd518e1039462a8eb082ca3a528b8e864a2ab5bc2212d3159461d09650ac230584afa53db823e4f6aafcc0df2bf150360ae940cab63086cb0853b984024ee2991c6892645564e3399592a76f069cad848818d6a22029d3c3a3274d21e610e93b68e931d2443c48c7828a231a8b0c6c122c129960958a64aba701fcae956b582b2501aad4c0e32b510c7e020831e8b1f116c2c7556d81be55b2a9ec4652a7953b635194eca56f116c95b5127838a449a312c45b0c49446e01e911aa2671b3c06282bc90970f2c4259132ad6708b41e58362ad630e2c16496aaad5f0e64164922728414b6e96d8a72ace30be4b3856ad86961d82912c72b24495aae1da94c911914d3616b934cad53432c1b1534f874a4d3ab53c65d0cc64fbab52c46d0b71479e11191e6ad471b2c31a56a188460094054569f88d61bb4b4ac2250cb50c860ad8129064257ba42ec0eb0159106e2298611014e438c242824508362174b4a569d88d216d2b4dc45d09a21102b4cc4670cad5a5e02181490f915a56103861103860762157c23d055e496ab49c21b0c52195ab48c0e509ae5a3e0d39272ad1b1b3c27153cd81f2))) (q (ReplayFast.packedGroup 6 0x24143e083f7150e37d41748b7313820b3c62249c197ca27044e18b7330062eac362918d2b5a46ec6f3501b8bb611dc35190bb0f161e346f081750f6a1c4c8c6982107d6406a6f2c8ff1145149e60885db1c1255841aa97270e52604c3b4874126f60efc84b87950b2e23fcc0885e507ce3794814852711a60bbc9aa537b9c122f94c008c1c982338246089317afba2bf2608d8130e82304470483552ac25c9c3d88dfb1bfa37fc8119317077e0ebcb6e86a9227a23fcbbb8a86a62f604c23b8c111c120d54ab097270f624c5c61e851b0bca2cac1e2902d06de4dea608ce093016304298bc5250ad2165c28b904298235c9c7048729182231e46248cf307165df2704d31729224c5cc0997270e5238241c4982305ea608423b8a550d4e5cb40ba980905ea4624b6d939902ee24f452a914d303e4b52c11c39b15f960861df83c507862cacbf28baab03f46341f557e582ea5be2704d813153a0efcb9387b130264c5c394981f1c120e7c52a4e098e524c5cc0997270f62607c704904d2fca0fac52a97fd30115f9629281750bca5cb428b97e5171d607e54e834b0e822bf4b6f97f9298e0fdc35c8afb057e48fc568581dae7a2be2a48c6a30e720e84a485317a62e2abac0dc6b922794c5e23b98130e821ca41dc8a9d05de5de42ed941d2f761c2c28785cb02ca47548589316aef30ee43948afd071e5de2c0cc597212d605e36184f90de91c2e3b4870ab02b5a9cb625813ae4e2bfaad6d1b12b5a172ac08cc0b300231b2c07cce125962e3ac06c6ad0d164af2c05caaf30022a1ac04c74115fa2bec57b86ad0d165b5495e58078c8e4c8c298875ea6f71d0439485cb0b9a1e5447e87bd15fa4dec543580595fa4b6457b57fd8d8a43f259ad7fd078a2cd258dc3c51635600e1cb88e890430e5cb6482c3104160061dc87410ed20d34175838b0cca3b9c335c8450cd51c2e332870b11a6473c335c8ff29bd1996335866496370f0c58d57ff8d5a58f2bfec3b9076e2d4a8c6c6c523195fee82e90510a6a3bb2bfcc69907364af2b61c6c52d855fde23285b8afeb0e3c1c68b94afe71ae495e5727ae4e5fc62f197ef8a4a145cab083552f7b1ca457585110b2e37cc6f797bcafdb1b348c657eb97e65edc60e57e98ed655841aa87290a22165c3a2970f1bde236c9eb88d105d62f92becc17902ee4532b93d7d90bc65c9c3db85eb1e6531ce63b8c6d0a2231ca799c5250a2e2bac2cb8f3314715c9eb9385db0d461ce43c683a1155d5f9e2f58b34afcb165c82e57e38b2e2baabf0c6cd21f95f7e61e9753171d5c9ebef85e30e525c9c2888aeaafbf5f6457d535597e64d5460e57db9dce23c2912c73924d54026813973b2011336e6058cdb244a2e3abecd7db0a4a5f642f1851702fa2bac2cb8f33953a0d2c097904329ee3cca639c76d0e5231b42cb8c732f995f761cc8a86afb31eac57e97d90bc65f72bcad795070d5f765438aeb07320d34b8788db0f7a48e457b57db8bd628e2becc5e30d821ca449c893d15d65f6455797db11e24b2c52a92d52dca5cb2bedc5970e52221cbeb57d98bc62bac28887290cbe2a72bebd34315395dbe1ba8684ab5b1484291976f0d094eb6033803f00720184ad693acae871a7c27c9742afab30941a58b81177a5f4e1cd9308a7c31ca49f09342afa313e423984b8af9f118c21457cd98ee30743b99295268531ce6398c47071e3072639c7292686236c3de8c73071e4f5c3028cec98e731dc96c8c72af970b3c1648b5eaf930d2c1d9934311ca5f1e3e083f8a71f03dc0a2938eaf8b17cc51757a987425ea2be1c65322495c9e54e972715ed5f062598278af7f0e8c97357bd953a5edc54357bb871a2952bdbd7b726855ee60b081bc915b0d344565761ad4a11b4bb057b78f9a2362942c3dd25091f363a387cca7af1dac177874727ae4d0abdac6c70c6138463b583b305de1d1c9a18e1127ad4d26352826326915c561649714a0ab41543bf907aaf67412482597b188ca10a2bd7c3b507160d34a1788c8af5b0b24bd652718b9e168439497670c8e49c4902870311c21d7ab58c34d2d615eb635886d8af570ef41fe48ad872e22b2bd4c3dd2de149c6394841324e25d9abd3c3bd07f15e9607088eea6871d1c9a1528fa8f64a3abbec3b32ef35de4bbe87728a77144429d57a184624d2c8d993f52f415e8e1a58aa4af43071413b579f91e2221cb87579d87665df2bcdc1eb24191ffe1c783b30ffd4c261dd9308af331b141f5579787322a42b7ac70f2de94356af180aa8ea70d2cb5683f70c720afc37a465f871e1d9c1d982ef0ea6197c86a8770af2b08d41d75793ace21c82bc8c3bd15495e3e1dd89ccaf1b0e1c1c182f5075d5e2e1f592d4af1308ec1ed8382af0f0bd4b7c5785a38a4b2abc1c31707515de61c797832ef2198cae45783871e1cbc1a5874705de470cbbc88452b92221c32f85270ec55e063978773234b23dc3e091a4aeff1d7c2949322aefb0e3cbbc577b809a013c31b481b8d0609da0f7c1ef10361fe2bbcc8f70f8223ee1a583f88fff1d1c47d41678ffe059abbbc74705d23b9aa63d2cb22fa531aa81c5d5154d0bc619d833f05e20114a8181f0aeeb0fcc7cf577381f2044a9c7d38f026114fe01980370a7d5dc632187430ec1531e1cd94c6aedf08f411c802ca1a71dac177921f0ea6434abb6c4830902) (q (ReplayFast.packedGroup 6 0x2cd6a6a842908c61bd20a8cc11188e311459a956106aa05441c48a9d15fe2a1c1df87470ed20ba46fd8ee71bc9311e6228b352ac20d540a883af07121dfc2f085e5153a2bfc5438ad114721d1c3b482e921b637d447f4c458bc6304659a97ee9727149428b97bc810b02ac36d80850b952dce42e971d0ded2cd60a88527166a0e845b9878f0f62311c59a85270a4a05441d085e50e522dcc3a08c4496e7054459a83a1190a29543948afd153a2bac60892ca966b05441d58739193a2cd4557874102a20e2439483b917262dcc5c782ef0a221c2a5c9c15107120ee4332872917252cd659a8151075631cc3bf8aaf0a4a145c3948c4916e62e3c28885971c764f5a624cc490696487c42288872e1e17ac6714c498bd6312264ec15107561ce42f28b34972f1d5c3904b3582a20eac1c48729166a3ccc3bf8aaf14aa31cc1dc866517272a745c98aea966b32143c78b3502a20e2429385e1155e29545608b9715a132162f18afe98e705441d58aaf153a295457f9753181a2bea623c5250a2e177c57e8aeb2c763be2622cafd14aa28e4b1d869918870f1499f4c259582104c57b4c0d8d3a1eac3c24c05869a1d04c014b97845a2dee34d8b7a965740cc81348c3807e00ec77247ff9be637bcbf545398a4e315c63b85d518e51266293872909321ffc302841327ae14e4623888311e249b23ffcced0ffe310a24ccc9f0ffe30920a8c49902a21ca454e8aff30322baa0a8cc0d093205445cb8c050e720bd4292851b0bca2cac9cc875902ee230c0e88c4514a92eae11582c3265d2e5e2928c850a2e2eac6428151181a12643948739203632745b98b8f30322e5a64ec2f515fe3254b898741153a29bc1a588e8992b16fc9cc4c85990a1264ab083551bc6377c54e8aff150e0efcbbb8de4990b146c0a88c0d0932149459587590bca295439c82f50a4a4e640bb9719188b149c3948a9d15822bfc57c83bf0d36459c4809205268a2bda24cca550a4a05446068499180a311428b97a90e720bd454e8a6f15d60d2c16183bb0b2e40241ef96ed147204bc78e973b1e2d311628d87571655126652a85250bc6145c24c8bab86aa5584bf1901e893314940a88c0d0bc6145c29383012f522eac1618c4509320b7c66d8aea988b149c5604b2b85ea1ce45958720981b40a429385250bbe30343d8905f185758ec57e4c0d8a4e054452a85250bbe178c28b8c0d0a4a0bd41aa956120425caa606c5250bc6145c29385df02a21ca49428c0d15d6165c57e85d520b130461a5979e981b303464f4c05950e0e5c52a4bcfa122207a595c60d0d025bd41c24151955e295459583b90f1e5eec11687290a4e19940a88bcf0d362dec29285172fc6412c1f38c0505de17a46154c0587721d04394870b0cd61444443934318792f3e6128c95172714448694151845a2cacc0097bb0772149c3948b930d362dec0a885e118092e563f080b682a30544595878f0e72406cbdd87290a4e2e4c3a08b95176b17941f34b958a360ee42928e01176a1d643908b9505ce0be42c993f90e165ecc2978eea976b0ee4116869b16f617846159223196d2e568258e010a4a1c84173870b0a5214ac8248eeb2c1232442c84b93845a309442592f10d661ae46424b81807a00ec1964b7b8d7211c49f94151965630443c787b116f6149c62b8c770baa14940a84b7b965630443c787b107724134293872907ce2dec5c08b9516e61a5cb624b7b8f1e1ec429387290a4a2dec34d85e50a2e41742cb8ce12d8a30f25bdcc9f184a2d7e34c96c496572dec57f8bb516be2cac60e83bd2fcd2cae1db83b30bd62caa5afcaaf193a2f3c6228b5f16e62e4c1a582ef2ead31165e78c9d05be14946229753059e178c61e851719b7165c8014c45988a4dec5e94bcf8d822f3a64ec6cd179e14942f18517193a165c82e87a320953276bef8cde979f1ca42938bcf0a4a12642f183010a2e5fa466d4bcf97023094ba992f12996327431c82bf0d3a1eac3794bb5af762aba24cc6c10f5612625d5c5250a2e2f3c2cb905d0f560b7c5e997cb20052dee608919f16f62eac2f1959497571ca45d58c7718da17542cb97cc9757149428b85270766311c61e85d526a92dee8cf8cf317561ca45bd8c77176a30742ea926d06962f568be97d2975730445d58bd5172a311c9bdc2c329952f5611787290baa49b447590cb23865e045b94bab8e522f549ee8baa99e7467c394937b18f233cc62493dd8baa5e74936537b98221ca49bd8c770baa5f342cb85e318d94dee9bd83e126f6178c3d18f32a6f71ca429285e30a2e412c2cb8ce1187a5e74c0753558b2e177c82c41518bbe417a09dc1510275467e293872918ae327c5c092cb11d6432c90f8c2499370f0c4494c85993618e49ae8c84a08b0d54ab09044a053608c52a501b8f12467c3c64c0da59623dc3e097d48933149434e901b0f0e414439c8413181911be34984130d3a1b1416b9349046211bca0f827903a2024c24c9344a037535421484630de13be62cb90849c133be4842853520e53046bfa93dc97cb039ca2049c184621a8416b97068a4f1ca429297271c120d54ab08c110d4611dc2ed8527302627041c48a9d21761e2c3c683bf02ea2fd43da870f231a0fac8148ee10a66425a4e0d8130e821da460885270bb611dc3518e092ac20d54b93901b07465c0cc10937d11fe) (ReplayFast.packedGroup 6 0x47d25b5d47102712346a7e91f48c071ca43a382ef0ed62dac30181512c724d3c46d838f0bc62bcc28888d10c0a2c12301c603269e0542301c60316d61eac34e834b0a4a0e243c3873906aa05442d0904321a7178c28b4b6b867605449a7972502a258e447187bf269e0e341c485a106765bf452f8739283a53042e68acb16d6429456d4e1181ee4fea5b5c151269e0e3419d8a5f0b421ca4292835f08fa40841f285e10a2e384457a4603869614943018b6b02a21edc2d085eb0bc6145c82193bf21c23efa5b6c22f06c52dae301833b02a25c949a74b678d1a46425b2c33b1621180eabb81510b4258e49a788e307120e2c1c687bf2e02434c5b285cd0c064dec5278a4d14b65d6c52b4b658f161e24352873916ce2db45b2975b16d538462888e108c072a3453f84ef0c055c0619d83b302a24d3c1c5838d2e02168429287a30bd6178c0dc85171f395c9e35784eb2ebd5c063da9700aaef179c0a8934f2aee0cecb92c38f162555de19d81512c72236c857921f269e0e2cabb85e72e03297c9bd8a90a69f168439497c8a3ab0b5c15b519fae4a0ce219dc33b23a9204e900876e867723fc4439707102623f4857921f233e0cec2ec8a5090270cec409934f0f1e406a9a7c3cb069623f4857921f233e0cec48287c10e6e1ce4b808b68a33f467c9a787270e522b829a7c8ff110e4d3cb83d63902a14d3e47f88872e0e0cec352934f107a0f2c177874706960ce40f5919f0f1e1ed456f96ad0c724d0c1a5859b15c22b74b8cd28b2e7a2b8ab83c3cb0696467c849970387162a0ab80c38b07f1467e19d86a5102653aa19dc33b071e467aacac6392e790cee19d872716090cee47f888726865ab431c883d07960bbc3a3834b067207ac19d876b160a1814b70928b11a656542b58af2ab2b565458756f587162a3ab73c40508455aee3f59412ac77166c66456398e5216849a15427833e509aa04c6a10d8a5022affc6c309c55656b9e8b0aaac313ac36c554789de1a3436c442188c61082642c6b91909539630486cb21f92fce46d88d90f7a42445f954e189ca17e2a6ec7cb11fe221ca3085f727c116a60a485a8a78b1cec2ae8561083e4f12a16c1c52a8d4fe639c87888a830c242a053f38e565aea850c59b21414fbe99193e1081e164c2ae53e18e4e53929eec8870cd5321e27584ef190d4f662ec95d4a7af11942b253c5824201d29d6c40f0ac94dee352934ea6ab0f9c96153458d9e4d2a0ecc1c303b14cfe2cd85f8a6730d2c19d532f84621b1416b82b4818311ac8f180c10a094bee36282b6a33f1d1c8cf52f1a5f6045a8cfc725233d4b063218880a4fb1ed48974c098e561c9c604481387120f2c1a596e72859076640e881303e24a2c0ec526d8b420542911c35f074d2f2635d8bc8a33f0bbc1e59814a29f08c415b5127abf60ada881c25704ca1a125e4c6b9179118d635f8634993b1ae464e50db8d7658e2869c6a30bb61e2a834c23505b9412e0d490baa0935a9c95e50458b9246ea810c6cf269137be3048deea0131b2c8a750038e52601a083c10702813cce35086f29e3b191cbac4f178d8e1d54ba5430b90660c2a775c69f1dd53be635f87fe9dd700fc01c97d1275914ee394853a9dcf1a2c3b74e3b8446447221bc437081937d60258049036537ce01f8039097937be28d933880af015caff4c3d987a1f2a422c1ed108a20f419c4de5804e05ea679c4710daa4b042624ceda8e20502671d5fb04ed1dde85787bd0eee0d8a670d3f52d2212ea66fc46b0a09336e35692da996f11f4b614c9f8c8e53849914c9d8ed608b4642c4712e6d31e6394927c98e718243288e4298db0f3c35d822f27dd3126b3a817a987b191c30287410ed21ca448088ff240a221cbbf88d2984b432c45348b78d7a11c445b4c1d8cfa09e2605c6a104ed2fce9ec876e976b1ae43c847498c7a1d225c9c6a104f12c6e31e935891f30e54116869911f11ffe3a285970a22223c443856f2582440a293c3952789126607080c888df1c3c88d832682a311bc1aa9561172611bcab087ff17e612640a8852716362a745608af72e9a2bea58dc6a504c60e8c5da83550bca0fac0dc8f7f16365c025dad17b046a1b1416b8bb52da609e4afc832f056d2fce3ff87b108de149c29285df18e641123ffc46f2fe11266605849918da165c288846f17e60d3429285170e520d543ff4c0b8a4a126428b846f2fd230f4a6e8c0a8b83175493644998bc611bcc058afe88df054424c87390d4a098ca0e83a50f0e11bc96a972d02ea17042e192e50f3a607c3da446f88de12640a8941d0b9a149c54e8aeb0a22165c61293e088df2abc24c873902a20e9435287870bc61ed4a0e85cd0a4e1ca46248ac1153a2bfc1778c1d14de11bc57b4c1d86961d1c35d913d11fe20f444383392d5a07ac0f6863930392ed616b912689330544293852509325cb40ba81b90bbe31cc5da851715d6165c7dd4bb5ae5a177c0ba81b90bc614e63d88fc28933149c29285df18e612643d88bb50a2e14e48428597187a5de46714bb58932311c29387290bc22ed462b8c77183a31e462f86970e8e0efcbf94bb58a4e14942ef84990f6231cc6248bb520d1126624c85e30a7112662f1852718e62bac2888597093131ce2928c2a98930ee4aca4c47988a2aba421c3b9108531161c78afc98234174830875d2045))))) (q (q (q (ReplayFast.packedGroup 6 0x18e46688b3d057e604a14acb15165a2cc45a6873b0e722f2c9a989050f82240c3df8901105248141ec86bb13f227f43a091810c0a1c8cc1696ef0bfe16942d38bb52e5a2e2c34a822b052a0b0c1ab80b501620ff43ae834f0c26121c8f74bb58e722c545988b4d0e762f2c1ec935312061efc9628cc90e820594a6d85e119612d363a091810e461a446214b31962a1d042d08b3130592d2e3a094ad27764f82598cb4b0ba22cc25a5c5a10e46425a596cb15165a4d5c47f88872c722cb419d873b15552cb68c08b15165a2d2c5a688fd0f7a48e439d8b4f871e2aaa5a6cb4b0e761ce461c4b4b962a2cb447e87bd230261545984b3d967a2f6c3628b08967b1afc3658bdc96631ce45514b2d8e8246d43c88795176a197435483d10e761c345988c19165a23c4a3c4b318e72307a596cab3110e1ffc8fa8639301d2c56c30874123021ce439d87230e1e2cb41a583bf212e5b3c45185a1169a23fc47e8b4f1662221c3de928b26364b2c5a58b3d162a1afcb6e4b2db0be1ce4596586186761ce4596833b30bf1cecc158b28b0bb0f0c3cb585b877e228ac2cd1390f2d615e2ef9072b0ab1a44a3c436787a20d9a8d4c3c32351614e4809352acf31a84b3c86f6a7e31da435c847127e14ad61dc92b4a577059485e4575a57615d2c28c22d072a472ac27c63b1101430e275947911da430ac26c7b722bd612e31d94fc97ab2f5496558498d8a43ea8c0d1810e762b82c23d82b02a1610e0ba972cb07f49843ff88feb07b1184110865ab0771a2ca3c52e1871e4b828acc37b22b146060a8983f02a21684c1d85d13086611c0a885a13076174439c87b7307a612c1e0918115621b04c1d87230e1e295c350917b3092484c569584b8bd628eac24cac314ae11dc88558478e7661162f185eb0a2e05442d092b8b0870e3c96f93e4b0831a7c8c656df86965b7c1fc583d82a260f4c1fd83b30562c1a5f9c5d12c720efc5f9583db07660f447a87bf0b4217442fe583d8e4660ec2e88773071e2994c1d85d10e461dcc1c783890e264a14558583b8e722c12c1cc6890c8e60e2b18d63111b14f7e3a093df295960e636b9721118a14c444393e099a3335c3238cd0b06f23cc44c9656b06b221cc19d6ad187160c61a58c38b05f29acb758a989113139c2388888a0071d04801582d878a4baac15c5d10e5e16843a092ccb0530b245b358278e5a1dbc47685feb04b0f14849937cb04703b41725821a706504aad7c46b2b5d607e1a6872b0ec160762cd9098b0370b3c5b3520789ce481ac0cc74b233160568488c9ab01f603c60b58138dea1be434e87b0b023085c0e5829903e9603e9ae8c1aa88b0f1455c48978402225a40cc7f710325112bf3c079016d5dde1339684a3cf119401f804901c6479a978d0151dba14d480650bb87465e7a80fc3bd164937fe0ac91049bf7053407c92f090631fb408b45418d3e1ec4379452d9522150429683890e525f4455c83a310624f9c442ca5f03aa2c1a418c83711ca5c1a2a0ca910f6214b41c48355069605446ff8dfb2eee23c49f28b128a5b14b43d883550696408c2a08399162515062969797182914b6548852d0e5214941aa834b02a216842e7963911c2236c4729205110a1f0458385411061378e0f68b0c90635e9c80f8a430bca145a2a0c4130a824e12296c35515220544565963911c61efc2d0834b2fa21a8c2ed878d0f161c4c3da85fd0a5a0e5c85d87cd88ee3baa296c8db1062236417487291bc60c3429687cca17742ec55c895314be5f9c973580b88e613e425a47cd9bbe1f32c04c02100d2048ac03c3eb22455fd62cd9212afe74cac1ce81d506170c2c47857f189f21b0c8ce52f384764bcabf5d6e324024b62bf3d6e502ea5e62be8d7e72fa20cecbe9834b0766297ca17921e99c71b1411882d719c55f46bf5834b07660cec177835f0e8e5f44bf8922d238629e411497f303d60ce441e885307f15fce16b86c5056e4cbc0d883e6afe30d2c1d9942eafa31a9493e97d0afdf1764a0e57eb8d4a5f441c494eaa24f1b1411882d7224e09e2bf4c19b056d5f9e19d972506960ecc58987252fc75ef4befc85107f15f5644c8846afa70e3452f57d18676180c5744ce399c60adabe6c0f728b55ef61c797bcaf0b5e1490f57cba7ea09dabe4c59b26855f06392934311b65ef685787bd2386198c3b84b1b8d2a2c6a237c71d08dd5d1e1c79746addf0f0cb77562380fa588aaedc0d52bb5435e00f90d6af771d2cc0d53858e664e122e0c72f0b815ed634f97d0a35f1ccc8d753598d2a4d62aaec7ab2ab951ae022946aa8a70d0ca2953638e5a4d8a94cc72725315ece035865aaf431a7c379579f8d4a423abcec6950c7a4d64a49928a8d271a4cb9e484585de2114916578185ae5e82a5dc22f29755dfe3aa97b4aefb173c53f57798b9e2afa93bc73924ed5c060389700aebf1b443db4573808e010c2b9436b87920daa9a7d34f25b15d663239576ae7b104cb9e47c38f860d8ababc0690a095d2e2f08adaa69f18f49a752f980da4be2b9ec4e7092919be3df866eae772264abb57378d125cae32393e129b255dab80c0690a0d2346355864311a155de35784eb0da953f635586d4a9eb191c58353fb8d3a1b14131941d05ae08c41d297c090e7181411786bd0d264c742388872a69f4a548fa529fa5b253d491d5191a53e) (q (ReplayFast.packedGroup 6 0x17ac5c18b89182e46043238691052a1cec3918b2d072a48e447988f11132221cabb8c19168217b45a24b8398622cb66218295185a1b3439d870f165a43f46278b82965b310c5c48c172302191c348873b0e462cb4a4588f3113255dcb708c28965b238446d88990f7a55dc5964c319712305c8c086470d220a5439d8723045a0e5491c91cb11e623c444c88872aee306461485ed185d2e26635831b0e7631a46168c1723021a4414a87230e1e17acbf08b47171208b41ca91cb186131ae18d873b18d2305c8c08c8d18d6310c65786af2dae23cca454c6b8e76323460b91810d224b644798899090e310c6574c2d985a305a627cc1723021a4414a873b0e46178c56f86472aee23144438c1915b9310e2f382949883191c46288871832178c6334c398bce316a45dc3951176471491c4c178e721cec5734bcb871a487c90497a6969f1d1421686b5169d0c6e39c873b15ce1cec56f8bcb052a1cec391870f06362a641a58bd5126624c45288ae50d4208d41cf86c121f62cae60b972c86371cec54c829523021ce439d87130e1e1c341a5812b07ba17ac2f1928526fe457cc2681b90a2e0e2418d85c92472463447b86e50f822cacbd38bdb8b362d125e5c70d0e720a54368984d2302191c344873b0e4630e45ed8bca98731c3439c82950da26134616d1810e7660ba613d1a525952f6eb8a983511890a5614a8bda98331d148a844878d5e121a5e0c6bf254d2dfe350934c96631d0c2e8934e91bf071c121462d8b9a4aea14ac15124da2f048c0869128f218b439188f1110e1d7c3a382951549222e46f91ae8c5b4604323829511162f043168cab0c7a33e439d8cd90c722dd4674935d1662330a445c62d23022f04348863d052a1cec5bf8ca919aa1754677926d28f2222c4798ce710da5cf42f08cbe982f456496a4b7f96fe2f6e39d829515d12dfe39d870d0d7e18e4318858f0c5a1ffc8c08bc10e7217545ed8b7e97bb1a0c25a4bb5976a17fa5edc7390f612f26c2a92952c712f1e1a5920a978740343088fd08c5b460414a863d161a0a548c086470e1a18e431686310d7e2c42316d1810c8e0a5458887390c721afc386920d08ee1a7c31698110a812f0614a873916252cc62ea91810d224b64479886d2e7a0542564d2df30a91ffe39c8ac90ffe1cec5988abc8fff0a545658bc123021c343ff4bc18e762af25dac8ed25b11ffe36385e325b223c43ff8abe9717104c3a086ad0c8e4c8cba088a7240a4244470913d07e61d825bfc4850826615a3a4c8f311e222d4443874906624a2a5bac5971117104c2e0888b25dd2d3e31e949a969b0efcac096ac967b1a443a086ad0c8e263496c923930720fc4b6a498d8d5a1d0447988f111d6226444390910dae1d841f987ca91bf48042e044878c8e5d7214ac98d2302121c35c86912c7a2cf439d8b4f131a46043a084870d721e4447e87bd25b2173446f82950e221aa60ba90bc890f2cf414a86a9090e2cf414a873b0e46425c2cd85e90bca32b2354c73b0bd232ba243d181131a121c3548b3d0e76306259ed847131b1c8c4c68b3d131a237c3a091810e721c3c3868b4d175e2dd462786cb24da2d2c628869f16fe31044b6983f11fe30b43ca8473231a47da5bfc5e505292dd64c6874123021c8c31e91b511fe221c5ba4b4d931a1d048c087390e46326c47f8887169a313c31e8b75a4da1d7a5a6c741193623fc443873923025bbc628898d11be1e3c391870f0e1a1afc936875f0c722dd24c6c7410e721cec4c68795077e30e24c6c8df131a1e3c8c087390e761c3c3868b4d0c7218f466986bf16eb48342a0981121f52d3647f88870e721cec3919832931b1ce439d872319a2335cc1893de92db313c77c8c4091bf26344b682950e821da48c087390e761c4c3868b4d2fca05d4b9685e917921e444808b7f16ea309c3a08bc90f2224049028605235e5d9c63c863911be2eba5bac1752e5a2dd246fc76911be08ac0f58c85197a48346604b7f8c0a324c5e58b7f171640dc6584b4d969a26344b687390e7630e439c898d02a249b458a874107724baa5a6c739131a25b460f498d92da460439d84870d52263496c9503155526364b686a92302121c14a874111d642443c885e90d72305a354c2950e821cec389870d2fca17a44c688f111d642448da879119361aa435c8bc7178217943ff8bc2931b05d4b9691810e761c8c96c92cb16622dc2243c741071e121a4b6cbb523022d3419d82950e761c8c3898aab2fca05d45ed972d12da26341a58bd497b705d45ed88eb2122616a5edd23925b20e242e696db21152ed65a6833b052a1d048c087390e761c8c389870d18d60efc1a5937d2d9e23fc66b88872d5a4a2c31c8cd3241a07acbf2817517965cb446f8b8a969b1c8c59ed26d212d2cc62e88150965b320498d8cae962b173c56449fd8f2a27e61e283bf14591a561ec83d51459121e91c88eb212252fa14ac29502a2121a2d3c33b1545121e14a83578e762b7a14ac74123021cec391870f162a2cb459882950b9a0d5c2e983c50f2a537447e89030f7a201c91c838915ca24c44998abd25961a7c845847714a205948c6917b031204ac05a8acc86af1cec598873915cd0a565988b150e821e3c8c087390e761c8c5a6829504fe0f143ca88ff1206241444387bf0f8230e42ff834b2d5a5b84272928b2f56) (ReplayFast.packedGroup 6 0x1504b9e835aaa5b182ca9657df82be4492bcacd810c36365abb3c45308b238629c2c6091619469e304860d29654526304860b087e178421e4e1395d22c4c2e88afe9b5b38543088da49a8b184461dcdad0a6a35125bbcb77179b18248d34b9d82c60d6c03985b896ef47fc38e86730e1e390c5bb816306aa0d6c039821f0f6216e45ce832d0a9e1e325cec77f2ecd2dde5bb9794971b351cb7c4b77a3fe19e434086730c1201ac10f8223043236c46ed8dc7171a381c13a824916ee2e741f881ed1b2e384c5b19149056d2e368ff82191b8e088c6ed821f1b62387471c8e430cf21a0430497df301e5d046aa8535171a30ec12593851799603e38d870f0ac6157418c877f075d5f7e8ff8e4304c61ec2a55c6730d02235c33c807505b65a1ca558274af2b47fc9828d96af27390c67accf516215d9e38d870f0aca0c641aa575d8efe1eb2ba0c3192a3936ce7218e1f0c2236ca9ced39d1b2d351e0b68171229933566a38dd6987733540f68c3aa293066c8704b1f97620ef458f499b8d021c74306860b13322ec44cd83b3177245241c3573d82be3662612d359184a0e42b9dc46d2d995bee11391caad9b0894634553f8dde54fab62c60d25755ace33f86730c16480c25d8422ad5f0d34b5556a99b0609246c356a7835a0332b13c7bd2471150633c860b00e6088c2a08422aa87182411396989c0b4ac42114d0f9a1e380c2478e049aaf550c6ab55979a0a360c1258d7eab131d0cb305581843607daa94cd7f1b0a0c0c6c3550388da31a2a79c21722b9537e032806105b95376036806b18d136be6ec8daf0496346aa6dcdcb1b3e092c68654bf881e158aa5ecdb70c3637aaa55c03d0d0219cc13c81e101d601d2a4dc4a7084515fe304860b0afe10faa45cd9b0c2236f2a43c55325c14fb60a981b4a7bf164c2b153afa44e48e29ced5291afd0b66340867304ee0b5c16c915c9027204c3094cbf8d561abc65f539b81be01d29c2cd1d269f574c15b4d479a8e14d46e8534d9b6637741258d1ea667086c8ae53238e2a1c6c38e870f032e064492b52ef8c1201b40358654a5d71aac3969146a5c31194b254cf58c8e182467a52df8da63772130c60d04c24aee10e81e2a573365cac48d829c3736bc3088e1aa4371304066520b820a565a8f2c6790d0247948ae5209a5f24806234850aa39711ac63451c58bae455c23b869f096a12f4280963ea34f2c1c31e8b0ca34b19dc33e86f2a33b3d7c72d824b1ef5464634c95c8a31f5e541c0518182a227c28bec39d2a69456e16182cf13294566c0a88d8a2a349b43b1510d8a2616ca87ec6c3009e012423991a6a1d3178c2db504f8e864432824c6b9295540de34891b50c765cec4804fad8d8e1d54bbd4ef99f5a130c7da498d8e4a1a2c3568741131a3be41f783f129793be64c687250d161ab43a087cb2d9a24041fa9486931b1a2c392898d2b910c6e18d90709be71d341df921a93d727ac4f4802c99f3453414a87210a421454a79802c99df1dfc3db4ce987b2536a673c0a7015a1a84af14169829205a266bc04f2c4d334e34186771be53346352878c8d27173c3494cc9879e330635d8840997b0e84b784cb18d4a0e8c11a939b0f1932be22e843e99531d2c89e474f8dfe1dc2310c74f0c41329e14a867f09065e4a649c5110e961c2a422c75110890a4e1fa82928f871a3c3e1825099031814348915b247131ae8c7836898d3182432b4c4f8b8248049c24c438e5a5b12620c3b91083210462086ff27d9310689e86fd108130e61ca96b2986f1a2c3b84c3185d6537a614c295281e07d410c8326984708840f14c1785f608fc1c346b5852a0cb4194821f2609188635a862097931d2c4734ba9824e2fd49ce4b8387765aba5c0c08100592dc634893ae8c5b0e7c3164b2d8bb2406a595c38d06c525b61dc96a720925aa43b848bbae4a2ae23ffc295007a00ec195473b852a019401e803b00c65bea190c295064e0c841964739a23618dcc1e86328c5b0a5417a8b8116550c6e3bf904e852b1cec18d81511176165c8c0862d052a1ce42f38ad88e77460418d88bb0e7605442cb862c8e772cb439d8c310e72290239dc8bb06361c8c8c08597169e1ce438687ff113e1cea3ffc5110ad2223c999896c8e770c6c0a8873b117615a428b87232302165c5a78c310e721c4490385fd0ffe173485e917903722a8c0978f0c965b0c6c0a89181063622ec2cb87450e725cdc58747ff8e721ffc65346618d6a1982564c7470c7a464491d48bb91762b22594c235073e43a2564ca9b16522b2418d4b298e722bca564d1811792054245dc5e3052918b62e88ac886af1b048ce431b8e76460460b835706362e0c6218c291872308a18dc31b0e762e0c6188b28863718b418d82950e76178c28b87a302fa4ae2316cb8306ae0a5439d859b0bc630ba18dcb83165a1cec61b82950bc62e0c1ab873b0636166c617431b86360edc38782950d8243ec5d497fd06362e0c60b835723021cec391871116e24b8431688ba97531cec14a85e30a2e05f418d8b8306ae310c96b83b715ba166c7578c29016a2ea261cc6910ba6139cc134c318bd60a52616c38f2f812e0e60b872317060c6e39d831b15552e268be97a697070e3c1d997bd06965f7a5a0c3b711f52cb68c08c170d220c6c14a873b0e46191c5c48b2d188255dc61c4b2d852a))) (q (ReplayFast.packedGroup 6 0x26cc7018da3048a558a006d1a7006636f40228cf51ad2051463e8d470f8a00346bc8e16801b00346de8cf51ad2051463e8033008a351c3e280d101ee319413f80d10fea218c234845d08d6386470a8e1d2b7e15b430d817d016210d490d8d30801b36f467a8d69028a31f401980451a8e1f140688d79001a385a6bcc0dd1ba23596bef8d8a801b33d46a38d691b7a205c4318c6508d211742358e191c2a38742b694630c3600342194c6599ea35a43fa80f70e2a1c74304870f1aca3864aad92591c2a56fc0be8c649acb33d46b487f502c635942b485b69acb058c463817d036e362a6a3c6090c1611146a396fb1c3a1134aac8e149167111438a871d0c121c3c70c844b2ab622ca6a3c6091a8d0d4e0d8822305460d4c9d883e3252e5cb26a3d5e92ad533d66c58c7f833206e263ec203040e37445ac8e1c98cb43846c54bf7808a081c3e24be996b238743ae91211c312f6631e8e1c979b1114bb3844d174b15fc70a4b7d8e3a1c3c130832927d52dbe07b8b9e96b318248b28e1e964b03541f98d8b1a622c7e5b78e0a83370ea40da819b070d2c660cd91d2936701fca53497d80fe02924aec2250dd61952459d2591c29221615e8c130571183e1df8ba48a8337e46d883031c0d030e0618541104e304c5e645418c1e0ec433c8681116625f458f82bd1336221455285410e3a0ef4237895d164a0e1c1a2920b1ac60cdc6db499b8cf21a04024804d057925f63078aa512fa2214061854107662fdc63f8399068a0ea46f0497d9166183c1d8899b02fa22140618aa50a821a0438e86730c120dfc5c68b5900ce00fc01e803913660ebc1a2921d04ee543489a8df891672a941dd860e910b2a9430783bb110a183c1d8899b163d2216061860f076219e43408609110a437c15a96c505ae1ebc6324885954a183c1d8888525aa0ecc55c48858a821c74387832b064e030c30783b10cf21a04442804d18260ae45d18387075522162a0871d0e1e0cac19380c30c1e0ec433c8681056a0af40248cf488df0ef41d98b388187030c552860f08de0cc41f98dc918263772237c0c30a8237f20d5c3371ac5030e1318aa50c1e0ec42a0871d0c12359423781ab0ffe0e845598c7d16fa0ef41dd8b3917725e8c4428261018522163408609110a304c5f491331bf252f4312950c910b19e43408bd9057106ae13181ab154a183c1dd888483573594552860f0a821c7445981ab17ee2e3480f48b38c1a098c0f38d651af21a0438e860f07620e1c5528541077a2d64459897d163225ec6a34b59942e2e345ac4d79954a150463e88b316f911be552860f07621504340871d0c1a0dfc63e8b7d07762ee423781e711662fda237c6790d021c74387846f064e5b1415a4d658c1e33de1d98aa499eb2e8c90a83aa97d31bac5f4460f954a183c2a0834b1bf9319630486512f25304e304860d042e07e25c6cb8d009a304a60ad5271b09304e33c868107b647ac5c6460f8c1e1ec25ecd5d329b52e3638e8b8c83571ffc4d941a59ab605fc69240c38d0219e4928871b0e3a1824306860b21be0c8c15b82b507ce030c0d581a527812f363d886790ce61bccbc94ba380761834305808701fe00b25b1c68b0d2233da442cb6317b2150430681e711662e8a307c34b0c1e22141d085410cf219cc6f38d6519ea2f346098df90de61bc4130953f2a1a5f4463e4c139aca2f341d0882707ca150433c867f0d02305469682b70dda5b346f6846109c637ac26197d118c92f361d083e504c6150433c86810c1a2f346fc8c23104e1bac6094cf58a8235dc67a8df89aef18243284d658742098cbe88b7c982b36645b7c19b0371221613185410c1a079c5b78d9f110a2a42609d34f29b52216131888497d34bbc81f4b6f868a2a42413c6090c1a086c0fc460f8a82209c6f08e010c1e2dbc38782630a8219e4340871d07ce0f945f4832708de5b14bf493bc96df209c2a08de116de2fa2307c5411bc2183c1a2854116de1c7434083851bc235dc33c867f0ce626cc8dd4b6f8e3a1a041c28de11aee182438787ff064e0ca46a390df1bc5183e3078d6507ce065c6c3460f9af215046f086810e3a19cc304860d0e1e0cd46dc81f921be086c88b83271b42381c5b78c13182a2fdc30797849af315041a28de09aef012c026980e904f209c6bb82632e2135debcb8b129ab335dc6ac83351af1209e4a9871d270a209c3409627070a5c7c3b688baae3f1c743408827270a589c1c286090e1e150419390df0cf260545dc8c7f04c65b149de82b7056a066c1f35627ac4e5c7cc0ad7d304c65c92b8fc5410e3a1ffc340971f17720dfc6a383eaae3f150438e87ff0e1e0ca407f914d010e182419390df0cf21a0415b96c504c62c4aa93d5271b01589e2a0871d0ffe1c3c19480ff229a021c7608609064e437c0e886790d020e6c53c8b0714be0adc3488b7f057e2c4467a86ab2e3e5b8a6f1d331301d209e304860d04fe07f441383e51bc636ea413c6091bc6209a459c34503aa367a413c6090c1a09fc0fe85411b6e0d1438e8681302a0e141c48b0d160e2a4435b839f0742297c58988b32c4e209ac0ac6090c1a09fc0fe98151b760fac0c88d80b02b18246f1580f9aca0cd46dc4b7780e2108a2a0d3c906aa2ddcb2585410c16108ca7683a12f2b2a94be88ab8ae7b5e546c6454196ee47fc3d88e4319ea) (q (ReplayFast.packedGroup 6 0x19e405784e509c624bc01f908d09ea1c5438d870f0e3a31fc92b44f588561c5438d860b290e03f42c88acf09ea155cb258427159a2b448c384850b2a05f49ff8d1889eb38dc2b68d7089e710ac224800113ea13d427948678e36182c38784270c83108c232856089eb173433f842b0cf202bc27284e3000219cc304860b15a62b5427a84bb08462aec23384910c7a347227ac5cd0cfe139438d85cb0cfe10ac33c80af09c624bc2e6871b0e1e5904760826315b213d42b08acd0ba22b4227ac00118a24b82279c67f0cf202bc27284e301ae0104304860b1aea13cc67d8d5b15a62b544978ec11702350c07a814510d2119497084230a4a1214a09945b0fda07fc32088671b2e13d4368865490d3350c2e6871b0e1e15846c98533159913ce2e680d709ca19fc339860b0976341421180790922026423287d91b2621a42fb84f293eb17344fa4d8b84360ada6bdc0e72ca521ee348872d22d11f6e06b80af0c12189488884c109e6162c43d81a50fb535e672192df1c6535a602d81be9a6300fc38d860b00e201bc02d806902c2592c69884229a9b19fc339860b08b6108c26884ba9a8f42fc4634d31a78a1c6c387841f0ac20564af881229a27182c231949a90271cb4348881299f7012c0828b8099eb064ca474c5183261c6c305870f18a2108cb0b867f0ce654f40b084bb195f039c0db4c5180da01c4b5c4c4d8e36182c38784671c0a57825f4d3310b212f660ac819324b92f360c681b6974b4ff404b49f58e3619fc4fa4ba38e2a1c6c025804f0b21260e19b898296b3012499b4b258cfe1c6c8de85ca900711a4a1440018002362a400c4a90bbd05ae0ae95f480032c940008d4d0cf219fc339860902b205ac0db9187261e03b407780e12292195c6e88e171a62138c70a8e1d0dea1b4c2618b090c7a32ea0b5c6090c1605f42f4819d0326067c0cc85e5088634c46bd8e0b1ad2385403e80fb16b2380c1b0816b1002200c3fb87e12b7e589470c96111c2d2d6638d867f2c6656d470f4b259b162c7e2f581b8916703f48a6480d8c1255f231fd76521c512260ce81b885170c042c341db8dd21942058c4a910b900360ac9680801701245d140038c12182c6574001800200346f48111041e082c6e88b7d1b4500060018e17001a37a40a580011ad203dc0ed8d130516044c3f6800b102202c2145c00d1bd218341808307060a368c701826d03cd076e0008d6901ee010c0018e17001a37a40a58111006633ec33c86730c1a036c005811306020c1c1828da316fa0cbcaa481e71ba236f470e956b0dea091413183350da64254626882d18a2122414582811901002e07b80431c2e00346f4814b0066182430587e70fda1fcc45c84452ad6112470a843f0ad204d419a88271b7900060018e17001a37a40a5811100661c74304870f009618fc45987ed163e000469880410f8a20345928da306560c1cade81131af603d400581d703b62e04689824b1ba22a2c5ac8bd897031834305803917012c960018e17163e00cc31f800d1bd2052c0008d3100821f143e988b30fda012c08886790d0219cc306860b007a2df46e88b250602044c07a800501f200b46bd80811a26025c1228c232236387437a8dbd056e1b4c1448a74964b00340888b7d1ba201046f4814b00661834197954903ce36f470e82452a6d00060018e17163e22cc3f6863f009600346f4814b006618345928dd10002368c01e920b1af603e40898301060a0cbcaa481e71c0636f470e824504da2fdc68987d31799000645987ed164a37440018e17163e18fc025800d1bd2052c01983072b7a044c6bd80010016482c3e28039101a344c12581d6964b012c0068de9029604445be8da3060e56f40898d7b01ea33d49054b1f801a37a406e8dd117d2362a459c0031c2e204445980b181ba035c0588dd11a6236f448bc217053f0a7c8ae48b38066000c70b863f001a37a40a588b9008a36f40068de911660cbc6d18307122d22ce088871d0c121c3c86f832a8c7f111422a8449174a3862001c00d1bd2052c08880330e3a1c3c6a38d791af603e400183010656044c5be87ed1ba218fc698804101aa22e46c580ef037e05840a988b28c7f0034088871d0e1e000c1958b7d1ba237a41f98b1f1b150b1e2be85b68007362c0068de917d236e46d18d791af603e40068de902960b1c08987ed0fae37440018d1304962f32001c0ef0cf2000c42e81ddac9a438a001cdd11b72368c6bc8d7b01f200346f4814b058e044c3f688110fd2351c304824503ba4ee4a3a8dbd00062a2c31f88271c3918fe0068de9029600cc31f8b250f8936e66bc8d7b01f200346f4814b058e044c3f687d7022218345be81e71ba209145e68d1304da0fd47014bcd80f6036404b42c79af235ec0068de91a8e052c08880330e2a1c6c38e86090c1a182c3878307060a368c701803d16fa0794aa4924303ce0cbc1368dd100e638741228dbd1a26036402282c70faa1f24a118bcd1c2a559492b4d9f849e291a6bcd1bd1b15359607793ec9a8f18240ff8213041e38746e886ed08d61952006cd8b001a03bca204cf580c6068409c4c6585464a5a006cd8b288235946e891a71b7a003440680b10fa6039c0708d131a62319463ec079012d3196306824504964fa46d149b38612044a058ce170c1a037406b80db1ba234c4689897d10f2) (ReplayFast.packedGroup 6 0x1134023860b08c6108c2428d131a0a255ca438d4316fa052c6c18c5181b242524abc60b08c6108cb25952d0e361c3c2b0800b22ad027e05789571b310276a438d430c16108c242964b0a4a341401f8c510fda1f5c408809f013a03640038d8328ea479c6c24c519a86012434086730c12504cb418d5b1b0a15fc0ab950b220e5cf452c4bcd844e4472534c3232a9127d6689846309ea266c6828d8301b2182c21184852c961494a4396fb1a8636140a5809f0faa1fac08c83012a9252e24cdc60d048a308cacb4957891234fa42bc42309a719fc33980ef238d02f6306860b009201fc05e419589a6189205ec02d0e361c740ca818f021d02ee3789552815f000405d80bd000202bc3f1d43b2c9502fe3448f1c815f000433f86730c1602fc05781590aae50ec211958b097502be0dc80af007e1c5438d871d0e1e06640c988bd10ae1f8c02d9256917b1c5438d871d0e1e016407392568fc71a0438e8609098218940c9819f070e1f8c38d871503321644057803f0e1e215c92b805f00ba251c492899b126a54cc490842d078e383242bc71b0e1e1f8c4fa85608fc754f433f86730c161194211942509751f6e53d833b14f91916492833b124102fe000800d2a5a03bc05f4435828a384205fc71b0e1e49142b040bd8c121304312803f0e2a1c6c3058d8d0986363c231952d1a26592c2118d05090a00c4069962d0faa1fac05e94871b26112c05f8d5b0b2215b4b4b8aef03fe19146348d96817f02bc02580fd211a068c99840bd8a4a19fc38d870f1a861584a098d5b23f6172a05dc001017602f46c680bf0c16116c21184850b1e1824888804f0e361c3c6c7950f0b16364c6ad8455086a12bc9588d951d8217dc3ed8d74886b1214292867f0ce6341425d962d0aae1f54b5d8d42817f02fc6c640bd8002182c05e84632a5a03bc6898423090a02fc68a8d8b27fd02fe30486251a2654b46a640bd815e000401f87150e361c74304870f017e1f8c0279111017a543c2c58c4d08691f8e05786790cfe138c569867f0cf202bc271860b000202fc23384232bc21f8c42b85d71a61215e00084670c121954497860b084618e433f91a12ba24724b5985cd1ae11f8e05786790d02089410d8dd31b7e0adc1448a68817f02bc33c867f0c121f8c05e84e3017e38923f1c0af0cf219fc27984e31c4a182405f44f3807e1c5438d871d0c12182c387804f08b644442c784232a1e162c9588435a37a495a05ec67f0c12189488885ef0c16116c211858f0ce6155c8e38d76817702bc00086790cfe182421584f3086a02f405d84e31c5e02fe56a863d15a502ee38d860b0e1e118ca9680ef2c96108c24280bb27fe05f405f97b90ac102fe0ac80bb0c16118c211848527fe05f492e40bb9a2603bc0208d1d089a02fc68580d5042202ec3f1815317991f8e231964b0a4a344c6808bd919fe1bb60a297cc81770354231964b0a4a344c01f8d03017634040bf93d30fbe1fac3fb88568177340c03e821101aa11340778041015e012c8f98153211a03d407e8cff28b6052c6869107043e34246838289038602eca31881d0fc502fe6898d1d08c6592c29280af007e3144681807d0dda02fc02980b90fbe1fac3fb88571a02012c84688bd01fa34340a58cfe817f344c077803f017e09fca798d090c360a446888eb71a061bb405787150e361c74304870f033e255c8e9815924ad31460c98dbc817f118cb2585251a2602bc01f8d030dda01f405f87df0fd61fdc42b8d010096423407a80fd022a33fa376c0ef030605fc6888eb71a0102f62158467017a034c06a8c511a2613d468540bd8c16119c211848508561bb43ea87df2c5a3144a9680ef1a2613d46858d1f017a362e0be8d769a3f09fc14493331a1131463058467084602bc33c867f18a11bb63058467084612142158041015e19e433f86ed02fa4ffc68f8c5189c6345c2578d31125e5744112821b18a237541448dc29a3f344c6d186e91a3d215ea0980fb19fe56fc6c546ed885602bc37688571b7201e46288dbdaa5a03bc6bb4db9815e10ac42b86ed0c16119c21184850c1202ec3ee87d30132314407781bd00de195a6d1c7eb0c16578429284670c12195494681ff0442343468380352d061f4467f8d8ba90e34626bbcd31036d31463058467084619e433f868109c6345c257892f1a6229a46c595d090af119cb6646ed88ce09fc99986ed1b860a24b668dd48ddb09fc99984671a2613d437680311a120a2468544f58c1213d2376c6ed01de09fc99980411b6a215c6db820f0fa25ee46e2485781de4382376c0ef00820a246bb86ed10ae43846e54857840a1f44bdc8dd68fa3112cb4444358c12182c6c784632a5a344cb2584231a0a1214018807901a602649ff87d50fa205f48fc80bb04fe10d49998d810512360c27ac6ed226910d63f588570a4a01046cb844d09ea364ca438d432826356c21a8d850296084c3e44435a34e365c226842b2e7a10d42b494f689eb1134020871b0e1e164cb4585611b0a55cc6bf820d2d2e4cc46ad44f3885602bc33c867f09ca138c27984f500023654215860b15a6314431c8467240635c64098ad898a3182456a8ad30cf219cc6cb973d0c762b5c60986f489eb000427a89f50cfe1c6cb198d31195d27d630584af2876108a27ac4f3237a13d2434c5572d6913d6000842b0cfe)))) (q (q (ReplayFast.packedGroup 6 0x8046da4195808e01146df411d83fe457490b41199a7a34e43ae8d2c81fb333c31e8ccc81bf06c406340af9c725664712409f9b6e06ac6f340938dde1eda043ca9b06762ab2000c0870912000405780870126027ca96953d01be348401f871b0c161c3ca1d84f32c96108c6998525256203f469781b902fa04640a9815f1a4634b4199957e823334dc69e86790ce618240df806b00b203b48f28d2b0dea54ec694409f81be027c0df871b0e1e01c40b085612c95037e33f871b01be027cb198d7681bf155c3f1409f8c1601b442b4093810e000430584672bc2108c049855709a655ea04ec0fb0b51024e00080af013e021c049809d08ce037c69595431a5a182caf08639007e19e438d86810e1e31342b085cd240603f469782b9266634a41438331175e204c5d640fd8372065c0c89323117a35a204ec46701be34acaa18d2d0c16108c33c86810e3a182438794872a7a348426986572d6e086c693832b056e0c1c6bb819f1a5234b4697828706622e82049c09f0002119c3058423010e00fc33f867301c2024c04e80fd2a7a058425d80bd037903f6000809f010e024c04e84670c16108caf0871b0e1e175c2b0409d81c2012423380df0c16108caf0803f0cfe1a0438e86730c1a05640058557234212ecae9822100fe098c13a802d023e066a049c08701c2027c3748eb9037d021e04f80af00021c6c305870f1a4a021c23395e10126037caa1809d2a5a27d42b040df8c12257204ec001013e02bc6928093010e119c6348d851b06083c6c780dd1a86052c019860b2bc214942338423009200fc33f86730c1a086c1108d811afe52e4022809d1b2654f425d807f005a03d408b87ed0fde22e4adc9115066a15fc6ad409d808a360c06e8d430066164c22a8c4d1336225a049c60b010e119c21195e1009200fc33f86730c1a521c2ab8d930126363c25d845501be01fc01680f501fa047408f8d5b234255240a481ff044e086c1128d7f1b0a36046c18035066a070c06e946a8127182c04394871b26119c21184850c12344c374819521ca13d468286551b1a36146c1899b03fe011c225814f18a1021e024808708c60394049809d1c76255a04ec119010e024c3778d9708c6592ca96871b0e3a1c3c2b091e729720caca8a409388c6592c0728d132a5a04646bf871b0e1e565c049809d0ac1024ea96867f0e36002c2e540879b2e04646bf820d006a012401f86090c1a363c22b8087290e364c0498d832572492c06e81ad101e5a5c6ad80fd229a01fcacb94b31b020a2c9dc41ad81ba002c6ba87d510fe075c0d68d9483af182c2ab9579084e3414242807b2b7506b6a438d930bee13dc24284912bf63412049c087290e364c6cb8e3d010e0124305860d007e363c04980db1a0a01fc01680fd1ab6521c6c995791b2a17dc48b80e30e2a1c6c3048223223a116c6c6973d0b2215b466e4093823235fc48b8d810386038c04394871b26365c6c78457041a00d4024803f0c1a182c0498d0500fe00b407a80fd1ab60524a3583352ae23612049d4871b26365c6c78e3d1b2e115c6bf820d1b02011401a81d70f8e207404981c30d02088c88e845b1b1a5cf4a3181ad04fe4f549bc82dc83af521c6c9814f029236146ad8223223a116cb9e81ad083e32420d6c6090c16109c2ab8d9509222b12043cd971b1e115c6a181ad1a0a036c14f8087029605346c291e71b25021e08c8d7f122e36040e180451b2e083401a803f0c161f143e987e9010e35d4b0081d72809021e48b8d8101c60124306860b010e482c0168d5b01ea51ac19b8c651b110a7e0d681190cf21a0433992b90dea565c13b8a5a83af14942428426835b350c0d68143028a05346ad8d9308ca0b1a0d6c0490c16183401f807f005a03d46a18d8f1b2e04646bf820d0e361c3c14f80dd1b06245c6c081c3035a09fc15187c910ce044c3f387ed0f9e2044a3181d71b1a091422d858f0afe4ac45df4867860252e411188a88f9336246bf89171b02070c07a807f01be350c38d871d1ab6043c19b977728ba361c3f389b2835b245c6c080490c16183401f807f005a037c6a18d7f0e361c7438780c7035a356c0879777252e361c1968d8906120cdc53d429fabf6365c08c8d7f041a00d46c78457053e1f2443f80490c16183401f807f005a03d46a18485095e219c970852528b5219e6ca8d4308ae1c6c304870f1b2615842fb85332a2e13da14fc71b0c161c3c02380431b1a356c22d858f0afe381208ccd97009200fc33c867f0ce61824306860b0232363c22b829f1b0a084c5fb8cff1a862df4433814b1b064ae437a84bb01ba01fc01680f52496364c970852528b6287431e8a1299ff0a7c4abcd851b2e521c4ab4bf79b2e0a7c6c2953d12af1d746c9429f9b2e04646c7860d043e53a4ab981e306020c5c6a189571b26053467f829f095e57ea14fc033048a115c34086731a0a09e406d940b17ee0a7c6c04cff9b26350c6cb86790cfe1c6c339860d0e1e36542b088670a6612eca8d88792d0d255e024803f0cfe19cc30584652a7a058c211939b09750466024803f0e36182c231952d01ca592c2118119043e53a403a81632789046630481951b1a11346898d050062118cb2585250c1a36144ab82452d8a079c88d8d830602360406c824d1b0e0c8c6a1814b02321fa45fb49579b0a084c30481951b1a) (q (ReplayFast.packedGroup 6 0x1d921b0c2310d4a235a1a9c04d00921a0c33d82bc83e3116cb7341c382da0bf4b7c416f8062010445f4119a2524d2c0fa409fa7460a54af740538a8e1554390405182a22b7a005c00b155a01442f08aa8801f1ec4bf8400b80a62ae414a8a7d0e462ac4302800f156e1cdc0058aaa801f014c0078ab880a31c8c0298ab9013e2ab43a58aaf0b36412447f8887052a014453e40b384b64b4a04fc09f00a62ae414a8a7d0e461d0482488ff110e01460288762813f014c55c829514fa1c8c04f8ab324da2aac8248737120223fc47e8ab1156e481444387bd0d2218f494594852471027e557805315721ae414a8a7d0e461d049368791155623f439b87bd156e42b49378a4b154e455ca7285e502ca29946748a2e80a72abc04f859b155a014c2f88a2e80a7014c5558737156e0a5453e834d15621c8c1cc86910ee223dc3e097a71525027e0298aab0e6e2adc14a8a7d15621c8c1cc86910ee223c444393431525014e557829514fa014c04f8ab680a714940298ab50f56611204fc3990bc64b8c556405380a6179c5544053955e0a5453e805315561cdc5588ab70d1250848a2975880a70a5453e834d155e1c8c9368ab10d12191cb9f975880a30d1c549400b8ed21444005400f801e2ad4323898c801f0a5453e83990e820d34391870d2cc248e455988f1107a221c3b08639241a07ac6f98a928017165cbdb8a928007000c6ad809f01a2002c6b680d71a4657ecae981bf02b202ca005c0031ab6027c0688001081e1c6c387800b09524e5413185df03e205ba005c003164a356a001c00b01a2491404f80510386217425495d300a603448718021001e002c000840f0e361834387855d10ce519400181bf00e201bc0f18bfd18d21f8c08c88b301aa372a029c09f00a2070c42e84a9090a034487180212c7e003c00580530002103c38d860d0e1e21e427a8c13248a1574433946500061f8c4598d591bd637dcae18d488387070c592800a83870144005809f01a212a40e181f182c257b42f481b68387098c04f80510952177c387871b00160004207816f801a158a02acdd901aa34ea028c09f00a20344000840f0cfe1c6c33984b52802172a028c05500160344000840f0e361c3c02892450ac50146005809f00a24e5406fc2630bbd014600580d1037e0144609809f00aa002c05981b90cf21a04a1397228167016c38e80390e36028c8a6810f02de06e2028c055013e1c6c38e80512b36204202ac00b02b2215a028d51f1a56035c6ea400f80160344a20400b813e0344000840f0e2a19fc38d86810e3a19cc306800b1aea03ec0078d8f01ae03746928d83009201fc48b88112bf6574c43c897d1b02043c25a82451afe361c1c283531cf6364c02882232a3a4474292841b1b2e037c2308d891b1a16441b083370ada306a028d529182a29ea007c00b1aea03ec04f867f0e361f1c6ba809f0c1a204469280d500fa360c43c84f51afe304c2bf80011b1a100c6cb805100aa00dc6c0973d0386003c3dc8859102e575c05981f08017027c000840f0c1218340058d8f0f922e04408804d009e349406a8d8310f213d49ce973d141d1f260058d8f013e183407f880b1a4a03546c188790f91202e00596911b1d1f26000967d1b2a350c29b840f0e1e1c6c2b284f5273a2b82005c09f00a60154068860d01ae03746928d831022002c43c8c650f911f1e01087c686a735fc48b8d810386034438e870f06020c9c08d93b91016203c1a98d88902300e4306860b16b1027e40e80d9112e20444338003013e374c6b080d91bae15b40698d2b1b06034440980d90002103c38d870f0ac6335456e409f9022225c43380030c1213d404f8c132fbe356c6c9973d1b1a15b4577409f902213d444b881d01a6027cac78c1309ea219c00188a9001a1f8a454d6c504c613d43aec09328a9027e60984f5182a22a404f88b31ade1d746b948b3917a22ca04fcc131a5a2c6404f48bd866a1d746e348678e2a1c6c43385909153304c27a870f0002103c38d807102b2556c2b18b7d00061f8c45488b3117a49b469e8d330ada3312454c001081e1c6c38e870f1ade35cc6a08d5d1ac622a4a2948bd8e360004207870f0ac622cc93688bd1b8e0cd46fc48bd998a22a4097819d169122ce6f883351b891f8e38d8001081e1c3c2b186090fc630ec9368e21116638e23f1c71d0e1e0cac3048c33186a2f843f195209023225c40e80d901a6036c0688001081e1c6c38e870f1b1e35b469b8dd51c52245c6e188bd1bda0cd440881590ac6353c5be832b0a6a36a41838be0917b057c4084897903a225c06d8d8f01b244846ea48b38c22312a44bc0d1248a225a454c001081e1844a45950d066a357244bc469103a036406980d11a4a360c26b850b10ff1bbc6cc486788ba556a42bc0d1037d2076682881d091233f240ecd0501a2035c06a8d171a1606fc27a8d1d02be0584686875d1a31204e0ac8811833a06da06fc07f01bd203e029805501a20cdca2e40df8546037a2bfc4d10afd1f8e000840f1b5a186ca4547c78cce172a2bfc6090c16595227ac46b09e913de201842e83df07bc09841db8c12076a279c6090c1a07fc0fc953089a7543c71243318bc216da163c6e90a150a7e9c196008517113445c41d781c631920cad1a7032906b656e8ae3085a2b320d5c04b1165066e02e8c68832f) (ReplayFast.packedGroup 6 0xd641a383bf2d9e27dc90e896b072e075472e8fd71fa63f74249877f1fb50bb62e7803b007e1b9470486ef202504f64d48647135d0256409892712ae2504198863d0c721f2404a813d03b210e44e3833b156504f614a8063007600fc033935d0b6e27aa04ac33112821f2449c806300c20194033894d263623ac848813d243a0254a9a413d8c8e07642f4936112b1025649c8941066207643a0931b11e220cc31e86390e4e02549ae8975138e07541ce93e6812b01940318359263623c44438727002604f404a8963214225ba04ac64b0c9202541a3891c812b075498d88f1110e174c393803b007200bc01e97f31cba3b5c3b18f1505d20bb404a81450b361f8e02192788f93250419886471272204c03080670a0a1f8c3e4921d12911f8e49c81d9052a26cc2e687e3263623ac8489049137610e419d89d08fc700ec01f89ed0a2a4f7c50747c983b2018c01e806512d21f8c4bc89ed03aa139c1ac87c91fb11f8e32381d9263623cc47888eb240a20cc848904913fe0e7485389bb0fc60ba4a624969934626c43a4d04922724c6a198c93903b21d044a088130e92282c198904912d2255c4f685d313de5fac14a81d513451d260ec878f00c20194033921d0cb614343da8563807200fc73c9075091e420221cc2f50e750cc6031803b007e019c28a8439052a0cc42b1443992ae1bac2e687490a2a24e44a08727129a07643a0931b13de23c4386854d110e10e460c8761137e0d1c4d34749928207643a0893914161c9c5628a1d0e92459a562c1d9052a27bc50f8b4d13951d2650e8749263625e43e4979d13611d264798749240a258c9ac899c943b287c4ba89ad03aa5faa505ca1d0a2a255c5058978943b1c9c01d803f11fe23f444387bd0ebe4b642c985cd0abd10e60318013087217bc9544a138e6e491a507d0a521724122505c90111fe48144438727007600fc9ac875f0b26158c14a87371361281619d896293ff27a490e896893df1d0401d803f0e4a4c6c47888870ebe164c4f5c5150ac5266e1df834b07ed204e0ec878f13d61ec44f5803d00c600fc03289ef102628544e5835b178d204e0ec89ef0e4a1d0431c89f1140a48744cd881312e6279c1cd89fe940b018401c803f00ce142c2eb84b6933700f401f8db30d8a266a4ffc6b911cd27d63218a0c93e3175c37549ef80ca019c4f786c5133631a472149ef80ce018c030803b007200fc2eb855f096e16dc2f0850a9367018c01d803f00ce26ca4f5c063007600fc03387370bba26ca4e6c4ef210126ce2af94970ac9266e2eb8cd321f51bae031803b007e019c198855e83b3076437589509023018c01d803f00ce1c34408497d87565b6a4aed21d1421255e01d803f0e6e14542ec85648cc3004c0088015002e282c4f58a051422286c2cd8660922f1a443458a108dd71bac2f58908917f1a2c3ba48118e2e1d5c2db85628dd705f40318061036a1bac14a803b007e1cec38f88110ac5205e1db97471f151bae48e817d0dd6205c2e688bf133e1ddc2ec89b08eef0bbc1de838f0e4a1ddc4288b40917f05f437588171166018c032835d0bb20ea401d803d1d9222f67ab83091ef922ce1a5834d133922a601d803f052a1ffc38f8564912f14542b24817807600fc2af881180c6019c8744809871e5bd2375c6cd00c6018401d8011007e0194033823b07ba20242af881122be16dc2f685130af203248d9856505721cdc3db86eb0c624372408c03b007e203e38687170ac92026031803b007e019c28a85e30b7e16dc9bf87130ac51ee679d88091e0d0e0e34590c283b30e0c0ec87b88fdf018c01d803f00ce3ba481a85350b72410a3e3c34d1dc91b9601c803f0f8d07661c186e503b11f1e2e78e7120d91b96009801106c317ac0bd41d98706076427a89f100c6019c2dc83610bc627ba1b0c9bd0b360d8227ac9230c0624721b0c06300ca0d6c1a5904283b30e0c0ec8361243a1eac8c0926d09ea17443e38963116223d43df86e5137243244dd85e1137e2dd44e246e58d3e1b923e3c5d10c062594b1c929511611b962e88039007e258c45888f50f7e11dca7084b886c30e0c0ec836113ae180c4e44361870607640a8806500ce196c1c181d900c6019c2dc85a1007600fc10086471dea41bc29b8361210513d64e5860313b10d8601c8e73007a3f9c01d8ef500c601943db835b0efe4104b6d836120b60c1c12789608403271430189d483b31e8c4e9827f137a018c01d803d00ca1d1c1a582ef07660d6c7ea8ee11e8e13d44fd838f2f821c94bde814d2f0a20ec46d940506721fbc10081d889eb019403387ab13ee27cc32d864720550e0e27a83dd04760e0c3b6880f102e204411d83dd102e1b3403287c7057a0ae45fe86e50b925fb2408c76d0f6d203e1ee823b1152462a1c1c4f50d9a0f7411d88110706462c4598897101e0ae2459c23b11535e3490e87b6912f018403287ab07460b92408c23b09ea0f7440b879b129a204440ec3a306c1205e366806300c2019403391d721ba1f1c15e48138d221a644b948118d9a018400a806500ce1eac172865b05720ad49db863103f1203e03080110bce202e2f580c88fc726ec1a389a28f93272c1a389b08f8f018400881a70bce032227ac9ff139a13d429647b9939a27fc30189da8aff01e40698ba52fcd13d64e6873b2fa20bd44ed441ba52a))) (q (ReplayFast.packedGroup 6 0x1a5c04a86ed0f5e26144ea86bb07861cb495e874d13691ebe2938697012a48a440e899118862602376c3892db514ae29386970a561bb439287af071e4f423d7c6a10f5e0e2446b82350732267a3d7c7250dda1aec29585270d2e1d0495e46ed8a56149c34b809512fe1cc44c88399247245a447589932122432c3048741227a1ae44c48c3122f62612295c0952461149e36b80950a4e1ebc48b852b0dda261c4d08967078627843488095130e1aec01c803d26a2273c11a827707320afcae289b88ddb222c37687cd012a0f0c4c546ed8dda1a444a046ed8dda26943e6c5d70f991bb601c803d0e621d0437688fd0f7a1dbc3b885cd07125d5477549178f5e149c4f189af12ee1a9c508869112ba1d0448b495d812a26541ea89c8922f1cc404a89950d764d4495e89d7071208d446b47af8a4e1b5c04a87af122e261c4f0896707861cb434896db07120e7c9e889ce922f222cb6d829507120e7c48b86630cba1a444ea884b1389245e04a8917131627cc91e89d2922f00fc01d85150bae1592445c88b12d520761178cc08f5f149c04a806100ca278c4bb82e3007a28443968917012a265401c827316520e248db89d68a4f1b5c04a803b007a1ebc14a881d132a284439688f913ae431417a83890ffe0b0c1e18526903b207414a8245012a00ec01e895d218a0bd41c487ff0686222c4c389e105860f0c9d7495d848a257444589ce92bb1a641ca822d199225724b1c3cf1081257604a8039007e261c91497b510821ae44c44959932226144c0872d16bd22be1ca8840911700fc8e2481d93e61cb404a898b07360b0c1e188f9275e274c1a182f50ffd1ebe04a87af12fe26a435d839b0786616491c47af812a1cc41ce87af13224b2c0ea88f110664f9c4c047af8d7642b4475909130b91bb604a8039007e224c89e89870d725ed44c446d7923a1d34397852517e60142302c1ed1be514be1cc92bc8a571a7c35089668a5346bc4d0452786864eba27ac3bf059e47a48bb4439877e487c8e789051145104e35686d686b3018c030806500ce54d2185c6ad115d0bb602186ec83b31cb4937409583b202541768725082613d41ac89bd0676274c21c89a5215a0e740ea834705d20c2a1acc4f505da104c0ec87250e8214a429589b5045a149c47988f111d6481444390910a5e26e41ac89c90d5a191c80187cb0ec20fcc8a3452fa40a18143b48b75111631e464289bf0c72271c9ae89ba86b300e401f97b506b114ae29484f508260bb411d8439133a42b40ea88f3189e48144dc8b1b26b2271c32386090d9643ec4e4452988260bb4031806100ca019c294917d0872076419d89228a530d2c27a82ed03b248e447888870ed21d0420986050a5e1c943b6809525161d8cb87852911a60b9c29587ff0e7a26b46f789a68a57018c032835a8a53018c01d803f00ca14ac294835b1dc514be856839d068e0ba4bed4201840227ca27ac1d905da104c39292cb11ee1f041cd89c506960efc1fc4413882625cc17686910c0a104c29781d90e4a1d043b489630c060d2c4b2843912c20e6417497db0ee1104e29781d905da1db43c78063007e019490e87af103a256435389e309ea104c1ad89c9069640d24acd21d103a07641768231007200f413b88d7057e0e2427a923911ee1f044cd89c8903b08c40ec82ed0e4a1d0401c803d0d5a1a2c40e827711ae0afc1c48c37257a23cc44c86d70c8e0efc4e2481d8a5e076417687250d4e2cf429781d905da27842e088eb212245dc4e2452f85da02540ec896b243a27dc4c6864713e513d64ae897285db0bb427a852f12b220744b383310a5d256604a852f05da13d44ac89691246076419d9801137925a60ec8039007a26a44b089a1046248743538277103a26bc15f87c9133d256629784f503b25b6c409c3a1074a28144b2452f89ea0bb40ec8039007a27944bc8231243a4de4353827714420afc29789b1073e28544ec87c987725272297c1d909ea25e490e803904620bb44f286a7007a09dc51086ad057e4de41c495c5139513d60ec84f5012a27ec122852f13b260044be89b08a5f13d42978439136114be27a809513f60914031806506020e5c1ae83af069a1ca40ec8769007600fc6ef901d1dbe272c29a852f2f6d13d6176894100ca018c27a830106ba075404a803d0f920d341cb8fd28f9300ec01e803f069a3f747eb8ed70efe3f6c29b893086631a8c01c803f066113d6031806100ca019c27a86e5adb654d227ac1d909ea26841d089cf067626e227ac09509ea1b9439981d90e4e1d0401c803f133a22cc1df96cf135e5ed44d186b9227a23fc44397068e670e8449146e5934a0e844e944f58712091404a81d9067608b491189bd03b21cec19d8039007e0b9c1dc8c3d06c627248e797b5120a0d6682489ba866311dc2ed84bc86370cec4ce42ed929a2504198841300ca018c1ad81d900c20bb41ac831b048a0b941a58039007a00fc7eb8e6504963fea1acc7331716272218dc6032e9a275c40e897685db0cc4209806500c60d6c04a803f00ce48741768963069616e4936903085db0cc404a82ed087213d2176c41300ca018c1ad8039007a00fc0338359133a0d2c7eb8e650496093c0a885b924da0c6c1764359807a00fc0ea88b31fad0cc604a81d900c600e401e803f00ca1d044f989bd0e4e0cec4e98439134a) (q (ReplayFast.packedGroup 6 0xd342f886d1012a018c0308039002200fc06381bd12aa0f047c08f891c9a309c74786e9016a21f47c144cd8f463dfa20dd26d08364f92208c755012a005403281f524190f3e009894c8663025401e824505860754a6f8fc886374cac4798825249e250209ec59b2085004e198806500265b6c031835d027a00ec01e9235079e0c6a198c09500c2019419882e30d3a004c36b955d29be098c360813d0f0e568c39b918100c6019c2dc96db06ba091401d8039005e00fc4d48907134a16843f790711dee39d475f834f06a2104406995828663025419884cd22b604f40098039007a401c731824f1fa113361988013007200f4139813d0dae025403180610022005403280670d3a5b6c36086f70a4e55743c591cb099a1a1412183df037a3e5c1cb89148663004c01c803d04e6243209ec0130dae02540318061007200f403280670f565b6c32d82e306ba09cc09e897312be25844bb834d0592191c7ff413d8026019436b80670f56196c04a806105c65b6c8ad833100c60d747fc813c866300e401e8fcf1cc2093c802401386621ccc009452b87662112294c1f52e610cc619885eb0dad0cc619886d70bce1e4c48442ff8f0a1a941d340138f8e1b5c04a8015002e019403381f500261b1c3aa92a72e62196c8b083e30be617c421d40138f8e0194031835d07121b5c033865700261a743d586c10de60afc459852905fe27544cf89b5156618f491042ff91660bfcb55899c8a53019c0328657012a26444c9863d208d0bfe1d994c92459004e3e3806500c60d7429580130a5222cc17f452993ae272430189f685ff019c03286570a51004e37687810f0614ac04a806100ca0b8c0338657002a1f1c00982ff03ea018c1ae86d70072005c01e9267102214341d3826304ee1c8433e86830a1e144c3d494152b46138c33088b30a53411c29489f48ddb1bb4295809500c2019417187c700c61b5c01c803d00ce16e43d786a504ee1e1433e870d245e1ea2295c09500ca1f1c031835d00ce1dfc3bc89b30b7214ac45988c313162694b5889f68f5f0194031835d0f5d1f1e032806306ba1b5c04a801500ce0e8c3e387ab0efe1de432d89b30b7207d4b9887af91661ebc461951713ed1f1e032806306ba02541d194df00ce1f1c32b88b3208e00e401e87cd121a39a41258fdc8f9b00f401f8ffb1f9218444a047c780ca025400a81f50746537c031835d0dae018400b80670c121b1c3aa91d7254e18cc1b686390cb61a7437b868527ee13343d7c03b007e157c04a88b31186262c4f989a5104625aa3c9c76b012a24444a08939125a21cc49347698e6a4d1a376c73713651b963bf8f868daf09544a845298c8e18f450d45278d3a1b04379425584aa149cb77894084ab09544a443cf807600f418183051db10c6e01d803d1fba0c2477442558636018c030806500ce09541c486e484ab149c1e182550e82326c16189050f820fea18dc255180a149a12ac52704aa0f3c294869d06361b5c46b823512451b5e1e782550a4e14a4b6d803b007e25843a08c9b11fe221c84c859312e249b42cd896b142625ba18dc90d079e5d3cb6d831b057e149c1e796db11665aaa294c9792e9e1a8415f88d72db608d44d896af13b10f3e1e7825512990f3e1c4806300ce204c48683a3079e1dfc3bc89b30b7214a4295c06500c60d7401d803f133e1f1c4e943cf87460e2429383cf057e14a44cf8741069a0f0c8f488928a53149c36b8914879f1a7429386bb007200f413b920f045218e429583cf0f26229c37689a912ae0cc429489a48ddb149c36bc2eb0b831d04636452b8a4e27544cf87410e4e0d348ac876085071a9c3458039007a00fc1399755057e12f425c85cd09ca59647734255812a244448e82830b820954164852a8b831cbc39689f28a5714ac12a868b0d5a00e401f916f07aa240466d88990b9a5c3436c4563812a018401c803d00ca1a9c11a82e304ed14ae2b183c30a55158e12a8095130e0a0c4c585c111d642448bb89808a57249c141893104aa1ab439785d525b62472245c3cf10390a0e04a8283091623ac848852b130e45bc4dc452b8bae14aa245c52b0b9a4b644a0428392720a0c479931a8507018403382550da212142868039127213bc3b6878f0f5a39bc01f906b091600f47f28e310d5a14ac2e685630d161da404a889911561b5436c861113220a0c3e5456389de1a2c04a890111fa22643de86d903b21dd415f83892e9e264416289728a570954368876d0f1e018c030806500ce14ac242850d0f5a196c2b186d70dd7174c277907e8a5714ac4ef803b007e157c2c982550e822784b9b86eb13b91b5e3238a088a57018403382550da200fc01c84b713e2142a12ac94904aa149e04a891084ab14ac48686d704aa26a485688eb212245bc4e2425580c60184032806722fa08ac35d85270ed2018c030806500ce48e464088f3240a095424590a72a69095691c88eb212245bc47988250a4e08ac34b825503aa267236bc52b012a1b5c376895912bd1bb629585270dae1a5c35d86ed12e62754115839512c51bb629585270dae1a5c39686ed12ca0e3c8db46ed8e5a23e449146d7812a24444a083c30d760bd43ff8343052a00ec01e90c50712149c34b86d70e5a21ec9d792bd05861d2c4b5897525da25ba295c03b007a14ac14a86ed073e4312376c52b0a4e) (ReplayFast.packedGroup 6 0x19840278049121611f4b46861d1402263c46783d911fe20f41a089c28c3b1bf40278049037a254c8cc8901113211f4b46861d125213bc34697ad12251876391858d129e1cb44a1458d837a013c024847d084612ec4a9890b2d1a016c02c801b0032012ca60858d074606dc0bd83e90c3a1ee2330c5e1037919363ac977a884719c433a84e2837b242c497804f037a193433085630846130c3d88fb0884701243d88e9c837b06f449484772c9e19844978423016a016c02c801b003206dcb1b817b081e000448998410f5a3ee2211c01f0092017c75e85f50a361c1475a8423294a198485e87ad0d3e505c34f804d00923a8c69b8059003600640bd90e3231a5b7449089130d7e07b44a3470580b20064207864d08ee58da376c53701ee0514a33464d925206f649e892f003e017c242842309ce1934242805b00b255d43768493037a3e8a376c05b00b206f472a46d78e1a1c442c8464d8092193236ace591f6a123c7d3466180b2006c00c801f00be11dc351964f282e12d421294ed2eee43ac0bd915321c5193675d805b00b2013c0de8ef88c3b0f5c1e889b68b1b016400c90e28ac7016c02c81bc8a5360ec89c98188a4f004411f966689c3138426d868486570a5419545078afa4c52266d26d17b62d1a263c155027204fc2c69470887f0004688848f1c1d10be8e888ca8837193c89643cf899e0334064850b0a0a0224362966886b30044ad7405382ba014c04f433187320e6c52340098fc2219405c8009085d0c6e201844708310b162a9815d2fed0a3e42e80a704d6578a02bc0470b46165402b428385ea4bb2140c7450d5e10b4321861d10ea131212ad3a50f9508060ae8547013d07de34487450b365caa0e9c7450b364f820dac6af113221dc2748cf2827b221c41e8747068e4fcc19c86391e2d0256077965280cf2c4c2e98afe80cb0a541cf832680c73e841f98f8880c3114420a403f8d4e08dc0518276807b0a5417c832c80770524099403989de13a462f40178d3e1afc27f864d0de1005601b848f089e4a92008c0951222005c00a83cf0022018c032838f076a1c9439d835b05ce2db48e788f724721dcc10085cd1151005e491801584aa254400a8011052a00ec01e90c5073e0254031806100ca019ca9982c31219005603185eb0022018414a803b007a43140da8095073e537c0328067123a54cc1dd81d280273a341488f608023004c04a801500ca005c36b81f70c7200445108a150c7614a450f4011802200e44f080110072005c4f1864703ed00e60fb8017027a00e44bb864712e500e60fb8095002e00e44ca8647132100e61ac839d05020b14358822b0e6200e401f965b09ca12dc2e6831a850304f404a806100ca005c1718359002600f4508915b075e3f2a0fbc01700220d640fb828113c604f44bb882314210a060fb801106b2004c14089e5027a25e44118a14827b02540308065002e0b8c009856302790a06c1b942083ef025400b801106620d640098997132a26244c387310d5e53e44af856307520a0a065c6710f51004619880950022262400b89e9002627b41ac942111e62264b7489e68023025400b8011132a13a43578013132e1a5c238806100ce0cc424285070dae0d6400a803d00ca0a3c14088f310ee226426286d5085618e4065977f03ee264c30d8fc6851f0d6401d803d007e3f8c7788307087e40ba140c6970e621dc43b784930835032e04a8611132100460088017129100460308067002e0cc424285070dae004404a80cb0026005401e806509d20a042638da71b563a7c05a895b051e3f84ae58fc705c60a247e6428f8d1a0a341478b67116e2302263c017098e0254030803b00ca0b8c1648eda898f0d6400b809500c20194183843f05c60b247fe443f80c601941ae428189d21a340308067002e0cc4242850706b200ec01e803f0ece1cc414087710ede106c2498fe306123bc220dc03b007200f472483091cbd0a06274868d0d7a11c40308067002e0cc424285070dae004404a80cb002a019447988eb10ee226436c86d50c72106c2638d35085622dcbbf828103ee3a8a20dc4e90d1a025400a8065050a0a2445b81f51b81104634184b88663179c12a80171446004c512809513320d64a1088f31132595c12a8a23002602544cc82c900c20194171803d007e1ecc5e18a1683a743bc7b8413d87525d3a063d26d2029005e48a801304aa0254031806100ca019c1ae8017133228941a6839914320cc491c897b11d61a8486588c913b6031c15f978f275d031e01c803d246d005e032806306ba005c1e7402f8762475a00bc3990e621b440328067069a005c348923911e623c447b92051066221c3e0813d0c72195c3b093592dc6184c3b2870503a61144186814d08221ba41fc83ff0bd602540318061005e004406381bd1d1e497c020828d1059104691c88f70f82475c1d883f8827b0d3400b8399247223c4443928b0822251200bc41b069a02540318015002e01940338a07027a133420881f7141a17c421f85b71406166c7f79040899b02544c8806300c206f44aa83c1099904f604a899100c2004409e85ed0be2149a09eca0700c6019c2db813d1405149e06589e72566255220dc06300c201940338a09012a26443988399069a18e420d806300ce149c2db803b007e27cc501855f183217349e145278e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2adc42989e10bb22a9c55592711561278617a8853154e2a4c1a5874705262adc1e6941d1496278416788e111b2239444c90910f82606c89f97ab15525f1455c49e185ea2784549485385ea2a4c1a58293156e0f3438986a30bb650743c68a4b07120b3c1fb8853110e27863308ab089eb0d2c27a49df9526178c2f58aad145e050409794e693b323ac84888a285270bd41498aae93a31074016429385ea0bdc1e68a9313a22ae445188fd0f7a23fc443874d0eda1c7438c82e713c227642e989df154e46f44f18ab10e5a48e49658a4b13ca299435d89e713d21afc87d82292f3623fc41e890110520a4c19c49e9956607f40f68f6493cf1ecc7d049e58e3a5ff4a1a94e5156a2aa481b8ab293c718e439296ac93c30bd44e88ab9079a0f9c549874d03521e5447e87bd13b2277e2e885d31556455c55349dd8352455a4ecd2d9156127464e887a305ea27644edc5e31559276617a89d115260be42b489db13b204bc2f58a2e93b706bc0a049d98bd6539a4e8c2f515260f3417c85eb145e178c0a08aad025e06e478343cd85ea0f3454989d1077e275e2f58ab8879b27442f583cc93ab2a742d08a98879b0ecc1e649d388c614321e6c3b915490f1e1e383cd0792298a1e3ca29078e28b24e8c9d1076e0ecc51649d185ea28bc1de8a928e9f0c3c87f4395872a08b434c874f06c5264e4c99048939f0b3c5ad49cb88f245024e4c73123b50d660af80ef06b122be11688ae938f08b41ca884a938b130cb1187e50861270e019958290b359bca6947d981d6118cb0342c788d60b1a233c4470806130c04d843110b21f62150c1c505420134233911b220611e4a5145b182c216c2211c2eb07161cc421149bf852a4bda461d4cf0da6230a2b3c56707f126f601380210485031636780c4937707340fc43cb952a2b2c1e58aa693733e8c2498e54936f3a5c7b382891ee526d63398784936701c4091896e930f17644c3912e9363013410d8074818b031494449afa0a25f3c82b49ad97a613a45e249a989de139c56b49a795f62b042748ad0906b1da441a90a6934b093c3088a56934700e462c8c74807300e462b84eb18a526860628518933f3af440e8e6e933b01cc03785b093330aac2678684932f308c1934995852a0bd41d090c09327240c4c8c7bf2191263e17b81e29317146c5cb4365a85e0d924c4d08f130f19d48514957852a0e8480d48ed8902255a3bac5ff11da1dd24c2c2110c5d2606390855d081e00024bfc2fd02da0e024bec72922a125ee57f8b1109de2b2a1a3c3470e8e1d8a452c63d114a59224bcc39b045a31024bbc071260125d61108227065525ce34684ef29f925c634d913a92df4f5c2b0496d8446087c139425d81d609744b5d5e32c5125a607093b692cf0efc849985a9033060c2bf458d872616320f7d6d7120102deb01848f289d001e0888560800b080c40c87df016e001400381ee92cb05742a996048fbb066409d421d843a0c9a0b3c1670fb9258e0e8873292c31bfc61b46298c52437a30bc035006e1a4430b481f810205ea128d5c7103e0942461c881226e49821eac3d51185257e2f484e290e34c6c438931c8c2f1cb430b495d83f607f4039802b0879004600891e4835700440d5495b80222e3205ec011017925660088cf892af004465349558022335a4a8c0112089253600890cc92930044ad6494580225db24a0c0112dc924e6008965e92630044b38492d80224362493c0112a011c1e00887068a3f004428f49238022455248ec0112375245e0089254922b004492b491180224232205c0110815243600891d8837700440dd49098022477a483c011210d23e6008908a88ff004423f4479802211e2170c01105c1235e008914c91a30044883402d802200b203ac01100e9230e0f688c2846f09e411b823502f5233e360979891971c6c9d680009187188489b97ba91670aecae748ad8d721d2c3c890b9240d22a6acf878691273a740c28f128f9b1a843e6488b8b9a2c9204fc15d013d1f4602387d090fb351400044878d12121a43dc727169d21d63a3933890e71a8467145278d42449a046c08d0a4d21163488c4288df0efc237482582a65882411c5d11629198e39386628227051408940f981f2561227bc44709ed019617a80648a3b0e6c8c844378a3a10da40ec0d32fcd204e14a92fe90230a549724327852a0c9a196c29506590ca614a83288e7b0a5439e47ff852a4d8a3f7c29525311f3636297808f8f59d485447af8e8623423c9c1a719c11d463a891cc8edf0a54b7647658e4e327a39dc72b1159094634782508e671c9ca4c4705aeea3dda364c7272da9198e3a096ce8cc31c9cb70461d806e57aa2c7c5d1259d044e07b811289c71b0c27c869f08ee176cba184b5081e0004a37858f09c516363de90af05d65204331836288471d2c4b643418d4644220dec0112fb246c200fc049009e06f423e84e30d86252c49e8341037a254c027804908fa108c00f805f0c3a46d448088fd240a1ef433086c9096a16344a746c992a618748da89030f7e1b2449484ef0bfe173c49946c98092013c0de842312a611f427183410c3a46d4480920511fa1ef433086c324fa253a330d26f12521a2c25a840f2912250a30ec1bd009e012423e84e30d92251a2c6c58d0e6e10921a0c1bd009e012423e84e30d92251c37f81bd12a6) (ReplayFast.packedGroup 6 0xc925a1c36f0755221634088848393072428b4a138e3a1c6c5094a6b8e8a1d1c3a18c3e940f281c53584e91685001619a8004974311a42f3944693e3010c4f84b8b85ee0caa3bdc269245507265c581c90da21dea5c6c8a3168d2e2e0e48b818da233ba3bdc7b70ef653aa5bac399156d2d9e039944c96bf0f1c517490d926224341d44b5996b2014a5adc6090eaa43b45acc31316352d567878f9f03023d025a7c16328f616da5a6ca3109de28e25a4c287051a3a2a4f6c8a313d92d1e7c18f9b07de3e3a5a0c32304ed2cf6882918f07512cee339868104f5072636881c92f3e1eda594c25b04d61a12593cc87196a321c2748c98957719cc3408278943f0574081941100a5029eb1b80a684e319d498c425f8ce2307212cc6470c86328a0e4c6d10f3607242aa815d04b2048c08182630f6d0966a0e87b683930aec3cf8a17039209c412f95e30d0a11dc05341c98f361e7c50b975f0e6e42ec3528361283a096450f84650a8a16dc03781c91036428a50fc737112d09663cd879f142e5d7c39b90bb0d4a0d8412c86850a2a455c50f4361821a59d41b048a38da2269c4d484eb157502de45180b68883117c2204b258a8a12da58dc15d24fd119e000973d1a4a363c6c684671a092c6614a8896962b1a9c25d4ac58116033a506c46f164e0ee459749ad8d5a32fa137c26f2c55206e33a881a860b0b244d64285805a0b842064247848e0a142bf4303860a3b1476483031d9528160f281c9141902de50280b693e3011c4f84a6b940e2cfa512c46d0cb659ec0378a189447194c5114a05940a037406c8e5494470aec8df85b694430de43904a1f92de528c2b24a1d800209cc6858dcd1bb626946ce4a1b8c8e190c5aa4a1988be493250bc70f119517ce60785f32ad9285633b8bdc9427043c46b4a1183023ce24f6cf731f060fd47c747b98d9a4a2239cc7b90e723a1c0c28efc93cf0a7416f40b7816e279c7d58f0b1d9e27b47db49e78da6279c2248fae941b18343904a0b8c22092452b48bd806a18442299518860b22f418283071eb1224e11d83dd05790bb64498fa0840f08e411881e2816f3b1c7b08f79040e0bb204bc44f016d01e674e8e5b00f2025a504c04d00e9281672580db1ee5280e5028a02940f13bc2758b3a940b036c06b8e44940739540698e9688af3d0c74e817f1e250bb67b98f791e02115c1764a0188da16da04bce5b1daa025c78949fb93f63e5a4ffcf1f1e9605fc75549fb87ea3e224fbc23d24b60ada4d6c6d1177626b45de49f5809e116c03a49f38eb2437a4f8c0411d0127be146857e93db11341764409a56e10ec204856493d7093463e49e9829a0514786428b808e0a2a4f3ced305da3c424f2c69f3015278e2db85b90ad214944f0c8c7271a504a4efc1570b6d275601b92a4939b058407081be92f7113c20180b692731e8c3d8491f8ce619fc25c47e5898658943f284f692370fd47ba4315852a0c5439048a5808a010474548a39146229410882031fe122964518fe9040e3ffa451c2050426083c7f5485fa8660c6a429d32700591f0e9d98a7d071a291a39cc7b90306060473e40058512001204bd821012d1a1e29b84931579185630a86871cee12347364687891e12448394615a0d639bc249907e8673067c3d443119d4e130c80742cb85960ce418897ef15c90c461498603062110e62f28af086730c4414982cb26f61eacbe8431185260b2c9bd941d15421eac4ea85db2fde2a543a08a9d0b9a228a165c31105261c641658aa114b60cec3018b1115ca499c19c8439147d0ce65638afb14b6598c2f98a7505be140c4d482c320210b2e1888293079a0be4180871d0e320b9c389869d0f0e1e141c483130b9a0ce44ea92110d821f1c30a891b123e292454e822d06c6212486587bf109e0b2c2f58a2c859705f40dc8f4307f617fc2fe8ed5059a0b2c2d084551bf5185614983110672275438c869d06220a4c30a912f0c06294451a966329960b0c5354615a25e180c528843986962f2a19cc69d05260f343c797d10e261e1c1c482e7149208b4a5a431185260f3417383110f56275419c8a49045a0e34a5a43119542296c19d8b1106962f2c2f58a3e84a30a4c42983110c2a0944550843914b5094630a831103a20a4c128829306760c42128c6ad149208b41c682508c2b0c44429937b0a1b1e3c3da431190a6074418889211542143454f8a9d0e4e191c344861510be2314b939715152e298c49c90208a1b214c1888aa103a20a4c1e682e7149208b41c687c28623214c38c831105260bdc389860313c219c435186a50e72308c0f1807300d61a1c3c4850d0bb22b9456f8abd2a2e2732343c9e10ef60bdc35281e300de01cc38c88530ce21ce435186870526180c38f83150e2622944ef90e90ac1229638f871316222ba44bd8b07161a159439386ab081e22924f0c31110a60a4ca7589df8c061d1c0e88ae506961ccc570485386220a4c389869d0f0e1eac42989d5afa22a92429c3110e261a743c685cd10a62a743a085db152a1764451c9d5305a283c51685e9152d214e18887130d3a1e1c3d58339afa20a4e17a8293156e214c55a82f906722ae43d589de86730bd45498853156a0d2c5578747079a0b9c45188ff107a221c19c81eb13c2166c5568ab10e4e4a2cb569595156527869a187271561214e17a8aaf0526)) (q (ReplayFast.packedGroup 6 0x17946188c4f08da50a407985e10eb216b42368c571f723dec22b8579060a018c15886590c6d03ce2a585ad0a2611b436885dd039212fc328864d0eb219545ee86a701e6022c23a890d1015313e4f186d11931312e61885ad064a15342f285809863278c3689760979705446464b8d8806111c2194b819daa396c7a18c4f1e252dae15584e093c7278c3688c4b064a175c5c045818b022daa5c0c6d118fa278e2be8b8102fa0c94643854f0b5a16ac6428b8d13c62f2a5c0c325170230c2643c5e5064a327c643877f0bbd327e2f28325190a175c643d2f92f72232a642cb81064932060be81b898f3231c00487f8989f231c8f89600987b1dfc62743258da231e41928609187a19446bc4c3d864a00042078c790bca1b442348d99187a2eb4b394c3d81ce5ee2192c57d06491cf628d90bc896f499c21284b6864b1cf419285e5037231e461e815d2d4a232a39ec3250bca31e439e81b91f7217844514c318372232a39ec3250bca06e463c8c810e7a16ac28990bd08ee15ec32a86a717ba12d42a88c30962b4d6c64386508e7b31e42f281b9064a146c85e84770af61cf423688ca8e7b06e46408655162a1cf46184c818da2499cbb088ca987b15ec5df43258bca31e464281b90da20e2464f8c810bc6178461e82ed0649327e3688c4a9903320428985e50bc64ba485e4c998ca24d6ca158c878436458a642c6d11902499c6254c818da231f62f0920882973cbc77980f7029531e636885e30f6931d65218a2f067628b212ac3c504a91f3601187cc85ef4c4417b4c6d8d1655da619c38f256922160738c3290b319e4442447b84422162100c717040110de23d843692471ac4992437986f2248a3ffc7430ffd005606d8014928b0a544a24c65997213a46504c5995562abc2e88ab698af281c7dc4c318e4204346184c51876e5112627c6d1189b178c3d94c4b8bc2140a4dac70f1369310e525833b14913106077850a814f4be490480a6987f018c7bd495d8c56257261ec0e5240130ee728824b1eb50a7e06d829e884b119421297b0981f17d423e90a2974f19144a94b5d87862e9a4dcd3f5181e57ecae9847320411b5689f91430825124636a84911371286e16482cf16b903ce0798a1a85ab0b541698074983728acb588a2e864b2904521868b2ffd0946192825106510bdea0781fd05ee0c9a255c4ab18351b66a3e86d89867331ca324c15832227ea5fec0ef24012f6e2369134901f203c28b4bbd87560ea4136832a9743035c06e8ea6933326644774a25944a058c1944a2586524a4c19642ff85fe1cdc1d442ff85fe0ea20a5c615207a3bcc83f907720d6052cae04a1baa8a01d205bcbfd016e30eca0680812be60aec0b585c9014d16d60ae8c150b6a5a7461e47a78446544a248c491091a394a05bcbfd187602dc0d385e727e902de3688a25016d12c604082bb21c502de5fe85bf18761b445d08bbd08ee145c50b82bb18762ff405b87a50f4e30ccb1f86a7096a154425840b78a2e2ef405b85eb17fa47ec8eb8bdb08ca50c41768a1b1f8930f623284b698771b4451285e70a2e2ef423b82bb17fa30ec368920117ba1b4415d920116ce02dc17288ca8c8319042b24c3b83264c3261ace5b1f8612447dc4a218f4a288217dc2fb005930ceb6e963e986302041b9817a984f28d45168603145d1ee68eb87b8884b12dc35184bb08ea109260ed74714960e6c55b4bfd97fa145a60dd5e321c530560b58553096d2ff68ab8bbc97ef1c3c38e871b122906960d28d7497e70124a37807f14252f763538b150a9612e25edd71b101e1ea25e9c6a704f12f2e79a8f190da63cba4e8c67b0ce203bc07389d126252f1e3d38684978b0a8c89549fb93f63dea375ca4114621bac51c41018246040459e4bc39e863c4c0c08fa0977f15545ac4b8d971a3b725dec6d1116602dc2f585e7261a2eee4518fb8971b3bec3698ef296b7099cb8e4b25866e4e3a511c6cd269127b67858e9702fe3cf232ac6d1075e0eac40882f50c1235e44ba865493635e341d548cba1e23dea405c80b0a9a150c2a5891f0e41202e50b8b248823204458d40b78bce02da002c147000902a604080a8839319dc20840b78a2e02dc0e482bb015a58fc8ab46ab8d561abc56a40b7901602dc465465993620ab407940b793da151c05b829516b617ac36888b3037207243cd865914464ae45ac4b19aea628b24f6cb672c1e27b45b380b70392263a4f6cb8113da2c6405b49ed88ca16dc0b18b67016e07244c786d10f6e119405b911907421df4232854b052a1e6c3cf8361294a428a465cb670da222cc0e4943d1446583c4f64897844e583a05bc0b70aaa153c0ae91050f3646c458d40b7816e202e368975f0bba1a8c15d9201282d0dc65208a39146628c43929212816f1b443db85d9057649145a786d10f4622cc5c686d10f6e1cdc46582bb0f3e1e6c0e483a70efa225c2a283710d0a02dc045880a816f07241d3879b0da21edc39b88cb0f461e7c44b854505f60dc495b8a23016e196415c92a6816f07241d386d10f6e1cdc46582bb248a2d3c511879b16ce22cc2928465256e15142db977f213a055c05b4baf8ce619fc25a43f387e63dba5d6c6730cfe12f24c7c98f06512e961988a5d072e2a3a4e8c54b287112c628a88cb0aca12c41b0447988f227441424853a92a25fc429498f931e) (q (ReplayFast.packedGroup 6 0x1c44ad99745084e0a545fa829b05560f14364869d211e0f9c7cf8ecd0a662b72364ced11f4a3eec7c88f9d0a6e1b2450196f716f10a6e38895b3052a1c8c2cd829a914b17dc7cd46c9872e0e345f842ab96662d14c008b2285371d2c7c885f50b921b0c34282ab141a1e547ce88ff07d20a6c4438f7507ea1d8a155c5f50d861d2c0b286d1078a1e547ce890307d2280c14d82ab22261efc403827f04722cd47ba8e99114a18040c381e71f4a03547a9812d1eba00dc2278249105911e627185f483bf077c3d98479123a3e5c98b902925aa2bfc57d83b10d922bda48ec47903be1ecc6238f96894b12fc678447983be1ecc1908f97123a23e40ba85f509a2135425296dd136a0e6c1988a5314be0a5423c858f14a126d67cb83211f7e2e9457982950b2a11e457344a5864225dc9b98fc3094a174c94d8abe894b4a6c579447991f205dc0bc8479257e52542528950923b077c3d98f97183a077c3d98f97064224742f4850311763f0c4da838f0016316455692bf22ae4adc0d1929a936b0c842f485031f7e2c544da8b1d8b2a2bca58ad157035247dc7d0491d83be1ecc7cb891d071e2ab4503c59b1f7d24763d985f51f862474b2183211f2e25dc41189b50a2a303ca95961a923b50d41f48b1d1f410c861908fc283bf077c48e88f9140e2bf40ba8a5515fe2bac51c919311fa1ef428e4a07940e24724f3d17b0be925e634c897892cf08e4c24491d923a259a1cac8fd215e1ef41ca491d83be311a29cc6972c79077e29c8b1511f205d42e485f50d86077c4cf8f972d221bbc37192f3123a3e2c7b78e91051a04aa0efc1df0f620c820efc1df162a23e40ba85f50d861724383817709f213ec27e84d110461ec45ac8b5d174a0a542b089e696bb4a1c88e8bcd102208645adc6350eb52d664fd8f890dce0fbc48e8fa0964f140427f8074962b077c3d88c1d1f2d2856038975683bf077c503c8f922f605d42fa4a038bea32dc1f441df83be14e24f3cae70ba62af20efc96703be1a8445d8823136a1ec419089e70bea590c60786c309f6312407f930a93cf0c8441189b50d4217a44f390a30d0619ec241959d04ba09e416d850508c64afc14a88090015279e2e481a92d863e845ae83b90786174c5db49e381fe31224dacc59071e2b9a4d4c9a907e20fbc7b649a99efe0fd47b841df8f6226a42fa89e303bd26a627c966b136a5d0a0efc4770d42455c85e89090e3e1c5c29185210cfa26a40ef8321005a1b7c99e49e391761ec4bfe81a91f4227161dc83c314c926d633e825b2de50c867df85f71f71077e0ef83209353202462c416781f6059a4cfcf910bee3e3a4b3c7b11f2d24361c78aae88472bac5438aaf08462bfa45eca3b0c7a28f22c0c6dd0b01225e33a867b0ded216600088bd0c3a3692405c6810ce6182430681fd21be5f2c42c403f807e11e23fec34b12cd1f2655a8b651541169e2d38b128ef726a4563470595fe2a7419d8aae8e0332ac2738cc28dd71c147c346558caa2ba232cc69f0d06090450a84bd0a02438a32acab90c062a9225dc4bb0dba1a12318c0010926123468b45bda6125c5c9a145ab8e820ee417593dd21310f3e07283ce8b031b8c34244b788da11a437a449188d259b2229c46d08d21be2223c00108a6111c712442586960d345ef43918d2e174c273877486e730ec7b84371878a17442fe87bf26d50c9634f9816860b0ed45b642d5868a259a153c69114ad008e0118de480c71ae434d822d07224fc48e7870124c500e6368806300721824000840f064a44845ed82a705aa098c32a85ab060a1dfc5d78b5b1b2e124412c430584c60b7c13087150e3a26d48af9429074e5c2419542d58da21edc2a642a78da21ed4aaa414b86560eba01cc5e10bc615e42bd82d5064a018c3688593054e00e42d587370f6a1e1493396950ce20c14318837080730a9c2bc857b0afa0b541928063057e1b4404f889704ce0e941d183730f6a1094947803902950dce3da84b6860b12fc5a58b26854f0b542bd878116b21dfc3c18063224215f419285690bb617942df85bd16b60c1412283a30ef60a9c50183730e72281c7798e6f0ffa3d421b9c2a507d10c1636882df13ce09fc2a58739140e0c1201cc4bf00721f24593429da4a60a721b8d54d21010b562f080630cb216ac2d685e505aa17942bd857d00c6448436886590f6e0c942b4890d05da0dc41b985bf0dd50dce5df97772242202c1b9858107550dc62c9915706e124362f2890d06de178c1f3490d8bca15f403191210da21edc2c9845706e2455c32c42d580922f14ad4927505a919663688c4d00c6225c2f28659064a15a42be857b013e2eec2c0c26704d2121423b94170ef616fc2c082a7854e44aa44bc0630da2195216ad12b05aa26c232cc16123a5195632992f9237e16e22c0c45714062e0225fc4bf18ca13ac644454b85360a9434243258da2018c23485e11355018e1928c3d00c6152c6bc96771b31153630486d12a9a31ca2a5c0630da23ae4977952e897f13bc63244759fea0a1c1468ea4860b3bcc4cf8d471e5d0ac63fb88c681e711244e2406380c617940dc4063864a16fc19286d119de0c942f28063186215342d682b12bf603cc19289e300c60ac4368846d289217943688b1518ad0ac619285d7186103ce2c0845680c7278c44b89e30da21944625832513c6) (ReplayFast.packedGroup 6 0x35a2629d7232249070e0ba81c285ff0bfcaea4c4ba0aa41f2622cc45190613bc6594c4589d6325a616c17513112eae3218ee7228a31b24adc59b25411106220895a92e7190c4b943478e560d1a349c735069a1a4a055c0ab301202b25c8c2c3172111e6321834b077611e25c1c7252c89279e1a5902292b7477422146b787761adc5d5483b8d960ae240dd7d52f5908e611c89e68f335e0c13b456b876615aa30fc15528e5183e1e1860e8ad71c942b5457fa73e41222b5c2ef185a197cbde856b107621d2287c2d723c64cbcb6195fb21be206a23cd32d0dfe187a09ec2e90279001e28780070619108e1a28b8286a717ac1a9870508461a7423c8a87137e1764028447988460d4c5758aff189617a4568926111fe20cc028869d0e6e53ac2ec851507121584088834d0e565cbc54e44238e0a108c1a983a102ea2624028442386a62bfc3828aeb0e9611e40ba82450afd0d4e1a9842305ea2bf457f81752fca5cb43cc8a6f14aa1aec34c963c88472abc57e8aff08463114629805088472abc6228165155e2bf44218afe86a72a1c21183530f322a7416a8afe884705d41a9c42315f9070e4ad81c307b60d4c8c64c5d8e6e176495f4c5b868a600a1a9cc1706a5315e4ad823b30912f3e5e796c886a7120c24083530059230e33688c2836b1a340da49818e2a260262ac7370bb23032625c5eb0a2e164c6258aff18ae1a7438294eb07422a1c3958c5498af2bfc2c98afd0e4a315684b8a9c98a717a48ab853995a22b0435c8538989f1afc3ad4c4d847641a224ec49d0b01312e2c98aff15f62d2c57b4799a62e5cb4814457f996230f41d885cd15f61ab43c88901113221b40be85e90bb62b4456089a708e21a34bd687990afe125a623c6c505ae5bca61ec3a32741150e1d18cd0897b1c842a285430979001606a8004987719d433d86f0931317644c44c318e6e1e1a617d3cb0d3a46b2603c9e91da1300e14a8cec977f1c3c38d94bf0001247e000840f123d16ce0ad8653177d0b8617085b29803249c2e54b1d963a58ea4c0c70f0e3a1c6c4c04bfb8e3a5b14196450b80e201a428541839aea060c6924bf99e7e3e740c08f0c97bf2f7c5fc8f2702fe3aba5fcc18103063a0a5fac96d04e62fc618e835c97df071c95d49a993523a3a5f6cf9d1e7e060c74c4beb80f601f47234377a8d20ddc120810f00592f7e7448f4f030a3bfa203d2b7080e56aa5edc69d0f152efe8198f9c9777152c1f44bb78cee19f437a49a99e6e060c7bf43f393523e2c1f98f7c8853191c3f744278852109c039938a970f1cc41758c6a936f03c44db4b7982922de242ec5a10b362b72255c0eb095621725c0c59b14a52de60a78f02936f0a3c59484aa93572d744db85f71d320a247b444fd8dde26aa27dc4fb09fa44725b6c7170ab926d64da8ae896d314548ab80848ef7228c3bd491b878e246c5324b5d9eee2d747b94b658e961d3454d4b5d8bee3dd2380c06d2f6512fe25f870096b33e744528f9e968b3edc7e085f71f7902a607580a8966b051c7864b23ab420f441ec8a648a7b1684394853c854f1a641534a71864e527c38f88ed0b95279e0f982b68b4f169c55b499f8e4a4d92435c677056d1a4e3a08a710ec1077ea69952b0de9018e031870f0ce61e343d88d9880c7018c0ef866500a111e652a8afb150e5b2c54e406380c6077c14d886b0d261a8c23c82aa8d2721ac03188f903be267c34986db852a406a349c2ab0d4a1a4c4f386db15d1279e4f386db8b2a1b6c5428a53072e3e4a4f3ca5115322a0cb658ae48db71654bbc469385561a9436d8bf505561a9472b8ed11f761a1c7d2842900da01cc231947b05ca1a4a4cfc86b00c623e40bb829b03be1a744df89e70db6267c36484cd286e0f1459185f50d861f1a591d4951ca23e2c0f3824f1eb5267e03188f903be1a7414d85f50b921b0c979895102563e7448dc3c30782290a435c66503bd1a4e4cf891b1f090a6e0ba88f880c7077c14d80631572018c349886b0d925f4c7c849b58b9e2b2a435d7d316451a4e55c979f0d925074b7e8f9080c721ac031869300165302349c86b00c6199480d82950bd21a4a332c7372035018e1dc80632982412c14a87c31f15018e1dc89b520360a542f4866516ba0e2cc008c8b170e018c65646658bd20ee43a58b350f2a19944808b4516b21654bbe905896b32fe45b48c9d180126d684785e90a2a53b439b92bf164619d434e850303e20e342e581a9034e4904527486b99a22d640054693936a317462a8c6f18ce41244358692936b26d45f78bed115a2faa4dacb6d0b2a26d43a58b6518a52db63a58c5b16cb58c4c0e4b59a83a5e7c1dc8b5920963e2c1c58a8507725c0c2ca8f9c96b317a4a0e979f16b22d74c0097d1185d2d765fd8c07123a300a5acc3b919a21c8ca0e979f166a2d642ca8c9320b20bacbbe4b5995062d161dc874b0f2a23fc443981c966b0ee43a5879512061efc480886d0bd20e2c59a8a7f15121a4c5404b3597f230042738b338b361802591d08f29da1a742f48503162b267c7c9491d8b9e1684507429b83be0a6c48e4a0384963d624dac5cf1f75247615586a520361ed414a87c31f2d0aae3da878a8537077c80d82950e221a7484795b32e8a2fd423c842705360aac364d26d0b36332a155ced11f4a3eec29b8ae885371a7484784792036)))) (q (q (ReplayFast.packedGroup 6 0xfe051846d18d24c7c30495e90ca215f410d822116ce543c2c985bf0e3a182432885cd0e361a04339860d021e052c13b803f2bf6178c2f285e110e60694061891b1462267c5078a3290031a043398277032b178425440a381462efc38e860d032a200446b826310fa510407381aba37a06aa46bc801176e2c7c3d84801832a028c5df871d0c1a200413188d710fb0ca40f38d4b15062a24936887d1c71235e051871d1002098c6668d02900306545db80a30b7e1a0438e8385177e19e433987b70dea200413c84b9983a361a0cac195089f50ec136cea118d106560518195032f098c68893bc832b028c5df86810e3a18242df838500a2361c8ff83292a9257646a58a83151e2cc45454183819a060c5af40a381462edc3bf8bbf0b9a177c2df8195100206ac0ca84e5177e0144340871d0c1224e43d88799070e178c2f58d971b1240cc45e8b1d076e2ed455841958002103c33c867f0ce61bd425c954f032a365a051cbb7177e076c2df877f0002103c33f86730bbe12e4051819597ca32fa051c1db089e561c6658d430002103c0ed867f0ce612e401b86790d021c74304860b12721ec463389b1070e178c18080a304da2ef4b0688d7104e065407a8197173d2ede5df86790ce62edc3798c72976f2efc33c86730c12194437b88010cf219cc30486510dee1a048e5822104ee2efc6634197976e065c6ce4c738002103c6ab951b18e5344638e860d18460cb4ab44d0f999a0ca2686d0e10655342e11193ce994b55bc1934259923e000420786091a1e1844703825919493426520838f145d341e33c86730175340e19683549a031c741968d4b14fa2a0c67fc60314f533f68958bc505ae26c267cc22327a933ce19a8dc697ef1c545fb4cf18d0219cc13b8daf14ad2fde0ce819917ed14de29b800099db039ca844611800236843088e0699c718245448a8b151e54549758a8c87df36246c283ef1b0d3386000840f1b662c0a66ec249049a341a66dccdb0c1246d45808af915de2c2c2fc874b0e5a227266dc8fd12061ef43df85f93009335e13680b096a31a0433982770002103c5a848538e3a01bc4294cd59afe4e74b548a569677088c3779704934b2cec4d2800099a7017c02c85048f331a0438e8673070e1e644d845378a6214dc6a840df977e0004207867f0ce6183466888792d8a12e406f4cd19b0e1a0438e83850002103c19687c304c64e74aec4ccf8b1604fa666c60d27d1332e6c780dd1b05332659d8001081e19fc33984b91a1e36845618a7f03aa2932227c001089e11447144cc78002103c6ab934d14a117ee2fd8a3e998755cc9de4b3d84420c9a4cbc71d0c1a098c3bf8996934b35fc6c38d05134a365a429c221064e4412092cec1024a16fc4c0431982b619e438e86732e820c641d78853167a099c33387a32d0e5d72660c5e506a506ae38a871b0e3a1c3c0dc8199035532fe340871d29e232fa400c80104c602c265fc3871779011602280431abd052e38e860d1846052a61fc26301592ede10482031b3506be0d7838081fb054407e41258036016c0924bab8d3a52da5a9c35b13f52d466d9934d14ad06ae0dc8c65033a2452048c1ab0cfe1a0416d82d70b7e2d44b538090814306ac05080a316a22d4c3d885eb0bc604ea5a9c6790ce61bcc66f86f696a317a42f0813a8afb19e4339857c8337017c0cd40058d0219e415a85bf034a2d7c6f38d671b76373c0028d2e90171824306880b03fa135c9a24b3f9b0a051c6ad459181de20942f784d12f721642313d5ff0c4e58345db44db8d821a7c26d92d71589136e26d86c309ae597437b499f967e2d4c5a88697133d2e2e5b3960f187d278e3928baa91bf19f433b89e28487237c5c58242883719dc20d4cb98a9e145a656c5570946177a2bec57d195932de0b18b6706b5049e15d8320815702aca768126978f1cf42fa455986f62f1a094c1290ab249fa65ac1e504e52b1634284e115892c861a6834b164132ce8b685f483033c0c0c08f36995b12dc4ef47838f0645c2655cf371d1e05fc7814c3f96ce0aec1728c3e994f03bc87a4a119f1628447824ca38d421b04b9480eb2a81310682f905d0bee415a42ac8550f0912a6254950489ab1354620441b8396106a603c69f282d2de639b8c0722192cd65bc8b351f09189e5db86272bfd3286304847d26e1207e07f881e993f00e405b4be181da594a21ed10f0879214e010928717c105c64298171005921be3a0886f0ec510462aa8410993b01c432b4c9984764782199c14706651f963f29010992f11d48058fed05223a9a618c69d18611f968078ea7201a1f947a2441b883607d2646c6772431106e20d81fc991703a40599728991318acac04c858d3a3212643c5130ac9049e094812700d2585258dc57b1635321636e896b81d625aa641c6dd095531f6750943b01ce31a46734be1977e578a4ddd6f904760acc41d89ba93470d345f047e393460ee4252433386661f8a603ca170aed27a64f48c0702923b0a501ce4f14063dba138c26304e1183e1dc860e897f086489444a5897e1292317c4550c5d2f8e28b8fbe84e308d4352825f04e21a125f0c34b17c1158628a856089670d2c5f140b381d202cc2594c6f86aa3df2635c15924fd319e1d483af231e305c38e82fd139531162818c451f711b963728f7c93831b144e04c6580b2) (q (ReplayFast.packedGroup 6 0x114a918536808b000c4c08609008a03f4a928001081e02445d691b119f6219c662859b1b25024e00180012a36187437782111bb102460018981008a0214048860901fa2034000849304c654948d880a91a09024630480fd104600fc2e98ae6808b365c0018001081e01140488bae808b0114048c1db1b31011600189812a4a2f2c0428631008a30aa042c0031b290116a6e8c3e807f182444a4021800646c4000840f175e19e438d8085280203a4a6e96868023182432880031302000471b8e3f1aa614d4a8d40059c82000e001805b00be004400285d90b71001600280028023000c2e68609129e250c4a380050e4a4b643a1863d0b2653ba002cba30336013c0258609126a250c4a3863d015d000e00286730e1e000c01f80450022098c3c386ef2f85004600280a127d6011401f97df000600440108093001a352a010d3eb2fbe1734ac980910cce352c010948c81430114002803f2fbe000c38e800d06510116002803f01da2094bef8c1300060044304804527d602845448a8b14f618f46fc8cf31ae50286bef95911a95024e9f58a8f15120cc43084091a7d60afc3048a8f15122a2c53d929f01420b5c5304045800a00fcbef80030e3a0c9cb628263000a183438e8003007e5f7c1938879123e0ca45f0819d0b7e244408f85de807f000c00880050e3a19cc387803f008a098c3c396c501621bbc59d83272a9e381c6d885411b3e3472022c045007f00fc00180050122024c13196c500221c7419380ab1349024e00180110122024c68340a18e3a0c9caa7854119c5024e49c83ee812300fc00180050e3a1c3cab98d0a807f000c00880050ce61c3c01f809104c61e1cb628bfb01622cec3778d4b2a9e291c7038db1049e3472048c03f008b00140498d98807f00140018011007e098cb6289a504c65b14b428cd0807f001400180110c1a341c01f8b7d10f25b1448f824512721ec43db85df13820b6c5df91a70bd6179ca8780cd08cd00fe000840f0e3a0cb401f8d4b273a2a2201fc7a70b7e037a001c0050cf21a040019125037246f46098159284e2fdc1338c5280070014008803f19f2000c40195570eb9000e00886790ce60284002803f19f2098400886810e3a182430585bf014624e43d887b713620e1c16d826705ae0b6448f8091023a178c2f585e70bbe000c6cb8045167e060c2218525087e2162051c6790ce61bc42a68ce0807f052c0088005014621fc01f40a38f6e554a01fc0110cf219cc01f80a18efe02ea01fc0110cf21a04339803f0b7e54e43788939136100fe008800504c219e43408673048a099c48f85bf0bbe2efca878d972a9e1bc416c87b10bd6179c67e846680230014b668071224a18248b28d98800b00fc050800d0ce619e405186f5007e02840ac80050e1e030c3c382630d0218345ff8ea1287656340dc91bd03c60044a138a1d04b20d6c0928cdd032d028601f80050146030c66180a0818719e4339877f021d028e01f8005014619cc38787870c12030c080899710a6327488240c3807e001405180c30ce61c3c3c381db04c6183461186810e3a0e140d28195132d06963e18cc8832b00fc080c15b2951030e339870f0f0e098c30480ab132e056caf4806d0c7e177405640a384c6183461186090ca21c5433c86810e3a19cc3bf86f701623664a7891bd22c20e1c0ca80c2800b00fc002800d0202028c33c86730dea1eda0cbc60914ae18f43238b98824b182430681fd1afa37e2080c0a3007e00140808cb9285217948c34101a8aa55cc5f28b508147113c00240a18d0219cc13a8001081e3352002cd99000a00fc49c93bd0e3a1a041bf86732ae609d425c4005807e19e433980a3000a12dca1440058ce619e401f80a3024a1bd46cc86811272065c05080050b7e26c2002cd99127200fc3408673000a3b0413b40a18e2a1c6c3878323140a01bc080400581461a0438e8673070e0ea419182770cce028403f81b3101600120cbc939063257943cc41259b3200fc2df868112721ec44d8819714d2028c33c86810e3a19cc13b812501420e1c41382b50be606cc0024197844e4f520cad34d1885028e3048651049100fe051803f284a06aa01fc03f034a19cc13186790436065c37a8195088d086e3048651032a086a0d2c03f02971dfc6cc403f814600fc0b087150cf21c6c339814b096e50c40d286f50b22497467a84a917ed069663485e5261d052e0d280a3007e1824328821b032a2aec07397b90bd61eb40a541a5807e028c33c8673034a12dc13681e7acee1bd20d2c6090ca20caa0cac71d0c1a343c0f3403f8146069401f86790e3a19cc306814b09e60ca43db84b70dea12440f381e5157606545b344f3814600fc0d286790ce6058c12484b709223334a74821f2955124633986790dea1a0413a844781622692124c7b70295086e340871d0ce60cb413a954f1bb6381c6d893b50492291a0d2c03f0146182423695e9277900fe2df80a3007e0694a878447000200dc38a86790e361c74339870f04360cac37a857d19ae000c59f8d6b1426245403b849109e612143e287d301323412195ccef0295086e0a580a30b26173433c86810e3a19cc19583af04ee086c25b86f509ca12a440085e719b6030a10dc71d06561eb4aa78c9f2a422a320d2c14b0cf219cc0b187b10f6e12dc874414b8cf219cc087c6f32aa5) (ReplayFast.packedGroup 6 0x24e43d1901a866b3a9419a8e8481671344b2a40a98ce602cc054485986a20fe2063c0c71469214e18c81408927144c39b8492909f132443b98528e1717c41a9466b8772001e022859305d60e2c33588330e560d34003870a90871c943a0980c904f1d04408c4290f9519761eb874d0e620e64b5e87710cba44f448287c1218d20361c6975090170644b964305a15e1ef44b08304819f0e3c11791c32196213c1da88fa81174b5c04580ce90071d049be93bb23e920063e386bb10dd0d9e85883668c07200454f860315c12006400860314f6309452448019506309452847c794c629941e3833b14f10f1e2f585e31452298c536812f0f8e02dc98a8a75100229941e3812b07c63ca2400c7ab0e391f1e5378a6d0b3629941e3812b07c606e47ce460fa8a2183a334c6990ee1094e32382cf27c2094c470866929fd1eb65b2874515e91d763ae8a7c84a74f8412988e08f4f26fcbca476187364b2c167917e8c1f183c3b040139692004a004c0d7098600223ccccf715711e4614a96d88f0f1a84131476fae464aec652476197620ecc5dc448b871e122a045c08b04b11d76be88a7a837b06f455347438592273a37ac6c10dea2dca390d40710251c7653b8a6d14ca15ac531471b8ad628b238aca9b15ba180c55641838752060c1d5465f8cbe2a920d5d0910356606454d470f81ca49ca000c00116d5156600085588df700044b54129800204a237ac00119451bb60008cb289b7000426d468580022b12340c0012f4919fe00088de893b000424e467980025dba059c001016519ce0008c8a88230004208466780022c6a32cc00118d518fe0008c848c630004641461f8002187a30ec00124fd12f600084bc8a1f00042874611800230ba306c00117750c5600083148c17000460146098002259a2f9c001309116ae00089b68b23000459444ab800212aa2c0c0010b0115f600091968aef000462444bb800212ea2bac0012681153600097288a9700044cc454580024352137c00104dd15060008a1e86c300041b0453780024402279c0011395138600089f689a700044c542a180020a8212ec00104b9131e00084c6851f000414744b98002138225bc00125e512ce00098408953000488143cf80020f3a249c001172d0806000820080a70004029409f8002027a248c00119cd1236000918c88cf0004bfe444f800259d2223c0012fc110fe0009434887b0004bb44433800243ea20dc0012d85101e000917a87df0004b6e42af80020aba1bfc0012cd50de6000881086d70004af1410d8002043219fc0012bdd0cae00091a28647000437d4319800251c2173c00128dd0b660008544856b0004a0d429d80020de213bc00111dd09b6000890682070004081426b800243da134c0010aed098e000910a84c300043e3425980021a12124c0010e4108e61a58aa0834b171c0d241ed83da3daa10dc403086507f600092d5286a0faa0f3cb650f2107763c891b50e962bba0edc68b0d2e2b1a0dec33b152906cebe88b2e818705f406141ab87ae29ca0d2c0011441066e34c8697149905c6a4a8170832b1a840ca41978ec226143b14195a5aa233c31641838d4208c416b8b4116fd055e0ad831d23550536173918e82971d141a5812f0aea0cfa092c3bd10e9047616483fc82371ab4c2c88be821f457c09540e38002038c14e4107877a42da080ca9906762aaa07ecae90a5a2a92074c3b91525037e51583991481030e22b8bc5178502f6b568a9881770004134854a816331441dc8a2e815f0f143e540ab8d5a1ae456b40a984d65c72053d7031555028e1a684b281430e4c5c34093ae86101a048c2350cb10216083876e80ff604420d405785de0daa02ac38f108501161c585aa807f1b2c11c402184ae2fba008c44900ad001617a895880071a6445740018042222c0108001000619e433980111c7e001489081e7004244843db80210c1a098c750942503c60242008c00100425374922400180060084000840f007e2ebc022800d000638fc000840f175a2ebc2428e371302008433f86730c12182c6a980110a6a05344f2843d1c460014377809300aa02f403f8498808b0004207800301462eba01fc0031302008400080851c7e00fc4428d1b101a123c0068e2c807f000c71f80011c6e26040108d530a6a00fc0228d1b091e38b407794412acd02160018981004253740428d5328ca323c08d81be810b000c0428d1b000202842478e2d0147076c72040a1800638dc000853513022af2042c6090ca2008433c8c7c808b000c67680218c120084026804f03365cf44a34021800600042078021175a548c0018001081e00845d7804508d21c5438d871d0e1e285c98f85b902c602141948a05037a3402042c045004202140018a170a2e00042078baf0c722eb407586790cfe46c4b2681dd0bc61784bbb80a704c61ec47994085800600042078021175a01140428485175e11a405080030002285c98f85b92a06055c6aa8d730dda134a010c003010a00840518a170002028468284931019028e30480fd101a173caaf40218042365a050c0032a45008602280030142285c010816b29ba178466f40219b2e0114a818221000202146c7848d2e761a0433980212b2e09dc52640218c12008432840a1808a4c7ca818d968123000c000840f1c3633c2022c0030002103c0488bad010a))) (q (ReplayFast.packedGroup 6 0x16c02c80f3126a17940db40f3803e016c02c8569036e03cc490401f803e242c49085e501e724f42f4892f0fca254c0798947236a23f4857890110ee24d41ea88d5122624a42338c57121e30e449240f38fca254c027804d0c6a1afc31b8639174e193438c8725124224d460c88d92fca42448b787c6803f1f944a9804f009a24f400f89470c6a1afc31c864d0e4a248449a93572776306200fc7e512a624f40be8049009646d447e87bd003e1ce41d880f321fa24a42e989c926ea24641c4838f27522492079c3b10fca05f42fa851b01e61f944a985cd16e2250a079d0bd08b5007e49e87e512a646d447e87bd120221dc41486b302fa006c00c804902f617242df801f09ca1fac497845b09661f1c05a83d909ba03cc265866d0dd2160414b837b0c363ac23f5c40721fa243c49485d311611f962f585e3126a016c02c81bf1f5a251c02780490096242c2f3892f085a3c2474a8fb1030a1e8c7cc47e3809a0124366889300360064024804b0bd605ec48587a30e711ee635c89788f071abcab042fb82160bec0bd442f816a10ba33dc2c314b519ae5c88bd08c470b243e3461d94a65d4c5564619852a24c4124461189de25c2191c2930645183e40d88c88b0b1a34c0f94d92ed513a640484e88a331b0421944e9956e13261cc838f14f910bec14842f0d5e11c427484c889bb1ae405a884e897f174c937899111e912be2c992aa88d3155c257888488870f1461044259f361e8c7dc425589de09520efcc1b147d05a607096528197032c3c240e38a261cdc2ec91570b96038c643896f2945038e28985d90b9617842f18569266206e4221857b038212fc08f800708d226244c380070bb2070438c81b909021a0c3be915719620e1c3da8b6907d654ac1aa93310cf605a421280e303bd05a61aa8b21146628c42738e671e923c6c0b49038897f06e499885d922ae172c39b84bf132a26cca514425995627b421284e7152a0d1453f44bf8bb2001c234cc7507ce1ce45aa8bf918a2133c45244439312144c39b824908862fa4189866688b7334c00f44438e6e17648ab857903e24aaa1fbc2df00690cd638580068633330400342cd8e8219aa151c2a30c21065e1d093a882571d5c18c40079472014409585d921765fbc39b8a87155e0edc0cb8aff0e82001a0cbca3900a204ac2ec90bb155e0edcbf78a87069a1a94897979f0e6e179c6068afb193e5ac42b08a6f17fe1e6c081861d250e111cb8089a7204904ae19a8a3900a2176439b8151126e24ec57d8a550d3a3034a758aff07120f149be874111fe241444387c10e0a255c543872b069a607c84c8c0510b20fdc22c812b059a08ec0cb85690dd90cd602885d90a2a1cdc52a833515fe1d04a56890111fe481444393ef15ed0cd602885d90e6e178c2f380b715a24afc35782cf081e5c8457b43118bc602da158c7ab225d0a462ec90ba841b08ec2f94207877220320fcc353147107063868b6c8233217c08a40f381e63aac07cc05b00ba0d6a079c04d00960cd449040c5849a270a01acf7b006a06e205cc5690a2d00fe31184dd287d00d67bd819d033e3a9c80580351fda0acc14887c6806b02e42b48c7f1e32064c7a280fb033e402c0ce8ea70086222c0be804d01f21ee4079802b0382305c01f81cb038a478415c80c51fa2110c01a900f0ada40540b08bfd056201d480885b113a21f8a079c0b90ad203cc08c94312029046605c8c7f1e3215b4807856911160d4c2cc85950292067c0ce80f90a3209fc75381931e8a010c0be81f9023244a4ad8883b0de6406411e8ca72c1640447318ba1006220743ef87eb2d165a5ca029001041a3b740af887d28bd03ce07c827f017231fc78c81931e8a0674753819f0086222c0be844501e640542b6900f08ba118422d9011203240345d080372b4a1f7cb4596972002083425f8fd1040e0ae2079c19f033a222c0c98f451d4e402c234846508be4044806900f0806186407940f9911607d40c9819f182e03e2158c07d08d21194808900d2c4a100c93d40f9833e402c44581fb23ae183a05cc1931e8a0674753807d18fe3c6407d819f201605f4158901500761fe43f080f920222e84b1295df2b4a02e48078fed04fe13044ae81931e8a05f463f8f1901f60ac480a803b0ff21f840ce8ea701f240445d0819f201601f4aef8fed2b4a09fc80c8585281e3f4207cc17d03263d1415880f920290ac663f8f190326067c805819d1d4e222c0be8161112a0ac40778782856305f40c9819d112a05847a2819f18fe3c6444590110622013c4aa85792c32434426c8e63056240342478abf17ba0724933978d1362307480342b18af221d44b287df05623b72188c19d20222e8463f8f1903263a9c0be900f0fca0c442248c79058a3b7244ac46908ca117c3f24783941201d47f682b30522260a07ccc7f1e3203ec01d87f50fd203bc2c981bf288200348008edd279a03e4a098435202e401c29292f10602128c4e994d5142a1b0c3c186f286230674188488b9d423dea1e7c4d7079d21fe109828a831b04140c692fc90fb0c747e8487980e607fc21d840113a921d6ad392b71d4e2e8426093d282d301ec0b44831852a0cfa183c0f728320c1c41848738d3a12322c8c32f229d11ce1cb8331151d0dae34f84730d8648fc1b58591294d219e36687a88d9f1b3c36586248ce7) (q (ReplayFast.packedGroup 6 0x4d40ca40939456077c520873100ba08d417d88f1110e024c93684da8127017411a81df148228ac39882fb01260ba451642fb83be290484f8c371462146451f409394560d340ef8a410e6223c4419883d110e0c3451c909b13c20d5c31c88bd2e6207ac51687470679017651782fb03be1c6c52040178bce28b42668a3f03be290439285e3146e024c00b86392d5a15ac46d8a2f0f7a017406f92391475133651680170c72133446281df14821c94ba444cd9466077c52080170c7231b451c4383859200d21abd6ad1459024e51882fb012628ca00bca33002e0c2651885e3146e024e0ef8a410e4a0e0a00bc2fb0ad20c2451d8a33147211dc2cd81f70bae21ec51f8a3d0d825e841ab80172efe16ac0494383afea28e2184ca39061228fc2f18a37146a077c520838309e50c2617d8a39146a16540ef8a410ba215a41848a2b0a2e42142ef805d184d0c260ef8a4114ce23c4443909a83bf077c51f87ab14720c243ab8a37145a166c1a584cd0a2e309c8218a4506a913360ef8c55147d0c260ef8a3f0f561a74266912f061113360ef8a3f0d821eac3d483b1181a2f6c14a84cd147628ac5908a27074e20840874309946a28e451d85db1462178c2f38a37111228ca0efca3903be166c17dc5e3146d077e184879b14720bec0ef8b4d146213ec26e8a3d113225ca0efca3906121e7c0ef82fa89f728e4184879f05f62d3451884dd036a13ce2f38a3289bb28e445088e10bf21734a0e85e31456426c51b44dba68628b20efc6d10bb6111c1f7941d03bd13363d586a5099a0a749d344cd8f56133217dca2705f62c6451742fb85f60d7c26d8a2b052a0a4cbd490ed0f8e28b423c8a3c89b71cec51d43098da20c2451382cf006a0b7c5169753145e5ea48af8a2b0eaa1cacb228a3c86134dec5158b21145a0d543a384cd26ee0e8c11a87371752408c51d8ee906121cca266c6a5225e309a0efc1df0f8d0bee38f871109a628dc2f38a3303ee28ea13cc355277e50741d285dd0a9a09e200cc01905f5132e00c8618832b00640ca4171803205c21acc01906b10dde00c837685c30064170447f8032300214dc019053511d600c8e3a88b7006427d40638032018a205c019164d0f6600c8a70850b006414243d5803213ca046c01901190c2e00c8bcc800b006400242e5803223b2171c0190c590a7600c8950852f00644a642918032252213dc019128909d600c892c84db006428f422580320a72103c019122d072600c840a837700640dd41bf803224220dbc01904d905ee00c88f882cf006423f402d803200b203ac01900e904d600c805d0f461e6c4938378818f17dc74b405f82d6203a02ec05f0d82031c2f592110e2e017cb32839f148a1b0434f84770966017433c90bd0f8e28dc5798a530b9a4dba07cc34b1535031e1b6843280bf017c360869f0de61bdc23580f923ae57a406340f985ea0a5405480f38f4a0922063c46b05ea0c9c110865681530064383405f85ea4a1402f946900ff5cb43b7405f8032017c360894080bf0bd494292d5292a0bd43b7405d8d821a7c12c84b300fe1e1c2b4836d0cf2475c26d805d09b615a40dc915700a20f1c28b805f0b362fb202fc475018d01761b682412e4602948e9813f0e72017cafa915700b9017e34f86f103920894b4c405d899a3efa029c0530651016e360825880b31ab436c404f81c6303a026c07d02ce576a025c4eb210101263f987cf288604d200fc5cd135500763a0982c8037571c460830a8033319407983b1003e253c02d8059009e007402e805f0032248400d86a501f201249b3937b11521e2c4fd89430e1a54d41a5804b05d21f1c17187511782251a024c01b003e253c026804901521eac5d3823502f61b148ea417b9242007c4a780a90696006c3d58ba712a61d343e3916f11fe221c4be8291126502a649080f30762252c1a5817b0f8e11e44a38fad015105ee490834b129603cc1d887e30153254c3318942809708c413a827b054a02a200dc90f1242006402d805900ba017c1ad834b003654d41cb8f7c8037017402d801f129e00640bd835b00962e9c34e801b137e2f9c128417b9242012c4a9890f0032016c02e894b22ee5b2c48289190f82081c149835b003a01740f18326809703cc3d1805d00b60d6c7d68947003203cc1d8801f129e01644fd82dd05ca250c1ee8bab186218f449282950c05006600c804b124a0e2400f894f00b6016402e805f124205ec48783a52a6a0d145d380f31f5a0f844a3852b0f8d05ee490801900962494079921f108e20a40bd8fad07c2251c35b87c682f700645d3804b81e6007c4a7805b00b2017402f83df07b60e8c1d089530f8e243c6029534803303cc00d801921ce012c485804901e605ec4a987a308ad05ee00f894f121605ec1d0864482f7016c02c80490096017402f953506ba0d3465540f381e6006c00c8c65036e05ec2f58ba6836f012402587391bea242a079c05b00b206fc079890b02ea37d2079c01f129e016c02c80490096017402f817d0ac61ce42df96512a6a0d741a68921077a3dfa00fc01f12961f944a980f312160f143e588ff110e2484330894281e706dc0798297124106de4908297036e249214bc7e512a621144a141b7803e252c3f2895322ee23f43de942112321db4b96978705be188c3d9803481e705d4492401f803e) (ReplayFast.packedGroup 6 0x2b3c0da87192fca021a0eec89909de1a34577984b15d906ae3c781ab03ce240444c82d5157e1a3427797ad0f8e098c0ee42d5810e12140d581e711fe221c54d82d514a60e8ca7696390a5d0b560d58341157e1a8c0f389050f82037c3c786d115360f5c16a82ab8bb60aaa1a0c1e712022264356861085ab0e24ba841fd87a2000a0d5caf303562afc34580df0f1e0f143e588fd0bea1ef4a3c942115ba2a148ab816515da30cc3968aad259607f452941dd95ea1ab406f81dd12061efc480889915de1b441a08a530d4a0f542e6941d05562a141c482d515350f5612a85ff157e13ac21f8ace868352c4576426384c608ec57a81e71202226435685f50682328455f86a509de25c45294263810e2bd20f3c6ad03cd06ae06f81ab0467174c277889b0bfd05b657f8aa50e8e0d2c0b68a5f04662a4407e82e9072e2c1c39b85dd106a1da4207883711ca426c84c84af15e908ce55297d129222ae20b6caa52fa22ae457f816d07461afc36294ed161a1f1c5748ac9160d05b634f86d10c7e2a4416583a5283a4fec30c8ab904c65efcb9684a107d605b411983d48c3318fc54883a529da186231fc46707de1f1cbd78ab88c6b0b5c1188c0a8c5b108c552461986be1952302c6bb07822bc452d8a8d16062f3c6544603869a291a063c0c71d3115361a5834d14f501fea3482f500fd0a8e3a68c5a83ab2b7c0ea83dd2336219c64f835513461d5c42e904283ab1b442a6414b8bc6179c302860303aa052c63187ab18c1052e0ea86030f360a8c36684e70c3231c42cd85eb166e1804450889f10ee20f444788d502962aca30cc1d50f562ad4302c2a309de1b440ea879b090a18142f185eb0bce02dc28181b91f66166c936832394fa2ab41918aaa8c0b276c15184ef0e8a166c30242ff8bd6037a151c603066a31da0a5cc1f024b0ef409781250e12052a0eac5eb0c06276c0ea82a3183e0d2c2b48c77261e4c342cd930520850a8e59b8c1f025e31dc129c5690b363efc98a8f1283ab276c12982ff054607522cbc34b0b363e2465b8fbe854706e436685bf0b2e2a4c15193968b2f15a4557859b08ae4c547df42a38d3a0a8c28f86f685ff06e44ed8569156a2abc05b8a0684a7276c17f87451556002c55885970f0a1e2460686a50712094a17fc9db0e8a1cdcaea82ff181a0e241d280070b362ac4129cab504a6292a301c61913b6179c3018c5e8c33276c55781418e4a5fd209dc13b262a050409f855f00522dda302d09926061802301d31b11ea1efc2e992c48bf344e496345f78da20b3c1fb45c383723e222e0c97d18121d8a2c8c85d00a108ce11997328b1b06d445045638e824df49dd897c8a9b1d0c1fb454b8be201722a4c67d0f42448a297c6d1157a1e3c3da92250d5a2a0c57086470d2514ae3318ae08a4f04bc78f451f81ca152a0efc72503bd146e35082e280371ab400d44fb8f6a4dea279c3b707f216344284305871e0ed4164830510a20fea182c38f060913761db880c86b332341ac91a489b71b043c344cd83720d547c241678d8a5bc417a829504761a843c382d716fe5b449688167039257e412489f3056d0d5e1cc936d2466427a19fcc19277646d219ec6ff0dfa0e34a6843098e621a5c29741df86965ef41c788512f4d076633e867701ca09da06fc1d51482017452180df11d64244c2d8a2c83ab017452181d9145607543e381df14661a5419e9183145e23fc4438309144e1a941d18b210e8225f4a758a34867b0bac1c585c08613017452181d50f8e1aec0ec8a2b072e0b0cae28a2c83bf017452181d50f8e1aec51c86950f2e23fc44381d914561d04c0f909b0c7228dc9ae805d148628f40ea87c703b228ac34a916711fe20f43028a2c83ab075402e8c7483ab075451383a303b228ec0ef8a3f0d8a21cc16b8b7f283e26e42c841df83aa289c1d1805d148627e4352823b26bd075611d81d914560174521839714761cd40ea8a2d2d964f9c51f882f0d3a42448ba86b9087a28ca0ecc1d9144e0e94a0e937b0d4a0a540ef86d105960c249fd823116fe0b5c36285270c7e1534b43806d00d24efcb4982510492152419f430983b2289c02e978b18e9077e51c81d9144e0e9414a805d148628fc35681df0f8e0b24516917712022264aa394c11461077e02e8a43147e28b48bb890110da48140ec8a27046250742e683a50d4a5fbc2ed843d146a28c45198a3b08e249920ecca3900ba290c0ef8a3103b228fc35682cf2a8e230484891771459076602e81d918ea01745218a2d0e9a1a744df8197069623a42e188730f8d076602e8a4313f228b434e81d9052a0e241c6878d145e065c1a594eb0b8628d4439926d1001077e02e949118e907663938a3a81bf037c5188a3b03b228e206fca3903be0c2451f805d1486174451a847722ae059402a8a2f096628ec02e876d0e5a48e496580df2f16289a184c05d148660eca108a3514560a540ef85cd22ae14540b28055145e0de439f91991476240447f9205110e4fba0efd2d91475024e8ab817921ae006202ec01703be29041cd80df1a120cf451340178bce024c00b81df0f6e28cc18481df14821c9402e8a27026a0d5a049ca2b0bc6024a1abca2f2f0a28b2049ca3703be290402e8a27215a23c4443909b147101760ef8a4100ba024c19ec2f5073e4a145168a3b0f8e0becb758a3e85f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4405e8ae70a060ac4411847501c6179405b40e3856211d483d85950be22bca05ec435090a1b4428180e315be174c05e40e38baa02f62f58474807304f421a84850da21db401c804b0a060ac407187270c8e49c4b9388c5110e02f409e84350072012c24286d10a06038c35780bf081e0c4462e40e381c61cdc2ec93d91312145433985e30f3646f45a380b704921d3c2b040e38eda0ac43468ae10f5e173c58087550d8e1634864404b827a00e4025876d0562038c09e876d05625c9c46090912092231444386611549038e4c98b0680971db415885cd0cca173c3578ae915c207bc8244039827a10d424286d100721c343bc87810a06038c3b682b10da2327c190943b1d4206e432d83390d8e553402540e38e6e038c583975b15d1038e39b8295003652b40718901001622641d1848714ad038e1dc946115c26004544403982061dfc2e683890eda04f421a84850da2140c1588e351c62038c0ea8039189649b418993772f2a52b412a824712010c4e2ec8ae90467006c52841d58b9a17643b682b110ba145c62540e38eda0ac43bf85cd0712327c625859b24da048c9bb83a103aa038c5428b1f069a0d547c440e38eae17c407185130ae9048e2f1805c82071db409e86af086a12143688503056208cc64f83d10206150c2f1805d0b3617ac9c041038466327c3b682b1024641ec9368b8114a21d5c983849302060c4c94386032075048e1198c9f0eda0ac436885cf14a214542b08c5d081e02fc2098bff0f36178c2f5824902062e040dc83130b66048a1e8c6af0466327c3b682b107a21df43b682b1303623343e082cf048a327c3688b1f16ba0b7c0db85eb0296137406f43d1859e0914368878506424044338867707a108ce21286d10f6a1e143528b0714be02fc167840f04651096368878f003652b43da890120fe5b5c209c7850d4a295a1eac66114f5091e23886af0d1a21b443b88991156125c92482470f050f46b8582df3046085ca134233890a1854b8e9010827b04f456d83d5027a08cc56c8adb0da213ec2098a80827b08cc56c84350d1a12143688425152e126c1e88a8106aa12841d883dd0f8e5eb423c88c5027a2b52250c3a3187a140c8de8b4689372a5c24d8435149e25c446288870cc22b4a212c4250f8e2aa421a868d2f5a23343e08a97076a0b241a583fc884b2aa421a84850da2140c568842501be17c41f08acf016e166c83283b3152d109655483b702fa10d424286d10a06109224dc23315b21ab456d86b1078e10d424286d1152e0d2c24d97a907ba0d542819025077a0bfa24dca970d5a2b6c21a84850da22aa41d985030bd610960dc8424846710d4568931b0ba623d43df933f046511d60dc8fb484672b3c2f185e515a22b6c06f823321224d5c54b4435890a228a1e1c3c32841104e3a094ad11fe221cc0f864715a50f5600d8a4e8787538c475438d8bca037a158c31915f9006e34782cf0e820e3400d86d5077e0f0c15887c6871b191c209838d07aa2ac2209c4f50c8e2a7a1eac64707aa13d454f43d58c8e0b3c12286d107120e5c20985f7006a2a7c1ea86532e120d2c8e98f8888271b4428643d5ae262a22158c98d15462a4c34782cf0e821b541d88cbd0d1e0b3c3a08413118a221cc0f8a7a823b166c39287450ad204741c4827911e2221c9a18aa484f348e4583411d8eda1c9413c88bb07320e6c5488a5f25aa08d41d88b072f461d8c46d88e50f7a1f0498d985515962ba4353847728fe1bb42fa84b7162204743e342798eda1ec482e8aa5196e279a131c17d076e06e47c587a31f2d079e02e81df8ad62a7202ec05d15e62a6c0438af5155a077c17f41c180ba021c0f3405d810e2bd41588af115d62a6c30e8263144611f457582b115e2021c57a8aad153618741318a2307661d1c38a80f9016e2b3c275805d04f21774933941d03821e741aa849b204909e6578875515de190c5678abf0b0a1e6c9bd8a8480bb2bac1588af1159e13ac0438af5155a2a6c30e82630d9a08c451186a50e2a1cdc1d980f9088e140c1ea805d07c240949e4827906aa187c9df847506023c9421a8eee87ab05f41db81b908ee140c21242b18d3a021c57a82b10e290e96291802c85ab0ee4116838d16f5098e3e3878f03ce0b5454283a507a2098c55f94ed0e29098e3e3878f03ce0b5454283d1155a0ed4117876b05921ac4346954704c623045778607116e179c56743d1874a4dec352854906830fbc17142d585921ac454d954b15d9079e57a8af305aa23c444381e685ab1a2ca1095c9150a0e241c78aad05264a145768a9b2dd61f1a0b8c97f02e1098e36387550f8e0b24117892311c2079e54d866115d900168c4800483bb0774576868925aa0ec41cf82f50f1e1eb440841dd83ba2bcc55683b9071e210a0eecaad0d5a2bac0f3826311fa2a6c44c81dd215e1f1c90f82c914a6551ca0e85db157d0aae5428a9b03ce240416a8af303ba1f1c44c86ad0f1e1b4416482a32b8a551c5298389157e1a9415542d583ce53ec47e42639202079e8bb8a9a83bb098c0f381dd157d098e44c81ab05aa0d0452982630bd22b3a1a0c89929862afc21f8acf2aee1a2457642d595de18ec57642638d5a13ac8dc41e78d461ab436584770bb6096414882290476059455685091535077644c86ad09de46e452986a50462077436581ab087a) (q (ReplayFast.packedGroup 6 0x15ec2a78525008e3c843338541061e3f7c811814704160f647cb80471e42010c0c98bd91af6415c00a8e6a813b3e5c04e855308ca05642dc409d82a20274735905d0ad23e5c0598125029e054c5ec8f4c82a73e5c0238f2102b203ec03d803b0ff21f840a9925c829f417482b8c4108aa155c0a741539f2e05640ce819f1d5a4134069881d2bbe0a347f9900701da085c50489f508c6414caee9056816741740238f2102fa054c0b480b31e9905a601880471e4205247cb80431bfe2f6482b8be101b618bc01a81e704120c747ef41539f2e03d47a68bd910d231020a8c09d1cd600c40238f2120ba05242b48f9702b2010c29296b51e9a03ec0a8859f029e03bc231807503de07fc3dd87f3007605f40bf8264829f011c7908f972d6a3d3407d803120ba05242b481590086415c06d80f500761fe445c81ff06b6079a07acf97008e3c840be817f2ca6038475640b382fe3ab40b48f96813b41747cb84690166053c04e85252d6a1cf4442409d81ea15a47cb8159008e3c8404e8f4d032632ba0a7cf9708d20564620925d0bde1f6207acf9701ce05f4b2940b39f2e039c0ac844508aa116422581d500ea415c83090530166193ca88409f8af6027a04cc46505b216e2023cf970332141c7cb8199008e026473580db1aca415a023c0471cd602661508f96808f0a7c811905d029e06347a68f9702a6066402390530b160954af387dd005203d4776940320ae02640db848f20a2086c0f3945a813300c4811905d029e1494bfd821b2b4e079cb048ead0f8a1214b3f4047831a3d3403d8031053e408c82e814f1f2e0664023844b04ea1f4445c87d50fda026424282b10a4a4cc477697fb2b7a5dcc7ef8301084d0ac614f902320ba053c2258031008e09d445c87ed031a3d347cb8199280a4cc47764275831a3d3403d829f20463e5c0a98199041e084c99881e7200e4184140827520ad06360c68f968543039c4124027898e0a5438682192522333cafb80272c250a7e7cb8199278e01ac8704281a0a25fec4bd41e7a046082c0f38fde84cb0f3c756425588aa0754a019056848f010c83090510ada052412390070b263044bef8f96848f113401880d904221f143dd881510c20c6c31e8b8c83cf408c102820f04263fcc8039061054200a40f3421b808e0c7cad3905283df036c06990571d5a06741e741e7a85a578415082f9023e0ca20efc26518450756225845120a6101482841b7853e50120b1c1630b6d06d60ac807481d7129c23180eb2d4104f60be83ce827756fc3fd856d1719049609285e3022104961588aeb005e077c5574111805e1c12067d72d0b8e0de2017ca9d019e2bec18c82b10e4a1edc1a5802f14aa0444543842328420f0c3e388f115fe221c1ee977123ae2be2017c34b05621c940678afb00365914a638aff005e2be2088c1110f8e2a741a580cf15f64b541d883dd15ee198c57f4111953a033c57d82b12dd62bda081c5f90a39033e09282b102062abc1db811115fe033c52a87b915a2178457583952325033e0888aff02060ac448680cf0f8e08c4233857d0a7104461588103155e033c3e381250276119c56081110eee2a7209dca5505621a640818aaf024a1c94c288a9c8207040c2f3810315ee0c642039029024a0ac457f923911d61784848919315d5040e15880cf0f8e08ec2f98ac10d2e0c64568810315fe1ae409d90292c79040e5688103019e1f1c11d85f3158204940be81b906320ac41ee8111027a5e3435081b6827b49d493993bf0b7e1baa081c0cf0f8e08ec3628125056204f41ee85e323c60af45758a5503d6147447988f1116a20f4447862115f21d54081413d824a0ac457f83c5230623f43de813b0a3a295209dc0cf0f8e08ec2f986c5024a0ac435082e30279033e092817d06320ac413f83c1019e2abc09d8aff0d7601443d887250e825fe452a840715a202d40da928107d63aca0dac2b12e5a455c5438309158104f6543865d153904ee36080cf155e0494158872502762bac54e834b17aa295409e8a8706ae0fbc560413d824a05f417d413b819e2abc3ab80510a260de4543834d05621c94360812507822a741aa8bd514aa1a8411a827f02fa17b43428ad1016a3aa43d18eaa819f0ac40678a9c824b28e42f281f88223175456f85cd090a04942c981110a2a2a7414a855d0bce2b4409e8af90c4a178c1a98aeb03f204ec097856b085a0ef45578f231e5a1e741bc413d852a1d5487683790526178c0f341118b9a175456f81250b2612145438399213e23c44198887153a0d341cc872505d24fcc18686390222157c57b81f12b125dfc57c41258bce00e457d87250d2e121409288db0f7a1dc4bee86c10eda40a428d890c824b1c94beb40bd83522d6201cc039017a04f40928b13295a240444c84871609000e2b48295060214943ac8def05060c8c1e6800318850496092813d0e4a12fc82489011132121c57b4125817a1c9409e868d29ea5dac46288872d5a2a92071c37907cd02f601c813d01c60f1c05e82b10bc62bcc0fb8b04817b02f4292813d08e21abc21a868d0e4a04940a085d32636484c4f188f30b4a21b443b8899092a1314b93821b2b9a0c6a092c435027a1b34238870b01be178c575828115f21d540da883f11221d543668103824a2a72071c2ff085e04f205ec039090a177c01c8435090a) (ReplayFast.packedGroup 6 0x3da07ac0fb037103b63e480ed0bde03d207bc7c9022203dc07680f517160c848e080351342188a07ac03907963e8200bc2950f0a1a7433893f9071249dc3d485eb0eae06e407a9179024a005c2f382ed0a06049cb4740fb8bca17ac14a87850d3a4fe41d0941d01ef3a84c11943d260a1f2401a9067059e2e0207ac2950f0a1a743389277037203d43d4875701be04945e1813f262a25dc19040f583724fe41d080ed81be31447d040e789f25f3a06dc3ad0055034e06686c304ed02e605a91308167148420640b1871613ca04fca1b0cd502763c780b080db0db4036409b8e4e413a04bc24508e50226100841080fb1a0c313407b869616f203bc3db137501b61bd837680c3056c5fa404784ba12aa01fc2ed01bd00ee5498a7b07262a8a015c7c30021009609c812b027d00467cb801101a2122475680d701a6035482b8e6b200e0094015943b09a900ae255828f04b60ad2012c6df0922127c2d54011804a408c092800920ba00fc2ca8f9700223ab40238f2100563bb407b97df006a01840be8193033e00ec7a6904d0ff201f41468b9480c306e47cb40258056002401f97fb024a41742ca802520ae11547cb80471e423bb407b80330686079c1998060807f011c790802b1dda03dc0a28115001241740238f2100da15b48298569004a415c22a802b1dda051401980430fda22e403b9023060e081410782131fbe3fcc8039061038a18ac644803f03be422414c825880ef011c790804300563bb4019814500124174012905708aa1fb445c806d0ada414c2b48f972fbe00d4108820301e901b6004905d1f2e004475680471e4200ac77680f700ee1f9c3f9806d007501de0238f210056504c77640259f2e049403b807b004a414c22e800920ba011c790802b1dda03dc0a2804301de329c282869f090a02242b48599256e10ecb4d84d920a2100435f887913aa105412c8075109a057c3f89023022e083c1098301246a401c830825729ad022603d80471e4200ac7768c8113c1009603b800920ba011c790802b1dda03dc0a28043089601eca2d8f9701de009482880471e4200ac77680f7028a519c08c84850c96337c830407b89ca002482e802b1dda1494bfd85330a6a417c25189ae80ef0044756800920ba011c790802b1dda130403b84d120a615b463c817f1e9a01ec299809680f7011c004905d1e421344829856d098200ac77680771f2e03bc07b81450086516c012905109ee516443140778012417422584d120a5009623180b880230494004905d00563bb40238f210022111422a85990b3e415c09e89e080230224829809d20ae3e5c0ce91bd01c2011c0158f4d004a13045f98e6b013e026c092800920ba00ac77680471e4202e407b81450066010c03d945b01661004008402581c2002482e80471e4200ac776849927ea009403b8e6b0502027c05980b983fe079c0af8074816703dc0a2803300865a5c13e409f81c2461204ec00920ba011c790802b09ae3e5c0ce93f5079e39ac231846b2ff6091a044cf9709be0384b0f819d12d21264adb8e6b27223d34044809d08ba0f3a04ec1250012415c620809b0d9e096425681f0813700240238f2100563bb40a290512ff6123c0db406d830a0186a78904c801301b404d806120ae011c790802b1dda05147cb81611432414c4e68ead098606e40be819300123d34a258349196e408a036c09b00da018482b80471e4200ac77680f7028a010ca2d84450892414c2bc94311f2d026e7cb806120ae034406b97b9033a3ab2036cf971902149403080471e4200ac776809b00da01c4039845f08da414c04e80b9118d02768309057008e3c840158eed028a00cc3fa87f90fd2027443f902323da044a04ec02b008e036c06b8f971cd63ab4b5c819d17e5026e2928f9702c216e2004c0471e4200ac77680f7028a15a42bc813320a61fe42248008812f16fc82f4061acee3e5a018d69f13f500ae7cb80b3002a3e5c0238f21013a3d3404f80d101da038407380351d5a39ac0bf8031012e41740a48455027613042619053256e414401587f50ff21f4c3f0816f01360b04ad2402b802a02747a6809f01a23e5c076803501c23ab40738e6b0062025c82e84550276130403684c320a610ec01580471e4205fc03580fb00760184ad295db04fe07d47f940619f2e027c0738e6b002a02747a680d101da00d40708ead0062025c82e8455027613042619053256e4144247806d087610040238f2102fe1f7c42d80610b2a07e209dc0471e4205fc07d93d30fbe1fdcb4b95bf0422080c82980f5a0c243e47f94097813a3d347cb809f01c2039c5f58e6b1d5a01b42728015008e3c842d889650a4a153c828861528ee1304261809720a61004afe409faaf63e5a04ed1bd1f2d00567cb81b91f2e064c7a6809f20a6051c2c4813b008e3c8407d809d20a2005482e84510ad23e5c07a85a9001a31020a3c5890b06011c79080fb013a414400a905d08a215a47cb8159025203d414a8315007609ac7ef87f9061e408c42b94188277005482e809d20a23e5c0ac85250a62417c4188128813f3d3400a905d24da027a059c00d20ad027e04e90510806011c79080fb002a417422885691f2e03d401d85a902761fd43fc881510ca018420c84f7090a18f426084e720c2415c0778cde802b0274828857920a6100c04f855504d2))) (q (ReplayFast.packedGroup 6 0x4ac09980998af60262099c143026604ee08294828267050c1ad8b348257050c34f85f50dda4dcc192808d1402207c4f4411f989e10ca05fce5b049a00d2055c009015602fca76812b001253b400d839b162502fe0558009017e0e24092801b160e2c4c91c88f311e2226444381d32e4e5d2c57a40ab80122c4405585e90bc2037c578874b023e0e240998ab502762c0c587869901be2c4439696bf154104ee2eb85e901be178423b86a3137e12dc30287c682672c448ab81652591047e00494ed023e04ae3d98010823f0e6c58740ab80122c440558ad7023e179406f80bf161e1a640fe8ab501264124b1e8b0307120e7400780030ffe2c2208fd157001217d40ba8ab5162202ac05f8b0f138e2a8205fc7b524cd00262f18125017e003c00487370256047c05b8af1016e04fc587411f8bce175c2f18125017e003c00487230e6e04ac0999157023e05e409d413fa15a23c4443859b068e2a8209ecad903ee2c3a099c40f083e4adc957813311e604f485388a7111a42b45798b0b15b24b04587413d95da2b4c581895b160104ce2079205116a429c0998aec8277455c23b85152c3601a42859636823f04ac00487370bae178c05f800f0a2a04942f3915702ca002c3e183ad00ba08b41758369108e481445a81330abe586c6ff811e8267103c20f92b7214e4abc5698b032a9a2204580412b80121cdc39180bf001e455c0b291c50a32103c20e8229011a002c3e182eb06d2211c8e7920511ee429c3348b048013175c05f85eb22ae04ac34f91c518aa1b0428c841d011a1f0c1d6867f06c215843cd80088257175c05f81330bc617ac06f85150bce04ec2b0896f0812277c095413b8266178c2f580df0bce455c9b48587257e4a7495b812a8267178c09285e722ae1b4405b8561257e4a748828dff256e4abcbb1850b2a9a2d1208fc50b162902fe14a85150bae178c8ab80bf257e159415d963f0b6902fe2eb85e3017e455c2f5917901be179c20f92b7023e2d9c0b182c5131e04ac62a811882572a8456b8af116064abcb3d812f161218f4795411f8bc6179c95b841f22ae17ac8bc8295024a037c2b0811f02562a845788b03255e59ec097859b161218f4798412b8d3e1b0409a8576817f175c2f18295024a179c05b92bf253a103c95b80b70da24abcb3d8a6b0d56553405f8aed15a62c042cd9078817f1d9405f859b09d62b3a08cc3ab026a0eba048c2df21dd003e048810f024e1db4392812502322a342f08a85025623fc47e88870f7a306498d8639001e29fa095c0911522043c2f480df26ae29ea093ca8f022b024454881270bb22a0c09285a10b9a1d0408a810e824f043c23e80911522046454686c30d3a09641148127214617a4847816506ea037c1c48a7d06ce4b1a093c10f02322a340488a91024a1784542859b0e822a0c08a85cf12be29fa08ad82d022904660488a91024a043c2f08a850b362d2c544411787ae037a087c1251502045c53f80911522043c547891d1506176401c8a8d0d3a423c1c487fd14f5045e092809115221f6c08c8a850b362a040488a91209223fc4438741021e2a3c2ed8477022e21cc3e3812701be51fc2a685c0824f05f4095964e823302445488741021e2a3c2ed84771502179439e80df02ca049c08b887319d21f1a08bc091152241244808899151a5c9c544410f9502043c08b8a850232179409280911522412447f888714f604ccb1c8a828267049c23b84b30f8e037c0488a910e82455c095c16519d1049e048875c823329fc0488a9115021d2409241179502049408b814114fd045e39281170d222a2208bc09115222a04092926111fa1ef42b486b928f22f2454185f528fe1322087ca8d150202445488125151202e682491432e4d02b63b687b3075213240084091821e2a3405681250f562a3c2f18a850bce2a04392859b242629fc34f86c101722a0c8ab8515012210cc3cd836106fa0922087c1250bc62a142cd85eb015a178c05b80df03721e8c7ce83bd14f502e62f18a850a22149405681250b2a33fc53e85170e8a1ca405c8a8d0f562a3c3b385d10bd606e49c38d911f76227c46989390b7e053205cc78f19fe29f40878a88815b17ac53d80df0bc62a1409781250372094a048c737151e1b042f385e30bd62a04542814114fe455c2eb8433015a10740489744815b2a242df8477015a2a448248901116a29ec19d8a7d096602343e3843324761afc54540ad8e6e2a3c34884c10d3e1c8c23b86c10bd6178c21980df150a04942cd887b151602b425a840f256e5dfc31c8c1929264a8a056c6c109821c3405681eb024a1c8c272850109fe10ecbbf8639058e30643d488e107620aa441488770f8e1af405c41158bd2037a087ca910da2191c08a8117021e1d541aa854d0ca2411a08bc117118a221c1ea41178d12191cb8a4115952229ec33088e111321b443db83352e4e179c54040fb87320e2c005878d156d03de7ce8f070ada3e62056c6372d8218ca00bc017052a1e1434e93f9074249dca0e80ad07ce03d43e485e9007102b600b941d052a1e1434e80ed07c206e409293f924ee02b42f685030642327c1658268815b06e409294cd06420aec05681b9193e22cc61a8ac681db0b7c076803481eb2b1c526801b159503b63e386230cf5005e9fc941d24ee0e8414a87850d3a005c08880f501da) (q (ReplayFast.packedGroup 6 0x3e42006c2f501de0034a20832880db08840da4047807a1e9401e81350bd6065417a87550e2e007c89193290d0601a4046879b234a179cb4d8cdf081a01ac23d8790807b0bd414a80a9049100c60f18790803f0bd414a84d30bca007c33a82f500620e1489188cf0539007e018832b05ea0e1489188cf07d60964b48801f01d603243c8403180d2179411d83eb0bca00c417a9329016601cc01e806b048208fc01680310bca497499491fd0476076433b804700da037a059d25d06b60fca023c295298253ac023403d81fe00f410f832880db1ec4176406985ea03c406d8c4c808f1414073843680630bd414a806f00d2011c08f8683048208fc103826d0eb202cc09b80bf0f2231348d296b70062056c074806c806308d401840bf85ea0a541038759048208fc136823b046a1a0c0b88133064e02fc09541338eb21a0c034806f052a4f3cb9a812ba34a5adc074c589081902ce17a8295023e081c3ac823b046a011c034806f02564ca407493cf2e6a4694b5b82f5052a081c341808d0b1202ca074c11f04760bd411a804710260c9c0ac80e882574b7408fc2f5070a05d4c0382f5070a01bc3c880c90d8a5a4415b85c90655032617a8385052a071486f875903c604340b3404780d20bd414a86dd0dde1b8c023815b065a178408f9123070a113c5d9971301920adc0e290df04da4cea08fc06f046a047a023c06f05ea0c9c02385e11429011e37186dd008e1bbc14a87b10f1a09c424e811f847e078a08cc2f5144a0bd414a826902d5042e1138b3c81d7086410a832681d302fc4fd40db84460872068c2f522e5031e0ae806280630bd419383db017e30541c280ed05ea0c9c05f8813234a003401840bf81e252ba05ec52b15c902ae0af8355260a55bc17a930f043202aa05cc7b1183a0042055d6f907b651b415940a1877e2a8204cc3ab0021025e0018aca81271e641df80e8811f1f1c4e283bb154900ce021803316dd015e0018a5d0ba62932027c5d9009d008e11e84e1055e0ae200fc67110d50066a4a8cb4802b5534aa84013937a15da004c1bd1595000e0048a57024a000c52d801314be025c004801314be000c52d80570249004e004800314b600540924003803e037c0049157238a10740018a5f0a3231540468119183a098c5254003a38a107434f801f0012455c2eb878f0006293c36184f92e861784227963f0046006406840038f1e471420e869f003e037c00181250012455c23b85d7098217d43c98013149612cc049808d0f8e026425d8581016a590405040138d7200248ab8165011e17cc1148012803f00248ab81650bd605d452f8a4b003e296c8e2841d052e1824047c7c721b6292200fc0090bd6297c2f48a4f024a02e452b40038012000c52d812514ae007c52f808f012f178405c8a4e811f00240018a5b024a007c52f805794a6002452b981911fe221c0e9401f8012005652b85e70bc6293c0fb8a52800700248ab8165238a107400a80df0006178c28c8a53045202345258a4900ae0f240978849100e061a001c0150012175c05e8a4f238a10742078a5724ce297439682a722ae297c2fa86b92092240490286130c7a296435f80030866023406d40158012175c05e8a4f238a10748ab81650bd605d414b8a5f1496182435c94bb002714245244009a2ae11dc28a85d7001202ac0099267003e00542f2963302ea0eac03140158bae455c8e281250026007c00a84a72c820c8200ac5d7180e002400980bd0bea037c34f847722ae1e4c04780ff26622f6417682610d8a1b7c05f801506de0fb2047c5d70026007c9338561052a0ebc04b8010803f1a7c23b91570bae004c05e8793238a107400491fb003e037c2fa80990126042c00c8577011e1b1467a83ed05d902f61b59742803f47148ab940d0026499c20f841d001211dc2f289dd02ea05cc0d382970c12007c05e81cd0396047c16c40bd8f8e036c0b182430656325a00fd1570bae17940634013824a471420f841d0012455c23b85150bae007c06f85e90bca2774b1981a7052e4adc30487c7002602f4063c4b1180d02f62a8869f08ee160407586e90396073c5ad84bc80271a7c23b80bd180e12ec27e81cb038e004c1b940bd8c625a1405e8b5d051a02860638e9a803f471420e869f0012455c2eb817d0142301c047963f2c820064035806901a2007c011812b01fe58bcb4c911e8257175c8ab869f238a10740be8c07011e58fc00c80d1004617840928069027604ca011d6412d0a574c28a85f500461bb2068c0990575007e8ab85d702fa028460396412d0a574c34f808f238a10740048515003e17841bf802380c6023403e8023103e132c17083ac803f455c2eb817d0142301cb1f8069001204ac09285f50276175c8ab8c072c825a145ae963f01a201a403591c5083a05f434f808f0032574c3688477090a04cc07f881f0ab658bc259826b03f61f1c4f8801f05823a6c14480b51fee24ac8f74133a2ae301cb2091c5083a14549588b79052a1b5c31286bf086602343e183ad162902868e2841d0d3e00248ab816508ee175c27c86dd0b0217d42278229011a006433f8b790132158414a800b001e169c34c80a0813316b404c412ba38a107434f915708ee04ac27c86dd0b0217d4227808d003219fc5bc87b08257050c8e2841d0d3e455c603808f2d0a58fcb20801900d6) (ReplayFast.packedGroup 6 0x65a065c69d07ce233c14e8196813b1e8c5ac8cb7168d021607d807d013a021438b83b10e2216ec065877d0b8e17143cf829101d1021607d800101be01140878295079a09243cd926b010903ee04e876d074203de0228126810b0edc042409d81de0ec407b85bf2ca2027207bc0ef07624ca404ec0ef052a530406f809d076e2ae4042caa702960212078c045021d03a606f808587821f1a000c001010a1dfc2f481b90bb217840744085800216fc2f485e701de065c00085d90bc2145c0428c910bd206e42f380df0b220f9c5fc40ef808a0452042c08500021764022876d024e2e7412840c995e2032457a40858bc203bc00085e90372179c022876d024e02142df84df27520f9c04980f700b903be00085e90372179c022876d0b7e03bc1f393a9022903be09380df010a1ce2000c0450bce0004009407d88de28341db844280271ed400b8114800317a407885e70bc2011423e876d0d3a1b0c0938013283a0002009c0df18a2013c14885170b2203ba000c76d008a17a423e80f10d3a1b0c093829504b2590c33f85c70002000c32040018eda01142f481b908fa03c434e86c3024e0a542bb810d04b219fc00985e701be3144b2185e109c6145c2c885451f763b4472b8f9d0d0e18340008fa5084201f2078c5e7008a255c08a40ef87d23e74b23868117bd03a62c88be281cf023cbc3809281a709a42b040c5852a4b54112972c814f0bb49408bc280f7212c54f4045808a17ac0534045824a0c04022807b01fa029c2f28741014e0d34180851710ba426446c9091193641243e383db06aa17a481383bf152d01ee053804502ea04941a6872b185a261c1c4877d074617943da81c30f8e023c03d86bb180a2e04437407b94be2bd4552859b00f5011609280452f2a176405385e90e6e0b34554904911fe221c84d80bd8bca021a022c1250e56195405e885d008a425c54940bd8bca029e00380d3017a0d340628301014e02dc2cd84cc818b0d3405e80a7016e0c0406286a5037207041d1835529d621747c240c5818a02f2072c75515650316529873b15d902f605380bd18aa0314069c5e3014d031606f8af12136236441c936d154102f6b0e80a7017a1eac1a681b915ca49b48698f84817b0d342e140a7814e0c0405e8389018a297c35294eb014e0c0407e40bd817a029c18081b901be0d341aa8f7d1f121ed4372816d1596173c574804f06de5e447bf40bd86020d540538ab90716039406981b9014e0d34bd78f89017a1f1c3da86e502ca119c02789b481cb029c59c80a70365034e180834d03721f0c1d38c6e817b0edc1b240a7869a029c06f83c501a6158c07296c6814f037c1e280d30ac64b1c47f88870e821cac3b180a7120a1f041fe82bf303e18e41c483010d4a5b44072885d15c202f41979718814f0e2418093b30d4a03ec2ec80a681cb0d3439b80d307122cb2069d82501bd03465728039157900ae1d3802a8193006c52940c5872e003a05fc2df070502ce06d8790813f4a04749836f1d21026660e8098812b0efc1a5886e8103027c01a407582961f1a039d653065101c60c08f7e80df1b44956406d80e24f24390405180062942025c04b15ad011e3bd812480870c9c11387908043007c17a829500421be4021804700de01440368121065a01cc983855f00c604d423d4073803e008464690b480a3010c17a801f004232341c280510b7e0c82036c2f5003e32341c286f9112e1a84b79967904be4b4435f96b70102195c9ed84610509011e17a801f00421be45a9807300d6011c4ba404385ea007c01086f908a6010c0ae804700d6583c01089fa808f01d41858b3c80670514019404385ea007c01086f912ea583c1944021808e0bd414a82690042010c023815d05ea036c00f82950a2e0aec5008547189a255461d82492246075caff91730f4a17d2010c04705ea036c1c2960f0041011e00f8047064200ba034c2f5052a0e042dd80f2808f010c17a80db008e055c3c8404d8b7e5cb2023c2f521660bd4010c021064d010e02182f5250a011c06d8329009a448c14a81a4809b4efc626404785ea0ca406d972d2e71010e17a832901b6010cb96838504765ce2021c2f50652036c02192d52de25ce2021c01f052a010c02385bf260e0c84028404785ea0ca406d960e80870bd419480db2c1e0dec17a91730099007e17a801f0dbe1b9c03485370709007e04a806d001a2914023801f02320bd44fd80b3234a0e14021831d2da602fc00880351f8a3d7c5058fa8817f32b4031404393f653dc18089e900c6004401a967d1f8a3efc76a8f131cb6084422c804301b20312059c00d012a27ec0368047003e046437080b3017e0c744fd82f50602018c00880351daa3a74a7b8f1302261fb43eb80c91cb659f49cc40c981aa27aa05fc06d001a02544fd8227008e007c17a832d08b617d204ac09500db003417a80d100d2469423580bf01de0d6435a806d064d02fe0688069001a4694235823f046a0bd44fd93bf0616089c0f1832c812b03bc8708095102501362df81b900c50036023801f0f620bd405f804d019206bc006404d985a1642006c0bf001a1bbc08c804d1e1903260ba80be809b0bd48b9823f2e2605f41af8f751f220fc47ce81b1035230a474c8f3f009a3da205fc0470232003400f806305ea3252059c4cf01ca1234069408d87e2)))) (q (q (ReplayFast.packedGroup 6 0x1c6408e928505ee00c496a80070f3a045457781b903d900c638c811d250a1d5c0188135157e174c0a8839b01f222c20a8c75714a504763ab8389073e04740188135157e174c9c480f991ee1f0408a8a5301f24c2208ec7550eae1c64942811d009604d40868a5315de2e0c578411d8e324a1408683890eae2afc2e9938911ee1f0407c97a705fd00c60788030821b1d5c54d40fd809604ac00840fb813a1c9452f92cb11ee1f04079839b002200dc17a87c701f6043407e97a31f1103f60088343062e0ffc15f8c992ba64672070c6c50d4208c462386fb0c69036e079809d01b6003c1cc834d0022012c042814b0f8e038408e80de81c30f040a840dbaf2a03cc01a809d0e4a0bd406d8389073e297c96582c311ee1f1c3e0823b01f604348f09195031e446c07096531a1903ee11d8387076223ec55240db81e60274008839b14be011c0dc407381f602741cc800f05260e6c52f80fd071203cc06d802105b64f8c03940db813a0e64007838901f60a4c06d8b0716222a943c887470696258a0a8c1512f8e23da0a9d2cb07360b0c913415184f2027208ec5e515ea0474092414b954a083436286a102961a8404e8acb0d2e0b5c36282350e620e643b888f111ee20cc44387c127ce074460595fb0df6478c1d88752829f0e7c007414d813a2ba439785110cbd052e1a0800e8293502401b414790164b520a2c0f30021047608e809c828702845638af102822b5a07ac0f507ed04fe11d92d6827b049c1cc80c6800b0bd4002413b87ce12cc1f54137874a132a099c01b01a102a61f380e3073e02a2098c5c505c90006000813c80af000402b412b80022e9205cc001017100ee000803a824f00044044121800213a208fc0010b4d04660008182822b000438e4111800240a2087c00118b104360008b428217000449c40678002019a080c001102d03fe0008e1281fb000445d40fb80025c9207bc0012dfd03d60008b6081e700043d840f180021eda077c0010f65034e00083aa81a3000452e40cb80022a8a064c00115e5031e0008ab6817b000457340b380022c2a052c00115b102860008b0e813b000458940998002177a04ac001162d02360008b9a810f0004582408580020ea2016c1bb182e11fc1c3848109060bf401640838b7e2c52040c001001e20245d293a116e9002600081110b4e174c004407f8002029413380831361013e0ac80c6809700041d74047a5aa5cb41cf8191004101160598272806f000404c403185be0202015c08d1ee9004e0508b10801b0144526400787be4b9a000c0070002003409280470f1e00c415581dd0191001e000800d0872001a000c013006e00ac00680470f1e000402580f4806f0034023878f0f6a000401b4013801a011c3c787b50002004c01bd37b01e1004e00680470f1e00dc0228012806f011c0068125006e22b401580010bb2034201bc00d0056011c3c780f480570034023878f0f6a001c35185db08ee489442a8175005500360068047024a0d7c01880870b36013c34e803729d600340238125000e000403f97ef01e101fe3a583b90f2a24143e089030f7e23fc443888f07121e3c0be807f0e12159c384856f0ae20bcc37f97d118321d8c098860104261fe427884e712560a2a03fc74b0f2a23f4857835f06c608b4621404f806e0034023835f0f1e0004022810f2fde000c0044037801a011c1dc812506be1e3c003817d006203bc180804f0e825f44394926d010e14449be8563100623fc4818351069e220c44788870f7e16bc8678573271e113429d853d0b9a173c01b84030db60e2464982f302621fd43fc881510ca22e420b809b0c0213b4218404f8062164402380ef006200341af807f010e50740278a5080ff01fc09280470b9a176c5078abc809f003402383b9024a01fc8c188fd215e23fc443888f0d7200c43a08001045a0b5419e8b2b25ea2af460c870902ca176c31c856f217a10ac02781ac80ff0004566404f8e2e58d2006c04f001a03ba018c5e5000d0036003869d038605d4023878f148a0e8417a972d28d200348b9867d00fe00c40859812809f049402380070002013c5548aa709ce02f482489030f7e2cca027c0ef0bb6001c2f28125008e0004a0e8aa9010e000c35c859b15561ca404a8a92808f0c640278047000e000456d808515961794a3f915729da000c57a8ab902ca2c1c1c497ef021e05b458884eb0d12024c30792830f8e211ca7288b5309e2c32042c0470002013c2ec803916221a7402287a7021d013e0238655008e2a940038175008e2ba40278a5f2e5a14b2027c04700022b6c003804f159600e4588869d03861f1c35e847109ce2ba434d822b010a0e8452285e5001a2bd436485171c56389c3379206810b011c2968ae8809f011c2ed86a30002011408789bf0ca9011e2f580078eda001c07b401795b62c342168af4800f013c042800701f61ed49aa40078372005c2f1804f052a021400080071f421e7c3cd80cb0a2a176417283790b960d84351877d008e140c04e40cb8bc6145c2c88f9c802f178c02780010f46489400b85d90372001c28b8a071889013e14a80850da2013c62a85e3181a145c2dd81b90b220b2c0798f9c809f1b4414a8085000217d40dc8007059609a40658fa11f3a03ec07e804f0bb2034c2e48b590cfe160207ec65524da040207dc9570b7e) (q (ReplayFast.packedGroup 6 0x160008399001e0074b968165071e0a4c1c492e70762610c06f8037002a464c4818807007605dc002873f0d2200c432487ee807704b40c34031871200041cc800f003a0e3c14992e700620e240008399001e00741c78293006e0054c2180df23261a44b968177000a1cfc214838900020e64007801d071e0a4c9738037002a610c06f91931206201c48287c10d22010cb968177000a001c01e8901240a00ec47f883d0e7e0ec43ff83eb154209fc097834b05e1010ec2180df2e5a05dc00280070e7e0ec40b294a10312035c06a83fd00b20d0c550819504f604ea01ec6912e5a05dc002873f0c961fba018d843006100ee30b893e806f0e24b968177000a001cc21873f160e03cc039803507ea00dc58880db004100de32382c90e661f1c0e88065008602ac7e24015800200741cc800f07125cb40bb8005000e610c1c7829325ce00540ee8af100631a844678340802b0a546f781b901e6008432880151f8900761cc8001001e0e6c1c480310222007414d80df037200ec529803f006d00ee088839b14be0e242b4874b0b1e018c528859300ae60b200ec111073600041cc800f0062297c2e6801d14a214541bc873f006e0e6c5298725113a4b1201bc39b003a01440cd80010732003c1c782930062297c14a8a491bde0efc8b58a58803b04441cd80010732003c0188a5f006e294c2f280df24da007201bc111073600041cc800f0062163c52f40318712001c01e40298b16579c0149414804b5cb41c48125004a00c40be89f90206294452489d927c900c63fe80ca804b04940be81b905ea5cb414a8025013a034405e80070bc64dfc06487c70b2a0b0c0658853025e3c3478092f9133a0b72012c17d03720bd4b968389004a09fc9bf8aa515d2297c1de872f0ec203ec5884025824a05f40dc972d0f8e00942e680090ba2174c0168a51157a0b0c09a8090804b0494b96936f14be29442f192e314a5008e3458689010d002e393863d067d0026033809701fd000600b800b00020214093826305fd000600b8123024a002401180a5002e002c2cd8745004a02cc0438727000218e4b9881eb01960bbc1d9834b233e5f22000c009024a021c393859b0e8a1d7c47187bf006e008c00086a1002e029401280b30eaa1b1c14a8361026242ac0df402590f6021a011c5e7002f047c004c125001200dc00b8031009e0b5c11886c10d420914005838f0bd6037c0dc803b052a10cc2be807b00461bd400885e3006a311c08c8e5b00ba147c50a80d925c6009403c404f802e00c42f583e3009d005e00b86d10bd606e4005838f01e200442f18c9f140e017200bc00b071e005c02a83b910850156565806700724dd44788b07110e17840e9805c802f002c18287c70da203bc03a838d001600dc36880ef015a01d421f805d00fa539435382950126015400b814d20c6175c2204055871e046c29480550b9a059446e9157035a418a03ed4e5135a037c23b838f0da203bc008868b0762277405d8035029a14a44208ae311862b3203ac17d00e900c60058031154101d61f3807480f7042c011403b801e15340584023806e00ec07886a10d82013c16b841b08ce4cbc01184811382143c0f980850eaa04da01dc00b0bd6037c1db92c2801300dc005838f01e65f440498aa510861f2400492c300f600ec3e3407b8d4208c42f98149188e10f4060400981e60f9411880e10be605240e880090c725fac54f407582fa3144961404f80161f1c1da804f0bd64b0a027c6c1001600dc350838f0bc617ac06f81b904c6021414a85e70f36022c1b0860b0e7100de01b8075009d00de079803680eb034c03a80b880630d2c01840758f4600da027c0d3001617ac06f81b9020100fe02b85d114a100ee1c7822f09161aec348807a8017049401d8ab90bce2aa401d8ab9018e002c553814100ea0174438854a80172aa4027805d00fa002c01f8ab48017013c02e859b00762ae400586c10d3e026c8ab8ab106c221ec072409b8a2e043c555805d0b36031c01d8ab9001606e45f192e31f761e6c09085bb0526092203ec03b13ad013e01d85e3157100ee063803b1552026c3a48aa68077031c04d8aa7263623ac848804f0f1e4df403e805d0076166c3a080c70e4a174c966407d8bde01f201dc03b154d026e027803b8076000a027caab009e01742c780c6809f031c555872f021e1784554874920922a9c47e803b0f7a4cd4525403b818e03e447e87bd009e1d0407c809b071200ec090800b018e0a4c55887ff1bde2aca04dc8fd0f7a031c3928c370712028c04d8293001d03e607c94ad156903e68248aa90f1e119c2f48b2326f9026e06380a30d16003c2148ab0809f48e4558403b956a031c01d982b155500ee063872500ba11dc2cd87410f1e0e2400185d708ce2ac43e386bb229623fc443876301360d0c55986bf0866013c00783470075013e1498327065209bc0f0804f0816515a051c301027900fe0fb8ab080631c941c783b32fc500664b68018805f0d5455082390a4d001e0178031000e17ac0dc859b0f363efa018c5eb01461d5c15d9245016e00c498a8aa10f361b043c387a52b6e00fa051c031019600c43ab8517000e179c0018a9702822a52018c5eb0f36001c3ab81b90b2d001e017875701920bfc0be800706aa1d5c051810d077a06e47c4879d1efd001e08687550eae) (ReplayFast.packedGroup 6 0xe58f802f0a2a000c00085eb0bc6002c00f803500761e8c9904003805e000c58f85eb01be178c283801f169e15343d18070800700bc0008b1f002e14542e4807d0076000c2f18b4f16ce003c0f48302800700bc00085c900fa04ac28a803b163e179c2f1803500064dcc0928a150105005e0178515002e00042c38089006b00d43d1801f803e000201ac5e7000217ac06f800b024a00ec0958a112a0e1c3c0414017805e37fc0ac80010cb204a40dd8016805f14541bc800080470034068401f801603f200bc713052a0e14025800b846a005c005801d00c1002e00b800b0a9a0d542f48080802f007c00b85eb01e5005e00f800b06aa153412280231f12064c0cf819d1d424e847a5902d1d56023c13f80771032005c7344023803a00a200fc00b06aa15340dc8f890372002c1aa854d046a013c079810b0082012403e801f05ce016c045806900d6015c0f2401f81be17244d4400b846a5cb41cf91230046013c020801f006a019402a92d1018a610c173803900ce01440e4802f01c618a40054039846a0e7c02c9122806b008c0278235073e448cb96803f035200be11a839f224601cc1f540238046051c0dc4023809a610c1cf8021003a08d489182f52e5a0fac01182d3054a1e442e484a8804708d41cf912300420074c2183eb07620bd4b96802f006a0b9c1568039008a008c0f084df00ba583cb51875b00a500d6c21802f073e008400e8235224600d43ad80a8806b610c017839f004200d411a9123003a0fac17a90f301d6018c02e960f1f8a204c02986d312ca017c7dc4063873e008400e8062805f08d41cf912300420074c2183eb05ea5cb414a826b04d200e40178283201243cc036806e80735a44190812480472f4c011402f805e55347e240238072008c56188271595016e02d84b924a5021600e8000810303cc2e1407f89de1dd2005d2fb00150076368801c805300a4005407d89b6002a03dc14b0015011e023800a803f007c00540798a32002a02dc05b00150086010800a80eb1b44076407385f6002a034c6350015019e3c3800a80cb2e4c00540618afa002a02ec6d126b50166467800a80af1f340054055ada6002a028d6870015013e36880f080931b0400540418d42002a01fc2d7001500de377800a805f1b44328401d803a03c4021401d8f8e03c400e4025824a00fc0684013800e0de40098515004900762f581250bce0074017800b0bc602dc13f80df006e17242df81b90642140c28586a7021215640534037806e06e40058457018603349348701119500de1aa93930a9a3e2200ec02f04fe007407a402f801600bc00380ce803b0cc400e402f84fe02fa00bd77700fd004e034817a80170494000804102fa00dc00b801300062c0c57882350d4e00bc2fa8b111942002c584402f802e00dc28a9157008205f400183ef00262bc48bc80070f3e0de40174041806e005c2eb851500021aa406f4017802e0124092804101421c945508b11158e174c08b93aa809304942f380130285005e2f485eb002d010605081db009e0284348872500262a84672859b0092010484b8b62809300dc8ab80a10d222a840ba85eb18f60cec5b1404180260284348803719ca2a845ab812f22ae45e415385e7088e010465d8bd707a602d473f87a31d09004e0098aa0806f0124572401781422b1c58881250e922b5a009c5e3002e028402885e5002617848ab80550762140c07781b9006e12947dc401381de0284002801125d2004c96140558bf600b2028c5e30142012400287fd19b1013e050869119d5012609280a10ba21cbc002877311ea1efc2d085fc8087001c8af4041834e4a02019c19d272100ae1c49329010100a600383df2421009e00280d08033009c00c83f327924efc014815b00c2013c46880331e0a280c0158f6280670fc47258f011eaa3d84127802b866e2922014c00107e60d54180802700325254b7882f51852289401589e90052393c7b78f051d963d8c06c8113050e080c19b87e7006616740244029800a0fc407b8f011d8e3d840be8b24804f009c08283f302aa068c09c4027804e0104040402780320fcc0138043079a0d52013c0191ede004407883f3004e393c082805113de00a474886a1034208da028c3f31ede393c0aa824b25263d62027c21f17e100a64f78e910342003404a402782fa00440788e4f02aa131c013870d052a3d8cafb947b06ba3e540149635043e25b47c68f590c36092c006808c80870e040004041a652000200ccf8b1ee23944126800507e601040688019000101067b88e51049a001406892d5000100f600292e280630014008400d806200140068043007a1454528400d8e7e037c02083c5007a1e5447e87bd000a427c00640438076051201ec005007a4f9409240418062297a01ec03114be23ac84880df078a460c8c9803d00862e3a01ec3c511ee1f0447a87bf11d6201484888f111061cbc00285d106e202bc9a9804107f20fec2d1859f0f2a0374107870305a214fc415803d1059010e2f08b84808317442ff403dad2e01040c5403b81a60de40254037800a5b7a018c001000a06e40188301009629241a28c6e8063003c0928007000a0de428a803125c62942018c2f5052a134c529401d8096004200ac1b91f8500160008399001e0074b968165071e0a4cc2180df006e005400294a1153d))) (q (ReplayFast.packedGroup 4 0x4b54019401380260034bf280008027000402782f5003d00360068001003a006404e94ad11fe20f406f80c9002e0034000801d00320274027813301be0324a568903100e5cb40b28107002500660068001003a049400c81ab15e9006600d804f0031006e00d81250d160034000801d009e001401e803115d20dbc60791570b9a01fc565401b81be000400e804f00365e44961401b8002606447e87bd00364b54a10800e8037006c0114033801e0f0c316400d801a00be042809d026600b60058000801b013c01680310bca0032016c02d009e000400e801f00160a0c3928a5f154a5914586402d8d160494042802d15d251e44788887024a58e4552402d80021a2c092804f295a23f43de947904660f0c0a78030803300340184017801e4db40654013819600c4009800d8002006c1e1800f073e0032009caa500230214003c0010007005c2f580030b8e001c1bc81b900921724033812b009616fc0928b15002200dc25587a30031000e001800100261e8c016802f00720262017c5eb037200ba009c5eb01be000400980350bce178c021854d006600bc9c989fe806700cc7c440398bce17ac03c813f000100d62f580df0002004c1aa402f8bd6037c01787a30002004c00f402f8bd6178c06f8017000616445f64017a1a6000e00180070001) (q (ReplayFast.packedGroup 3 0x2d92009c00b005a008a005c0010006002c0098025004e17a42bf8a4e80271a643928003000e00043c780f3003e0bd45b297e50f8e1aec473800982ea00341c4802b033e0082003c5e50002002c01180030206037a001c0030022001c009800901e60052003c0030022037c00285cd154a4e241a58b88800700040068007000603ca003c725000200340148007008e297c55282f502ea5f9407387c70696054a003c02d000d004e000800d00f603a43e3823501be001409281b900c22b6c05a8391013e2f1c5654007801a001c025800502890036000804f001a004c1ed800b00e9004e000801d009e00bc00987c700ea) (ReplayFast.packedGroup 2 0x18001000a004404e800d01e606e400f802101960e243fe40058002000c06580030022027400282f52fca1f1c01680d1235224143e082c301e600244cd4005805a012c00780050f8e05d4bc440058006004404e802d01a20a8c0654003800a000c00580130d32001c4fe88fd0f7a5722003c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39107 : (runProg 6 (evenMask 217) (s39107,get4 s39107 0) p39107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h60 h64 h78 h91 h96 h109 h111 h112 h114 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s39107 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R Z7642 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R Z4596 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1659,Z5363,Z1659,Z1659⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z6534,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3692,(R Z7842 u64 64),(R u65 Z206 65)⟩,⟨Z1130,(R (R Z4788 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5653,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2748 117),Z6910,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1288,Z1288⟩,⟨Z2072,Z5962,Z2072,Z2072⟩,⟨(R u57 Z2920 57),(R Z7190 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z717,(R Z4194 u91 91),Z717,Z717⟩,⟨(R Z1496 u125 125),(R Z5131 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2225,(R Z6298 u16 16),Z2225,Z2225⟩,⟨Z3203,(R Z7436 u16 16),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,Z7693,(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4714,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1760,(R Z5430 u91 91),Z1760,Z1760⟩,⟨Z2639,Z6634,Z2639,Z2639⟩⟩,⟨⟨Z257,Z3761,Z257,Z257⟩,⟨Z1162,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1162,Z1162⟩,⟨Z1959,(R Z5692 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2783 117),(R Z6958 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z482,(R (R (R Z3992 u14 14) u78 78) u91 91),Z482,Z482⟩,⟨Z1330,(R Z4937 u91 91),Z1330,Z1330⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6030,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7256 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z742,Z4266,Z742,Z742⟩,⟨Z1533,(R Z5193 u91 91),Z1533,Z1533⟩,⟨(R u60 Z2254 60),Z6362,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3246,(R (R Z7460 u16 16) u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,Z7725,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4749 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1816,(R Z5479 u91 91),Z1816,Z1816⟩,⟨Z2670,(R Z6698 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z315,Z3826,Z315,Z315⟩,⟨Z1183,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1183,Z1183⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,⟨(R u117 Z2834 117),(R Z7036 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4026 u14 14) u78 78) u114 114),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1367,Z5002,Z1367,Z1367⟩,⟨Z2162,Z6102,Z2162,Z2162⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7303 u16 16),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z811,(R (R Z4342 u91 91) u112 112),Z811,Z811⟩,⟨(R u32 Z1561 32),Z5258,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u109 Z2328 109),Z6425,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z7484 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3642,(R Z7768 u64 64),(R u68 Z164 68)⟩,⟨Z1113,(R (R Z4768 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u68 Z1854 68),Z5538,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),Z6827,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3862,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1232 u96 96),(R (R (R Z4862 u14 14) u78 78) u114 114),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2023 111),(R Z5800 u112 112),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2897,Z7119,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z590 68),Z4126,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1450,Z5071,Z1450,Z1450⟩,⟨Z2185,Z6186,Z2185,Z2185⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7411 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z901,(R Z4490 u114 114),Z901,Z901⟩,⟨Z1599,(R Z5317 u91 91),Z1599,Z1599⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6494,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3386,Z7533,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3467,Z7655,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z4652 u112 112) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),(R Z5376 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3712,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1135,Z1135⟩,⟨Z1928,Z5662,Z1928,Z1928⟩,⟨(R u53 Z2754 53),Z6927,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3974 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,(R (R Z4894 u14 14) u78 78),Z1305,Z1305⟩,⟨(R Z2080 u112 112),Z5978,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2928 57),(R Z7195 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4210,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1500,(R Z5150 u112 112),Z1500,Z1500⟩,⟨(R u111 Z2232 111),(R Z6314 u16 16),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3207 u125 125),(R (R Z7443 u16 16) u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,Z7701,(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4734 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1764 u114 114),(R Z5454 u91 91),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2648,Z6654,Z2648,Z2648⟩⟩,⟨⟨Z277,Z3776,Z277,Z277⟩,⟨Z1166,(R (R Z4815 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1965,Z5701,Z1965,Z1965⟩,⟨Z2806,Z6983,Z2806,Z2806⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4004 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1337,(R Z4956 u91 91),Z1337,Z1337⟩,⟨Z2138,Z6050,Z2138,Z2138⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7264 u64 64),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u111 Z747 111),(R Z4290 u114 114),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5212 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2264,Z6378,Z2264,Z2264⟩,⟨(R Z3259 u125 125),(R (R Z7467 u16 16) u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,Z7733,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1087,Z1087⟩,⟨(R u4 Z1825 4),(R (R Z5493 u91 91) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u60 Z2680 60),Z6742,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z329,Z3830,Z329,Z329⟩,⟨(R u32 Z1191 32),(R (R Z4847 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2001 u47 47),Z5759,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2844 117),(R Z7071 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4034 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1399 32),(R Z5015 u114 114),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2169,Z6126,Z2169,Z2169⟩,⟨(R u57 Z3010 57),Z7347,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4354 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1565,Z5266,Z1565,Z1565⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z6446 u64 64),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3353,Z7501,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3651,(R Z7793 u64 64),(R u68 Z168 68)⟩,⟨Z1117,(R (R Z4773 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1862 68),(R Z5544 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),(R Z6838 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R (R Z4867 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z5813,Z2033,Z2033⟩,⟨Z2902,(R Z7127 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4146,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1472,Z5078,Z1472,Z1472⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7418 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z916 u114 114),Z4538,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1603 u96 96),(R Z5326 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z6502,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨Z3413,Z7567,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7677 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z4678 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1726,(R Z5402 u112 112),Z1726,Z1726⟩,⟨Z2576,Z6581,Z2576,Z2576⟩⟩,⟨⟨Z225,Z3721,Z225,Z225⟩,⟨Z1146,(R (R Z4798 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1939,Z5667,Z1939,Z1939⟩,⟨(R u53 Z2758 53),(R Z6936 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z440,(R (R Z3982 u14 14) u78 78),Z440,Z440⟩,⟨Z1319,(R (R Z4900 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u57 Z2086 57),Z5994,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z7200 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z734,(R Z4230 u114 114),Z734,Z734⟩,⟨Z1505,Z5161,Z1505,Z1505⟩,⟨Z2239,(R Z6329 u16 16),Z2239,Z2239⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7448 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3564,Z7707,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4739 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1788,(R (R Z5466 u91 91) u112 112),Z1788,Z1788⟩,⟨Z2660,(R Z6669 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z289,Z3784,Z289,Z289⟩,⟨Z1175,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1175,Z1175⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R u53 Z2810 53),Z7007,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z514,(R (R Z4010 u14 14) u78 78),Z514,Z514⟩,⟨Z1346,Z4969,Z1346,Z1346⟩,⟨Z2147,Z6070,Z2147,Z2147⟩,⟨(R u57 Z2953 57),Z7285,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u111 Z751 111),Z4306,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1553,(R Z5221 u91 91),Z1553,Z1553⟩,⟨(R Z2290 u112 112),Z6394,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7473 u16 16) u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3615,(R Z7747 u64 64),(R u4 Z144 4)⟩,⟨Z1098,(R (R Z4758 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u4 Z1833 4),(R Z5504 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6784 u16 16),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨Z1205,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1205,Z1205⟩,⟨(R u111 Z2008 111),(R Z5777 u114 114),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2859,(R Z7077 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4046 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5040 u112 112),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2176,Z6150,Z2176,Z2176⟩,⟨(R u57 Z3014 57),(R Z7387 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z864,Z4378,Z864,Z864⟩,⟨Z1569,Z5281,Z1569,Z1569⟩,⟨Z2360,Z6462,Z2360,Z2360⟩,⟨Z3372,(R Z7511 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3680,(R Z7811 u64 64),(R u68 Z172 68)⟩,⟨Z1122,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1122,Z1122⟩,⟨(R u53 Z1874 53),Z5557,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),Z6874,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1250 57),(R (R Z4872 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2045,(R Z5849 u112 112),Z2045,Z2045⟩,⟨Z2906,Z7146,Z2906,Z2906⟩⟩,⟨⟨Z639,(R Z4162 u112 112),Z639,Z639⟩,⟨Z1478,(R Z5092 u91 91),Z1478,Z1478⟩,⟨(R Z2212 u47 47),Z6218,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3180 u64 64),(R Z7425 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z940,(R Z4562 u112 112),Z940,Z940⟩,⟨(R u32 Z1608 32),Z5331,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2446 111),Z6514,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3420,Z7586,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7687 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4692 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1736,(R Z5421 u91 91),Z1736,Z1736⟩,⟨Z2613,Z6610,Z2613,Z2613⟩⟩,⟨⟨(R Z250 u14 14),Z3756,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1156,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1156,Z1156⟩,⟨Z1949,(R (R Z5687 u112 112) u114 114),Z1949,Z1949⟩,⟨(R u53 Z2762 53),(R Z6941 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z3988 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1326,Z4920,Z1326,Z1326⟩,⟨(R u121 Z2119 121),Z6010,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2938 121),(R Z7237 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u111 Z738 111),Z4250,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u32 Z1513 32),Z5183,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2247,(R (R Z6346 u16 16) u64 64),Z2247,Z2247⟩,⟨(R Z3237 u47 47),(R Z7454 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3572,Z7718,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1808,(R Z5471 u91 91),Z1808,Z1808⟩,⟨Z2666,Z6682,Z2666,Z2666⟩⟩,⟨⟨Z303,Z3803,Z303,Z303⟩,⟨Z1179,(R (R Z4825 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1973,(R Z5737 u112 112),Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z7021 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4022 u14 14) u78 78) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1363,Z4978,Z1363,Z1363⟩,⟨Z2157,Z6082,Z2157,Z2157⟩,⟨(R u121 Z2979 121),(R Z7297 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4322 u91 91),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1557 32),Z5234,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6410,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3319,(R (R Z7478 u16 16) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3633,Z7759,(R u68 Z160 68)⟩,⟨Z1104,(R (R Z4763 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u4 Z1838 4),Z5528,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2717 u124 124),(R Z6789 u16 16),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1221,(R (R Z4857 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u111 Z2014 111),Z5785,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2883 u64 64),(R Z7094 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4106,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5046 u114 114),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2181,Z6170,Z2181,Z2181⟩,⟨(R u121 Z3039 121),(R Z7401 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z887,Z4414,Z887,Z887⟩,⟨Z1573,(R Z5302 u114 114),Z1573,Z1573⟩,⟨(R u109 Z2380 109),Z6478,(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3380,Z7516,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3686,Z7825,(R u1 Z176 1)⟩,⟨Z1126,(R (R Z4783 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u117 Z1907 117),(R Z5571 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),(R Z6883 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z5865,Z2059,Z2059⟩,⟨Z2910,(R Z7169 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u109 Z645 109),Z4182,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1485,Z5105,Z1485,Z1485⟩,⟨(R u111 Z2220 111),Z6250,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3197,(R Z7432 u16 16),Z3197,Z3197⟩⟩,⟨⟨(R Z967 u91 91),Z4581,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5353,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6526,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3427,Z7633,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3446,Z7647,(R u1 Z10 1)⟩,⟨(R u4 Z976 4),(R Z4598 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),Z5364,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6538,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3696,Z7844,(R u65 Z207 65)⟩,⟨Z1131,(R (R Z4789 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5654,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2751 117),Z6912,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3885,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1299,Z1299⟩,⟨(R Z2077 u112 112),Z5966,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2921 57),(R Z7191 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z719,(R Z4196 u91 91),Z719,Z719⟩,⟨(R Z1497 u125 125),Z5138,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 Z2226 111),(R Z6302 u16 16),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3204,(R Z7438 u16 16),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,(R Z7696 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4718,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1761 u114 114),(R Z5444 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2645,Z6638,Z2645,Z2645⟩⟩,⟨⟨Z264,Z3762,Z264,Z264⟩,⟨Z1163,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1163,Z1163⟩,⟨Z1961,(R Z5693 u114 114),Z1961,Z1961⟩,⟨(R u117 Z2787 117),Z6965,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z3994 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1331,Z4943,Z1331,Z1331⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6034,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2946,Z7258,Z2946,Z2946⟩⟩,⟨⟨(R u111 Z744 111),Z4270,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1535,Z5207,Z1535,Z1535⟩,⟨Z2255,Z6370,Z2255,Z2255⟩,⟨(R u111 Z3247 111),(R Z7462 u16 16),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R Z7726 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R (R Z4750 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1817,(R (R (R Z5488 u91 91) u112 112) u114 114),Z1817,Z1817⟩,⟨(R u60 Z2671 60),(R Z6710 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨Z321,Z3827,Z321,Z321⟩,⟨(R u32 Z1184 32),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1984,Z5749,Z1984,Z1984⟩,⟨(R u117 Z2835 117),(R Z7038 u16 16),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z546,(R (R (R Z4028 u14 14) u78 78) u114 114),Z546,Z546⟩,⟨Z1394,(R Z5005 u112 112),Z1394,Z1394⟩,⟨Z2163,(R Z6110 u16 16),Z2163,Z2163⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7306 u16 16) u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4344 u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1562 32),Z5259,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u109 Z2330 109),Z6426,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3341,(R (R Z7485 u16 16) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3644,(R Z7781 u64 64),(R u68 Z165 68)⟩,⟨Z1114,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1114,Z1114⟩,⟨(R u68 Z1857 68),Z5540,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R Z6828 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3863,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1233 u96 96),(R (R Z4863 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2026,(R Z5801 u112 112),Z2026,Z2026⟩,⟨Z2899,Z7120,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z592 68),(R Z4130 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,Z5072,Z1469,Z1469⟩,⟨Z2186,Z6190,Z2186,Z2186⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7413 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z913 u114 114),Z4498,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5318 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6495,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3388,Z7540,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R Z7659 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z4658 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),(R Z5383 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6570,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3713,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1136,(R (R Z4794 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1931,Z5663,Z1931,Z1931⟩,⟨(R u53 Z2755 53),(R Z6933 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3976 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,(R (R Z4896 u14 14) u78 78),Z1310,Z1310⟩,⟨(R Z2081 u112 112),Z5982,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2929 57),(R Z7196 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),Z4214,(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u32 Z1501 32),Z5155,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2233 111),(R Z6318 u16 16),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3208 u125 125),(R Z7444 u16 16),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,Z7703,(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R Z4735 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,(R (R Z5457 u91 91) u112 112),Z1765,Z1765⟩,⟨Z2649,Z6655,Z2649,Z2649⟩⟩,⟨⟨(R Z279 u78 78),Z3778,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1169,(R (R Z4816 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1966,Z5704,Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R Z6991 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,(R (R Z4005 u14 14) u78 78),Z493,Z493⟩,⟨Z1338,(R (R Z4959 u91 91) u112 112),Z1338,Z1338⟩,⟨Z2140,Z6054,Z2140,Z2140⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7276,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z748,(R Z4291 u114 114),Z748,Z748⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5215 u91 91) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2270,Z6379,Z2270,Z2270⟩,⟨Z3292,(R Z7468 u16 16),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,Z7736,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R Z4754 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u4 Z1827 4),(R (R Z5494 u91 91) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u60 Z2681 60),(R Z6781 u16 16),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨Z330,Z3831,Z330,Z330⟩,⟨(R u32 Z1193 32),(R (R Z4848 u14 14) u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2002 u47 47),Z5760,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2845 117),(R Z7072 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4036 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5016,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2173,Z6130,Z2173,Z2173⟩,⟨(R u57 Z3011 57),(R Z7352 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4362 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1566,Z5275,Z1566,Z1566⟩,⟨(R (R u109 Z2346 109) u125 125),Z6450,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3355,Z7502,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3671,(R Z7807 u64 64),(R u68 Z169 68)⟩,⟨Z1118,(R (R Z4774 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u68 Z1863 68),Z5549,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),(R Z6847 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,(R (R Z5839 u112 112) u114 114),Z2038,Z2038⟩,⟨Z2903,Z7128,Z2903,Z2903⟩⟩,⟨⟨(R Z625 u45 45),Z4150,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1473,(R Z5082 u114 114),Z1473,Z1473⟩,⟨Z2193,Z6206,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7422 u16 16) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z917,Z4540,Z917,Z917⟩,⟨(R (R Z1604 u91 91) u96 96),Z5328,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6506,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨Z3415,Z7576,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7678,(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z4679 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1729,(R Z5407 u114 114),Z1729,Z1729⟩,⟨Z2581,Z6594,Z2581,Z2581⟩⟩,⟨⟨Z228,Z3724,Z228,Z228⟩,⟨Z1151,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1151,Z1151⟩,⟨Z1942,Z5670,Z1942,Z1942⟩,⟨(R u53 Z2759 53),(R Z6937 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z3984 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1320,(R (R Z4903 u14 14) u78 78),Z1320,Z1320⟩,⟨(R u121 Z2112 121),Z5998,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2934 121),(R (R Z7201 u16 16) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u111 Z735 111),Z4234,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1507,(R Z5174 u112 112),Z1507,Z1507⟩,⟨Z2242,(R Z6330 u16 16),Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z7449 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,Z7708,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4740 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1789,(R (R Z5467 u91 91) u114 114),Z1789,Z1789⟩,⟨Z2661,(R Z6670 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z291,Z3787,Z291,Z291⟩,⟨Z1176,(R (R Z4821 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1970,Z5721,Z1970,Z1970⟩,⟨(R u53 Z2817 53),(R Z7008 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z515,(R (R Z4012 u14 14) u78 78),Z515,Z515⟩,⟨Z1347,Z4970,Z1347,Z1347⟩,⟨Z2149,Z6074,Z2149,Z2149⟩,⟨(R u57 Z2954 57),(R Z7286 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z752,Z4310,Z752,Z752⟩,⟨(R u32 Z1554 32),Z5223,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6398 u64 64),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7474 u16 16),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3616,(R Z7753 u64 64),(R u4 Z152 4)⟩,⟨Z1100,(R (R Z4759 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1834 4),Z5521,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6785 u16 16),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1209,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1209,Z1209⟩,⟨Z2010,Z5781,Z2010,Z2010⟩,⟨Z2878,(R Z7080 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4048 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5041 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨(R u57 Z3015 57),(R Z7398 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z879,Z4382,Z879,Z879⟩,⟨Z1570,(R Z5294 u112 112),Z1570,Z1570⟩,⟨Z2362,Z6466,Z2362,Z2362⟩,⟨Z3373,Z7512,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3682,(R Z7814 u64 64),(R u68 Z173 68)⟩,⟨Z1123,(R (R Z4779 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u117 Z1900 117),(R (R Z5566 u112 112) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6876,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,Z3877,Z384,Z384⟩,⟨(R u57 Z1254 57),(R (R Z4874 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,(R Z5852 u112 112),Z2052,Z2052⟩,⟨Z2907,(R Z7162 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u109 Z640 109),(R Z4166 u114 114),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1479,(R (R Z5095 u91 91) u112 112),Z1479,Z1479⟩,⟨Z2213,Z6226,Z2213,Z2213⟩,⟨(R Z3181 u64 64),(R Z7428 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z956,(R Z4566 u114 114),Z956,Z956⟩,⟨(R u32 Z1611 32),(R Z5333 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2447 111),Z6515,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3422,(R Z7596 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7688,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4694,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1738,(R Z5422 u91 91),Z1738,Z1738⟩,⟨Z2623,Z6614,Z2623,Z2623⟩⟩,⟨⟨Z251,Z3758,Z251,Z251⟩,⟨Z1157,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1157,Z1157⟩,⟨Z1951,(R Z5688 u112 112),Z1951,Z1951⟩,⟨(R u53 Z2763 53),(R Z6942 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z469,(R (R (R Z3989 u14 14) u78 78) u91 91),Z469,Z469⟩,⟨Z1327,(R Z4930 u112 112),Z1327,Z1327⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6014,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2942 121),Z7242,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,Z4252,Z739,Z739⟩,⟨(R u32 Z1515 32),Z5185,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u60 Z2248 60),Z6350,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u111 Z3243 111),(R Z7455 u16 16),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3574,Z7719,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4745 u14 14) u78 78) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1813,(R Z5472 u91 91),Z1813,Z1813⟩,⟨Z2667,(R Z6685 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z304,Z3806,Z304,Z304⟩,⟨Z1180,(R (R Z4838 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1974,(R Z5739 u114 114),Z1974,Z1974⟩,⟨(R u53 Z2821 53),Z7023,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z541,(R (R (R Z4023 u14 14) u78 78) u112 112),Z541,Z541⟩,⟨Z1364,Z4991,Z1364,Z1364⟩,⟨Z2159,Z6086,Z2159,Z2159⟩,⟨(R u121 Z2982 121),(R Z7298 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4326 u91 91),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1558 32),Z5247,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6414,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3327,(R Z7479 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3635,Z7761,(R u68 Z161 68)⟩,⟨Z1105,(R (R Z4764 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u68 Z1848 68),Z5532,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R Z6792 u16 16) u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1224,(R (R Z4858 u14 14) u78 78),Z1224,Z1224⟩,⟨(R u111 Z2018 111),(R (R Z5796 u112 112) u114 114),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2885 u64 64),Z7112,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4114,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5063,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2182,(R Z6174 u16 16),Z2182,Z2182⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7402 u16 16),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z888,Z4418,Z888,Z888⟩,⟨Z1593,Z5305,Z1593,Z1593⟩,⟨(R u109 Z2382 109),Z6486,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3382,Z7518,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3689,Z7833,(R u1 Z180 1)⟩,⟨Z1127,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1127,Z1127⟩,⟨(R u117 Z1909 117),(R Z5573 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),(R Z6900 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z4885 u14 14) u78 78) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2062,Z5923,Z2062,Z2062⟩,⟨Z2911,(R Z7172 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R Z646 u78 78),Z4186,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1487,(R Z5108 u112 112),Z1487,Z1487⟩,⟨(R u111 Z2221 111),Z6262,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3198,(R (R Z7433 u16 16) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z968 u91 91),Z4582,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5354,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2476 u16 16) u47 47),(R Z6529 u64 64),(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,⟨Z3430,Z7635,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3460,Z7650,(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z4606,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),(R Z5366 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6546,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3708,(R Z7845 u64 64),(R u65 Z208 65)⟩,⟨Z1132,(R (R Z4790 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1924,(R Z5656 u112 112),Z1924,Z1924⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6916 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z3886,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1300,Z1300⟩,⟨(R Z2078 u112 112),(R Z5970 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2922 57),(R Z7192 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z722,Z4198,Z722,Z722⟩,⟨(R Z1498 u125 125),(R Z5141 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 Z2228 111),(R Z6306 u16 16),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3205 u125 125),(R Z7439 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,Z7699,(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z4730,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1762 u114 114),(R (R Z5447 u91 91) u112 112),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2646,Z6646,Z2646,Z2646⟩⟩,⟨⟨(R Z275 u78 78),Z3763,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1164,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1164,Z1164⟩,⟨Z1962,(R Z5694 u114 114),Z1962,Z1962⟩,⟨(R u117 Z2788 117),(R Z6970 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z3996 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1335,Z4951,Z1335,Z1335⟩,⟨Z2136,(R Z6042 u16 16),Z2136,Z2136⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7259,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z745,Z4274,Z745,Z745⟩,⟨Z1544,(R Z5208 u91 91),Z1544,Z1544⟩,⟨(R u60 Z2259 60),Z6374,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u111 Z3256 111),(R Z7463 u16 16),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,(R Z7729 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z4751 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1818,(R (R Z5490 u91 91) u112 112),Z1818,Z1818⟩,⟨(R u60 Z2675 60),(R Z6716 u16 16),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨Z327,Z3828,Z327,Z327⟩,⟨Z1186,(R (R Z4844 u14 14) u78 78),Z1186,Z1186⟩,⟨(R Z1998 u47 47),(R Z5755 u114 114),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2836 117),(R Z7068 u16 16),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4030 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1395 32),Z5012,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2164,Z6114,Z2164,Z2164⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7342 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4346 u91 91) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1563 32),(R Z5261 u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6430,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3351,(R (R Z7488 u16 16) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3645,Z7782,(R u68 Z166 68)⟩,⟨Z1115,(R (R Z4770 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u68 Z1859 68),Z5541,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z6831,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3864,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1234 u96 96),(R (R Z4864 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2030,(R Z5803 u114 114),Z2030,Z2030⟩,⟨Z2900,Z7123,Z2900,Z2900⟩⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,⟨Z1470,Z5076,Z1470,Z1470⟩,⟨Z2187,Z6194,Z2187,Z2187⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7414 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z914 u114 114),Z4506,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5320 u91 91) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6497,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3390,(R Z7556 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R Z7666 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R Z4674 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1706,(R (R Z5397 u112 112) u114 114),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6574,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3716,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,(R (R Z4795 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1935,(R Z5665 u112 112),Z1935,Z1935⟩,⟨(R u53 Z2756 53),(R Z6934 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3978 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,(R (R Z4897 u14 14) u78 78),Z1311,Z1311⟩,⟨(R Z2082 u112 112),Z5986,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2930 121),(R Z7197 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z732,Z4216,Z732,Z732⟩,⟨(R u32 Z1502 32),Z5156,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2234 111),(R Z6322 u16 16),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3209 u125 125),(R Z7446 u16 16),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R Z7704 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1782,(R Z5462 u91 91),Z1782,Z1782⟩,⟨Z2658,Z6658,Z2658,Z2658⟩⟩,⟨⟨(R Z280 u78 78),Z3780,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,(R (R Z4817 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1967,Z5708,Z1967,Z1967⟩,⟨(R u53 Z2808 53),(R Z7000 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z500,(R (R Z4006 u14 14) u78 78),Z500,Z500⟩,⟨Z1339,(R Z4964 u91 91),Z1339,Z1339⟩,⟨Z2143,Z6058,Z2143,Z2143⟩,⟨(R u57 Z2951 57),(R Z7277 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u111 Z749 111),Z4294,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R Z1551 u78 78),(R (R Z5216 u91 91) u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2272,Z6382,Z2272,Z2272⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7470 u16 16),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,(R Z7740 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z4756 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u4 Z1828 4),(R (R Z5495 u91 91) u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,(R Z6782 u16 16),Z2698,Z2698⟩⟩,⟨⟨Z332,Z3832,Z332,Z332⟩,⟨(R u32 Z1196 32),(R (R Z4849 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u111 Z2005 111),(R (R Z5768 u112 112) u114 114),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2847 117),(R Z7073 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4042 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5017,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2174,Z6138,Z2174,Z2174⟩,⟨(R u57 Z3012 57),(R Z7361 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4366 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1567,Z5276,Z1567,Z1567⟩,⟨Z2348,Z6454,Z2348,Z2348⟩,⟨Z3357,Z7506,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3675,Z7808,(R u68 Z170 68)⟩,⟨Z1119,(R (R Z4775 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u68 Z1864 68),(R Z5552 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),(R Z6862 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2039,(R (R Z5841 u112 112) u114 114),Z2039,Z2039⟩,⟨Z2904,(R Z7136 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,⟨Z1475,Z5084,Z1475,Z1475⟩,⟨Z2198,Z6210,Z2198,Z2198⟩,⟨Z3158,(R Z7423 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z935,Z4546,Z935,Z935⟩,⟨(R Z1605 u91 91),Z5329,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u111 Z2444 111),Z6510,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3417,(R Z7577 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7681 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z4686 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1734,Z5417,Z1734,Z1734⟩,⟨Z2582,Z6602,Z2582,Z2582⟩⟩,⟨⟨Z244,Z3725,Z244,Z244⟩,⟨Z1153,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1153,Z1153⟩,⟨Z1945,(R Z5673 u112 112),Z1945,Z1945⟩,⟨(R u53 Z2760 53),(R Z6939 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z3986 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1322,Z4911,Z1322,Z1322⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6002,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2936 121),Z7204,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z736,Z4238,Z736,Z736⟩,⟨Z1509,(R Z5176 u112 112),Z1509,Z1509⟩,⟨Z2243,(R Z6334 u16 16),Z2243,Z2243⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7451 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,(R Z7711 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4741 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1790,(R Z5468 u91 91),Z1790,Z1790⟩,⟨Z2662,(R Z6671 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z301,Z3789,Z301,Z301⟩,⟨Z1177,(R (R Z4822 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1971,(R (R Z5732 u112 112) u114 114),Z1971,Z1971⟩,⟨(R u53 Z2818 53),Z7010,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z517,(R (R Z4016 u14 14) u78 78),Z517,Z517⟩,⟨Z1349,(R Z4972 u112 112),Z1349,Z1349⟩,⟨Z2151,Z6077,Z2151,Z2151⟩,⟨(R u57 Z2955 57),(R Z7292 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4314 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1555 32),(R Z5228 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2292 u124 124),Z6402,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7475 u16 16),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3619,Z7754,(R u4 Z153 4)⟩,⟨Z1101,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1101,Z1101⟩,⟨(R u4 Z1836 4),Z5523,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2715 u114 114),(R Z6787 u16 16),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R (R Z4854 u14 14) u78 78),Z1211,Z1211⟩,⟨(R u111 Z2011 111),Z5782,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2880 u64 64),(R (R Z7081 u16 16) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4098 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5042 u114 114),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2178,Z6162,Z2178,Z2178⟩,⟨(R u121 Z3036 121),(R Z7399 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z882,(R Z4398 u114 114),Z882,Z882⟩,⟨Z1571,(R Z5296 u112 112),Z1571,Z1571⟩,⟨Z2365,Z6470,Z2365,Z2365⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3683,(R Z7817 u64 64),(R u68 Z174 68)⟩,⟨Z1124,(R (R Z4780 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u117 Z1903 117),(R Z5568 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),(R Z6877 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨(R u121 Z1268 121),(R (R Z4875 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R Z5856 u114 114),Z2053,Z2053⟩,⟨Z2908,Z7165,Z2908,Z2908⟩⟩,⟨⟨(R u109 Z641 109),Z4170,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1481,(R Z5100 u91 91),Z1481,Z1481⟩,⟨(R Z2215 u47 47),(R Z6234 u16 16),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3182 u64 64),(R Z7429 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4567 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1617 32),Z5336,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R u111 Z2452 111) u112 112),Z6517,(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩,⟨Z3424,(R Z7604 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z7689,(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4695,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1743,(R (R Z5424 u91 91) u112 112),Z1743,Z1743⟩,⟨Z2634,Z6622,Z2634,Z2634⟩⟩,⟨⟨(R Z253 u14 14),Z3759,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1158,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z1158,Z1158⟩,⟨Z1952,(R Z5689 u112 112),Z1952,Z1952⟩,⟨(R u117 Z2781 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z470,(R (R (R Z3990 u14 14) u78 78) u91 91),Z470,Z470⟩,⟨Z1328,Z4935,Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z6022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z7243,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4254 u91 91),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1518,Z5186,Z1518,Z1518⟩,⟨(R u60 Z2250 60),Z6354,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3244,(R Z7456 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3575,(R Z7722 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4746 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1814,(R (R Z5474 u91 91) u112 112),Z1814,Z1814⟩,⟨(R u60 Z2668 60),(R Z6686 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z306,Z3808,Z306,Z306⟩,⟨Z1181,(R (R Z4839 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1975,Z5745,Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R Z7026 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4024 u14 14) u78 78) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1365,Z4992,Z1365,Z1365⟩,⟨Z2160,Z6094,Z2160,Z2160⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7301 u16 16),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4330 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1559 32),(R Z5251 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6418,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3331,(R Z7481 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3639,(R Z7762 u64 64),(R u68 Z162 68)⟩,⟨Z1108,(R (R Z4766 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u68 Z1851 68),Z5533,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z6795,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3860,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R (R Z4859 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2020 111),(R Z5797 u112 112),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2893,(R Z7117 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z587 68),Z4118,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5064,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2183,Z6178,Z2183,Z2183⟩,⟨(R u60 Z3072 60),(R Z7406 u16 16),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z890,Z4470,Z890,Z890⟩,⟨Z1594,Z5308,Z1594,Z1594⟩,⟨Z2391,(R Z6490 u64 64),Z2391,Z2391⟩,⟨Z3384,(R Z7521 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3690,(R Z7836 u64 64),(R u1 Z186 1)⟩,⟨Z1128,(R (R Z4785 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5576 u114 114),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2745 117),(R Z6902 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3882,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2066,Z5954,Z2066,Z2066⟩,⟨(R u57 Z2914 57),(R Z7173 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z705,Z4188,Z705,Z705⟩,⟨Z1490,Z5114,Z1490,Z1490⟩,⟨(R u111 Z2222 111),Z6286,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3199,(R Z7434 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R Z969 u91 91),Z4583,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5357 u114 114),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z6530 u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3441,Z7637,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3465,(R Z7651 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R Z4650 u112 112) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),Z5373,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3710,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1134,Z1134⟩,⟨Z1925,(R Z5657 u114 114),Z1925,Z1925⟩,⟨Z2753,(R Z6917 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3911,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1302,Z1302⟩,⟨Z2079,Z5974,Z2079,Z2079⟩,⟨(R u57 Z2927 57),(R Z7193 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z4206,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R Z1499 u125 125),Z5148,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2230,(R Z6310 u16 16),Z2230,Z2230⟩,⟨(R Z3206 u125 125),(R Z7440 u16 16),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7700,(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z4733 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1763 u114 114),(R Z5452 u91 91),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2647,Z6653,Z2647,Z2647⟩⟩,⟨⟨(R Z276 u78 78),Z3775,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,(R (R Z4814 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨(R u117 Z2789 117),(R Z6981 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4002 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1336,(R Z4952 u91 91),Z1336,Z1336⟩,⟨Z2137,Z6046,Z2137,Z2137⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7260,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u111 Z746 111),Z4278,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5210 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u60 Z2261 60),Z6377,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u111 Z3257 111),(R Z7464 u16 16),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R Z7732 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,(R (R Z4752 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u4 Z1822 4),(R (R Z5492 u91 91) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u60 Z2677 60),(R Z6730 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨Z328,Z3829,Z328,Z328⟩,⟨(R u32 Z1190 32),(R (R Z4845 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2000,Z5756,Z2000,Z2000⟩,⟨(R u117 Z2843 117),(R Z7070 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4032 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u60 Z1398 60),(R Z5014 u112 112),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2166,Z6122,Z2166,Z2166⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7344,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4350 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,Z5263,Z1564,Z1564⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6442,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3352,Z7495,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3647,(R Z7790 u64 64),(R u68 Z167 68)⟩,⟨Z1116,(R (R Z4772 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1860 68),Z5542,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6833,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,(R (R Z4866 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2032,Z5810,Z2032,Z2032⟩,⟨Z2901,Z7124,Z2901,Z2901⟩⟩,⟨⟨(R Z620 u14 14),Z4142,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1471,Z5077,Z1471,Z1471⟩,⟨Z2188,Z6198,Z2188,Z2188⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7417 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4530 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5321 u91 91) u114 114),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6498,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3412,Z7559,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7672 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z4676 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,(R Z5398 u112 112),Z1712,Z1712⟩,⟨Z2575,Z6578,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z219 65),Z3719,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1143,(R (R Z4797 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1937,(R Z5666 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2757 53),(R Z6935 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z436,(R (R Z3980 u14 14) u78 78),Z436,Z436⟩,⟨Z1317,(R (R Z4899 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z7198 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z733,(R Z4228 u112 112),Z733,Z733⟩,⟨(R u32 Z1504 32),(R Z5158 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2235,(R Z6326 u16 16),Z2235,Z2235⟩,⟨Z3211,(R Z7447 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7706,Z35⟩,⟨(R u53 Z1038 53),(R (R Z4737 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1787,(R Z5464 u91 91),Z1787,Z1787⟩,⟨Z2659,Z6666,Z2659,Z2659⟩⟩,⟨⟨Z281,Z3782,Z281,Z281⟩,⟨Z1174,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1174,Z1174⟩,⟨Z1968,(R Z5710 u112 112),Z1968,Z1968⟩,⟨(R u53 Z2809 53),Z7004,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z512,(R (R Z4008 u14 14) u78 78),Z512,Z512⟩,⟨Z1340,(R Z4965 u91 91),Z1340,Z1340⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨(R u57 Z2952 57),(R Z7282 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u111 Z750 111),Z4298,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5220 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6386,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7472 u16 16),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3614,Z7743,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R Z4757 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u4 Z1831 4),(R Z5501 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,(R Z6783 u16 16),Z2699,Z2699⟩⟩,⟨⟨Z333,Z3833,Z333,Z333⟩,⟨(R u32 Z1197 32),(R (R Z4850 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2007,(R Z5769 u112 112),Z2007,Z2007⟩,⟨(R u117 Z2848 117),(R Z7076 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4044 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5019,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2175,Z6146,Z2175,Z2175⟩,⟨(R u57 Z3013 57),Z7365,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4374,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1568,(R Z5278 u112 112),Z1568,Z1568⟩,⟨Z2359,Z6458,Z2359,Z2359⟩,⟨Z3359,Z7510,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3677,Z7810,(R u68 Z171 68)⟩,⟨Z1121,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1121,Z1121⟩,⟨Z1871,(R Z5553 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2736 53),(R Z6873 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R (R Z4871 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,(R Z5846 u112 112),Z2044,Z2044⟩,⟨Z2905,Z7139,Z2905,Z2905⟩⟩,⟨⟨(R u109 Z638 109),Z4154,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1476,Z5087,Z1476,Z1476⟩,⟨(R Z2210 u47 47),Z6214,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3179 u64 64),(R Z7424 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z938,Z4554,Z938,Z938⟩,⟨(R u32 Z1607 32),Z5330,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2445 111),Z6513,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3418,Z7583,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7684 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z4690 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1735,(R Z5420 u91 91),Z1735,Z1735⟩,⟨Z2585,Z6606,Z2585,Z2585⟩⟩,⟨⟨(R Z249 u14 14),Z3729,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1155,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1155,Z1155⟩,⟨Z1948,Z5676,Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R Z6940 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,(R (R Z3987 u14 14) u78 78),Z464,Z464⟩,⟨Z1325,Z4919,Z1325,Z1325⟩,⟨(R u121 Z2117 121),Z6006,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2937 121),Z7233,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z737,Z4246,Z737,Z737⟩,⟨(R u32 Z1511 32),(R Z5177 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u60 Z2245 60),(R Z6342 u16 16),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7452 u16 16) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3570,Z7713,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4742 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,(R Z5469 u91 91),Z1802,Z1802⟩,⟨Z2665,Z6674,Z2665,Z2665⟩⟩,⟨⟨Z302,Z3801,Z302,Z302⟩,⟨Z1178,(R (R Z4824 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1972,(R Z5733 u112 112),Z1972,Z1972⟩,⟨(R u53 Z2819 53),(R Z7015 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z526,(R (R (R Z4021 u14 14) u78 78) u112 112),Z526,Z526⟩,⟨Z1358,Z4977,Z1358,Z1358⟩,⟨Z2154,Z6078,Z2154,Z2154⟩,⟨(R u121 Z2978 121),(R Z7296 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4316 u91 91),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u32 Z1556 32),Z5233,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6406,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7477 u16 16),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3620,(R Z7758 u64 64),(R u4 Z158 4)⟩,⟨Z1103,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1103,Z1103⟩,⟨(R u4 Z1837 4),(R Z5525 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6788 u16 16),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1212,(R (R Z4855 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u111 Z2012 111),Z5784,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2881 u64 64),Z7084,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4104,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5043 u114 114),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2180,(R Z6166 u64 64),Z2180,Z2180⟩,⟨(R u121 Z3037 121),(R Z7400 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z885,Z4406,Z885,Z885⟩,⟨Z1572,(R Z5299 u114 114),Z1572,Z1572⟩,⟨(R u109 Z2379 109),Z6474,(R u109 Z2379 109),(R u109 Z2379 109)⟩,⟨Z3376,Z7514,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z175,Z3684,(R Z7822 u64 64),Z175⟩,⟨Z1125,(R (R Z4782 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5570 u112 112),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2741 117),(R Z6880 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z4883 u14 14) u78 78) u112 112) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2056,(R Z5859 u114 114),Z2056,Z2056⟩,⟨Z2909,(R Z7166 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u109 Z644 109),Z4174,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1484,(R Z5101 u91 91),Z1484,Z1484⟩,⟨(R u111 Z2216 111),Z6242,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3183,(R Z7430 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z966,Z4574,Z966,Z966⟩,⟨(R (R u32 Z1628 32) u64 64),Z5339,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2465,Z6518,Z2465,Z2465⟩,⟨Z3425,Z7619,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,Z7692,(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z4702,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1749,(R Z5429 u91 91),Z1749,Z1749⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R Z254 u14 14),Z3760,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1161,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1161,Z1161⟩,⟨Z1954,(R Z5691 u112 112),Z1954,Z1954⟩,⟨(R u117 Z2782 117),Z6953,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z476,(R (R (R Z3991 u14 14) u78 78) u91 91),Z476,Z476⟩,⟨Z1329,Z4936,Z1329,Z1329⟩,⟨(R u121 Z2125 121),(R Z6026 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z7247 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 Z741 111),Z4258,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1531,Z5188,Z1531,Z1531⟩,⟨Z2253,Z6358,Z2253,Z2253⟩,⟨(R u111 Z3245 111),(R Z7457 u16 16),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3577,Z7723,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4747 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,(R Z5476 u91 91),Z1815,Z1815⟩,⟨Z2669,Z6694,Z2669,Z2669⟩⟩,⟨⟨Z307,Z3823,Z307,Z307⟩,⟨Z1182,(R (R Z4840 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1976,Z5746,Z1976,Z1976⟩,⟨(R u117 Z2833 117),(R Z7030 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4025 u14 14) u78 78) u114 114),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1366,(R Z4995 u112 112),Z1366,Z1366⟩,⟨Z2161,(R Z6098 u64 64),Z2161,Z2161⟩,⟨Z2999,(R Z7302 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4334 u91 91),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1560 32),Z5254,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6422,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3337,(R (R Z7482 u16 16) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3641,(R Z7765 u64 64),(R u68 Z163 68)⟩,⟨Z1110,(R (R Z4767 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u68 Z1853 68),(R Z5535 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z6800,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3861,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1230 u96 96),(R (R (R Z4861 u14 14) u78 78) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2021 111),(R Z5798 u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2895,Z7118,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z589 68),Z4122,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,(R Z5066 u112 112),Z1447,Z1447⟩,⟨Z2184,Z6182,Z2184,Z2184⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7410 u16 16) u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z895,(R Z4486 u112 112),Z895,Z895⟩,⟨Z1595,(R Z5316 u91 91),Z1595,Z1595⟩,⟨(R (R Z2400 u78 78) u112 112),Z6493,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3385,(R Z7530 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3691,(R Z7839 u64 64),(R u65 Z202 65)⟩,⟨Z1129,(R (R Z4787 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u117 Z1913 117),Z5586,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),Z6908,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z4888 u14 14) u78 78) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2068,Z5958,Z2068,Z2068⟩,⟨(R u57 Z2918 57),Z7183,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z716,Z4190,Z716,Z716⟩,⟨(R Z1495 u125 125),Z5128,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2224,(R Z6294 u16 16),Z2224,Z2224⟩,⟨Z3200,(R Z7435 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z970,Z4586,Z970,Z970⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5358,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z6531 u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3443,Z7641,Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39107 ok39107)
