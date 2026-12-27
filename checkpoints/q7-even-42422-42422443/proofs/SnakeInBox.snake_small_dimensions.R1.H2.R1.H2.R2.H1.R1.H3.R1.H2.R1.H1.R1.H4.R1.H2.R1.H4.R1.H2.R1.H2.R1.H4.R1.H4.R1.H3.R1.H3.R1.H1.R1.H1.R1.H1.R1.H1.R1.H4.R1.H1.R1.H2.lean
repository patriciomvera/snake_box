import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 118757322850326) (lf 90117)) (node (lf 8412526040113757855876) (lf 9060679756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97322144410151951708749891) (lf 9372080995515052818484) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076771388835266596) (lf 124804636852246) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1006739467) (lf 3342673) (lf 103365233573926) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 102265185058846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695947) (lf 8412643141396086767674) (lf 1695947) (lf 1695947)) (node (lf 811051) (lf 7010429357724455305228) (lf 811051) (lf 811051))) (node (node (lf 1237139) (lf 3375485) (lf 127555966140476) (lf 1237139)) (node (lf 132503030849681) (lf 126455380754476) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 131956697071716) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 6789077437138304417806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6241296397) (lf 9060319286) (lf 6241296397) (lf 6241296397)) (node (lf 11511025036863824265240) (lf 9371873826633658515502) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123159866572952) (lf 117655797940308) (lf 123159866572952) (lf 123159866572952)) (node (lf 13872496542763149099064) (lf 91269397528596) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335435) (lf 3440941) (lf 7969822190140798730272) (lf 1335435)) (node (lf 2751782949) (lf 1026938369496236039) (lf 2751782949) (lf 2751782949)) (node (lf 109964384813188) (lf 983094) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118798918) (lf 11140882470) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 774698310208405636) (lf 3277151) (lf 7969930285327948841008) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 927828389892030494) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 1026922977675739194) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389533805) (lf 7674566187574735667212) (lf 8389533805) (lf 8389533805))) (node (node (lf 84022336846697872777953286) (lf 8926461959) (lf 118760409858116) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 8855464070661142249516) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 1026933971449659468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 747675609777618958) (lf 679987) (lf 679987))) (node (node (lf 52231030431759) (lf 12483338298) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685107379) (lf 927840484519755828) (lf 12685107379) (lf 12685107379)) (node (lf 16913268957) (lf 9298194958719975735382) (lf 16913268957) (lf 16913268957)) (node (lf 1139544861982818492) (lf 855765299369590804) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 188423) (lf 3424567) (lf 8560172043696106668064) (lf 188423)) (node (lf 15637749925) (lf 138547391594616) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 1026938369496236086) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 1022435875822960708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 7674737348549831868472) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 86869472346142) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 17046683724) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 7231970430594467725324) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 1080958476085460997) (lf 14764720220) (lf 2214797333)) (node (lf 103916265447589) (lf 102266258800686) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1080987063388209228) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131093) (lf 103363622961166) (lf 8121131093) (lf 8121131093))) (node (node (lf 123705863954585) (lf 13825531982) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399665325) (lf 131953475846196) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690018385) (lf 1022395190134030348) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293443) (lf 120956211920916) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605869320014184452) (lf 3359043) (lf 6789149506826970382372) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 783713204634501150) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 117660227125306) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388457) (lf 1859678) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456911) (lf 3457393) (lf 7969876248729490063420) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 7600842279266732589100) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 16912449620) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 8117504218126684389388) (lf 16040911055) (lf 16040911055))) (node (node (lf 7969822190145161576596) (lf 98964972666932) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772796967) (lf 138550143057966) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 8855401038958056620110) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 675621314274443284) (lf 8121147447) (lf 8121147447))) (node (node (lf 8338730055520019054755) (lf 1089656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638307647519) (lf 1080962874132299828) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013430876934635680) (lf 9530269710) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211535) (lf 7305739397988488773654) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 6789149504627947126816) (lf 548871)) (node (lf 56628540203047) (lf 113257751363591) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 963872580610506806) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 1022420480244023328) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476770955) (lf 3473749) (lf 118758396592166) (lf 11476770955)) (node (lf 103915728511147) (lf 837756400163045406) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 9371873833230728282170) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941731) (lf 8117234002149041668108) (lf 1941731) (lf 1941731))) (node (node (lf 1728659) (lf 3473789) (lf 108864402407486) (lf 1728659)) (node (lf 1080961229026328744) (lf 139649520484396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134467) (lf 131956831289446) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 6125039686479826386958) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1279072875734892556) (lf 8926167094) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 12416614552) (lf 8855401021365870575662) (lf 12416614552) (lf 12416614552)) (node (lf 1810525) (lf 1035953265466703956) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 7010591491709087449108) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3522863) (lf 7010609512704666730528) (lf 1597603)) (node (lf 3288670245) (lf 117656804851798) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 8053686326) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 15235153968) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1171471) (lf 3408225) (lf 118759067680816) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1080950779504328734) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 9372026955618059157562) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 87970325725196) (lf 7315693645) (lf 7315693645))) (node (node (lf 118207768879251) (lf 10604306462) (lf 114362497499206) (lf 118207768879251)) (node (lf 31339638579237) (lf 810743596075876398) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1135020364117164108) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 792711606051405838) (lf 2007251) (lf 2007251))) (node (node (lf 12819112095) (lf 927843786745823290) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221098) (lf 102266661453876) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701903) (lf 8486529217773582450784) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902529086) (lf 107762072190996) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1237127) (lf 3211577) (lf 108862389141536) (lf 1237127)) (node (lf 1400875) (lf 774706002963824670) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 1144037459110920246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 15235334214) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 3228009) (lf 7969930289725995352120) (lf 1140973581)) (node (lf 97318524477583) (lf 8855446048566051340318) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 125358150811726) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 846753702068322316) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 837765197128482862) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025301) (lf 8264979110216524578862) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 125352379449420) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 108861181181966) (lf 8389566517) (lf 8389566517))) (node (node (lf 123156108132504) (lf 14362001415) (lf 123156108132504) (lf 123156108132504)) (node (lf 103916332548268) (lf 98961684267060) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332555800609) (lf 1022407284762116108) (lf 53332555800609) (lf 53332555800609)) (node (lf 3514795) (lf 6936696430122569564182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3211591) (lf 7231952429390097743908) (lf 1646727)) (node (lf 12550758563) (lf 8486313008707584557086) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 131953878499386) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 6493893502061884063756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940557) (lf 3424627) (lf 7969885255928744820796) (lf 14026940557)) (node (lf 26941189365777) (lf 810742496564248620) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353743) (lf 126458199326806) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 8560262104693537964044) (lf 16040714415) (lf 16040714415))) (node (node (lf 1302667) (lf 1035926879268028468) (lf 1302667) (lf 1302667)) (node (lf 34638307680279) (lf 963865983540887598) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865689) (lf 8855446074954330406990) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 6936696429023057936404) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911243935) (lf 963869284357554228) (lf 105015911243935) (lf 105015911243935)) (node (lf 1013430876934635680) (lf 1022407285298987028) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178773) (lf 101165136543766) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 7010555469509138186272) (lf 286739)) (node (lf 127005338443943) (lf 125351037140999) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 622646) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 1044959918857977888) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624270987) (lf 3473751) (lf 7231952435987167510576) (lf 13624270987)) (node (lf 97318390243469) (lf 117658348077086) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1144016568389894202) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 5903633720499123699724) (lf 1958091) (lf 1958091))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 990896377935134782) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 927836086876094508) (lf 1466419) (lf 1466419)) (node (lf 51133264076883) (lf 16107110512) (lf 51133264076883) (lf 51133264076883)) (node (lf 974965) (lf 7674566188674247294990) (lf 974965) (lf 974965))) (node (node (lf 34636831121431) (lf 126452763508790) (lf 34636831121431) (lf 34636831121431)) (node (lf 1531963) (lf 9371954891426951331886) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 126451891093588) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050138345532) (lf 7010609506107596963860) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 172037) (lf 3260721) (lf 103364830920736) (lf 172037)) (node (lf 7046832169) (lf 125352379449351) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 963883575726948406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 972878682836893752) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 7010609525898806263864) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 8412643126002923978782) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 688204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 91268860657676) (lf 7315497005) (lf 7315497005))) (node (node (lf 963853893275631750) (lf 1026907585519583262) (lf 8560262142076933308496) (lf 963853893275631750)) (node (lf 33538661720085) (lf 11677384750) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 131948912214092) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 7305739393590442262542) (lf 2023603) (lf 2023603))) (node (node (lf 12819095703) (lf 1026922978548154426) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860085) (lf 9371783757939645825076) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232641437727) (lf 1135030259722158176) (lf 52232641437727) (lf 52232641437727)) (node (lf 140204310388927) (lf 8117504222524730900500) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 204807) (lf 3359035) (lf 114359947362336) (lf 204807)) (node (lf 3020251147) (lf 8855211861385427648542) (lf 3020251147) (lf 3020251147)) (node (lf 5436416071) (lf 131949449314358) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 118755510960216) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731789) (lf 3441003) (lf 972878680890736696) (lf 2214731789)) (node (lf 105015105904783) (lf 1026907584512950302) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 138552290541646) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 855760901323079692) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393367) (lf 963865983540641799) (lf 12416393367) (lf 12416393367)) (node (lf 134702322458773) (lf 113261375242286) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 131949449314380) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549861) (lf 990869989656068110) (lf 16980549861) (lf 16980549861))) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 1135006070465986612) (lf 138551150149804) (lf 138551150149804)) (node (lf 12986944728738600517664) (lf 1022421578413490188) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211529) (lf 720658410059857942) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3440973) (lf 114360215797796) (lf 1646725)) (node (lf 33538124898341) (lf 10603642910) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564335817) (lf 927843783054819386) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 639588119208902668) (lf 893027) (lf 893027))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 936852082894962748) (lf 7674638256168252850316)) (node (lf 62125695672337) (lf 102266124582956) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 139652339056726) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 120955675049996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 102265185779850) (lf 98964099989511) (lf 102265185779850) (lf 102265185779850)) (node (lf 93696104703966975552176150) (lf 1080959575597350958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103972048137830297584074776) (lf 1026933972792016974) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783959) (lf 8117288049742616723476) (lf 17114783959) (lf 17114783959))) (node (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015844126878) (lf 1026919679140855860) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 1022424877485293588) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 103364159832086) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 96767761055776) (lf 1204359)) (node (lf 1035920284480454790) (lf 9060679764) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 15033172022) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 1022431475628900388) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3020005387) (lf 3277145) (lf 855780692532379696) (lf 3020005387)) (node (lf 103915460010125) (lf 131951999451166) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 9298122885732774887482) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1663147) (lf 6789122472035066576908) (lf 1663147) (lf 1663147))) (node (node (lf 98966046916740) (lf 3506559) (lf 7969930296323065118788) (lf 98966046916740)) (node (lf 3959840803) (lf 1144008871808499756) (lf 3959840803) (lf 3959840803)) (node (lf 51133264076869) (lf 17046683768) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 87970459942926) (lf 974931) (lf 974931))) (node (node (lf 52231030448159) (lf 9060679734) (lf 52231030448159) (lf 52231030448159)) (node (lf 11585104751533025091626) (lf 9372026949020989390894) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241820749) (lf 8855464093750886432854) (lf 6241820749) (lf 6241820749)) (node (lf 139104597410012) (lf 846758100114833428) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1220741) (lf 3424565) (lf 855771896439357472) (lf 1220741)) (node (lf 12416524455) (lf 126451891093509) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1144027563506122806) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 103360737558588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198713999) (lf 3457381) (lf 103366441533496) (lf 113811198713999)) (node (lf 61026184060943) (lf 1008893184392724510) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858300559) (lf 15435874380) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 6936804511016068513804) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 127557308317776) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 1008901980485500974) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 1080981565829988428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1108019663920054450) (lf 101164599672846) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6509830175) (lf 1135009369605242938) (lf 6509830175) (lf 6509830175)) (node (lf 4094074925) (lf 117659824472116) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1080990362460094566) (lf 1843297) (lf 1843297)) (node (lf 17114710206) (lf 972858889681436692) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 204817) (lf 3506491) (lf 8560280130087163756576) (lf 204817)) (node (lf 90067113590792198824411146) (lf 95668115193886) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973286981) (lf 139646433427510) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 120952923603036) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436088337) (lf 3285391) (lf 127555697705016) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 9298239963929923944478) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523155985) (lf 15301640276) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114734831) (lf 107761535320076) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877013) (lf 12080021509) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 125356003328046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1080977167783460942) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 5903633724897170210836) (lf 2023543) (lf 2023543))) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 927840487338524724) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961569) (lf 1044959917515800588) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 91269531746326) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384601) (lf 3457359) (lf 96768163708966) (lf 1384601)) (node (lf 33538393350157) (lf 1026907583170396190) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 102262635069498) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 6051198665889813790732) (lf 909411) (lf 909411))) (node (node (lf 10134659219) (lf 3449251) (lf 118759872987196) (lf 10134659219)) (node (lf 97318524526761) (lf 11543412780) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670224) (lf 15033368672) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074417) (lf 7010429358823966933006) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4093911053) (lf 1089590) (lf 4093911053) (lf 4093911053)) (node (lf 66524279136309) (lf 927837186387722286) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 1144027563506466894) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 6493992585651732906004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229502117) (lf 9060384844) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650795946142) (lf 9298194940028278063156) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876069) (lf 1022425977131155478) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 107762206408726) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 120956346138646) (lf 155653)) (node (lf 1368103) (lf 113258758045774) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 12482723894) (lf 13356277955) (lf 13356277955)) (node (lf 134706081112293) (lf 1022408385615937568) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 2885787659) (lf 3375445) (lf 104464745218086) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 7896044219945569435678) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 8855364999165921312826) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 7231790286609372577804) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 3391869) (lf 8117450202418946539582) (lf 12013723795)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933443) (lf 15301804132) (lf 5704933443) (lf 5704933443)) (node (lf 132506789224625) (lf 6936651389728249266190) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6241624085) (lf 113258623778870) (lf 6241624085) (lf 6241624085)) (node (lf 94300641405253634983526424) (lf 1080959575597416494) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810643) (lf 1135024762163740756) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 6936768486617095995412) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3457325) (lf 828750298675085344) (lf 1597579)) (node (lf 3288670247) (lf 1026938371845161046) (lf 3288670247) (lf 3288670247)) (node (lf 1026930679425286276) (lf 16912449590) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 15235072038) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 79174300680324) (lf 3318163) (lf 936845485825196080) (lf 79174300680324)) (node (lf 8707655931444491223180) (lf 86867056361502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 9371972912422530613306) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 8117288045344570212364) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517438318590189256710) (lf 86870478733342) (lf 120959433146436) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 1035922480349102124) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632852) (lf 1035941170838618188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 91268994875406) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10551960982613844549646) (lf 12482723847) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12685107371) (lf 98961684086836) (lf 12685107371) (lf 12685107371)) (node (lf 53332690001999) (lf 1080981566367072342) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089087) (lf 8560145015501272629268) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3473719) (lf 107762877497376) (lf 319495)) (node (lf 12416589993) (lf 139646903238776) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 1080981565829988406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243913) (lf 15235317828) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600842271574581174406) (lf 3457383) (lf 7969885253729721565240) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 1134993975838146590) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 13825114190) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 7674692288364302270476) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 1080958477495304236) (lf 127558113624156) (lf 3825410069)) (node (lf 103916265447573) (lf 7600896323561772761134) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1144037459110920268) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 855762000834707470) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863954577) (lf 1089620) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100906021045) (lf 12080578612) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690018337) (lf 1022398488668962828) (lf 53332690018337) (lf 53332690018337)) (node (lf 3416479) (lf 9932881940) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3227973) (lf 6789194542823244169252) (lf 1187975)) (node (lf 11745452195) (lf 810734797969588254) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 123157785346106) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 15571116136) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14026940559) (lf 3482023) (lf 8117450201319434911804) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 7895990184446622285868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 17046683732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 936825694615896076) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550660243) (lf 98961684070407) (lf 12550660243) (lf 12550660243)) (node (lf 34638441930791) (lf 139649654702126) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 963883578008715342) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 82473304375316) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351717) (lf 983047) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 98964100251700) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709823844512) (lf 15234875406) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244303) (lf 7969822184643240591382) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 8560036935707285307424) (lf 155659)) (node (lf 88858040197222780681601030) (lf 113258758340686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 1008908577555300406) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 1022421579755667488) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624254603) (lf 3490133) (lf 120957419880486) (lf 13624254603)) (node (lf 103915460059301) (lf 10603823134) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 963872580610719802) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 666609716973174796) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 3506557) (lf 114361960628286) (lf 1220629)) (node (lf 1080961229026328720) (lf 1026915279751970860) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 15436021862) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 6493974567954688507918) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1279072875734794252) (lf 117653515976709) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 101716906541208) (lf 963865985822670894) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555767885) (lf 1080989262411497556) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020088513050675347548) (lf 7231952420594004721684) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7674692299359418548256) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1026943867054456839) (lf 3825541157) (lf 3825541157)) (node (lf 56630151028807) (lf 138546787221558) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 1022420481854636088) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 43433863667727) (lf 3440993) (lf 120958090969136) (lf 43433863667727)) (node (lf 1433647) (lf 86869472280606) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 1135009369001230394) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 6789140486433576091660) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171548823) (lf 86870478913566) (lf 118760544075846) (lf 118208171548823)) (node (lf 33538930286629) (lf 8855247898978539700270) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 117653516222540) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007219) (lf 96766553096206) (lf 2007219) (lf 2007219))) (node (node (lf 88521357582479) (lf 927843786880041018) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548349) (lf 837768491838160948) (lf 1548349) (lf 1548349)) (node (lf 53332689936415) (lf 8855464099248444571744) (lf 53332689936415) (lf 53332689936415)) (node (lf 14093884496544902398014) (lf 8117459186528457113620) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1368199) (lf 3227961) (lf 8117504229121800667168) (lf 1368199)) (node (lf 3154485291) (lf 7895981169550786134046) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489704943750) (lf 1080989262411497526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 15235416144) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 3342697) (lf 936849883871707192) (lf 2214731791)) (node (lf 131403519221927) (lf 9371954882630858309662) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656526) (lf 126457662455886) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735143) (lf 103363488743436) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 11678031918) (lf 5973155865) (lf 5973155865)) (node (lf 103915996881045) (lf 8486340039101441851438) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 1080990361923141708) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564565) (lf 114358739402766) (lf 7852564565) (lf 7852564565))) (node (node (lf 123156108132496) (lf 14362402902) (lf 123156108132496) (lf 123156108132496)) (node (lf 138551150198964) (lf 963869282075770932) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555735073) (lf 1022408384273760268) (lf 53332555735073) (lf 53332555735073)) (node (lf 3547567) (lf 7674566193072293806102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3227975) (lf 101166076067876) (lf 1187973)) (node (lf 12550758539) (lf 8855247890182446678046) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 12483231802) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110232232) (lf 7010402336126691033100) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879587985) (lf 3473779) (lf 891816086621175868) (lf 11879587985)) (node (lf 62125695688749) (lf 8412526040109193527340) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573265) (lf 131955757547606) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 118756651761676) (lf 1974385) (lf 1974385))) (node (node (lf 1532063) (lf 1080962874132037637) (lf 1532063) (lf 1532063)) (node (lf 34638307581975) (lf 1008901980485681198) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1008919574282502222) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798647) (lf 7010483405318030360596) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274414891845003001860) (lf 16912449543) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 9298122882434240004148) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 1022418280415428628) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 7305757412386998288406) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 7674638256163890004000) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 126452763508820) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042054213) (lf 13825065014) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 15235022880) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1400971) (lf 3178841) (lf 8560118009296671146032) (lf 1400971)) (node (lf 130304007577765) (lf 123155906297886) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 8412679170193105797178) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 7010438364923710062604) (lf 1958059) (lf 1958059))) (node (node (lf 810731505810817156) (lf 3408255) (lf 120959030493246) (lf 810731505810817156)) (node (lf 3691421747) (lf 7896134299634698403884) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 138554572243056) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 7969714093854136991758) (lf 958563) (lf 958563))) (node (node (lf 52229017165847) (lf 131950321729590) (lf 52229017165847) (lf 52229017165847)) (node (lf 34638576115755) (lf 8855464071760653877294) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 131949449314388) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 7231970434992514236436) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 303109) (lf 3309873) (lf 7231979448788838760480) (lf 303109)) (node (lf 7046897705) (lf 1144039658604183652) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 1008919572671742006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 12348842040) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590043142) (lf 3375461) (lf 7231970454783723536440) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 8855364983772758523934) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 14362001484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 6936768482219049484300) (lf 16175177957) (lf 16175177957))) (node (node (lf 963857191877664902) (lf 1035914784774340638) (lf 118761215164496) (lf 963857191877664902)) (node (lf 93091568025198314593337380) (lf 95662612332590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 8053751884) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 7674674275065304383502) (lf 1859795) (lf 1859795))) (node (node (lf 12819095695) (lf 1080966174076698682) (lf 12819095695) (lf 12819095695)) (node (lf 4094124077) (lf 12080218164) (lf 4094124077) (lf 4094124077)) (node (lf 69825364418591) (lf 9298194966416557129828) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114775790) (lf 936830092662407188) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 335879) (lf 3391803) (lf 972865486751203360) (lf 335879)) (node (lf 3959808043) (lf 774706005379743774) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 1135039055815114806) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 1044959922616074328) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473613) (lf 3457387) (lf 118759604551736) (lf 3288473613)) (node (lf 105015105872015) (lf 8855473070163815612446) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523156041) (lf 139651802185806) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735087) (lf 8560145011103226118156) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877015) (lf 963865986829303854) (lf 14563877015) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 11677630510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 1144046255204073548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 120955809267726) (lf 16980549813) (lf 16980549813))) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 1144013269854945332) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 1022425976460066828) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227913) (lf 87970996813846) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253521) (lf 3457357) (lf 11006623780) (lf 1253521)) (node (lf 24741897609229) (lf 86866519310366) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638077641) (lf 963872580610654266) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 78074720927756) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 3375481) (lf 114361826410556) (lf 1204243)) (node (lf 11215841098488869093392) (lf 7600896322462261133356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069898670280) (lf 125359358771296) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510992432) (lf 9396011020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214764557) (lf 1135006071070359604) (lf 2214764557) (lf 2214764557)) (node (lf 93696104730988573316399126) (lf 95665565302830) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 1080977168320561230) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 720657310548230164) (lf 16577781975) (lf 16577781975))) (node (node (lf 125906229436579) (lf 17046683655) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 9371972909123995729972) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 1022431474555158548) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 7969849206241004863510) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 6936804522011184791584) (lf 1335431)) (node (lf 1035923583082487942) (lf 138547391594580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681115941660810297348) (lf 15301640246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 1022435873675477028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5167521805) (lf 3293529) (lf 104465416306736) (lf 5167521805)) (node (lf 130304812884133) (lf 10604183582) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 9371954898024021098554) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1071986468854513834) (lf 6936696424625011425292) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 98966248267908) (lf 3539327) (lf 8560226106682844512324) (lf 98966248267908)) (node (lf 3959840787) (lf 8412679162496524402732) (lf 3959840787) (lf 3959840787)) (node (lf 51133264076821) (lf 139654889193596) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 90169483231246) (lf 974899) (lf 974899))) (node (node (lf 34636696838159) (lf 138547391594550) (lf 34636696838159) (lf 34636696838159)) (node (lf 11585104750433446281258) (lf 1135002771931463726) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8389369941) (lf 1026938370838528086) (lf 8389369941) (lf 8389369941)) (node (lf 139104597409980) (lf 103364025614356) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1351813) (lf 3473717) (lf 8560145022098342395936) (lf 1351813)) (node (lf 15637749927) (lf 126451891093511) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 117653516222518) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 12617277500) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 3506533) (lf 855785090578890808) (lf 113811198828687)) (node (lf 34637770711055) (lf 1026907583170641950) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 16107044940) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676909) (lf 7231952416195958210572) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 11543814188) (lf 120960775323736) (lf 2214797335)) (node (lf 103916265447603) (lf 1080959575597170734) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511405016791359471638) (lf 117655797940300) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 7010609502809062080526) (lf 2007157) (lf 2007157))) (node (node (lf 6509830169) (lf 1089612) (lf 6509830169) (lf 6509830169)) (node (lf 68723570810925) (lf 123157382692916) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051161) (lf 9298240003512342544486) (lf 53332690051161) (lf 53332690051161)) (node (lf 140204243271870) (lf 118757188632596) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 335889) (lf 3522875) (lf 120957017227296) (lf 335889)) (node (lf 11745468587) (lf 8264925058224903012382) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 12482871354) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 14764761180) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219409) (lf 3375473) (lf 7674701321951836094524) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1134993975838441502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 15435874388) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 8117459182130410602508) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416458905) (lf 12080685108) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 126455514972206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 113257751412814) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523817079) (lf 6789077440436839301140) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013838499) (lf 16107217008) (lf 12013838499) (lf 12013838499)) (node (lf 34638576082975) (lf 9298086853637220974644) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890896033) (lf 15234859020) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195149) (lf 96767089967126) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646745) (lf 3178833) (lf 7231952430489609371686) (lf 1646745)) (node (lf 33538124849165) (lf 1035914782559354910) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996995) (lf 1144016568389828666) (lf 5167996995) (lf 5167996995)) (node (lf 909387) (lf 6493920523659648335884) (lf 909387) (lf 909387))) (node (node (lf 1220755) (lf 3473785) (lf 990895278423507004) (lf 1220755)) (node (lf 97318524526737) (lf 117659287601196) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855446076609906933904) (lf 138553498501216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 8117234003248553295886) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6241394701) (lf 442375) (lf 6241394701) (lf 6241394701)) (node (lf 66524279136297) (lf 8265069182209072152622) (lf 66524279136297) (lf 66524279136297)) (node (lf 123159866687640) (lf 1026938369496236116) (lf 123159866687640) (lf 123159866687640)) (node (lf 13872496543863466164280) (lf 7010501419716539875348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6641602578041397330052) (lf 125353251864652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196232862) (lf 1080962874669400116) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 1022431474689376278) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 108861718052886) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 10067099670) (lf 155655)) (node (lf 56628003282983) (lf 963883579015348302) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713411) (lf 927843783054671926) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1022413883174158368) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9597722763) (lf 3391829) (lf 108862791794726) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 8412553054010376405022) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663171) (lf 927843785873408058) (lf 1663171) (lf 1663171)) (node (lf 109412288176133264657432618) (lf 7305577262904345001996) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 3416479) (lf 882809986878046270) (lf 14161207443)) (node (lf 132503030833297) (lf 11543707692) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933395) (lf 138553766936676) (lf 5704933395) (lf 5704933395)) (node (lf 1085498367919587536) (lf 7969669057857863204878) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6241624077) (lf 113254932594695) (lf 6241624077) (lf 6241624077)) (node (lf 101716906541208) (lf 1144009971320127534) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810635) (lf 1080987063388209236) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 96766955749396) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3408175) (lf 8560118000500578123808) (lf 1335443)) (node (lf 3825541159) (lf 1035945571099918422) (lf 3825541159) (lf 3825541159)) (node (lf 125357547602052) (lf 17046683702) (lf 125357547602052) (lf 125357547602052)) (node (lf 108203214782563297027211302) (lf 11141079078) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 94567463469188) (lf 3342687) (lf 114361021104176) (lf 94567463469188)) (node (lf 8707709976289488486540) (lf 963857187447865374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139655) (lf 1080966173204283450) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194605) (lf 720652912501719052) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 10603446277) (lf 13154107460) (lf 84023517546404981246148614)) (node (lf 837768498751226002) (lf 1080958476622889004) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974726246480931749908) (lf 1080977167783411788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023669) (lf 7010555459613533536270) (lf 2023669) (lf 2023669))) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (node (lf 12819325107) (lf 963869282075590708) (lf 12819325107) (lf 12819325107)) (node (lf 69825498701911) (lf 9372026971011221946454) (lf 69825498701911) (lf 69825498701911)) (node (lf 69826975096895) (lf 104463537258516) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 581639) (lf 3522871) (lf 8117459193125526880288) (lf 581639)) (node (lf 15637815465) (lf 139646433427463) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 117655797940278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 1022435875957178438) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574514024582) (lf 3539303) (lf 891813887597920312) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 8412679154799943008286) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 117661569302606) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523751535) (lf 7969840193544191967244) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 1080958476085460999) (lf 15570108510) (lf 5972893717)) (node (lf 101716973625493) (lf 837765193840148526) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1035953265466703948) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 104463134605326) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521290481808) (lf 1106004) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100906021037) (lf 138550545711156) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332689952801) (lf 1022399588180606988) (lf 53332689952801) (lf 53332689952801)) (node (lf 3449251) (lf 127553281785876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253511) (lf 3260741) (lf 96768029491236) (lf 1253511)) (node (lf 12550791339) (lf 98966650126366) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 125356808634426) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461608) (lf 5460875833932270125068) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10805715085) (lf 3359091) (lf 882808887366418492) (lf 10805715085)) (node (lf 1450033) (lf 98967589650476) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 123159664394326) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 114358605185036) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302675) (lf 963869285229969460) (lf 1302675) (lf 1302675)) (node (lf 34638441930775) (lf 927837185985052718) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 9298122896727891165262) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800663) (lf 6493974571253223391252) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 1106040) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672799) (lf 1135006070466052148) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709823778976) (lf 9530466318) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260687) (lf 828744801116946454) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 91270202834976) (lf 286731)) (node (lf 88859811084653856798556166) (lf 117656670355540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 1026922976333217846) (lf 14161633475) (lf 14161633475)) (node (lf 134706081079461) (lf 1022425977802244128) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1171595) (lf 3408215) (lf 11140841510) (lf 1171595)) (node (lf 103915460059277) (lf 113260301500446) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 1008908577555513402) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 8559955859918876213260) (lf 1941675) (lf 1941675))) (node (node (lf 5704458261) (lf 3539325) (lf 972881979425620030) (lf 5704458261)) (node (lf 1080961229026295952) (lf 1080958476085723180) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728707) (lf 138553901154406) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 6789122473134578204686) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302559) (lf 117656670355510) (lf 1302559) (lf 1302559)) (node (lf 12416516248) (lf 9371909855430677545006) (lf 12416516248) (lf 12416516248)) (node (lf 68725987057749) (lf 125352379449428) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050675347516) (lf 8117396136133673811988) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3211569) (lf 8117414157129253093408) (lf 1089541)) (node (lf 7046766629) (lf 1035953267547095140) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 139646433067062) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 882806688678707256) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81604190059559036492267526) (lf 3473761) (lf 11811930160) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 1134993975838081054) (lf 26941189349415) (lf 26941189349415)) (node (lf 43435743043599) (lf 1144016568390189114) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 6936714439023520940044) (lf 8389501005) (lf 8389501005))) (node (node (lf 118208171532435) (lf 927828393717252126) (lf 13288325190) (lf 118208171532435)) (node (lf 33538930286613) (lf 9297969756748374245422) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587159) (lf 125351037141068) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023651) (lf 6936804512115580141582) (lf 2023651) (lf 2023651))) (node (node (lf 105014166282383) (lf 102263507550266) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 7600896326860307644468) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 8855473106447699329120) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544365527102) (lf 891794096388620308) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1630343) (lf 3277113) (lf 936836689732173856) (lf 1630343)) (node (lf 3020251171) (lf 8412490003615593103390) (lf 3020251171) (lf 3020251171)) (node (lf 1646665) (lf 1144039658134208566) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 118753900347480) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 3359083) (lf 8560226100085774745656) (lf 3288473615)) (node (lf 105015240155279) (lf 8486529181489698734110) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416623758) (lf 131955220676686) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449927759) (lf 7969849200743446724620) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893333) (lf 11678048302) (lf 10268893333) (lf 10268893333)) (node (lf 134702859460773) (lf 837765196256067630) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270019068102) (lf 126451891093580) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852564533) (lf 972855591146553358) (lf 7852564533) (lf 7852564533))) (node (node (lf 1008894837821472912) (lf 15033475168) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 138551150198956) (lf 1035926877187440692) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332287299617) (lf 1022413881831981068) (lf 53332287299617) (lf 53332287299617)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3260743) (lf 7010609514903689986084) (lf 1253509)) (node (lf 6862972516324592599178) (lf 9297969747952281223198) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 138550948364346) (lf 14564270277) (lf 14564270277)) (node (lf 1080992018976014504) (lf 7674485122781442850828) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14027071633) (lf 3506547) (lf 108864268189756) (lf 14027071633)) (node (lf 62125695688745) (lf 8855247897879028072492) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595473) (lf 14362280022) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722499121) (lf 990868890144440332) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1532051) (lf 1080962875541815348) (lf 1532051) (lf 1532051)) (node (lf 93696104730989123407855654) (lf 1026916379263598638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 9298167932724164952142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986667575) (lf 7305631310497920057364) (lf 7986667575) (lf 7986667575))) (node (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551866527) (lf 8486529193584326639668) (lf 140200551866527) (lf 140200551866527)) (node (lf 843875) (lf 1022420479438716948) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 7969840199041750106134) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 7969786161343779700768) (lf 1335429)) (node (lf 783718705347707014) (lf 131950321729620) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55531042086981) (lf 688182) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 1022418281489170468) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1663115) (lf 3211609) (lf 101166881374256) (lf 1663115)) (node (lf 103915728511117) (lf 125354929586206) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 8855401027962940342330) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 82472767504396) (lf 1859787) (lf 1859787))) (node (node (lf 83572884127876) (lf 3441023) (lf 12751454270) (lf 83572884127876)) (node (lf 3959857203) (lf 963864884029325356) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 139654083887216) (lf 48933972369429) (lf 48933972369429)) (node (lf 958515) (lf 8117288046444081840142) (lf 958515) (lf 958515))) (node (node (lf 34636831121423) (lf 8926462006) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665770) (lf 9371972905825460846638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402717) (lf 1144046255204073556) (lf 8389402717) (lf 8389402717)) (node (lf 139104664395965) (lf 7969840197942238478356) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 565253) (lf 3375413) (lf 7969849211738563002400) (lf 565253)) (node (lf 11342766245) (lf 1144039658738401380) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497987) (lf 1026933971449659446) (lf 118210990497987) (lf 118210990497987)) (node (lf 8781695141208057757862) (lf 15235219512) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 96217938927759) (lf 3391845) (lf 7969840217733447778360) (lf 96217938927759)) (node (lf 61026184060967) (lf 9298086841542593069086) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 15033172044) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 8117360102938608271372) (lf 16980517101) (lf 16980517101))) (node (node (lf 963857191810515078) (lf 86870479274014) (lf 120960238452816) (lf 963857191810515078)) (node (lf 93091568025198314593337364) (lf 927837185984872494) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 139646433132620) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 828740403070435342) (lf 1859763) (lf 1859763))) (node (node (lf 855771900802154638) (lf 102263507845178) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860077) (lf 113261777895476) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364353055) (lf 9372026978707803340900) (lf 69825364353055) (lf 69825364353055)) (node (lf 140204243271870) (lf 114359142055956) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 598023) (lf 3440955) (lf 118757993938976) (lf 598023)) (node (lf 3959775267) (lf 6641611579735509680158) (lf 3959775267) (lf 3959775267)) (node (lf 7047028807) (lf 1144046255204073526) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 14496325720) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 3506539) (lf 120958627840056) (lf 5435957261)) (node (lf 131404458746023) (lf 1035914783767707678) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412365) (lf 14362001492) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 104463000387596) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805780629) (lf 1035923578652311559) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 117659421818926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 138546787582028) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443547829) (lf 9530228750) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422855203) (lf 15436128358) (lf 3422855203) (lf 3422855203)) (node (lf 34638576148527) (lf 8486430114392524308532) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944727638820388896) (lf 1022431474018287628) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260681) (lf 6936723451720333836310) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384593) (lf 3490125) (lf 6789194543922755797030) (lf 1384593)) (node (lf 33538393350181) (lf 86867056181278) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 1008908577555447866) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 5534689831825006821388) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3408249) (lf 8117540273311982485564) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 11543347244) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1008921229322158224) (lf 126458870415456) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312605488510795824) (lf 127552744914956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4093911061) (lf 102263507337270) (lf 4093911061) (lf 4093911061)) (node (lf 1515577) (lf 1135002771931103278) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 9298239990318203011150) (lf 123709622509721) (lf 123709622509721)) (node (lf 139654554501334) (lf 8560009907512451268628) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044446) (lf 8855473082258443518004) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859779) (lf 990873288526495764) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 8117423158830949711894) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 7010591498306157215776) (lf 1597575)) (node (lf 1035923583015338118) (lf 138546787287047) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943860034904068) (lf 15435874358) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 15235055652) (lf 1892455) (lf 1892455))) (node (node (lf 5167751181) (lf 3342681) (lf 107763951239216) (lf 5167751181)) (node (lf 130304812884109) (lf 138549069316126) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 8486529196882861523002) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 7010483400919983849484) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 8925921287) (lf 114362363281476) (lf 1237015)) (node (lf 12550840499) (lf 963864886311043116) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 963883575726948428) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 7010510423617259749390) (lf 811091) (lf 811091))) (node (node (lf 52228882882575) (lf 139646903238710) (lf 52228882882575) (lf 52228882882575)) (node (lf 11585104751532957909034) (lf 1144009971320422446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389369933) (lf 8855473100950141190230) (lf 8389369933) (lf 8389369933)) (node (lf 139104597278908) (lf 7969849205141493235732) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1613957) (lf 3506485) (lf 104464342564896) (lf 1613957)) (node (lf 11879653541) (lf 131949449314309) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 123151745450038) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 15235252284) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6420178585566483398790) (lf 3359079) (lf 104465953177656) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 1035914782559600670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 983116) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 101164465455116) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 11543830572) (lf 14496284760) (lf 3825410071)) (node (lf 101716973740181) (lf 95665565122606) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 1135024762163740748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389599349) (lf 7674692289463813898254) (lf 8389599349) (lf 8389599349))) (node (node (lf 6509830161) (lf 1105996) (lf 6509830161) (lf 6509830161)) (node (lf 8389107765) (lf 125356405981236) (lf 8389107765) (lf 8389107765)) (node (lf 53332690051153) (lf 1135033558257041510) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162371) (lf 990873288190951444) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3350935) (lf 10738188320) (lf 598033)) (node (lf 11611234467) (lf 8486285987109820284958) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 113262180548666) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 127558583386206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956877) (lf 3408241) (lf 855787289602146364) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 1144001175227400222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 16107044948) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 891789698342109196) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563942553) (lf 12080021511) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 131953073193006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 1144027563506171982) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 6936651393026784149524) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 16107233392) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 963869282075836468) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 1022413881966198798) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 6936804516513626652694) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646761) (lf 3244369) (lf 8560118003799113007142) (lf 1646761)) (node (lf 90671650296583557193433100) (lf 86869472100382) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996939) (lf 927843783457488954) (lf 5167996939) (lf 5167996939)) (node (lf 909355) (lf 6789068428839538032652) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 3187075) (lf 120958896275516) (lf 12013707411)) (node (lf 132503030849709) (lf 123156845821996) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898621072) (lf 139653010145376) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057856721) (lf 666610816484802574) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6241624097) (lf 1105974) (lf 6241624097) (lf 6241624097)) (node (lf 66524279136281) (lf 8412643134799017001006) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311374549144) (lf 1035945568885194836) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466033208) (lf 90169885884436) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8412490009117514285188) (lf 125353386082380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 9372026952319524274228) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 972859989528608790) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473693) (lf 114359276273686) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 286727) (lf 3244321) (lf 127553416003606) (lf 286727)) (node (lf 30239724199971) (lf 1026933971449659399) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161584323) (lf 102260219002934) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 1022418281220735008) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155211) (lf 3424597) (lf 114360350015526) (lf 1155211)) (node (lf 97318390292645) (lf 8855274911780210950174) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663115) (lf 9298086856935755857978) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 7674512144379207122956) (lf 1958125) (lf 1958125))) (node (node (lf 1466515) (lf 3441021) (lf 107764890763326) (lf 1466515)) (node (lf 797232803100295312) (lf 138550008840236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761491) (lf 139653278580836) (lf 1761491) (lf 1761491)) (node (lf 1085498367919587504) (lf 82472901722126) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279072875734892564) (lf 113258757996598) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 12416614568) (lf 8412679163596036030510) (lf 12416614568) (lf 12416614568)) (node (lf 14765670602) (lf 1144037459110920276) (lf 14765670602) (lf 14765670602)) (node (lf 1007675) (lf 6936804515414115024916) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3457327) (lf 101165807632416) (lf 1597587)) (node (lf 7046766631) (lf 117656670634070) (lf 7046766631) (lf 7046766631)) (node (lf 125357748953220) (lf 123151745384502) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407277777095) (lf 1022431476434206768) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 94567664820356) (lf 3375457) (lf 972874282844225584) (lf 94567664820356)) (node (lf 8707709974640019669132) (lf 1035914782559535134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 9298239979323086733370) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 8560009903114404757516) (lf 8389501029) (lf 8389501029))) (node (node (lf 84023517546408279848181766) (lf 10604290078) (lf 127556503011396) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 113257751363660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007267) (lf 7674638246268285353998) (lf 2007267) (lf 2007267))) (node (node (lf 10805829775) (lf 102263507484730) (lf 10805829775) (lf 10805829775)) (node (lf 12819325099) (lf 1144013269854765108) (lf 12819325099) (lf 12819325099)) (node (lf 53332690001951) (lf 1135024762164019286) (lf 53332690001951) (lf 53332690001951)) (node (lf 14093884496544902529118) (lf 8117450179329202356244) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1171591) (lf 3178809) (lf 891800693458386976) (lf 1171591)) (node (lf 15637881001) (lf 94568603549726) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 1135024762163740726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 124807858077766) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3211625) (lf 8560181064089500958776) (lf 1187857)) (node (lf 105015240155303) (lf 963857189729648670) (lf 105015240155303) (lf 105015240155303)) (node (lf 936862535504150670) (lf 123159127523406) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211023) (lf 8117414146134136815628) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 95666571755566) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025317) (lf 7896044228741662457902) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 1080989262411497548) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 107761669537806) (lf 8389566549) (lf 8389566549))) (node (node (lf 1008894837821472912) (lf 14362001413) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139100905971885) (lf 139650057355316) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555800657) (lf 1022405085738827788) (lf 53332555800657) (lf 53332555800657)) (node (lf 3482023) (lf 6789122477532624715798) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384583) (lf 3162439) (lf 7010591500505180471332) (lf 1384583)) (node (lf 11745452171) (lf 8412526032412612132894) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 126456320278586) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 5903597691702104670220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456909) (lf 3391859) (lf 107764756545596) (lf 11879456909)) (node (lf 26941189365801) (lf 7600869300864496861228) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573321) (lf 125358687682646) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718383) (lf 972854491634925580) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550660235) (lf 1026919680013271092) (lf 12550660235) (lf 12550660235)) (node (lf 31339772698647) (lf 95663149383726) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 9371909873022863589454) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800631) (lf 6789122476433113088020) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 16912449541) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216607263) (lf 8855401024664405458996) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709555343520) (lf 1022405086275698708) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293455) (lf 8560117995003019984918) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 6936768493214165762080) (lf 548875)) (node (lf 127004935774371) (lf 125353251864660) (lf 127004935774371) (lf 127004935774371)) (node (lf 8338874188302428700867) (lf 102262634922038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 1022435873407041568) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476787339) (lf 3424599) (lf 127554489745446) (lf 11476787339)) (node (lf 103915728511141) (lf 10603888670) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 102262635135034) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958115) (lf 81373255860236) (lf 1958115) (lf 1958115))) (node (node (lf 5704687637) (lf 3359103) (lf 118760007204926) (lf 5704687637)) (node (lf 1080961228892078224) (lf 94566053675052) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728659) (lf 139653412798566) (lf 1728659) (lf 1728659)) (node (lf 1085497268139327664) (lf 6936696425724523053070) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18144022421519) (lf 125353251864630) (lf 18144022421519) (lf 18144022421519)) (node (lf 101716906541208) (lf 8855446057362144362542) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321749) (lf 1080990361923141716) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675216444) (lf 101165002326036) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 106501) (lf 3244337) (lf 846764697184600096) (lf 106501)) (node (lf 3825606697) (lf 125353252028516) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 113255335444534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1022435875017654328) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370651179753903570950) (lf 3490145) (lf 127555160834096) (lf 81605370651179753903570950)) (node (lf 26941189349391) (lf 8265069173412979130398) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 13825065036) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 7010510422517748121612) (lf 8389500973) (lf 8389500973))) (node (node (lf 711652314142883974) (lf 963857190736281630) (lf 972891875030270032) (lf 711652314142883974)) (node (lf 31339638464533) (lf 9371756733043346669614) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 126450682986572) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 7010591488410552565774) (lf 2023635) (lf 2023635))) (node (node (lf 10671546511) (lf 963872583764852794) (lf 10671546511) (lf 10671546511)) (node (lf 4094124085) (lf 7896044232040197341236) (lf 4094124085) (lf 4094124085)) (node (lf 69825364418639) (lf 1080987063925211232) (lf 69825364418639) (lf 69825364418639)) (node (lf 115457101795695841518534718) (lf 108861583835156) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 139271) (lf 3309881) (lf 8560226086891635212320) (lf 139271)) (node (lf 3959791659) (lf 8486276979910565527582) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 126451891093558) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 124809066037336) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957263) (lf 3391851) (lf 114361557975096) (lf 5435957263)) (node (lf 131403519221903) (lf 8855464062964560855070) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 13825409102) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 8117423153333391573004) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780631) (lf 927837185984806919) (lf 10805780631) (lf 10805780631)) (node (lf 134702859460757) (lf 11677564974) (lf 134702859460757) (lf 134702859460757)) (node (lf 972895731106496662) (lf 1135033558256894028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852433461) (lf 118756785979406) (lf 7852433461) (lf 7852433461))) (node (node (lf 123156108083344) (lf 15033171975) (lf 123156108083344) (lf 123156108083344)) (node (lf 1135011022429913260) (lf 1080962874132234292) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12986944728738600517712) (lf 1022420478901846028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 8117288050842128351254) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3342663) (lf 103365099356196) (lf 1384581)) (node (lf 1417261) (lf 9371756724247253647390) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 139650460008506) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 8117206980551277395980) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 3539315) (lf 8117504244514963456060) (lf 14027202705)) (node (lf 62125695688721) (lf 11543167020) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353737) (lf 138552827412566) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 8560280119092047478796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1532043) (lf 1080962874132037639) (lf 1532043) (lf 1532043)) (node (lf 93696104730989123407855638) (lf 1035923578652557358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048106303450790821912) (lf 8855464089352839921742) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783975) (lf 7674566191972782178324) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551768223) (lf 8855464075059188760628) (lf 140200551768223) (lf 140200551768223)) (node (lf 811075) (lf 1022421578950361108) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 846759199626461206) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 792721501656055840) (lf 1138823)) (node (lf 8486285992611741450374) (lf 8053751815) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 14362001462) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 1022420480512458788) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1155085) (lf 3227993) (lf 103365904662576) (lf 1155085)) (node (lf 130304812916909) (lf 126454441230366) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 963872582892437562) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 6493974566855176880140) (lf 1859755) (lf 1859755))) (node (node (lf 810731505810817156) (lf 3473791) (lf 127556100358206) (lf 810731505810817156)) (node (lf 3959873587) (lf 94566053740588) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 16912449656) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 720654012013346830) (lf 974947) (lf 974947))) (node (node (lf 52229017165839) (lf 8053506055) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751533025091634) (lf 1035923579860729902) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718556749) (lf 1144052852273938516) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104127525053) (lf 8117414150532183326740) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1155205) (lf 3391797) (lf 8117423164328507850784) (lf 1155205)) (node (lf 11879653543) (lf 1080990363332509798) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 113257751363638) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076843046387410583718) (lf 1022431477239513148) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113810124972175) (lf 3424613) (lf 8117414170323392626744) (lf 113810124972175)) (node (lf 34637904994319) (lf 963857187447930910) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 15301640268) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177901) (lf 96766418878476) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 94566925910060) (lf 13959413840) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 95663149203502) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151174) (lf 1035945568885194828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 8560117990604973473806) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 102263642062906) (lf 1318945) (lf 1318945)) (node (lf 8389107771) (lf 12080283700) (lf 8389107771) (lf 8389107771)) (node (lf 12913153249393488019486) (lf 1135032458745413732) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 17114775742) (lf 8117540251321749930004) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 204805) (lf 3473723) (lf 990879885260718112) (lf 204805)) (node (lf 3959775243) (lf 783713200205316126) (lf 3959775243) (lf 3959775243)) (node (lf 5436416069) (lf 138546787582006) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205487591464) (lf 15235481688) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288604689) (lf 3539307) (lf 12348801080) (lf 3288604689)) (node (lf 131404458745999) (lf 1080950780041494558) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 15033172052) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 8117450174931155845132) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393365) (lf 98964972421172) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 123156980039726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 1144052852273938508) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 138554908639412) (lf 127552879132686) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11208532131) (lf 15435874311) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148511) (lf 8855364995867386429492) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709890961617) (lf 124803965763596) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 8560036930209727168534) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646737) (lf 3440975) (lf 8560081975002093977638) (lf 1646737)) (node (lf 26941055082509) (lf 963857187447685150) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1026922976333365306) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 5903624713299868942348) (lf 892971) (lf 892971))) (node (node (lf 3422724115) (lf 3424633) (lf 972880879913992252) (lf 3422724115)) (node (lf 11216124826914660876304) (lf 113261241024556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823360086160) (lf 131956428636256) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192074449) (lf 5903624714399380570126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6241394709) (lf 442373) (lf 6241394709) (lf 6241394709)) (node (lf 31339772813353) (lf 1144009971320061998) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687688) (lf 1135020364117508174) (lf 123159866687688) (lf 123159866687688)) (node (lf 66527500640313) (lf 87970862596116) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125906229469349) (lf 8926167116) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019321196232862) (lf 1035926878395613236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 15234924564) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 104463671476246) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 7674674284960909033504) (lf 1204363)) (node (lf 1384489) (lf 1008923973335646294) (lf 1384489) (lf 1384489)) (node (lf 125907571876035) (lf 16107044918) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 1022431475763118118) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 108863462883376) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 139648580960286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 8855464078357723643962) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 7305631306099873546252) (lf 7584194661) (lf 7584194661))) (node (node (lf 47832447049751) (lf 8926167047) (lf 8560262135479863541828) (lf 47832447049751)) (node (lf 12148170915) (lf 8486529189186280128556) (lf 12148170915) (lf 12148170915)) (node (lf 51132995510293) (lf 1008919572671742028) (lf 51132995510293) (lf 51132995510293)) (node (lf 811059) (lf 7305658328797149446158) (lf 811059) (lf 811059))) (node (node (lf 52231030431767) (lf 12482723845) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819341499) (lf 12080037940) (lf 12819341499) (lf 12819341499)) (node (lf 16980386013) (lf 1035945570093285462) (lf 16980386013) (lf 16980386013)) (node (lf 139104060407996) (lf 8117423157731438084116) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 122887) (lf 3522869) (lf 7674728328156437577760) (lf 122887)) (node (lf 12416524453) (lf 131949449314311) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 8053751862) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1022431477373730878) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600770206283894702214) (lf 3408231) (lf 107764488110136) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 1080950779504394270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 16912449612) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399366828) (lf 7010609501709550452748) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5972893719) (lf 1026915281966759980) (lf 127557845188696) (lf 5972893719)) (node (lf 103915996995749) (lf 1135002771930923054) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 1026943867054456908) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 846754801579950094) (lf 8121131109) (lf 8121131109))) (node (node (lf 10625756950164884619280) (lf 13825515598) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8389107757) (lf 126455917625396) (lf 8389107757) (lf 8389107757)) (node (lf 53332690051105) (lf 1135039055815180400) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227907) (lf 8560280123490093989908) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598057) (lf 3547567) (lf 127554087092256) (lf 598057)) (node (lf 12550774955) (lf 8855220868584682405918) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 12482936890) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388489) (lf 811102) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805715087) (lf 3441009) (lf 104466221613116) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 95669054717996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 983124) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 108861046964236) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139161) (lf 98964972601396) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930803) (lf 11677925422) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106603545) (lf 8486466157483194499150) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 7010438369321756573716) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013854883) (lf 983045) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705567) (lf 1026919677798547508) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709823844560) (lf 1022431474152505358) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162383) (lf 7010591492808599076886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7379454317793767374980) (lf 3260753) (lf 101166210285606) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 1144001175226859550) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 7896134307331279798330) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 6936642381429482881036) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 3219847) (lf 12617236540) (lf 14161191059)) (node (lf 132503030849705) (lf 125355869110316) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 126459138850916) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 81373390077966) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 4093812749) (lf 8926101558) (lf 4093812749) (lf 4093812749)) (node (lf 66524279119913) (lf 927837188803641390) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905540248) (lf 1080981565829988436) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 113643491687329514818043960) (lf 6789149498030877360148) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8412526037914533249156) (lf 131948912148487) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 1144013269855305780) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1022435872735952918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490077) (lf 972859989193064470) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p33191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470636d84e909991e3e3c1878ea2af094c8ab503b85121a6a7d1c6db09d21c2a769c6d70e0d382e3c687a9a3821ea243cc8e310f137be7d18ed302e640ea6e8d21310a1234e29f8738891b37bc6e881731c151226354874d0bd61e1c1298315072a214442b891111c622cc46985fd0d0a12342448dd4864b0c9439c52918f0e094c1ea839491730ccc41dc8b911c620ea947c03700760bf412d82a2a51b1a4c385528b904e215a474c8f909fe23a28c6d18d0e454a2636d84e90e091ed636c87b4a0c300ec01e906120fa17ec83d52878dae18ca8b6c58b22d9230646088f910ed4a1647188b8a5072a04940c3e5180549fe36586208fa723c43e98060946b139451a8060a4ab018492a81e6a4fb22dc47c8906a4f7054403f52798a8a06d293bc8930fe323f43f8525f82b6497a473c90511ce1c8a93ad27515e20ec45725275876a0eec5d4526595be0ed45a0482f80c21f4c478882f05e923fe93287f48fd723fc3f552739066228c3f3527181ea048a937c153025d49b622384cea4d713c403f484191f22102934c74d24cf23e4474c8e90e4520de4828836912f23c444b47df91fa1f7a932c8f1100d497692e8c6ca4c7230c42b47db91fe1f6a930c15d24bf03ac03f525d87b2308a92dc0ed00fd49662088520a4af220c2915255901a1f42314c0610c52226251aca350fa5494e44b8a3591e221f2407c8f1101d28ce5198a3500fd4946071807ea49f057c03f524d9a0a1abc57f524b85fa492636e82de8817141c2058442a48f1cbc2c3524581da073403d84faa3e31b9c8f852438ede1b7c3da52418f0e0f6445752318eda48c28e3c24f04aa079a447c8f9111d216e42f885a9187238c461490f8f0e0f648e347a9921e214438dc7850f521c6c1ca523fa2f2240291ec0ef09fa48ee03e830ea4731e6c39583a8a46f478434d51c98bda472291ac7630d961e9a919c0e1017d48c608f8372a45f10b4310522d813a105424f522b88de01fa914c62900c1212e478884a909f228c427522787d61ee2912c62d0cd11f363e6881ea4471b143d3522191a61a1290fc6d90f65487635b848123f5486e2cf879d24331ca42c352178ee21eca481c74717c51f0e3e18902a42b135c37a52138f9a24043c6521184ca1a6a907c0bb0995483613283eb0dce482e1d492098e621eea3d6c7850f59481e36887aca40b1b643dc52038db646da457c7670f551f263e488aea403040409a457b8ab614e22bbc57700f615ea8ffc3ed0f750c2e122830686130c2c03a83088aab1adc1e8454f8aaa1cbc2a751fd8da61e143b383e30f5147ee36d869aa3f3120c23f802aa3ef1e143c587c723eb1e143b186cb0f5118962f68624a3e717cc37084410ee618e28f8c3eb0f6947be11d82350c2947b62f985f7042d23363e688cd0d0947ae3c986851202244446651e9812a05b4242802a881b025420681090055479e1e286bd0541479631e8622a3c7473448a51e18bea17dc01551df8eca16bc3d351dd921221ce4718872a3b71a9426b91d988f2027424e51d78de64756481890511b9474e36291d18f0a1ea28e7d03d10a73e940b98ed49053099416f48258be21aec8db47c7a382243a256c5ed10a6215c3e187c7104a22fc46982c10c4a12b434247cb8f9620a28e6c8f91181472e12582eb057947262168624a38f0c5c1ca51c584a60c5c1ce51c38a0214da3d3c7850f4d47064888900904f238c41347d580960854371919a8c5323643ea42cb809618a4165821686bb00ec11a81d703fd0d4e1a9872b06b903fe07581ce814300dc14a80a081fb03fc07e8738a37f0c741d451bd8e621cdc2a651bb8072055c03f51b98c5a11a48d6504f83ae07f2820c237046a0a8281fd03f2082115c827503f88be116c81f51b784be1a6a8d4c25b2351000600780010a3a105a8d6c04b235946d6025823900fd46ce1f886e707e946c61178380822703ec0ab8112a35f01dc03a8063235b08640148446a357056c0e251a98dc60b728d3c04d08d201fa8d2d05f0dde41428d1c5f30ede1ce28d0c39f02e1467e07281c4919f1a1431188cf120a22fa406c8ff1019466e11a919aa33b056c0e6519b8096075c10c5199809608dc10d486791fa219a8cbc1e507721f128cac6b90ea21e6a8c9c47300fd46468c7879312021f3442888e5072a1a04391518f8ce219dc3918395231b23a447c8854a31703e408c51898f0a0f7c8b3915d0f5d1f162cc84150e9602742f58601116e1f144108871230f4564341849ea30b01cc2bc518390ea1a143e488d4a30314042ad8536a2ff1ba4267517d82ca05a4015517b890a11128bcc91110a145de3c283170ece0e748ae87a889f345942e744f389e601dc27c517589aa11e424e45d389aa174a8acc6b122b145ce0fc82a2a2e31e141ee86d304a61eb48ae8398a2df0c741ad516d8ab6173a309c5f10c2545ae3fa88f10fc545a60f182e504fd459e3c283df0766093c1cc5165a296229a8b1c50722c312042c3515f8e921abc1dd878ca2a70e5c38a9152a2bb244c8adc90510a5456604e8282a2af0c541ca515589aa173a8a9c3990cee1e328a8c46f0cd50e260dc85d0870f0e2403c8386a29f1cf4356878ca29b0c5c1cd514b9222243a0e5c09d031107260e4807303954526204844aa28f168c23c842d096119960398079061d198e331807d0cc9) (ReplayFast.packedGroup 6 0x135495a890aa6471e3491f8396911321cc4445321847619b298fc23b04294c760ab8384886f01ec21b8573254e153a98dc51d1f854c661de8792a62f06e482e53158aba14da989c6b90ea21e62988c8f90ef24c3e45888f2a61b22dc31d8778a093415482485331fa54c2e4738912a6130dd41aa52dd8d724b72983c08d01794c163e188f4a60708fc1c651eb88f247aa980c10125ff054409752fd89d6179a97dc15f0b014be639f863f0ef54bde123866aa5eb20cc3e852f384ca0ea23bfc63f0efd4bc604680c4a5df1a1c30952eda0be41543bb9026a5d718fc917c6a9245d4ba60fc8354a2f745ec8a252e78d5e1e4a972c41522454b8e35c8612a5c3049496fc7f10f814b763a88612a5b7023491952d9811a02fa96bc59f25ab161c3458798a5a704040b852d18dce485a967c6e70f714b360dc81caa59717f4964c521111622ea963c591258b1ab43c548f189aa23c2961c4810b3e161a960d23f07314afe07180c2a57b1b9490b52bb8ac644f295bc0ed038d4ad63e485cea3d71e0c12983b723d54ac678c81911e0d199e1228666a54f0404097527f8e8215943bc52718fa220cc17b525f8a0e161a917c4150bf948863538792a3971af418451c78ac61de28e2c2450cd5468637287b290ef21dc4478536a3230384061518f84962352263c691098d45ee86b8777227945de2018446a2af1ef43e051538aba1de2256c6d50959453602292b6a28f1e0c8c85037808e4ad217dc2fb22f524462f892a6920b005c81b46738ce6463a47ec78322a523e63b4922e8f8b1ac43e248f787b245da478c6cd228d23be2f692b091db1e1c8ab48eb808249c2472c5ed24fd238e121925e91c300cc8e348d98d92472a46bc3d5238922be3c288ae8003116400048c9810e46821ccc787073117f62f585fc8c4317b431041e9806607a20f5c03303d5079e01981e6883300d420c4417806a105a20dc0350835027e017809e824b010409241238082048a093c041024d04860208120822300c408840ad807e02b2058c03f016102be01f80ae816700fc059420d80860832105c0430415107601a841c917b1e1c8a64431808a10c2217c045085d10ce02284328f571e143d546238bda188a442c905110922d648288b4903b244440e440192221002458c9111179219646c88649033236440c47dd91b21f72418c8d910611f9646c87e490ff236443f486d91b221b23dfc8f10f7d21ae47888c890c723c4431481791e2205a3fac8f10fe9217e478886a908b217c422483f90be20fa400c85f1001222e458888a90eb22c443a48039162200a3ffc8b10ffd235647192209197238c47048b791f223da41cc8f91071221e47c8886914b23e445b485d90ba2292451c85d1195227642e889c91032174440486f90ba21ba419c8a31065206e451881a9023228c40847bd91fa1ef240ac8fd10291c8e477872291a323b4391486191d61c8a40ec8e50e451a1646b86848fb3235434247d791a21a12200c8610801096640e825880c31f6403047d18fae01823e7c7d100c11f063e7806080271f0400947bf8f7e004a95cc4150d521d2c24f8097054e078c30051e58d8617b48f252078f0a481a1cac78707290e763c3839c872f1e1c1cb439b8f0e0e6a3c5c7830f151e4e3c187928f231e0c3c8514f8f06453a3d7c7850f5d17fe2f585fe8c0317ac30051978d62465a25bc04d096d4ab602392aca5471adc9514fbd8bea3ef2937c04924dd48ce0239232a50f17cc943440b809a102a925c25b2495489e3739226859708dc16547d5846a1f52050c0e7014147be2f891eea3cf097c8f35201809248028efc6d123bd413e11a904e822700e408951b9847646e210ac04b0429085e02582168433012c10c421d80960872223c04d088d112e026844a888b01342224443809a110a224c04d0891452602691488437012c10d41fd807607f2052c0370149028e01b80a283c317dc0f0440f8bea103a08cc0390231045601c81148183011c06040c5808e031231cc5f30c71462e01c918a826301240984135809204d2099c0490265030e02380c2817b011c05e40bf808e02fa053c037014d045e01c8116825f0124097411b8072046a30ac5f10c2918662f886188c6f17cc31b46358be618d2319c5f30c6518c62f9863083f700ec0fd4201807608020ffc03b03fd108601e8420884b00f42124423807a108a213c03d084d457e3c1915e8c2f17c430b461b8be2186a957c047255d4a3e35b928ea3db012c8f647bd8f7a004a95bc0db256d3f5e08f8fd6a56f114451a52b5817a023c048869a9faf08247eb52b39a262d841758b0684d71a5c13582690e72142e284850b00554ac63658622a55f038c25c92aca2f7096c07180e905ba466c15144b7896e45ea956c091017d4aae023804b05b94aa6026854ea54f17dc34b81ff05454a9623c84d509654a8e182929aa54306b42f3526d9e8a0acc84150378046120c9364f9f9d9e3e7c0b99036a53f05740e74fbd88ce11b42074eed9dda05dc0bd8e8a9ddb3ef40b98eec9f5b3a747b58181206d3bf67d98efd09523eb294eca9d037233ea94dc6db09da1c2a6e8c7831ba14a668a588b2a52f17b4367876b0412188a705c7831c1521464d3859713591f363e68850a52b1d14353878d8f061e32949c25f0545208e4718822a42741bc7cd832f2171)) (q (ReplayFast.packedGroup 6 0x1bc2a6ac11f1fa14c4636385ed0c824c42a69c151026553464588900a99f242446586f0a99b141c2a654cb83de524aa64c4410ee61532a63c6bb054912c623c84b0a98b191c3bc531ba24a4c6c89e54c390b6246c8e854c189021312a5fc23d060d20b63ed882ca97b52343bc54bb8ef24c3c31054b9906e23d2a5bd1d10cfa0e52a5ac839116e499c19a85150ef952ce3bd94b1916e237aa57c7730c6152b60e085750bcd52ae36c9216a9531ddc29054a791aa21829f5d3eb23a14bf60e192fca94b4cdc21084030a995286a50849ea94717f424b94a190ea22eaa4fc46f084d5276189881ca93711bc21154978c760b9437954758d4251d43a294970f154c2648b8915250a22dc2ff877b03c64c22a3ac6a128ea525c3c8878b076e1d1c5a254998e620d52a3ac6a128ea0eaca4b8790a8eb51d4a4bc59b0b3a2d9aa49c31d292552560b69493a2de0d540ab8114a8eb1a843c8878b26fa0efc39d8711164e2b7c35086c504be46fc1e991d1122e232ca3a863b0de60b945ac81f90d760a82a3ad47503f22d62a3ad47516b1524645a88dca817502c48a548f8c8e17f2a46c8b511e94ade0ae92b6a917452c8e854898e920ec43c65487a2ca1e9a9c4c6bb271123162c687470f15211694b8209118a21141b9548581da17740e34129804a007c094850aa90704140818738a903021406e80a2a8ff1b8c16d547d81be069c0e2547b8a3a51e607a8110a8ef055408a54758d761852a39c15104720e2aa38c7f1102a0484105818d055602f2a37c02f01aa1f02a36c605084551ae0ad80df245551a623984fd0def1bf437b869aa8cf19aca32c6b30cd1518e2eb870aa8c31d5430d44cd90de1fea263c4c70999517e2e6913ca8bb19aca2dc0790afd516607784fca76f01e49db545782420044105545582b6073aa29c6eb288d51462348448a89b0574a268b1d80ee073a58bc6e707de1ee258acb170aca158c58a4b17962e156c58e544f8a6a4002a26c15d0afd512e3779144a8930404937544781d60c3403c81cea88b039494f51d78d42475aa21c07d061951063458699054150fe35e87530f4150f61158033008204f4914543b91862182a1cc4e9183d50de0838738a86b08d410a54338c1619b2a18c545026150be07d8114a85b182c211542b8b6e02bc3f288a0a853021c05154278886509622294238ee615423f0c7db0fc1508667c8cbd0b22345aa0fc0810161507604280dd017d1c6e8a591790e35506e3c3941911aa215c48b871aa8331c5c38f9417a3a250568ae8394a82708f40ff51d7a3ae1e2aa08c23f03f9503e3a3858d0f1d48ae01e922a875b2f1458383ad18d950362838550a81722dc3bd54098cde4742a03d18d11d9501640e88f2a8070c5c8a35401819a032c80953ff82ae0d0c1c753fd81b2033c78553fb8db6132a9fcc15706b54fde07082cd206d4fd603d807d07194fb603a93eca7e705441c653f18d5e1d1c3c6450b8a1615428f1c76323ea478c47253ef8e621cdc2a853ed80e60e3215fc253057d45de2319176a7d722dc48a53e983a2079a9f3c29103f94f961d783b915e14f8e16680e1060d4f8665d84d519994f7e9cd83e5183d4f763578790a7b7056408d53d9877e2c0a9ebc55b021e4f562808522a7a7039405353d1829e04ca9e7c0df01854f363f587f2a7971b8434d53c981ba029a9e3c6d30f5d4f1641c8334a787043c19a53c18f9217429dfc22d24514ef639e878ea5cf0efc97353bb8a0214e2973c74725cd4ee63548600a76f01cc18653b58d5a1e429d9c1e30822186a9d8c6e10ee61104318474d83ca1d342ff53af87ca22ba9d6c3b111d94eae3a3878ea6d71d4c3cd5369a6d24dac3cd53a98eba499a9d3c6770f254e9612d82a4a747096c16f53a184b61a6a9c3c6ad270d4e7e35386af1641180620a8600a2af07e41ad49ff93fe455a9cec3a10e711f2e8fc869a8d0b02ac23c82c10f961a12974c75525d14e6e3c587c70f554e664428912a6cf1edc3dc873126cd4e5e3b98738a6731b8499c53958eaa184a9c9c63b252d4e46442888ca71f1d243a38be0a6331d2498c4539823e157429c538d8aba14829c5c14d025d4e260fc8614a70f1abc5865385a3c64a5a9c1c7730c654e062f6876b24cd463e36a918ea6ff18ec319537d877a1d243c7537b8e7a1d1c6c95379903a24029bbc07d26eb01e42c052a581561b54952457b823e1db4280857aa58f1cf496353738d320a929b8c317072d4dbe0a98132a6db08e410d536b8d0e1a3490553698e4a1cac3dd93678d260ea291bc16f02da0e9c91b53658372414a9b1c15b07194d8621e802aa6bf01cc27e535d863a0d5a7ffc7710f753d367ff818f1e994d6e14d869aa6b3053c09753158a024c529abc1f90d76186a9aac31507354d4e374869aa6a31404290534fa2ca17429a6c39f07e94d2e12f83a8a6930c7439c534784ca0fe29a2c9130f861e2a9a1c6a70e8a1e2a047c08f01894d0612f91bea67f07bc150533d8922242c99dc7ff03114ce622084c4914f229c2e85337880e108299ac76f11531b7c3d9485f90be21f2453c8a9114e1f0c8a593338f1619bc3d353318c7610a4318532581563d1231bc6310c6e1a1c37191ef264a0852997c63b265b15643bc532b8f8e1e320edc1db03f54ca6445890aa64f1afc34d532583ae185295ac591258e) (q (ReplayFast.packedGroup 6 0x53be0bc8dc2a9db1fdc09154eb80ea01cc1c7547380f601f41c7448989121c9c35e93898b3e1e629bac15502354b2e31e8d109b2317c42f98d931b1b363431e8d909e37048c93b856c868f14bc1a34e4181f6046270dc63d1a152fee31e8bfa9be303249144de3976e2ef420a8bb29b571f7c0564da988d63d1a4b8c5f10bee25c26becd7d1b52191c6d64d7d8c7e19046d547eda2f220d2244c4890fda378c2f885f319e633d431f8e6289131fb41e283c707561cb434785f10be61af431d86631afa19a4239870b052a0bf424487bb07a633cc5dd8cf518c632d478d8b56891317c42f98cf3177633d46318cfd196a2d5c36583dd091135f61e3807900fa17c43f68f4719e62eec66b811b1be232d2488c379183121ae00f80a28fdb17c42f987ed122211c443593750cd135ee09d8122948b057c1c7486b922221ac6f183c70d7a4f6c7098e630d1e4b2c38382951bee05cc6ed49118fda378c1e3891100f601f4239838f286124466f189110aca395a488c3c71bc629144888e630d1e1af46bd4911878e1af43f689110d2e46e41229429054535ee96583030e0d29162fa85f1084617cc2fb81ff0cd229147208e1b1ca617ec66c4a458be617c4334856328620e3c0a88a451cc617c42f98d7d0c7e35ea435c6bd078e1fb44888de30be217cc4359472948b1cb439985508fdb378c1e385f10be61af49c4886b148a1fb4a39d29f039e01ec03c86692863398c72b87771c694e266f186bd1c9e4e242f985f10cc64b2c73153898d1e17c42f987050e160c0c97ac4750cd14b2e96585f10be6342431f8d00a59717c42f986410c8e33fa912c1b9153146e62f885f7048207fa8dac6a9082a4b2a8d7ce430a3a395a6f8c10f082a37c28c5c3050e153d1e2f885f508452446035807501d203bc4884f1b8d9e1222727ce571c9617347094e4788d6108a6f1cde319f1380618182470e0d378e4f089e51bc624840e44de393c2279470981b912422a6a3f7c0390fdd2916035806d039d28c64898a2ba2b60e5a435c86b02b601ac0e74a1d81d213f250bc7d30209284697a82f293c703a427a492182d224824b8c23f03fd258e0749428924305948f0491f9c8e393c2998e00912f06cc267486b8fda515242fc2fd0e0d1fbe07d808723c11fb603a80eb01ca244232ac075039d18a6239870301de13ea304c7510f41106e362875b23a10d463aa9388800b01040028f06869318a42b6434788ba1704253842f10be138a19ec7d1109e46c2097c6870d1a0b7a02ac6bb0c2501460a99430809f054c2a28052800b013c0228f49025e15147a7841b06923bfc0028f47080618443aa8609067a3d5a002c3491dfe106c0228f49025e15147a78f550a52013c0218f230a3a247c002896300a20d1c2fc835d1e360cbca398f3880a301242e185c11e323d2c0a780ed00fe46d411a8f39065e3c6a002c51d0a520024002805100aa0c9c3a98111143a1fb43f78865113a105c2b685910b7216847a94349883601147a4812f0a8a3d3c02780431e46462c1a883490eaa3c6c79c86111e8e19547ab823b244919563bb85fb146118462018422883701147a4812f0a8a3d3c7aa8529009e010c791807d087211a42328463233608647ab8f4b1e8e3c6c01285c10bf60d1c28e8eff231651dc3aa85e714550d1e004805100aa15b420d8865113104be0218f23008a3d248dc8f57025e3d3c1a3807b00fa118c0988f4701f23bfc28e8a170eee0e3479c4347825e3d3c0228f4900863c8c8dc8f57068e04c40a681511dfe3ce43bb8a170a3a3d1c2018420868f013c01380f91dfe0cf43aa84231e8e147450b8a110eee17ec79c83471e350cf602780431e4651cc79c8777142e25c428e832f1e8e3c6c3088422825f01147a4815300a7119c2be404f80863c8c0228f491bc6013c0a9854508ce04c401394830c5e111a027c0431e46013c11c823b1e723d3c19e8f56809f013c78c80531e72053c1c64053809e3c640a78f4f00863c8c0228f491bc6014c0768f4b0caa152ca418f55025e17040e189ce8cab04c48d7862f2905152624084ca80a7013c78c814f00863c8c0228f491bc6152410c802503be014c09845499e9e010c79180451e9201246f1862d0c5e3d5ca4187770262248421c807e80a715242a58738809f3d3c0218f23008a3d246f180530a92152c39c81df009e086411d82391eae3ce419ec77713c5013e0228f491eaa378c2a585490e7214a47a794eb00863c8c220862d266a3d5c02787771e7251cc19d833d1e8205d477f404f809e014402a8a450ae2282444b85b50209014e7a780431e4601147a494ed0c3a18b431780531ead041640381be80a7378ca4194eb00863c8c0228f49009e014402a8053020a3ce43bb8a17026204d403d814d031a3bfc0df851d100e3d1c43584030caa17e4211410582a251cc0988321020a1ce2a76cf4f00863c8c0228f4922ee3d1c8cd91b91e3618647ab85fb142228842ae8a30a9d7170c7aa54e983ae07eaa73c32304d20ea298fc639263e18c2a72c61b0482184aa71c16b025d538626f84db16c9523e39f948ea90f15943ad94870ba11c0606f93068df71c0437d869aa9bf03ac94f54a3882a528aa6ec76723a1536e35a94d987864daa387d32b0f4d1c3638786870e1923e62f688f8a3ff1b948ff54d78f164c143bc54b1a962) (ReplayFast.packedGroup 6 0x1ba4907516f863a524c07d916f28220d5aa49c31d292607f403c823f29f5578635b870aabbf209c42154998e4a526299fc25d267d525e37182db292e18caaeec63b0de5576e13291be816f02dc26354d3a9a604cc0a6835685431b7417e86b70e0e0a8431d81e32bad5766172870cabaf1a9c3a285feabab120491b55d3890e00aaae8c50d090a161aae7d3f906a957360f781e0ab97097c15055c98c8e502ea05841aab8f18fc94b55c584b61adc34d52038d6e120490141a38da616d405581a30f5d486e3cf868b243552cea5986f2ab87008412e8e5cab83021c05252398d7a097c91c532ba6564742935c4ef24d54eb6a44923f275956ee18a83af072d36263238d88ab2b0de43b0877a8d0b1b5434253458d424d12082c195020950de09e94368a731db429c52cd8b264b32a61c7672985557e2309594a6a31d1c9a8550d827654329c5c75b2abd04a6036812881f303e49c5545d88ea5172422c76b1089506633c9418a7771db49dd55b9862e56eaacbc6df2b71537636294dca4b7012492d5519819e54629f4c22127d1380635b8e00a90b0554a42546b848e51aaa3dc13f28f5519e23a9466a5f316b49d752a58eba4be22f7c5ab254910062f784008263054c09855478482551aabec2412b2d51b6239946caa5311a4abe541d82ba54a206ec0dd283950ce1209432aa8b08ecaa255bf88da1082a47c77123e1507e34f948e9c571a2471548f98d9a23e2a00c0c9283d4b9e2cd92e6a7cf08f49f353fd819e50029cfc0db27f94e1e35093869b571a849cf48ef8ec623ba475c13911d523963b188e491af1e1c46b42f5819a0bd46d5882a800b00fc002461188c618427a3c46d1e8d4d5e3aa9356896f119425b47d583ae1f52827c03b209d56f637480bb05c5530e1ec94c3121d56ee12783d9072956e63b7931eab6f063c0c98f34a68b4d14a6e557b864255eaadac1731f0d56ce17e93a4ab630f1c9b555afaa7a18c2ad6c66f0cee505aad5c4750b01493e121924e8c6b1b8c31a41318a8e04c2ad4c45d01b61f02ad3c0e9014d5696238857caa8f11bcaa355a1835e5684ad1c6e9260d56860d792d8ab3f01f403d82152b3b0094098539583f64e540fe559b8d16132aaccc243276e0e32acbc60b03fd5656119959382961f4aac8c6b70e11563e07380a6ab1b0384983558b8d261a64267558981da073aac3c6870d260a82ac2c405084120c64188808ab0703b494f558181c603028c9c245232555fe04a80930d3555f631384bb088955ee18f802aa86b075ca1a55798806541aabbc0e309e955d60b6802aa4b7053c92d4bfb8dce2feaab9c2c501c240da9a8c59726a155c623c8496aadf475437a556da6320c4c9bc556b8bea17cc399872d0a9a55a62328444aacf05540e2410581960412170c7df0fe202bc005812085b30b8434982d88c131ae430448039226456c9b841a39006068aab2c0df25b1200e4018918aac70554a1755618046009c0b853118ed21574988555f8e7a1c3aaaec25311ed53c622b83ff094e53c244cd229113215c2aadc4212a7a101426255598d661852a1bc3832a6e0482084c109286d195603c8654aaaf0ffca9d555580f201d40e25553806a115c914555188ce01faaa7c465097a110a1c2c15b070955360c681c4aa9703a405142a98fc602ba14fc29f0d1a0aa2266c327070110c62668430aa930574a8b55478c1619a2aa2c62d0431550e0af838c91ff23fc0df554188d2111aa9fc1fb00aa07fa072c0e5014554f62018463084154ee228842eaa73091c03f5537909e1fe2a9ac68b099d54ce0d28132aa63020406480aeaa5f119c221552d820204c2a78c535085d5076a0e83e929e154ae37287b8aa5311c42ee857eaa4f03eca8540fd81fa0452a92c0732a4701dc2c05521880a108aa8fc2470cd135ee0c98d7a86870d0c08940898112022c34d542d88de50b2a8ec2bb015953a611a94e8aa3706cc98355198102124404f518b8d6e462aa8bc03701ca01fa25cc4b9097e1a6aa8ac6e50f75544e1f78214a87f0f1ca1f48978d664a22260c6e5112e1ee2167c4c109861a6a162c2c5059e1a6a142c07900f618b4335427d84fa19dc142543388de50caa88c7d1109e0e02a87c033027e010423093beaa1b08ac1b28380aa17056408a518580ee46120f5c22103a207aa50bc0d7142d464e0779192aa1300d422c9228aa0f11ac21054138ea61d440ff44898d7a1c9c244879a9cbb0a8415380e7014522d645a88be9ca7394c2e18e5ca50702348f04e2b8d2e504a70ace1518de30941eb8a9e9c2b4a0c1ec83df14e137ae1ec8c189bd337a470a8e2b066237aa6efc0cb1bbd504e1539413054936263208d88aa0b04e407a8120aa0717c42f98d031a0236463208cfe97e317cc5f88d91082a3544a80c63d1a992fc6323863f1a9610546c74bed8be217cc5f68bf10c822fba008c01103cd4fa619893e8a9ff00ec01b82a6a82717c42fb9412a9fb05642c054fb822a0d5a58ec07b163953e62368422a9ef053470bc0f9022937b60758155039d2fee1f787ba97ef2fec5fb4de99c2e37b41958de89c2f0cb41978e16868f0ffc1a353f9870e4fe41c6525583a24952a77c157285d375606880d91ba9373ea778dcf02e637b2a77c17529dd53d600b8063014525c61a28970a9e7090c1c6486b90d60452a78c0850181)))) (q (q (ReplayFast.packedGroup 6 0xf7c51891d08bff1d04280855d103a495a194c6470d3e1d6c3a08917122a5c3494288b70bfe0ca43bd571190fe2132b87c24f15f95c3632385eb0eb61e143a08917122a4a1445b966924cd5c2e05d86e92e13483c34c82de9e77065c79d570781ae23fab82c6590e0d5c0e36a847911995c06b6f8cb4adff166c9be56fd8d260a92b7dc4d109655be63598612adcb166cb7256f78d6e0a8aa04d4090f155bd62bb8ce50aba443aae9d5d12ba6161ab79c67d07315bc636885b50f4d5bbe31f88eea65f4ec499794c8addb1adc15256eb8d9618927decfbd0b015ba61ee96b0adcf094c1cd433d845e0cf2b72c3b70f1d4cc63af855d0a02223c45b85372662454ab71cd3f0c8e35029f8c3b527e1522618a9379291136ae6d5878aadc3096cb2856df8b2e4b12b6ec77117f65b22b6dc0a3053d22be48a88aeadb3497c3489216adaf43e4880877721715b5635496b8ada71d4430a56d1813a3adab67d5a72b1e1c2ab66c7710e715b2eae08ea8ad935a848d99216ad8f1ad43cc56c58d62506ab01d62b2c055b0e23584c4ad8316848b156bf8a0e06c42a856bd807600e41ad541b8da211e4a0d56bb8dce3ffab5cc375082a1d0445288870c0248bc0f1877706a6042c29356b788821dcc370931eac731f0c96255af8dae56ba95cc873250a17ac354963925715ad632c93b0ab5f1964ad78612863702ec16c431986360c643de880b03cd528635484150d6a1b7417e93a104b611dca2082a503c6025ca508600a93f527c213846b0e095ace7e0913b0a3a448aaf7c25b0d6e0bf4af747238f0a1c8ab58c6d323a15abe36286a12655522ea458900ad5b2154b564723a8321c8c933885b2d5b2454a5b54198d025062060c1b5011a0302b55cf41032e40c2908c6dd24215aa687c90e70a3a3e6ab53c0810192027aae2c6dd2b895a962368580ad4705bc0b691e0ad431dc43db544380ee510a089d0d502263f02b4fd05b1f8205cc778549da96a241a718ce3129391fb63f695baad3b43fc7a0819d1fe15a6e1d1869aa5bf4b7c091569987de5452a39c3c328e551569f69454aa474a7c0ae9522ad2f0f149a541cd82ba0732b24d5ab08ea5922a4ec76129395a5636f8630ad271d7ca029152a7431af424493a0ad2311b42135183a30655c2b47c77117f55a363a8968b8d72186ab1dc58b0aca1d04b27864724b24a1438c88fb0ef158ae01e803b0c35580eb01962aa8e70facaed52c98ee2153292cc741082a4b24b2747818e82221c45b87810efa18ec38c92590c254beea3992faa0671404b1d4f9d882a40ca766cecd206a05cc7ce56898eaa45a2b43c7790a3217f2a54d22f082a52a2b42c4e9241d4ea62f693a8a2d31acc38491690c295a0e2ae9681a2a659feb388520907f20fc486567d8dba0fe2b35c3170e8e59aab3dc461113159e6abd8738acd71404b3554978426525a20cc5fb083159de22f87d2aceb105488156738dd2132ab38c63b0822184ab37c47911a947ae35686d523d559b62538620acd71db48a356698ef2144ca0f56678d320a8a40cc20b10321fdab0ac6c32c29500e3b09402accb1d8418994b48c471b0c320875d0c45598e0f99634a99b1dc4a6656618cf612725a5c6410eba1dea5a3cb43168e4ec45a54325804e00a4192565f89ae55c2b2ec481241d581e3a586a32c0e48bab2dc75d0c41596629088d191162342b2bc5ed0d9a2352b2ac5070e71594e1238350a2a71d048a955f98e8257e29c6c501271921d6ab888751079594637484810d35593e20a941eac9b06a40e2564b8dd213128a9c75f22a5592603c866cac8f57448be564589ae1bc2a48c6c70c8e1a7c20a84d7283e52443784eb58b323ad2b21c1f92c5a008c72e5641aa7a4c7ab1fc82711960af4379937f84064dfa009c8110025573618f95ccac7b1b7c3b78632ac771574291563984922352a5ac7412969573612e95cc880f101cb16563784b610162f886bb26ae1014b16563584c658ce10981e0ac6300ec01b829eac5f080c319562ba8c258ac30a4f25832e3c92b16d35706a258ae2378420a2af1d548ab501d832e4072b14c773250d589ea7591aaac4b027435882809d8f3e5c76381732059588e35888d4ac43090c1834f139f9a06747894fc99e1e3f240ce902eac3f05fc0c0902c9f9f3c547e7819d20ad5876b0d8fef1e07065c781561b8326063c79f55b7ab6e408c7e3819d1e1956deadb8fe5032e3c02b0ccf591ee6067477b56179d4a399c0ce8e90a6830f049a052158d8e4852af1c2092bc5585632086f2ac2746ac03a9362ac23191c6de560fa76e430a3f0c7e12801583604480a29cfb05d40bc8e7cac17397404382a6ac131a7c323941f2c0f52443794405880a1a6ab02c4050849580e0f9802aac030fa4aed488180c2220427155ff8b32027475a55fdaa7a1862afdc0771f5b01ec0e24f9f9f3e3eb40bb817b1d0157e63af855d0ef957de31d81e30c2957d6026843f005557ce03e857cabe322c446d42db85b60b6437492d8a18703ac0e24fe3a1a23f8c29a90c2abdf0a94a4093a2abdb012402381b4abd754f4309846929c957a603980c0abcf03bc18755e58e5e1a442c3523385b648cc171526fa4de155aa72d4e50cd6184aaf1c75d0d861904311930f0ef553ee1c68358a927038418753118e824c42977d2ef0c6150464618624a41f) (ReplayFast.packedGroup 6 0x33942ae811f240240026fec25f060d33d667d82fb0ec214e41e98741196a165c35696df23ee241c4808cf5111e452cba691d116ae1b441f48cc715264eecb928ce4939b1ad417d89d1139a14e43a083f9196a4c245dd949f19e637f4304549f8b3252848cb8afca6131ad43a9879d1bfb0fe436e8585246d21d63aa960285f721d41d582fb18c60c5c3c3853907a637f41f78b57266a094c67a83950bda215c98488c319ca214ca558cf6a8df1ef4a37487590ea465467982fb0a7237f41f78b57266a32d445a8cf49bfb21d417d8c63062e14e41e996c91bfa2154b96839d0d7a5c3a6feca93062e1e1c3b087410aee3394280855d023e499c9008dfc90eb33ec631853907a61d041db96e5120245e49b842fb98c614e467e83f32ed6527c1d5853907a621d467985f10ea21ae498997290b1232d420d8cf70dba5cac57e825b05fa5944b80870b05f61c1ab95d747049e0274358885710e6208cb12915905ca078c385861b09a210442504875862e14e41e987412e1a33dc35a86dd196a1aa420a85992e562bf424495b104b60bf45dd96510e160de40878cc709a221d419a572b8b325d1c12795d910ad527ebb58cfd062e14e41e98741232a33ccb868cf7196a16648ca8cf3082a1ad436e949f29425cac57e96cf013a3b02bb5ccfd062e1d8429c83d30e8233ec7188afd04b65dac67985f10d76594466386d1076e5dbead6932aaed70c5c1e98e3115fa1a9cbb583ab252a4cacbb6c9010cfa45e4487576b87a6166c12d94d9268633dc484928505415d26ba494aeaea31d04ba8576984a65d8abb3c48127431ba49d04d41901a079a69fcd411a7d52be2f99396a4331b8ca574dada4321e626b4cdad23a25c946b456e386f2043c1d78334a6130c5c3b087410a02499c42a88d69a8317e46a096e30d3e4c2245ad5c7116a4baa081c10302695d9635b8706aec70e54bb0d23f0f255d7e36b9700a81718ec3de940b0ef21bc4379837d06f656a2430c741082a2182baec9151caa499a457d3bb0b66223c45753698d421e0c3a0878b26f224244839285116e4da2b17c6df0ede58babadc83906655d663aa9680aeaf57d431c575582561602819c74120655d4e350878a8d0b0f842f68684a377090c8dd5495863a52529bcc5eb26f24d0aba8c37906260ef49e1574f8876103a6b4c6c50da235a29e2d3c5120d59963c18379077a5992ba6c3e32d615a062ae87412d0118de309953d0c6d5d2e37193972e935cdcb6dc31f087e45f29cbc507272d50661bc83d9062e1d6c3c396ad283259928a8d3572c5a0d440fc9151004601d412296daae8f0eccadc4dad883647d46d6570dae1a106aba2c24f29855d0e104885510820db2ba0c02502e15cfe3208761239a22dc31183630ef55cf60a995aaa77716cc9dd55af8d6a1d44ad757258a0e5c92b99c5ed2e655bd64848907118622dcb9c42fb85f65bd2a08d41111215cee3e391deae732d2c1b18622a92f098ca4b57378ee6141c2ab854d0c6204acad55735a9020a8a9d3d15b0f864e9c1ca57338c825a4ab82c64111ae498c94b57038b360edcb3557018d665c12b7ac47309e959a62889266a9171b44a4554d98d8a4d12a5ec2532e051a161048684a6d31d0432396689c63093c1da93f1247e0e52430c647297a507a29ccc1910c25bd429c8cfd07ca4e0229cc53910c253645dd810f18320c4c1bc83870e824da492196a1075633d42bb8ce5066a17b4280855d1c6220d2b7ac53910c253645dd810f18320de41c38e411f1153661e191bf0d1a5362430c5391832318c18b886119fa0f64b7a8cf708365c3467986b9232a0eacb9456f598c630644308cfd07b25c04b7a57318b320274b12818b0312035c08681beae5f1e1c127962388f2588ab80c86119fa5c04b9785390d6a318c60c83d90ec24744b959728ae5f1b4c36586d116ae33d466380bb088212048bf572b87560ebcb9557299226456c48a883918320c5c3a095b915fa56c4b97570198c630644308cfd07b20c5c3b08a932e0216cc2da8ce5198e141cb9281c919ea1b2cb94572f97760de49e152eb8e824baab96d3712b760eacb95d36b17755ca681e9257032605d47fb94f71f495c963b98441299251242ab57019832318c4308cfd07b244527e6c67d07392186631970110c25a846724861a48633d42f68c19062e1e1c3b087410a0221844618fccae03318cb64857719ca1574b924ff38476086a7e6d205162e33dc5ab88538412188a29ccc190a7233f47e68ff302d62a4c1f281c9207a064c0cb8ff71e8a53dca4088529fe73f347f9938182d62a4a7f9ccfb183214e467e8741275e244c3e197009f9b14e467e8c190ec21d04631831707b233ec1db95ad264514e69c08c632d4233942ae857719f630640b58a93023e14e49008ff3039206647e6453982d62a4c2808c190a7222343e187412e014e0660c83172d4233942808cfb0f061d049218cf527025c9e48396e4ae4b339460c8a93023e0f5c9008ff2ae47190431057218eb6488ab49c7410a025a4ab8fd15d08355c762f986631cc55a0e2809682ae37021c0725719916e221c3a085272ce21de2b40c81d110623ccb40571787ce4742b8ac6d107be16d451887aeabb3027420a86ab250a21cc411922f0942589431d84d12bb117fe3af85fea82f0f743698253282d5c4eabf8170a4af)) (q (ReplayFast.packedGroup 6 0x2caa573c56507b21d841d78781ae1e2f3c5eb9775123118de2b2874103d20f643b083172d5a530c45b97190f021b2c3bc810b06ea342431d83570e6218da4a2c26f0aca1d041ec8761062e2b9c1d995b92d5a5064391885b116e140448d87790c762f9a4a0c3d90ec20c5c3c3894512822944586925716412fbe2d68ab292df0ebc4b5c3d90ec20c5c3c38a6b179e2fbc4b5896f24af16b4a1d9240a4370f6486f90f9298615dc36596831a1145a667985650e821d8418b87870a52169428085772eba4902575c3d90b52481c489891922b61f242e784db09aa5d1c5864ae78aca1d041ec8761062e2b9c4f3841b2e1a245445b877d06f20ecc5754d858da216a4a434d2f848e519a4fbc3b3075e2c0c5e089eb8d7a56c24f3c3b3075e2bb24dec2fb1b0924f62cf921a9137158c2e7440588825cda0f4c1e9080a0eac67088118ec21cf4b2c436f8c8223e20f4c1e90756093ca6186c506de101466e436f86de07a620289bd080a07a43a18bb686df07a439f873b0ec210141b7452d8d6a3e8a1b7c3ab2b72216c48d924110ae208c12794c30da21b2c360831707b256b41b785a519b2336c66196b519a90dbe66c8cd719b6330c32c84e922d108369618ccc83d30eac1ec83170ec25ab445b88411072505c3d1839111360c9c1bc9595066a0ccc29683870efa0dbc1b6822703a2158c4f3893d217a0fd40c688eb0ff2206c408820d254a07a24f3c3ab11361d841938391079227ac36089e693d70f64bb849e78d6a0eac1ec83170ec25ab445b889b2b2a18eca0b84050e0e0bf45a9489b880a226c5db83c715f224f61d58405049e530c3628cdc9137226c202893d137b0f1c57c493d880a2eda44dc6b507561d841ec83170e4613fcad68405049e56e4a61885b0cf61b04365891b2482226c3a9893d0b12167c66b85a50b5a26f44fc89f71a562a8cba48d2e937b56e442b8873293e0274172849d09a21c2a49ec3ab29861b4420285870902330a44dc26f2ed514b61d5876107b20c5c39196ad116e210441c9417080a0de4aca833506661df41b7836d044e03d409c84610a5a07442b6889b1126206c3f8820d02461b2c92b4405927a0eac3a0970107b21d8418b89e713d61c8cb5695ad2832141428188b7178a26f42028d130d8a106cb8694c3122e341412b82551196502c1a8440587561d04b80893d0ec20f6418b89bd2d5a22dca0b8b610dba101417d85650ef218ec35b885e880b24f41d587412e021d8418b941716c21b741ec9419178a5ab44528cbf137a1adc12d82fd080a341491793b925d618ec0f18d0d0e120a8c2f984f12c1926f61c883cc927b4b044de874107560f643b083170e46505cb5684ff0a0222dc96182fb0aca1de431d9389078e45843cb972b2986093c56f86e912795cae36286cb2e5633aa9c4c3ab062e1d849609419282e5dac96ad767164d4b064de874107560f643b0831727120f1c96082fb0aca1c8c27f92d50b125ddc36286d119994b563a992d4a5831d4c3a083d90ec20c5c2cf872309fe140496086d12ee3200c8e85389937a0eac1ec8761062e5064518970e937b4e24bb883c707561b6c3a986b50e820f643b083170f3216242cf82fb0aca1c8cb568501116e1de431d87070e0a0b942688761127a19f4365890f10b21f242e785ad137a527c57d93b1160126f65458cb3137a26ecba48cb8927b120418b94c324ae09241278a470d3624ec49e8920a7135dc43a9874107560f643b0831727120bec2b296ad116e1de431d83c707565dca960caf7137e2704662824f2986161c3658695090e12149608ccaaee71d4c35a87990b125dccbbbc3d929864744127891915ee2bd4bbac7c922ab16a48aa57738d821b443838af7195e0b94a4f53898d6a4e22bb8c74107560f643b083172ee20bec2b294172d5a506445b8779164e18ec36e976b0912571417e84812b22163c5da84d10da216a427c91d0aee30eacbb8576f8e821d8418b87872edd5dc62cf93132ba250642128bb31bc61664891576f9072499c280976dadb62ee2bb5c39107915cb6220855697cf106c8fa8be72e574ec46844ae7a83215941ec87612e1e244c48c915b0f9256e45768ae70b1e5ca62d484db0b9d5c3e20d91d10da22f5ab80c7612cb11ebe36885af0f5d5b8e27485e4adb71d0418b96e2a93f093ca4f9746ad071dcc28384410362155ab2cc31707b256b43c6976d2edd580e7cd8f7702f250a474755a584b60b72aaec68b0d221c1aa63d48105b952863b986e30c65527e3e696248527178cad285e4850f0a1c149869aa87717ac3a08917122a244c942926722b648bc9dc85050a060e7432781d303ce095c00953bb8bda50ec94b465b8cb61dcc36b84390c614e062ac85e6a61317ac20a9658a58355ec9cb50018da65572457c3e5115d3d0e12f94c69ad320e4ba8483faea220fc9be4d3f8a0e1dcca5796db0a9933d605585b51e8533ce17d8c18939b1d04b41453984960bacb124329876e4b04b7242fb85f614e41cf853905f60ca41f6900119ea46546798329257a485c66386d919ee524465a432985f614e41cf82fb19fa14e41e9832919ca22bc9c0432985f605ac67a919519e633f43b0853907a61d044e68cf71ad25c3448b832906224a145dd964f0ea634fa67ac53905f633d467e83ed2002485c28386910b42161a800ca930aee) (q (ReplayFast.packedGroup 6 0x1d841ea860105d6215c42a8823104e174c140827f11b214142818099040e004a4fbc7410ec20de4b6d94b90ef9279e36384db0de127669a194d12b8d26fe3b0864110a64c3c93f45d38d721d442b28741110e22dc2e948e9882218ec96e479da96249fa31bc379164d180618b92908ba759fc93f440597e64c245e9439d9a0e4c2466043958bd650143c043899a0e191c68a437384a60e52133c6a32429095e3b9972c83d3174c0f4837324820f643b091d10d8219f4ba684050e821804240839d0b3e0bec2b285a504ae1ad41c485f30d3618dc408857715f62d5465983b3013a099c0528ec48c6f096c12e96b716a90e262e982570d6a0dcc92084050ec20f648e8867d0e821804240839d0b3e0bec2d285ad0aca1624337974d23ea27645ad8cb9152e33a431b93a101762efc580917f02d205941c4843b10ea33fa12bc4050ba61d841ec837323a219f43a0860109020e742cf82fb0aca106c0f489f72436095a300c5d303d224f41ec876106e6474436891f5199617cc2e99241195e5d345a889bf1382106c666840505f615942d685a50b162a3466287732b5e33243008bb50ea65d2a202c5d306e649041ec876123a21b4436091f503d2330c66d893d19ae16b42d28a8f080a33522e9c79d0e820dcc1ec876123a219bc33e831711d2174c52685890739174e24085d291d30dcc1ec876123a21b44ba691f5083607a43d183911a2634345b08cd10be61204ae28b0711d213a465f965d27f60ecc04e83f529023afa474c3d90ec20dcc8e886d119a247d468686c115ce204620297248f3b204467045d387b21d841b991d10da22044668437386e6244c8ad85d30e82279a2e9caeb0ba61d4c474859f15d607a43ce48e993fe174c1b9891322b624540f4876105f62bb4ba38af511d22bfa576caeb03d246524ffc3731226456c4f3d74715f1246635a879e8ba70dcc489915b2e8e279c572437395d607a435e83730e761e6a1b9caeb0d7a56c41b9437b83f20d449ab964322a2570c31d953d0d26096c3bd931f06ea52621b9caed15d61af40f4837319e6167c3cf437395da0c5c3b083d9122a21044ff88b70f0e49fc2b2863b0efa0df41bd837912b2163c2e98bbd0bd65c3431f864d24ce5dbc5e08bbf0a0a1404b1493b104062ed41b98d85037a06e496f45d38b1e1d8448a856515d61af448c87c91226456c1ec87512e322ecc9b881750ba6400496a8bb495db2bac35e89e72b622eda4f3c3d913cd2bae4088aeb1226456c48a88b703d20f643b083170f0e5d1c5838ce10e822c3468285eb24ce14046778aed197e1664b6a4b0d99c21d043b081f906a24d5c31d846f22a61dec3bc8cef06ea1564a4c94a495db22dc420876106da1dec101863b06a2341495295c91a1a58a46894aeb87b2279c5e24ae799de45a4670485f8d6e1b7442f470989a21c22559c63b24fd299e36286f094bf1b44b11482d905a0bca2e9c5a90ba529462c596d491d3162c35488e8896313542584a4d8f1624048a59179149923ce47a88f30f86452ca0448e9916e23a2526cfcd23a11f2e36d87ca83d704fc78d40138066004c0f549ff808601041b9449b8de259c424d49e79226456cadd496f83ae55f24b5c6ad2cdd25162f586a9128120461db881092831e1c369825311a9246e3a9879c8c031054354873f0ec20de4a0c877d11f623d494288850c020cc429348e98aca5ae43be48af8e86565242cc1ef2b8519e69d99158873b0f6418b8787073a23dc2c388550cf223a23c0c73f298918de1ec8761062e0de43a183af0efa22dcb5643898e7e1d84127974707660274a61885710aa19ec4398823116e127c8ac85fb0ef1095e0f482570c1216243a886b919e615943a087610c6e1e045758859090222bc48a8919116e1f243bc863b06a20e2452848afa482297c2d693a114a121664b58ab3123216b40dc93c08f0307a430485890d7217c43c0848110b2279c9d08b0c90b31d8418b941728322cacb708aec8f0315941ec87610f022b9ca0c463799e6093c42c83b30c6d21661d995b9283221645358bcf0ffe4b3212bccf30aca1d041ec8761062e095c20d970d122a246445b87c90efa0de448d894117ce15941ec83172e1a106c48c87c90e821d8448a88b70ef21904489915b122e21cc4a28481072e22bc9d0831712de235c5b6496f8d462c84341839c915f293458f88af2e4a2c6a4a2c9ff0b9e16a42d68ab09283299c2c783898b5a0e2248dc3d90836244c8ad974684af33cc2b2874103d21d8448d8945064e25042c7896f04ae12049d08a5f122a244c45b915b0efa2e4cb6a88d716e12e4e46b8b9294bf4904ba685ad14bd095e2c785650e8207a43b0896b122a22dc3be82571a4a5b546b7496f928a0c9c0f489410b1e15943a083d90ec20c5ca0b96ad116e1df44b7848127422e4cb6a8b7092df1d841ec8317146225ae1ec91d124821b445f7494592de50644b5491b99e625142c783b30aca1d040f483d90ec20c5cadc96ad10b622dc48d877d248216b455496d5159d2bae1ec87610b52481c5758915261a0d425f3c5890b1650fc5854b2189be17540bc849c93ff136c26f8d2084af15943a083d90ec20c5c2d492071b0a24544898919037605d40de8887116e456c3e485230a4e0e743be87790b9e1414281803508b6095c12a837b09aa27fa586c3af2002) (ReplayFast.packedGroup 6 0xe74444c5990b362f421cec1130b124c4c1ce48358aba14043a08834873b144428083970e821d8418b8787070e222445e8bbd0bd65a4c31f839c8a23004c08983970a2216645e54835abf223d44738e331caa057caf9838a8a230de41cb811300261d043b083170f0e0e1cbb68e3313ee20d4288881c917b0de4afc8e33280922261cb801303d233c45e3855d13ed0e5e089801303d20c5c3c38a4d0b324cd42c48405196632e43a997332d8e32ea1cac7b323661eda0fbc07b072d044e08981f70a020e5400987412dca0edc480917911111e76a1a95fc85f7120466241138f3a044c17d8565002607dc28089f717711e7608982fb0aca004c2bb81f70a021e72446c1dd04391e7667789eb15f632cc04e95c11dd5044e0fb850100261e746778bb906f2043c089479d802607dc28084ff19de1d4c96b41f783ee1d043b08317111a1a04338878b120245e43ce488d8e821e1c410d2672e4d0e7699a8bbe83ef07dc1ca8013073a0bec2bb85651ca90e762f68e5b266a167c68641f7872a1d043b083170f0e499c473881d10aa23d441a888d0efa0de44e689ff03ee2f144df8bbc83ef27fc4e683170e821e1c3b0881d11060e549338855106a2234290841111ce23d43bc863b104207dc45e86d9073a1d4c4f586b525c62bfc3838cb7049e0ecc172962483ef27fc4e683170e821e1c3b0881d11060e549338855106a2234290841111ce23d43bc863b2e662c6c0fb8d0496371d4c971933519fd22f66898d010ea622f20fbc1f71a1927fe1ca8787062e1d043b0926710aa207441a888d11ce23d43bc863f0e824c2499a8cb8939b0c5c3a087870ec22074441839524ce215441a888d0a42104447388f50ef218ec0098cef2eda1d4c9718ce7261232ca446c0130aba33bcbb689eb15f60ecc444c0990c022a4433fcb1716a90e7668286b32eb107de3aa83950ede1b7c3a08761062e1e1c473881d2d262234441863b0a425a5431984110852186429d81f303ee047c921951315390e5600981e9072a140467841138b3e044a1cac39500261d040f48761062e1e1c6788cc10aba27dc1ce8bc70d661d54b4085ed0ce219fc687865906a2184c5848411013a1484444849e937f1d4445ec6b92d011e761db88bc872b004c3a081e90ec20c5c3c38cf11a2a14042ae83951a0e1e742bb8e5524ce239c40e890711ea220cafc852106f210445e393570eaa2c24b4093f10d72346a3cec1e90f0e0c5c3b087411a2a004c678855d0a020e54683839113ee2f1c3aa879d1a360edcb728907110e22dc93389cd1c761aec1e6479d8f0e1d0468a8cf10aba14041ca8d07040f167c9894013840e004c2c496d8880b166c2cc8cbe8027081ca558207266a004c3a08405076e5b9448091790c022d745ad86a10f39101600982070e821d8418b96bb0dce5a3c1e98e31076e5b94a01890712021c748bc966501322a645328a4726d258dc54a401393fe081c3b885070722485cb6e96c92d424cd4348925f036215442ac89f70026344c5b097051a19004e2cf82fb00262f0459389bf177d004e17d8207002610145ae49d78d7258aa009c5650ec22c6c26f86a310c2140c67f8b5b13ae004c58083c722a12c6e5a789bf19712c36037803b007201b41c68352880b276c4ee8753080a32ec4ed89dd0ea61dc42838d09116a34042f886b92bd61ce4a66855706420c7c0a995d30b0a3ef48be49ffa956081a202c6df2e91081e0f4840513fe1014103874103d21d8418b87871a360edcb728909120e24049428839116e45e4b6d8601178e2d8c5868b09049e22f2586c6dd0e821adc17e96370e0e341c31d86a726f21de428985fc8a0b10542824aed8cb2185a573c90910e61412202c1e9080a29362cc8cc0903f14647d44405840e1d040f48761062e1e1c20282fb149a207c6604a4d8f0e0c5c3b081e90e82081c20282fb0aca29341c88a9f07ea072468383d7037240d4ab094f91f3a3302202c6b50b3e497c98987992c0a1d4c8918e4108092936103874103d21d8418b8787149a0bec2b289f719822b9c40fd195075615944fb82070d6a07a43b08bc713d6207c584863b049e49fc47a915b1179207e1a896d31612078c12783b322b2207c8bc88bc95d701cc27a4ae7998227c44fa8d07178e1d4c5598d0f0dae5d22559c63f25d6523493f4a4d8d6a167c92f93130f3258140b2875322460464202cfc1021e147428b840493ff166c2cc8d5690231b8440847ed8a0e12048b194c90bae4ce23cec741062e5b94b7a93228d4b02ec8bf45d388f2460a282c4d52ae10e5e03984f6840f1d040f4831707220e5c54f83f507ae081c5e385d30a0a330468d86ad076e4c8a2e9c2fb039206e481e45058b3e3304a1f85991612570404e8ece872f07a468a89f513e21d043b08317072e346c2cd83b72dca1a849b489071202341c41c88b722f217c4b6d8601178e2d8c3aa85051a1e5cfc99145059a7e4e5c2ac8321063e1de40b495f50c7648621cbc1e91a2a27d44f889f30ec233043518599072e0bec2b284df13ee21845e38d0713d61d4c2f88b0900262d8cba58d0f0a071b0c320879c872f33042cc89f50a0e4b0c2cf8cd32ba2497ca48868b090e05946838875178e0e1c7208379021e3e32140cab306a109fe91f8600840f1fb4b6d4099862e0f5c1cb401387661a94127856513ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c39d91d10cfa0ca2365c75519fe1b2c6d5c59b1a091b2e9038d050eaa1cac3658c3525e6312e1d5816b0eb61cec3c7890122965bc454a4c358eaa30368cb8c648d971b2c53c4a859902004c61a4a798eaa3322365c6cb240e1d6c3aa8a7907be0f946068d050eaa1d4c39d872b26824bcc9268cb715fe0eac3c5809d0e1e242c0cc933a94f31d5490391e919e648e42408a8504b629e468287550e7602ec3528bef085236ac48488c311ca19046254a858e761d546828a952cba56f42748203231e340253cca85002629e291cc2652682120437487550ea61c9c34d86bf09d2483c54a52078eaa2d628f4d1e92472481a923c7c7281d48e6682875d0eaa313436592150f4e244c917c7c324372f4465b4c4d849a313290ac5a90b5a16942dc87550ea62a5490a801302d6319290acc352d823102903c75519fd47a63aa872516b2306c00991f118c9465e0098c1a993f1d74350864129ad312e64f80131895463e350862329a21e2a8c3c84d070134163aa87531a09460e1f687b69b1b1a7c3238d8ca2db0c5c62b4d9387ca303a5c0c6c70d922e026c6c6f32c12237c28c88b70f01362e6c58d930c7e363a6c4cd891b1945a666e8cd90c8e337a6dbc6410c7a36da139c273093d40d626f84f8914f16343a385650eb6229a7e6c6e509893ef604692d29f3b1b142d987650f4d3e3623384469e3702340b84eed81d60c3a76bc4732a713b167aa818f2009397624086a49cab16649724e3b888e133a6c2c4d50b4645b2687c5a513e71d9491149ef8aee44ea47ac75b0f4d098e1319650917702ec37480ed01d65c22442c415224d20f605d848122fa10ec8bf483b888257aa41bc4cb08fe550241ac507258512d643c84b48443088492a48178fea205ca2b47c5810202b23bfcb0915e20f645774389852a563a19bd0a91f0a147484e424d9c621d84637824d1a36338c3e2877f106a2f1c1898cc10e820e240878599106e1d440b78d07232e2c2412f8e5d03c60cdc41d8be6906f1e8441b859f0aca33f21c4c6b50d7a1ae41c48b090d56341a41bc7410efa23d444288370a4e0cdc208841503c6186c683477f99c6093468d8e3118de1f144f7859f19fa15943a98cc10b320c743b0949503c620f43a0841517ce22ec942888b11f614842938501021633c41ab94af06ea1dfc68749ef99c61d4c66085990c1250fc68395c122de2c2420a8029013a109476b483da32a341a3e2c3ab19c638c4637824d1a360f0c5e38741106a0c4c9e1883d0ffe043c1e28b091982166404e818a8d570ee435547bf87f246fa1bdc43d0ee90a86bad890684fb09949a9424d8f1233042ce827d1d8a09f467e824d0e7a33042ce92c5120e22dc41c876119c649fcba88e3b178d09f61268d150e7a33042ce92c5120e22dc41c8909250a38c4637876119c65d44b278bc71a0e0c7413e8b0907821aec1bd427d99821cf42ce92c512124a14671964f1a0e1d5448587ff120e22dc44388cb104621cc35083bf013a09f43bc8559054213442f381b703110a86b3086f084fb476c669809d0c76190468793b119e257e4819837502160d640f1827d22b21bbc341849c849b1cf47188c6f1caa0a8466086ad0b3a093468787bf16120efc3c98909120e4a144398823116e1f1430a8d071796338a30ac09d0d661d5432c86148f8b027431d87c51a0e1acc3aa86158c26185420881e3230d1f1631d809d0b721bac4f989ef0c9a193c3e285fb093e128434184792c4a334c06d93b1146a33c4671837d2bf11f163e28ce28f7f1b5c2f989f513e20f0435b825f236e0946b0581ef23d1093672a8e3118de18741268b0907821adc12f960b03c607e48cd8d071b0a18fcaeb8b63116622c4ae3424d9982167435682a10b7238c46378e550e7a27d44f889f313de1d841df879312124a14439882311863c6c66984e90db63bb45b1824d1f1a341a126c265013a1bac2f886b30eaa484423b849f093a104422b94610c26078c0f9863b04fa45643e580db0cfa094412680f309ca188443e83ff0f7d3c6e39e8cc10d5a16741df879312124a147c68d070d663c6a7c6d2eb19c53c6e660859d077e027472a8ce30e7a1ab43c9890910e611e424f84110f0617b48c78b631c6231bc4fa89f1082a341c2f89461242207cc8f44eed8496571c94b8d070c765a22767d5d724fa4d0a150ce551c6231bc6608cfd0b2a1e241508ec5961202742d095c11de1022e05293c92b4e022c26542a199fa4b1c484928507824d0435b825f2c1607e468382a11cb705ac1fc4e559caa166c6714e55978e0ef418988350e7a33043568793120e20e49e18ce29c7718ec1a883889c670bf41514e3183d2004c6714d858dba096c17e94c7054935be13f878c9aaf17c4b8e4d218e8e5b925f9c1732c3d2fbe27493fa8253019409447af8eca1eba5f3c74b27712f4e3b196ea97a31d1cb6f4bcb8e9648ba5c9c3c524712dc6023946a96571d24ab648b9842657d23a6c0750cd91aae355874d03ca22e2590d76126e12c7e354850496373bb482b8f7303023a92526c60124c6214a4ffc3172e8618024fbc59f139a1e646d687250d221eca4e6c6870d16491c3d949bf8dba58da473c3d3240922f6392921e906b0de45e3451188e213d21cec76f2d290e5e10484ac822709041a940138ec20c5c3c3801302260e5c288883506f2) (ReplayFast.packedGroup 6 0x20445e88901229609c41b485b301ee47f418c8a7c81ef0da413885b315360ca42f582710f0a2044353834f0d8a165c20a8bd1121224049428bcb0c9619245f380330a02241c44393510abe0da429787650e764de40ea852501ee10048a591d107a618f4465831907b211ea200c87308ee120446a8497093e1004504808328dd11ee392816502d205ac6428c67136a26dc5a686a5292e4d8218cc27110220ca45e88909250a1b145e5864b065220445e88909250a265c13887650e76165c3c2850126f2241c44384150a4a03dc480914b23a20da42d98be712161ffc35385eb064e05ac60788230f0a0edc1c988d508fa11ec0ea80330f7a0c6440297308c4b0d3c408836904e21e14194873b0e5234ec69387650b6614048b08aab0b1205ac9bc8c79062e30a21a7c27106d216d4368832910221a9c3c285eb064e1cec394834f0b0e16249a18909250a21cc461887115ae05ac6a88ca5082a11e44b58bcb17ce55c44a283b704aa08b422f88e1094e202c40988151146195c3b186252cb2082a438c7290b0e162419488c709b31cec26c8aaa869f09c41b485b510221cec1a78d511556166c26ccc2929b20f640b58c78869f1d54b0284770d1609c4368832910221a9c3c285eb064e165c20a8bd1118e242451e8a3f250a21cc4b58bcb17ce55c424f822d08be074c26c809d164a079c95c880d069e1f3c0868fa890230da41388785065217ac3a98dbf0d3e1b144088db11aaa10544588d7709ae16d42d78adb1b4e1664b2f85d310e222945e5863b0c7a36f4520816b02ca05a465582531736528445c921891631d4c6aa8785065217ac39d88b1122e24549428bcb1616369c3b285b30a022b6c933816b22da32aa458cd550d8a22c46d387650b66474456d816b144232aa458c4810d8a1a7c58587ed1796581c6de88b3114a1d8c8fa88b111be479447286f1056210a4268964b1735204619487531b7e1a7c13885b90b5a16942d48adb1b4e35dc4088b0b090205ac6de8cab1882245c51091f498831b1439487251186232c47286f1085213442628557098e02dcad043698ea60da468b4b6d8cc64512510c3d918ad0da61948c3504e20da4362890122962c8c3d348c78d3e165c20a8a2117a11eae318861122490da63d583691ae51eae3a98dbf04e20ca419388c686d32db46208909250a0ca4480914b1aa22f2c31d8c4b04e248d46dc8907111e1d4c6df87850e761c943f686e11b4618c43b2850108521eac9bc853d06d23142625c7530b3636fa620c7531b7e0ca461ac59b2685231e36886a70f0a17ac6a8859b082a11e45e8890912024a14439896b22962f9c5e59571093e48d40e9822d08be195c04e8d41118d2db619487531b7e1a9c1388daf118a24048a58c351ae61b445b687a6986b36bc13887531b7e0ca435388c51202452c91a8d09102215dc6d1855b22792db63b38c5096471d9c6104b0b8c7618f49d88dbc8f5b1b143d64ac58e4a4682558c7531a2d09c63a98d1704e2337a542c59d23d529e607784f694434774b2f49fb8ea612b63948a0684e3166c68c87252342344419484ad0eaa1cec3d993350d0e1a4c36086e70cc64bc44fd8271155635345b9863d193909c635387830bd6105426b965f0ba621c443988a512122f9c5e5879303c618f41d582712c162c8a4fdc72513f5281e2d0916093f7468466748d78b2e2f2c93e8792895b346419487530e4a2fec8d091830f6e4cd41e98d111a2e2d7c6678c6b1a16308434f878304a61dac10484ad11ad194eb3686f086531d541948d028b9f1d9cb2c432986521d5466c43299a0a1d541948c4d0eb627ec679858d0aca173c35088c5120e240448588b722961f2468792232e5216b453c816b1882204454245cf9a0a173c5e88755196d173e39d8c4d0eb634144fd8cf30aca241c45b877d24fe08cc2c68887245e242c3e4890122960ca43aa8d010dae18743929215114e1e9c2e79331028e1b4406c845f0ca6228c0308a071022288253ccab113fa2b124fdc9fb1202452c626875b0eaa29e4369925523a129e653c920693fb1cec394932e93f727f44fd83c116d927f66828bd10eaa4b9c58549fb9a0a2f4419487550e762db49a089fd13f6166c3c5869d0d42094436b8d4696db1d546828c4d14f22f4463b87a916d929e6682875524361d541948c4d186a241c53c86e30e4a1fb46258ce70b664cc2625c16b152929e63aa8d05189a30d4480914b04ca1d6c3958a790da247441e98dab18960ea2948c469048219b292bc6a1118931066498013188131366269335065131363aa8c4c84a30e9c128923699ff1bfc34d4329865233fc6828755243624048a591fd18351ea6369825307ba0edc3d48d2099ff33fc3aa8d06a4ab0f8c60d522f806200d42934cff865234143aa873b0e5233fc3ae86cf249a1a4436c86e51a023324320931119ce48bc9648559193e162492f522f8852188491788bea49b1c943d952398d261eea8f4d30517a132760558f56981b4bc47ab43298eaa0ca45ac46cb88e619a2194c6cb06521d5462687250dce1eea365c755065230341f58d0686530ca41e98d050eaa1cec2cd8cff23ee1ab465b4329a40e34143aa873b0e561b2c1948c9d25e60eac8f48901229647d467f51e98b361e3a64ec73b193a166c8fb86ad18ed0ca66828329232f244c3e18d208653)) (q (ReplayFast.packedGroup 6 0x14f407b875b06521cec4fe8b73154233cc2c688f295431a9c294875b0b721fb42db8aa1114210545e88597147621fc4848901250a21cc8a58bcb23a2193433d849f092e03542724b73865227f428280f70eb61b4445991d093fb1d4c54e48f391e627f45464a7b94f62d3628280f706521d4c592ca9d15222c2e2ae8ad5151529ee28280f706521d4c3958b0b07a62a7453d81e907c6296454b8a8116424bcc1d5929494f729ec5928bd114e52c96484928525d629ca590c909120e230c45b96ef06c64a92585ca9711c303dc194863f0eb61cec394872511c12b6e2ae8ad495af07a45984ad5882a2f449949350956318fca5d4a3f8ea633ba1afc6a70eb61b143238a3b283e1bcc37887810836575c3bd84130452036c2b4835f09c65c441c04a3d99765a146574a3bac9e28e693e8bd0944f0f8c6014a218eb6320c64386471b1a475a503d14b23f9141629e85050b5216b42dc8a21151e05ac3a98729140e31f2510c53d0a0a16a407b85b903d21d4c3948a07185d28263e1859d2685243e36997168a0b1d4c67083290d4e14f439d850519ae243c6588c5f02d62a3c2ce85b30b6a47dc66a8cc30fda336a4a0cc8d03d230f2487c0f706521a9c3ad873b03d2243c61786d1076e4caa487c0f706521a9c3ad873b0e5245842c49343076e240499591792de5141607b850518be07a460a450582d6141454748e58c8e5912470d1e323ea10a448a854d116e4cb246fc5772279235e63688c783d2308a29ec753118e14f461148b1a5324baa29ec53d02d603dc19486a7118e1d6c39d872511ae22c46088c1d1806165c5e8939b1212241c48083dd250a452c5988bcb0f4e1b8c31d86d1266218c46098441182d235e60a88c781ee231c0f4853d02d6317a463c8c701ee07a43a98c6d02d614f2463c0f703d214f43ad8329118e05ac0f48c5a918f1a9c39d8597082a2f449cd890912020f8c439914b0f4e19ec368849709a205ac62e965d168122e60f48c3a90e307a461747ab8aca33ca29ec87101ee14f419487530f56231c689864711711eae3d588c790e21d4c54e93af18451eae3d58917250a14f443880f706521d4c65f92eb1a191eae4388753197e1c9429e86d7122e4a141948755082a2f2c31d87aa9173245c9428bcb197d21c607b853d06521cec43888b18d4e1d6c31f9235122e24544899285116e1f0cb43934290e30ca407b875b11621cec29e86a710e24e6a458c53d065222c44838c34916314f419488b11167244c3e18c34916314f407b875b0e4a1e9c36086d111624cc445993af15225c9454648b3982e5c9460948b1952e0f9460e48a588761312451c6d10da62d0a438c7530809205639487250a99204e2408bee8f7b11e44a2453d8ea633843d2853d151d1e962ce8cb08c971d4c670453d81ee1d6c194873b0d4e4e6c282c3e5182912b688881951ea103de256873b0c962ac419486a701ee165429e8369268630fc2828c36895b03dc3a985b90959192e29e80f70b721d4c394864b0b521e940b580f70a7a192c2d68a9a8c97192c3de816b15351ef607b8729156214f42ca8329268624048a585b90ea6303c3b387a70da21e965038c848c972ac407b8595037206342dc87530392168482d45059202452c48488730b5214149208c288a7b14f468c46498d4e231215fc55b27a903de29e8d1919f2337c1948ab101ee2424324934281ef32f455880f70652192c15f928517ce078c20a859710e61a9c3c185eb199e2c1436884790d6e25ac24f87a50492025c7198b5e857f4a141948bcb0c762ac42cb88270d4e1e0c07b87270db613a458286b72b220b9417e8b5f0f4a11dc15f47a58da617ac3d292b8857f1b4c8db84cb18d602a41ee82be8c972ac42cb864b0f79204659e83d916991ef61948ab10d4e165c20a928517ce17ac3c18273199d1e961e0894118d5192e9428329179618ec5f3841510e62ac435380f70e764a2435b8b050e12192a139c87308f209cc52f47098d0609ca32bc0e72851192e1df95d88c93166c2ce8d328abf097c2af462588ee1a2c353841511ae125c31d87088ba710542e9455f8d6e0f04b05453d917a03da292c6690e1913862c5847b8a0211ea26cc7290e4a155a23dc55b0a411006394872524de15321b4c3b707b22c821a7d4110a7909c63c28317231a243a07bccdf069e0da4138875301ee16e42d284011b465b046b94401902203dc3a985b90b1a0d3c4fd8d2709e6137c2d09134863318f456a40f7869e1d4c39480f7140e35aa07bc34f199e09c407b8d110d8a14a419488110d4e1cec39491610fda16249a18909120e24049428873110e452c18c91d123ee1c646a68a3b147210545e585210a4a192c32481451132138404d84a086330ca4408872922c216249a18909250a03dc3f684811a220da413883d30f4a0c64374840108f618f45e584d907be31e223dcc6707b2313a200c7550ea61c9c1329341264d0c6619493431202452c362873b06322e5c8fe8c4e86334d0c48488c3250a18f48f291d717960ac45b940f7865220441b482710f0a1cec07b8da31aa21d942d985010b2e2b5c9bc816b194a0c5c62840f7869e204413883290e761c94312859717a22424480928522962f2c31d863d01ee28a45138d631b3e1b843198631087a0c645c58213188a45f4a6c83e5158d0c668fe8c4481ef) (q (ReplayFast.packedGroup 6 0x8823aacc1f13b234222fec6470c7e3422293c00711ca52ac392918311b61d4c07b800711ca4cd43aa94ab0cc64af432682ab0c960ca43238527292217f2487c589000e5b64472c725000e487c51f864b01ee0ca46758a3b196522ce4598c1e91c30f04ac348db8ea6344a458c8b118c1235e45e80068c9b001c392921f0c9a192c00380f70e4a235c5c48c4323e2004c64a48d796ba001c39291f12db922ce0098c689163004c60b482f905e311a442cc530026329a326c64b000e03dc3a9864d16c22134a478cee909b31b40098c22905f004c64c464d865203dc3258a3b000e1c94608864d002647c462d422180860882326cb55169e52ac51d8b5c8bfb2ab45ba80ab1819149e00387252342192c19487550ea63594a5585270cc622146944413882619342fe481581362a9a325c8150652192c35380070eaa1c9490f8cb119ba45a426b86c70de2282446e481599862b14003480fa47e4a523bfd33516d914f62f5853d11b6189238cc75f085a1b34558464f8ebe471a312c6c711c9157e35b95b28a7b1e1ca5e45278eaa1844b4888148a0b2f2c94288fb0aca162c93f8719236907660ec826c89cb28e45e5448b802630e2128c25126810d363af931484e743e482a81791dd509660d39564800f001c07b81e7849a30920eac0131821026e658809b01ee30440e9c01318b5026e3a98cbf000e026c0e986df000e49340e9c59b1a69072e32386c905d6475a04dc007198232c407b832924860fb404d8cb31516304408f85010ebe15749a18909120e4a1444788b70c4a14ec31d84290739026e36f9216800f09cc003809b07ca304204dc00703a60ca4353853d0e5209cc2d9873b0136072c8b0858923ee1dfc69b41cb8136001c29e82730b6a16cc68e88e11a45026e04d80070a7a09cc2da8cae8137001c29e872904e616cc12b8cb2800f03dc0e983290d4e141429e82730b5a16d43ad83270e7610542cb8bd1147624244838901250a21cc44388b722962f2c5f3864d0c9e00cc293809b23a219ec24f849701aa139451a887d000e203c91681e681371ca407b85050a7a09cc04d832903a62f44484928525d6242c3ff8597069a16d42d9872b07a60f7c0cc83e503aa4d0497983ab03962c0412b8afa83ab0964633409b8e7603dc3ad850503a60ca420a859717a2241c44388b70a4e24249428be700662f2c327864d12161ffc480914b10e628ec1a682ab0d4e14f413985ad0b6a06343c285eb0ea60c9c39587270abe11dc33d91d107a60f7c0cc81a107ca261424584a1013648a43e7882f109a20341c0877d013a079c0ea92670a2a061c1d592f314425714579448b891628d4063942925b239ca2afc033093e125c06a84e510fa203c51a8007013a079a293c5690efa050c293434d81ee074c282853d04e616d43ad834d0902157c5e889012296243c5a8455f869a120407b81d3065214f428282730b6a1d6c5b288b3121d0d3607b81d306521a9c29e872904e616d42d9875b0e76161c2c493431202452c487834d16d22d9412b8b6f23ee0f94599434d81ee1d6c13981d3065214f439485870b124d0c480914b121e241c45b8887121221cc94285050b5a1a9c2da85b3064e1cec20a8a3b17962f9c975863b0c9a193c019810d069a157c2508497013a026c33d922923a221341e983df07ca0e045a3877d268215645808ae329922b822afc18d146a031c04d80cf28524c1c739434d92a2253c12b8954821b15a4086852683a714f42828329069a1ca407b82730b6a16cc3a9855f03a6334467782571a19157e139875306bf0f94611434d8a7a1ca413985b50b661d4c6948d3d04ae353c47083e51855096660482571809074e45891f4810721cc94286a70bd6105423c896b17962f9c24f81d30e12193c04181e7101e0962139c34d04e61ca48b0858902d61204251850501ee1d6c19483270e7627ec2dc855f268624244838901250a232c45b914b13fa289c51e88d706be4da251ec48114764bac6848bef0f5202ec5ad4a2798ce4bac62d49fd86521ca48b085890abe4d0c480914b120e22dc484928513f605ac24084a30a0a03dc12b86250c8e235c4fe8adb18c127f6240875b03d227f4b748b3093fb50e490748d798b628f43d48b4e8c4b2f2c8a98cb28abf05ac07b875311ad09ce1a68753065203dc29e8505080a09cc312877f0abe3344665934324fa4baa3bfc0f706521d4c65f8cb9268623845908c108abf1d4c2af8d0d11c205ac92e455f8a0a03dc1949491082a1aa436887850bd64d0c484928510e625ac9758be70e1234240f18b010abe319c0f48c1c8c4b18949a18909250a1dfc2d78ce925d632ca3bfccc515b632ba312ccd10b5e33ba139c0f704e605ac62d81e9182109ce3a98505080a03dc3ad832904e605ac31281e90efe2f44611477f9202452c8e886d1182518966368c5d29164d0a139c16b07a6141419484150d521d4c20287a30f0a03dc2f5925d268628ec484928510e62f9c0f188f30c4a1dfc1398c5d124f07a460946258ea6141420280f706521cec393892703d2307c59883b70dae571417e8624924f2d04634924b04b60bf435b973491e70f745134257a76253243f6973d04ad0d3649388f307a629ec28280f706521d4c3958a7103d20f8c5928a8114b24bcc132834d02da05bcb1995f5080123ce5a68a7b0a0a) (ReplayFast.packedGroup 6 0x79c68c4d0598de0edc68d4cab9cae384c2e18e60994f31bc1ea8c24994b11d464e45058e96141264fc247186932761228984993346bc6fb4c8d80de01ac1834c8790ce10ba17bc22f01ae0bda63cc2a30799164635685910f2131de0a781c498a711d43364c519c3a38a413b8dda989b387471a832f1bed312e5b182eb161131063778e28987f17c42fb828f187b08f40fe4c3b8bb2072261cc101250530de23884fa981b303467c40a98dba02a261ac473130930be600810f1b2d30ae34686930e0d30a6b8388ea981b33cc6c34bef97de3ddc0bd8e8e97df05dc5f74c0988e24942602ccf319f12fbe0c08ea897cf416c89a85c522812f8682d913b0b9a44d25ebd0a520e209dc7724bcf8d0e566a5e5cddb1bee05cc7094b9b8b9617248994b978f561df247cd3c50f25230647888c111f12dd6356873d0c82533c9624b73813a2bc25b7c7250e521fb25b6c6872a692d367a584af22512d1e39e8c9e966718ecb7c4ab3a26e44b42548f5493f712044fd48f580ca01a42c048b58da223d239dc46708e21312352d20f0ed61a92054c6b705fa492c38580a92df5014623380510a8a009c221420d916a31a439d820d15663452595c4151d812ace0b58b2a841b083468a483f8eba2aca106c20d02d62ccc2d68a98841b20fc2da8d130a0e083241fc16b15311cee63488b5163e34545a38b4d0e762db23f6c049009a155a39dc5b5183e0f9439d8b6f24be16245b98d11199a20fc3f68b74907f34c441f8bce96eb4e3c35692c523ee241c6c78d6917e92dce92f8589063a52bc1f2937b16e6352c8fb86a7270e351c1e0915096e70f9435691f71a112dbe2da848119991cee60f80070e760f942da878916de2f845e7888917ae1ab43f691f717e92dbe39d83e50b6a2dbc6ac8d310fda1ab42ce91f71b1d2dbe2cd883f1a212db658f8a9896d30c4c1bc94b4969b2a6468a85ad16652d1e58f88b51a2a2cae67585b315312c9611e8eec93fb32ec5e88cdc93bb4e841f948b5964a22d41f68c68937b111c2328548916b31a459289dd153222d42d386e5242e33aa45acc1f137a4af424086e507d60e9c8d087250e5e1d64396876f22c21a6c2c4869d1a2634441d2839f183e1e0c6758b5d19ba342465d811f0a0217b410488b5165634045e0882527b227f24eecccd13ba2a642d58c1f1a2626f64fb89bc93bb277454c4b3da3c2001c39c850d299600aa4eecb25199a307c1f585b119d627744ed8b5d0ee202ac1cf83a502da05bc97891e12caa34440038bc1070e0ef41bc8f2c964b2c7cb509243164a128c54c85b11b3a4b3c3db87b925e22e2460f87250d0e344410483e101563c7469c8d7f043622d48f78d989667307c4dec9bd1a212c96a958ccc963f05ac63441a387ce068a579c52f0a6640124e1c9c3138a01fa044c0a3014e1adc0444ae1809a5542530cae107ca0f8c5304ae1967a0f9c53e47a18d7a1e82556c58b163d2a862dc84a30b461354279912e950748c4aef82c094f7141c12b4a3fa1c63e5c28e90f4873b07bc1ce42bd8d9e0af2388c6d30e2128f623284f694730e1c85e4a278d5e0efc3c94a2187b259aa504c10f1f4d281e2ca81b9205927fe0b98ebe93fb534ca4a919b1fa927ee37284ce8ed7119422346cd8ed21b32243c0070d2a121cb3c471d8a021d9439147178ed627fa389c9010f2119d66e8839a89431c7438987170e3e451a24cc4a10cea12624c2c5f30be219a24aaca07120125465e8927d17cd1c4670587110e2a5052388d1d10e22382a4a7c3d929b9243e350878c91cb1d9ca5b47d98bd61aa423c87d8857b0f54300820925160af2470c007286a085411c835491b7001c1ad8357047e4d8a46cc2091d5d1b3636691c886731d3c087833891af16743569318902b1b941cf87b88f3b452c8e9475587820c748ab94ef25d11d4e043802a84a30f041284719800e00ec01c83588c9b001c037803b007201b4a7d464b950215a60098a708a6f2a0c0098a76873b07cc1b9d04f065318e4948863284a3001c18e96bd04a1072e3b786df073a1e7431940f7a47e0dca04dc6c90d421e2c484882705d623649bf91d6800f14dc0038725234215a407b864b039615743af800706521d4c392809b10c22b5490f8d748ad303dc32581cb0aba1d7c00383290ea61cec392921f0ad2218456a864c8ad3001c392921f01ee192c0e5855d0ea61cec6918d291a4a166c64f453781ee192c0e5855d0a021d7c00383290e761c943aa871915aa15a42d88815111e22dc29b87790f0210a431d839d243e352a40ac3290c961d5439d86a7120e166c3c54569865203dc32581cb0aba1d5439d8ad50e3215a440a48859f2a147c8704755800e22f439d832901ee192c0e5855d0e321d4c68994910ea6026c6a7456982d615a2326cdbb0e3235d22b4c0070e5215a434885870b121b7c46b80f703961d7c325855d06521d4c39d864d10c22b6c442464d8aba21344598c9f197115a692680068a4f319c0098c1c8827004c62e41d3a082086a0e5c1cb0c9603dc3a9884d0396239400394ab0c9603dc19488b31476074c19480f70c96072c4728007295622cc51d8c108397243c293873b065203dc32586a7268624249428413000e2394a55864d064e1c943d993350d8217f4aeb81e30eaa072c8eb82e505de15a44708b008ad300cc8c78c9f0ad2)))) (q (q (ReplayFast.packedGroup 6 0x95c9758c6686e3250c4f0899d0eb600b42f5878513720bc44ad431193c20dd40168943133a4a54483888712124a143c2875b137217ac178873d0f121c841888719111252a44af433593c200b44a1899d252a241c45b87850eb626e42f582f10bf21cf43c492a50efa57e419a926706220cf438c875712d252bc4b2433d80da01bc1c6433580da00e401e806f0a2a144c1c68f8a85e3457c1dd837906265272016c9b9133a250c4f0873d0eb61e14036803d00de290c48388b7005a0e2c1788a0f131e259c1bc83bb066a1df2178c02d148624048a58907116e21043c5899d1286278439e803b007a0bc430c86170e4a1ca434386b3067a256c5218907116e26744a189e10e7a1d6c1b8899b0ef90dc64a189b9077601bc036802d0716290c4848873120e1e2c4ce89e10e7a1d6c3c2803d0aba0cd44c8898d132625fc9d8859723b6260a19ac83906f20c4ca5a83350a3a38b219ec75b1312284c4b08a150c660de4189972104061df41b88559023a14c42a88a0c85e3290c48388b71286278439e899d0eb618ec3bd899b12b600b65218907116e2424465894313721abc4ce89e10e7a1d6c01d803d00de01c419380070c9a23bca3086190d6618ec335877b0ef20dd42ac87190e6e00b44d689b3134e157436286f1135e135ca6489a8805b052c01681e9131224744c985670d8a1bcc178833c91df283c4c7801313611e2e4a189b90d5e26744f0873d0eb61e1401c803b0bda290448b89151226230c45b87c322be1e2c3c683ab13a625b4477877b0ef20dd41a9895712c20d84b344a419482290e4a189e10e7a26e435783bf0f1929064ce894313c226e43ad8785120e29044b689d29483241c45b8909118626744a189e123ea1cf43ad877b11de0d8c4bc496d8bda00ec01e863b0c82185c30c86b3000e264c50a896d07762da250dc6b30c2d26e649d928f13b6096c4ce894313c21cf401b803b007a1b1435089b9054653fc17283ab121e242446586f30c76191c30b89d29373353c4a189e10d76274c51d89ba9287250c4dd497383ca01b40358039007601bc03889c3021e3df2138c76704e1250e4b989d713a627846a7841500de01b41c6806b137225e4009894304de0c3c50d837912b619344d04a1b806e00ec01e90691d7609dc8484943933a105401b803b0026250c362960912760b9412d86bd0545250e4d98bf5128526e6947893b1a9e286c32689b894371054037806d071a256c01d803d03ca41a44cdc37912f125ce50d8a4113361934521806f00da0e2c4b98039021e3e3a199c37906260cca6f9c04125c137c66ea87c7258d376677a9127092244e2326c31d0c99375e8aa9165116937562d488b4945b19045164dd38bd649a26e5c6a10f2137262d394d49b8b169c9b24dc38176562cade4dc18ee250326d8c5b122f526764ce89e09b0f10b48e1499d933a353c4dcc9a1002625e24cdc99b002626e26bbc75d0c8249fa6a7c06d00d601bc03889c2933b489c4ce4bf5878a2fd249fc6a70d5e24fa521c99b12e60de4520499d933a09345214ab18e7e2ac26a5c4450aad30e68f4915293af1d444eb4bf584b61af4a7f480b901624bc2d7892c901716cc2da8a048ea736c40df46a9805e00fc6f8443185660bca0e8cb63038f0f7c5a040fd819e554a079d3db000e03f2050c6a9294502162ec81ce80b705540e3405980ba03440658d4f00b237546e086671b0e37646e58dff1ba6187c02d8dc50a9a37fc6e983ff1a96370c6eb81930a6a10c4475405b81a201646a78dd50cce37640658dc11b0e372c6ff8dd30c3e016c0238c3880b715342f885f3007628b42fd8dc880b3353c06c896317ea02840238d871c6e387c02c85f70be24f9c70c87ef1be64fa4137958e80b303644b185f71a9e17c49f38e1917ea361c70f81d1008e00dc04291e101e6031c40587531bf601646bb8e3e80b3016402d80c706d651c26ffc4bd1bf11a5639986950b0d37e62f985f52ad1199e23986669aab0ffc2174819903204826a7c0d701b235546a78e27010a552a6efc451245137760708d769ba31bac1874dcd848e48aa6dfc45d09c6494c2b64db190620bca6a7c0d701a237325fbc1471c5d2fd606c8dde97db17cc5f68bf71a9e191c5fa4da9869646e22a6ce431b523d1c396868f0d2a1ccc2f886110a9a13147248e4b1cae39842538db097ef17cc5fb8bec9afb35f467c4da99b52390a64ec68f0be21a242f98663193a1c2a17ac08105e934c66988a249b7b03b40e246678be217cc3334dbb88a6564a333c7030ccd31067318c411c9536e603281ce9b6314bc6624daf8bba560a48fc91f1b5e14bc2988df89b5f391429a8dfe9b57053ca994753809204043a945538e5a1ccc024804d0aa5251e1b589469b4711c4a7e4d9f82b211c42bf4d7d8be217cc6be4d9982aa56226cbc079285d201640281be9b1f15b43d585709b1b06a40e447538bee17d401b87529b0f08dc16491ec9aef0b34a8d4d7582b659326b9c0df235535ae0ad90c29ac70a649e440a1810a02826acc3d91681355606580d71bb9354611d8c349a9f18fc9654d4d8de647544874d4b808e00e42fb85f5011a03ec0154d41873e0f2a69ec1b101f1312e6258d149a6f34dc7064d3982b603fa69bce030c3e3842698ce631c46187c7244d259cc6390c2fd8e1c9a47058c0b391e09a3b) (ReplayFast.packedGroup 6 0x377a49dc19d027203d429a871129d900ee2e0803a927324e481e905d03423c6249cc939222a06547aa49398332065c7a24937926e2a7c2d58cd2926f16b42d48a8c920b0efc1de8ae4920725549624099876e0262448c879112123be3a793d691130054b5144c98d0e1a2c2644851809a011c8268f170952411a420c01504d255d2407ce3115350a6e14d828b059d1f9e1e683d107420d6600383588f9b1f343d58cf90ab62b1a3e6cab9156e158c560465d8cba3b4a3c5c0151dad115622a806c8e333af477a87771dd51c463f2886d015e003c21746f382860cbc1c0464d805e03243e04431897a02fa1c5c4b70df50db603b80750cd50cf639e8749120503ce0ac80f2862322dc420876106f222bc1b6863b2c5d09de046890484eb03b4ab341e5aa6e049a038cf9b02e63b2a037c459082d01b601993be807b04fc091403b828a14c40ce8d8f24ee23aa01cc015009249ea01bc22904ee035425582b328021f9c4198430805b0d94a824015871600dc016894b13420cf44bc88ef002a00e401d83530756203c3004015871600544da838b005a00544a4803d006e26c49ab89390076518435989b305d61b2400386190c7623bc39e885123ad005601b803d002a4d5c4e94015806e00ec01e801528c2274a00ac015127501ae300923f229d005638c88ef076a0c44016801500de08543c588dd00d601b4300885b121a1e3439e864d145d01b64c786b3132501ae01b800703ca01b4035806f00e21bac36482eb0de609d431d8a33145e58f4388478b91de456c3e186010f1a1cf44ca471991de00dc01d803d0d3a518449f464d807600f401b94610d664dec477438b8c9a00da19ac24b076658943e68600842f1d241d89768806f07944f889e111de00b44a5821707160cd417282eb0d42256c3a18037007624ec14f888907561aec3c689d3120e191c45b88af12f10e2e10b895b071600b44f4894b134225e4350851787aa4eb210bc21713b50cd610b89db11de256c01689e112961a843a4802d002a01bc364821512f20de43b095e32966275431d963c842f256c0f289f100de01b41c7802d00d6005403888ef0f061d244a589e10f1618ec38c89d3066a270c10b89d512f21d7401c803d06260de49dd820920f6145c7bf47198e322782444c03700764a4a38cc78b0c761c644bc9295260a22ba3c5c93713a6250c016801500de1e2c44489d48f1700b44a5801500de187410b878a928700b44a5801500de1dbc10b89d50f1725e41bc878a926f00ec01e8a1a91df0e2c4f44889842a4a1a3c5c20920c11aae2808dd287170e2c355803900761e2c1a9895a8f171aac036806f161a0e3a1c5c6ab00da00ec03783270f162224837832f071642e2444c32700da01bc4af478b864e1aac036803900de257c7cd471992ae250a355c719266a1aac4eb806f00e219a2355c6ab005a0f1c64687190a2a276c3558719078e22241e183ab005a252c49d82eb0f152226016801500de0854b1e47858f321af41e4453d8d3e14f2355c71913ae00b400a806f00e20854355876f2c7a487c33646ab8d5601bc1d5871913ae01c433487850d6a1b6438382e50f1700b44a589d5134225e415ec25305791e1635583ab005a1e144f0894b13aa268452689788f0b26cc688899300262852388c71114591aae1e289d70f0a27844e989d512b625e449d87430c7e0c4c1bc86aa8f0b4cd438cc1e513e11c46323863f146d145635a86d90e0d0c3636d84e9298109e620a8a0883cb27843ad8279122e232c016806b00de0794186888913ae0c44369803b13b6274c34f86470de60bac49d87192c62479c4ad89a10756247213cc711062109d601d803d2c56186434e95dc84af0cc41978eb883cb095c4f481e50a2a01b401c8037007601bc3c583ab04ea09e43c28e7912b60e3c1968eaa8f17145418886d311de1e2c4ad48ef93ae274c4b9851483cb145447783ab1112275c3c2893704de00b40368039007601bc64689d3071e0794831832d1ef1257e4ab838b1285255e01c803b06560cb47be4943807200ec83583311f1d24de47783ab11121e144ad491d862a505a477c25713d223bc28a89d704de00b401d8c8d12b6274c0f2906491df0c4428a86d311121e2e3c283c313425d144bc451584ae1e2c4f486b511de145449d48ef86221e2c12b89e90f0a256c4f083150eb60ebca0b478b84ae1e2c4f4488984ae27a23c5c78b12760f141d589a112b60c4418a94170eb627823c5c3ab06221b4c1e383c31272094ca6189368f0b1ad49b54719805a01ac03783c7061a58c21b8c3dd06e11c468fe89788a2b53fc12f89a08a271674bb144ff8eca1694387437184a61c4212bc2571a9d0cd6359833484af25e4016825712950cd601d803d15d90c46016894a84af095c8fe42f18f8e5d4a150c6c507ca4d1212bc7c717a226ea041c6b1245900b64ce894313c21cf44dc802d010626240f489ad0c9a25848af83bb03ca0de418982a0810700b44a189b9133a2784041825712ea093c9f8890912fe4a142f5878515b613949758a5f131a18ec4c893b11305095e041802d1372250c326895703ca25444bf40838106250c1df89b8810726743c2894313c21d6c4dc802d0bd60bc40f4873d05564a544848907250a0cd4188926709fe14041b8864d135e166c12b89a90da2020c4d34257934e)) (q (ReplayFast.packedGroup 6 0x212205ec0e119360be405e80c300460244769c4471f993afe31e8647189d3a6652c82eb148d2b4626384671d7d2b3626d84df195d0c6618c8ad10c822b3218cc647063117d674c8f10864b11142fa83249c37191c70d4ec18cd6198c120968a9d7f1b9475dc4cb098e11fc2234eaf895e4302734c0d71cd138de71b8e689d0305047404e3781b638da701c64d0fbe500211bc04b046e01fa5c7c5c50b9a429a49fc93f1e8a40f40c78ff696932d245c747cf828605148694331a07e380c19887ce901b050c0a081391f8d0cc640683309937011c64d4eab809601fa74ec23d04860d4a722ce451e16032474b4e6d9cda3a7406a80cf1ccd3a7675080c91e2139b606880d9019639b274ccfcb033a4132740c14702763d6a73cc3ef036939a69fe939f1e4d392654083d9153d391606880cb1cd1390e2e590a49a9b1a8439e8d4c93670c7c19089a91366103a006c00d15e938fe1758b5e998f181c3364b7b89ae331a5b5c6eb29c22dec5b54e37819a3c4271ac773233538ce06680d31ccd38be07a81249c5b401c0c78f569c53065c0c78f609c4f2bf41758b569c3f038c6ac4e1983624802708c0ad16c5383623385451c17054c2bf4e03808600fc78448499092380c118822320f9380e4249075044e424a424c225046608bc83b4847a0fe088c84a480d844e08cc8044331a0160894812432d865a0cc48334121846659da008c22b06ca543442388490fe2203400881209bff04e41b2802d2a6e0e02529c09d14a5002e159800a927712bc49d4dfb94ca06e45dd4ddf88a2129c49d448f9bbe37ec778848f1db137ee24884932245377e88e8ee5092a44d26ebcab30956129c7a44dd3845608bc8324dbb848a26426c7c6b50f3512d610485b1085a12d26bdc20912fd356623584fc9aab416c0c28ea891d3245c24bc6a3119621cc24b88e90de11e2e0ad80ed0f152a0e12d88e58be21aec34d4843a2f2452c18b83d911c9182e9c291fc896b02ac36a92311506210c34184b4802b011c00a446f85120a5c1674093811a024c16f42cb83ae0b2c237860b209e54841434d4f81ea35ea314c6290aea2672687c78329112ca660f83791a212ba657482eb16510afe2c78d0f27320afa69fc55b1a1e169481a4d238eca16cc8c44cf583be0862616c3d507ba30b264dc0e100fd08ee025823b00fd184630896c3084d25260a38948991b05fc0bc8f7298ab13ac273807e98931a2c3438047009a133a52fc2eb066927fe4ff8e9d205205fc7b549ff93fe05d452f4b8fa8be44da5bdcb8f09ae2dea2fdcec91f3205cc817427b84f617ec57f4c0f8b5244da5c8c0bb025d2d262e285c322652ce659c8c9b18920f545c84b3996722d241f18c0a96730f741ec8b388a23175c2884c098286052c7dc4bf585a24abc34d4bf18db615225cbc7490762173a48ec3af12392e0683690b1065e3e424ffc9ff1f212da62d681b9290d2cf618f81fc9643141cb66439984a60f741cc4b0d890a121a4a7c803129d14ae3af91cd116e4ea4310852b0ef12bb60ba8ea895c31d045cb4ab998aa30b426f8c4894bf3dac0bc8e80949b0de43b0877c948705fc74c471d8e9e0c5438e4a4180f64d7a32cd04f0cb2466a51bcffd09223a52519ce8f09223ed2430c241048e0d62264c4c90e15196632c96f88873090c11f829e807308dc01c91990872567a41ac13f0ae249dc01e48198b52375a282cb530a0a52445a745058a0a20644fb8b6290332d443ad8505106a2d4c5aa855d10c22d3a282c64716ae2d4c2828b4e902f16248b040ad91e63564598400d99760bac5a7400b8446205c3f180ad0016003440c4a2f83220d940934a2d895602ca50dc3ed26cd285e1ee93c68ef708f41aa42ed8d92242448388cb2c7e22dc37882ed05de1dec3bc845d142b052ca884a138dae1ad434d4a0fa2d654c233cc47309f9126604e8873104619e424c48d191de1d3c28088d0941b03a427b4a099d2a3bac2998ede93e3021c0b849e987da48124f0c1c1038601fa4edc21b043a01f40148444802b005460449d7802a348a4eac0151679121e00a848693a7005457049c3802a591a41ec01510791f2e00a87ca93770054bab49b9802a34fa4dac01522f926ce00a95f493630054aea49af802a49aa4d6c01524b526a600a957a934f0054aba49a1802a493a4cec0152325248600a89208a170054285499b802a48da135c01504d5103600a840c932b005493048e3802a238a4c9c01523f1264600a91a680570054015407f802a01fa4c7c6d92cf9204640883e307ba303a4c6c74524411cfe353873f26862c848fb49898da21d942d187a722ca361249fd2b1033606547e9469f808a24fa01dc45d0075085e18a8216844301146dd410d8e820432019c0330441189634f86248e1319dc384494199e62502477c58f11dd2106049884088ab011422a40fd807e03f20e3c3e7038d260e3a0938c92ff1cf48c7471787aa1c5a218c0e3086125e62278d548a131424ba749758d8a2e023e2c0c90f8925ce003935c92db001c9a44355800e0d521adc00706b50d5e00383568eaf001c3ab496b80824012380c1a70e0125a63a5930892cf001c8b745038eba140a4b2c6bb2c85258600394d292bf1e0c4b5495b800e52524abc3e719e925565f8854c9297005423a824524c125261178a1692870a44ac7493f81b2) (q (ReplayFast.packedGroup 6 0x549427e4fcfaa4a50a4a92929f2a4e418a7e4c18d03913ec647587110fed3ea676c81731f513b7e7d781731dbd3eae03a94288a7f49e426343258a7e0c925a6cee503023ed2161cb4d05853e5e07c8bee9d8b06740cf8f44969b2d347624e6999f233cc66b4e2fa226400c0cd8f5296eb1cf48eb4ab18eba2ac2041c599010528b60678a2c945f04ec51749e78d42279a326c03f0c991bce11586f2942704e4a3c46b1827238ba284c5f3142511fe23f850889371a8c24d46158d62185247cc74911f126ee3618b7493731dcc4dd44ad800e26e21edc3db1f9e06640c98ff487b712b482b43a19cd2442a0e8c3a12ca9071e0e881c707b631ba792d0991e4a40427c8c24103c13dd699b953d0aad3dbe07684fa890f01342a1848681670adc059432f9f860cbc86b4f6983e60d62606cc0d2a4a50a2606d5272a4a4a7c5f7494199f2250460640b3819a02cc7acd27305e53c667788fc11ea6400c507ca0f11d53b8684d8fdb06ca4252763c54703693a4674881811eb1275e1d089d70e7135b673381811ded347e2e58d6d0b3a347a761d12720764272197c32f20e53a1689b944b215932b67e181811de520464088e85195a0f5462c4e8590222e726a4cec71d0935166a28d48906320c40df4ea1a0123b0c7504b7b874a0fd2566cacd16f5080611e82009d0b3a140bd8faa9d0f3a1c7b48f6e9d0f3a1c0b981771dc1080659e82009d4f038c98343ada4ea0eb26a4d5011a9102f6a9380bc9d1b11d4a728662986f03b42ee8c369baf11d48e24b4d832e064c7834ab39bae2d345594e299f2a0e32568cad120c23dda568c177209507c60f8861a94f3033c6ef4331819e036c79540bd817a3e64a14400ba0da002a187ce8d20b23a9c7ba42c39fa641740ce8f18817b42449b786eb266a424485882c32a5602f48d0872f20ee458205ecad1059a0c24a2193b701790b0e85886eb058611c453c42c38aee27dc37593351f2e42c47ca8f99061e3e4437392cf0586489c84883950e4a3ec4b488d911f92550c406873104de0b1c80590351c520c6482083309f633ec402a500ba0164b3c8c850e3968e149a870cbf5206d42c637590b120ee424c870457f88e215fa870c6eb216211c47cc84f6a1833e6496c50b1a66a1bac7cb8fc920c5429e06980d521493f267e4941d02ba424499a86eb038a430c1b68f82a1231bac7cc8577212211c42eb84f7212746843979160a1234cd458b86eb1f2e3e4483186eb162e3e4499a8f970aee50742ec8f839f8e0a2c0c08f82a10f05ac1e6407180e240c283dd07b02be0d5a83dc35726060d6a83bc4710bae15fa831d0631d2d3f262ec944c8f0b1e141e54f63a24e124477a4f039d2a05cc7b14e4583664bc2719ce331c8938a67e48f0302f205d47148e649e07586c78185fa9f933f24b0b817f2c311f6e0bc81751d1d0cc67368ea906621f6c82890432a323c6283ac14102763d8a522c243148941c61d983b7160d41b67fe908706ce433a834d61d206138b6716905ea0cf3bd482f81731f89418e7e38173051541860be8f9aa097060c8184bef97de5a7a823c1731d6d0c8e191802a896b0f8425a5041a20205d47e2503fa0a23b940b98fb4a0771bbc88e4a5d8d861b2452e4e3381ae38ca81ac3cd07960a3caa18358a05b401c7ed86ef1ff939a637791169c6f39a471b400ba14a421c8678ffd1e96033409e800aa04b0dac1b390bc996b3fdc7ec83631fd12dee5bd8cb4a01f212489c500b859a4642750cea1030a40aa7e3ceb71dea1bbc7724fbf82a65672145c28b1f0915fe520857e85173f143778fb483b70a2c0ed4f83a26a42ac37791429ecb42ac7c2851f21393ace23884fc9d2f469480c4e7b9d2e3acc73d81791f053a5e8078e9702fe3d92241d3c90dca132c24180a49df72ea45db8b9f00262f0a777c13d1f8d3ace0b981751d6503c611d82d301e133d68cd8cf506b13a367468fbf02e63bba761c17d02f63b0a0efc6392b2e077c8d14e6f9cde3bea59ec357167a0d4a804d04b21de05e47704fd5873e0f32426c84d19c1149e2938cda9f633ec44724fcda882132a7e5d4e7005537a66f48de28af301a403285789f8f0d9c00545698ad22a6a7d8c46d2b093e5603e8f949f4f0c7c1ac4f9980ee01cc2be4f9788ea19ac7cac0790af93e46a2193b70af93e2e0148218852f0a5c81d4f7f95020edc54e4f79950206e46314f7180fa516a7b5c6bb29c93da6750818120953a1e743817b1f613b6e1d783bd18d93b1e0b981771db53a8e3448697054d3a6e0dc904a854b1a2434b82a49d131a2c9b94e778d0e5bf25f9ce891d362fcc73b81851ee13a26751817902ea05f47444ea39d8e05dc0bd8e7e97e7060c5f98ea29d373a6c5f98f689d030fb40da4d458c8e19046a2480d9d0220327b0c46708910a2e145935a9eb7190454b4e8d82ee05ec7464e6f82e605dc7374f2daa5a06d2753c1811d4d38fe71f8b049e4f0914a494f1f8a0a2d6278ec3df250138fe5778e3115e12f5671f8b04979b2f3426b8bd49e2f0eec5774f118d16599a784cb5105d62bda422cc6b1a1630845af83d510893b5e0a9952c9d072ea45cf8bc517862c9c0358bb29b6f1a84a678e829b6736dcb088db29d071d244874e1b808a010c01f8f1e9b2300c401a802f1d0520364068f59027a3d9a424ce1b1b22340a17cc21f0436) (ReplayFast.packedGroup 6 0x490c1e9876f0dbe1cf43af88b706222ea462f859b0aba454c04d87810c762bc426ec35118c910ae635931118bd0dbe38788b308560dbc21583170eda0edc3a580130c8e13723a5cd0b0bda208466f42ed80260bb21cbcccf16be342c12983d5072e18021b7c3b7182630741b78c208c8f336c66f836f8e7a0dbca68890e89bb332c6678cc3094b166c2ae8b4688570edc3b7924317f60f4c12a970305db337c3a58b5284ab490c1e9876f17f61b7c3508c2112f62cc44bb875f0e7a094c9d6890f173e0bb4003863b0c8e072c60d420b8bda1e0c350873d0c821d744878d4d1212241c46188cb116e188c31086f116961de4111842b09ba12940a587d111aa0d2440d825304aa004c1054d6f8b3a135c4dd4c43a1d643a42988fea9007307c66e83d92e051c3e3878cf119de200c64a83b718863d1c6bf4a2b8e8e173c60b48b991723602401cc61182e0f643b388028e1f1c3c68e48c78c023092387c70f18da231c68b47158dc6084c31c470f8e1e31a462e8c5f23be1d1c2cd82f08e1f0edc3b28a2b07b235bc35086c5182616bc9c58e5f0e1e337c38a8820945728ac6b7ccdd232e3332515c7651455200e1db880323a528ae1db86a10d8a474c99589130e2a28aa289c6ad0a251d2e350873d1add09c62f5874b04e147ae351941aa3d30edc35091d306e2244c3e1947491db0ebc47645ff821e17fa8f2c5af271514aeaf8961486230c4c188436196960d8429551e3abe21bc28f0c3dd1d154776b9d93b4a3af43e47f8853121fd02863a580a0a3971b6c04551c9a4c61b328e3c8c3272545be4218900a09b17cc5c88263209a39728aec3dd2e3e0e62687c7491a1d20863c187470a022082826c43d136941166a490449dc712845424dfd84ca37f233ec67d0ce92bb60bf8aec9c4f1b7417e95e09baf389c67b48ed87ba375c4764211842251fa63acecb18ea43f2752c3cb079a0c7c0f78358991b3b8c7d98173209917ee64685fa9d175ac48ae839895a32b448b790fc991b323475281751d15380e01f8e02a3873b5484d80d323693bbe0668eeea3731a2c3488704a32f465c8ef51b5a1363fdc7a290bd1dde420a566cacd19ed0e861d0909aa35f4fdc35a91caa0a3089411790789d5b2b349f04e7f9b964eac55f428588d20a1411d45fd909234042fe8d109a6700c40178e7e8acb34cc2b244fb80f601cc27d42579cfe095c75645659a56159469d4bdd97ba15942ad8be897bb2f742b18be29e4f33bc63083b117710e3e21c829f068a0e3a5a4cb49235d1bfe37f8f2696932d2482851af969241528d3c46b2b094696076919ca347071c0568a9ea3271314ad184c6a31f442c2e39112a31310c4011954ea0a341742e090509a67158c2ad8d329f2744540c89004947f03d40f545198a3228fa6a1c749216107c635d81f098eb05ec8184c2798ea350c0f48c26910b1b146914519910a146428d8f92a3071d2418a8674a2fb147c7dd4d559aaa05e40be8ef0a2df2b4482d81751f8145b63748a828e9b01dc3a6516b956e14dc5634bdf8e8e1d143a48bdea2d31a3416e51658b9239a28afcaff082a2bd265bcbe119aa15946764819a7ca0ecc572458b8b16159440c46ab99621aac65b51578b1e164c658515599da22c64588cd497c3158c2ad8cde97372e6c5f0515199f60ef45dd5147920a2c1c1dc8bc4a0e341c457883bf18d92bae03d8aea8b9317248a3514f96820edc5b04b9b973641542e39050a28716542c78ce08b93450c2e45147a0b644ec2e191408b9341742e4913ca28716ec2df9054a2731adc8fd41db800e141c0ed51298d161a4438550f59afa355a459c8b31a2143be2d4934f1ba93c567e18ef302e64172737cd11183e0de45e048319cde3c52407ca71101e2a0217bc2f701ae20c2616cb77185a31ea292d0910a4932763478689193a1c12459c8b319b942c612786749e0f3c1c1598fd8a1331b6c267509188ea11c4386430598d238c460f430198260de45da42ff85fe0c0403f430386060c1403f5077a22a40f42e2910aa0e70fb4b50506d8b2a4df2830c6ad265541661cf81b4a0971ab41b8504787b2304a820c10f1f8540ee912905c9e8f1d1c2e742f5856e0bd2762c59b25ce263457f4dd7a2ba285a5f3c3152e290ce6291872106711ff601097408b971ff49664289a7a63bc20e8c6eb03a20a242f98c3f1bae153420886eb1aae3494a8142898b96074437594df20763b142e581d10dd61e5c5f38f4705125942781cf031fa540468088f8ea0772f9c14a83c727b62fba762c5cb0dd607445f383c727b60a54a6f8ec5159a40fa7e7d2ad05893d1e9db94430b01352e3198d4a97cf1994a92923b0b01172e0e8838929be549c2d08bee8b7b2f9c2de90510b7e44da2dec5bd0b964172762c1d10dd611c4a2c4e8d8d4255bc6e541d183a23a34620847129fa1bac50e8daf17953a360e88f470d1217cc39386eb1d19384693682b1056e3c8a606c19f03423c1a4d9cff71d8a44520edc9b3295d07466068fcf08ea1bacad5807902a619ac3b981db0b421e543cb850703a2155c313957e83b71bac7e784752b5601e4335877302a60194b248c0d0b421e543cb85070b0a05a4a5785571eea26cc31381db0c35329e0568ca71c2140d60718eb2a02305cc75e5009a08e3e120e8c10903a205c27fac2c312513f3e7e784710dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57442e985af2626390421291411f86147c89241d583aa32f22e9c49b0ba61d942cf8787062a4c4c2808caf199e33242cc855d12d1126e25088b909362f8c0f48ba289370ebc18a849b14621eba133cd1d04ce0e5a24dc3d91829099e2cf95d10732099c1e488190c121094310875b0d8a17fc66a849b196517fe3c385af23be43ec8728e39122e24546f183150d565cbc259c59915f1099e323818d04ce1c3a24dd49119cd099e3ad81e90d7a09bc36282ab0f0e16bc8ef8917122a21cc43c88cb0bfe0c54312875118221a8c23c84d704ce126c2598a67046203347ac87c48c4b1aac3128c1a8c8f167c310c6c50f0e2f0c66f8ced0c8e0c543a7876523be1404340930a860b0c1468845ff978607a45cf45d397b207a45d045138eb61d9c6224399924e333a1cbc59f072e1e1c1cc851317322e345bb8b850d6a14042cc879926262e740038b950ebe1574597831512d1144e1cc859f2ba24c4c212851316a62d3c2cc9141224616bc20a8b868a272d945bc8e5516f90e661cb839904a6167c3c3931319c6334c36a8d19198233c468385990fa10e661cc83ab12790e661ee859f07321d6c74543998732215c9898d110d6a36b423b85130e3634ec3de8d9a8a27349c4a28d70872f0e5c4ba8b630b3e094cae887871a32330467889f519c61a8c4e185990a26008401286b910ea2f1c08c85ff021e37d2289ccc119a6338c683859909ae14162f585d2872f25d42cf83970a262d7c5a78b5116aa2d4c282859908f2135c8ef88e916b10e5e2cf83ab075e0e5c3048007177a2edc5d98bc329222ed2289c621287e144a310c3dd04a61884323875b123a47ac5d946478f0e337c65e8bc319da14042cc86a308f20c543a787650b5e3964a534621976a331438e8cc28a270e6442b88230a261c6c57d85391965144e657853915ed12961d583b30f422c0a1cbc3ab076618243d08af515ee2c1456f853d15fd0c6e6d3882f1b050bb6b018aed00e1095677890fd02fe3f02101ced5222606047d240a9a76e2672035c36f1cd202a4101806b240a06cc409406b80d60954035842b18d2318460184a518d6316c62f874b18ce28ec61c890718ca18ec41c81cb2ea2001c5d4425587de2fec921875918ce31a46358c5b072e1cf42ce851280d72c5c1db806b06360edc45981d50b3a0bb44598c1504aa157487141d583aa32c218dccdf16be30841ea970280d733b460b8b5500d632ca101cd1d015239a410184e9063659743104611ac0a1842310c42b0c42063418685230852316c96289071202221c44788b72296317c630850118d62d04afc855d187240ccb5882330e8a14ea18dc0a91cd2080c274965d0636191a311c3d91841148e2cd87a486370edc1b887a90d5a32c2105c73d0ef1080e1018d15040631bc1018cf10d4230943b6831719c61d1c1054203840631a44018cea840702a42918c610eca188c3748481040641c462f8c5b1506319451d8c6a840710acb2e84d11cba013421486c50d42243cb57890907a6230c46586f505ca0c6c1018bd3209a319a311c0ad23a6244c3e1842b0e95148e1db852314563352291c3b70d4206343b286231cba10a436685cf121e5abc6108c151822241c2ae859b0a0230e4443888f116e1df4291853b0ca21d160878dfe8d9b39740268481076e1d1c3a487450d9a24043c885890b3a4584ae889c3179234b439b96630d491b364218c148c4702b48f444a598c231ac2528c5e8c431d6c3b28c9688571d1c62f43978d8619043118621040610a46e1420b876e208434086748153082c054836f240a0f4c90f8759266a2c5c2158c61076e33145aa8397103632ca215d335162e10ac62e8c671682300c6358c5b04121cf42ce86cd0a2758e445f442ba43e48141e98759266a2c5c28983b7072e1cf421585ed0fb230445a78209239218023ecca8516625c0c5a9442b96b610ac65c43978f06308465e86ad072d144e1db8b511826333c6578253062e1cf428940a9841602a41b747d1882a1f6444589828e3f1e1c18a874f280d02a6054871f18de1f4440e8c6118d6317462d83d30eca1cf42d786ad0b3a4e6a40ec6dd075657bc83847d198c2316c2ce91dd18b91e062d783928e3f02a46378c5b0b3a31843c0871f0e8e453c4818c028f03323c5a28c070e7a240a38fc6ad114631ac8f28c5c815302a4678870f982e07a467640a99a3a02a438744a190e2356a1c9c8b50f8e4ef2054c765076e1e0c38f86ad0b3a1e0436885af08f212843a385010f262424480887922961ebc1e980a9079a38e44af8393103912863688c15062e0f643d784a1122e244cb9787c3274e2be44c6833d137e33623c0c59d076e330c5108c128e3f0edc658859b14423042387c70f16aa1c3c67883b720961ea4695470f8fa21c3c3c083b719821ab42ce8d190e7a2a143c9871f11aa24022ffc3150bfd23568bc96e690371cf4215448b9af2122c6ae47d196a22d8c8ef89130f8634845a94781876e1c6e2d791708e1f334c12983b70eca1b4c1ee96b10e36244c480915b11f9191e56b8b5e88570edc2ce8ee28417082c1b7c84d1a2d082e387836f18c24cd467583b719d21b0c6748cc519da271c4e4820a86df1c3c1b78c6908560fbc9218c6718d631746b78c5a885731746358c031682191c2158c668c8f1cf432389070e975d4c2cd8c5e8c8f) (ReplayFast.packedGroup 6 0x188c5e38bc30da222d448a8887111e22dc0b58bc7178625744ac8ba903d22edc3a0858f290e0d3423d81bb037a113c1dc46238e3609e40b5849b11de220c8a58d1d1baa1ebc3118c6a8937337c24d8c5e8e370afc0b5871798ba333c6618013182519fe320975323aa279a1dcd1532bf208cca8843af91de4e448c042bf857e0c460b58efa857f0afc1dc8ced0cfe305c188862518c10c461bc83af0c020f5438b8855062233a21dcc2bf0e360ee415f867d0ac60e1c2dc857721a63904355810f1f750ee633e8c2106261cdc58283b902d631ac127874b07351cde610873718d60ebc3a58601162e2d7a3a5c855110e23bc66f473787da47fc39896968e370afc33e871b0e961cdc5dc474b8b1e16545f24737857e19f438d874b07a2451c5e18bc5173e2b9439b873d0d5e2ea418b90b08e972f0c5e28b9f0ac61d2c396876f177e2d1c5e0816b17520edc9de890122f2120430095c5164d1d2e5cf91ff2d322ea45938749876e180491f93bc8e6f286c15f471b8e36455438d82bf0cfa3b6c1e583870b7215dc65b836f228642d49be87370d551d163a18a4c8e37189415f467d8c4a01aa1b8ccb1013a2be215fc371057e09e42dc91cb0aee32dc38d867d0b4a32cc1ee8afa8e3705ac1e490f70d9b4f9440c8ba88cfb2c2466083dd813a3baa1b8c2790b720afc2bb8cb7227a34742d28cb319d62bec26f809d2266569c77542bf84f21b3415f816b0b7212049d08577196e44f42d28ced0cfa2ee215fc2bf04f24a8c366848102d61c3ca14892107ba0dc215fc6cd04f212040b5871b27420afc3a28be9175e07a45d2474589024e840b587450cfb1d6c33e474589024e840b58c971716144c48e4737a65223ba38ecedb17520edc5e2467d98c224745aa437199de2ee46598c611e4e1d24356831506e219d45aa824f2b8a2bea27fc16b07910f762d283cb07ba41c476484ff15ea2ecc65f8c5b0d5e0c546a144ffa0e22dcc04e8b0715ca1ab43a483150cfa13fa1eec5a50eca120490e95c504920f745d98c5b11da2d3a1eec3dd17522f1459383b720950f762d287651db60f7463688ed16c10f7635688d70e92240427f91790da64d545a042bf8eca16941ee858f057e2f0469f8bb2857f16943b2810f11de1d3c44182bf229631a450b8b5c87bb0f7462f471b8d9a05ac13c83cb0e362ea45dc8bc50b4a0edc87f471b879616e476d90ff0b4a31846778cb319d60c543a486ad09be0dc499190f30daa2d541e98a411176073a38ac52f0a6a3fb2366cbc704f233c43668ce311de220c8bc8b09077205ac6378315049e0e6a366c6cd02d631bc5e383af19e209e42408ce3274223bc5b1888322f2231a387c047009a426236ad0ff2062170c2e290f921e64f6c4b180708d9b2f1c13c8d1b0b2a33c49be8907110e23bc67146ab976e337c1bc8c148d4b0bac5a94653a852258c7cc85e68ca33ae4ada901a8c8f0e7c7cf462587da54aa310c3bf1609182601484468a271d9428945ff8d8e1904329452d82ea3f0a250c6ad15e90c2e35688f884f305ac0354267a7ba4ef49da8b0e8177007caf4406b9cd201ac0f882670616269437480bb0b3e12048b095d1072e204c4e187370e5e09e4352430b9cd201ac0f8826709420c2c2cf95c10612317c5788b4118d2316c1758b731d69129606a8880894327ac1cb42679cd201ac4fb826686e72c5c185c6b50a5a4a241b9830a84cf39a4035826703e1126e7188c1487bb2d4c4768bb684cf099c2cf91610e525b1c68a83970b3e458439496c71a2212943ad91e10e5e1cdc2508b5c84cf0e5c13386eb0b3e4584a1f87370e5e126c2508cf116aa144c1ee45d385d62d5224dc59f287e57040b491610e5e1cdc37584a10dd6167ca1f83090a1e574424d8c4b161257fc660449ba87e1d941ee849a8943574424086e91cba1a94026827913850f761ee96b123c2245c1d583b3250a1824582915f283e2bfa24dc39d129a1ae443a439d9e3e2d7a1ccce4105db50a417643739f324bf2133ccd50dd60e5c00389eb0b3e12048b095d126261e6439b872f0a1e05a4ae08687189200ac13386a506e658d2133c6eb0612099c1cc8c4b1a6a5b4458c43998eca47845a943978b3e458449e87290f0909e61ce963484cf0ecc57c41f180d639a44fb826700d639a40f88397195232442cf95d12d8e4c4c2128c7b02ca001c6518599023209e45d8439783e2099c0358e69072e3254645859f2ba25b1c989842518e605940038c930b32046413c8bae872f0e5c62f8c690b5e167cb638165000e04648a0859920822eaa1cbcc7d1906167cae896c7262610940b28c71000e320408c859904f22eb20f8c26718de39a4035826703e231842d7859f18b645042cc8c5e83e331f463f89ab18e23214280855d0b32167cae892591386320401080250d721d44304887502320f245d681f1021e56fc7db426780d639a44fb806b1cd2347413380070b3e5b1c1828267072e1c3c2cf943f1c7e0e641d986c523be5d1448b8873182216648ed43978b3e50fc66a84a123be244c8ad8af92e8e3052133c267072e1e1c2cf85d31a22126c6ca8da517fa4c4c280875f0aba0c546a98db50b3225a224dc5d3093633aa2e9c59f2ba21ad436e89191b5a1e6498983c90d321c9417e885f2bc24aac23989631386110c151871503da19a224dc49b0b3e)) (q (ReplayFast.packedGroup 6 0x706720816b06d503960538325172603941cb80e508de070c0e080a70d7a06ec0d2859f0f3236b4ae8872b16de13643de8699136a119c4e981ed088911be23780e484bb329c8e740e5814e0c945c981bb2d42122435e818d0ae219541d79523034a069c2a7874b088210ec240826302d226d4072821b04ba44e4a2382bf23861e84005474b8376029c2b8832526ea5a845c9836a8c47170486745718376029c35e83252d422e4c4a095ed1c820dac1318ca70a33473c4b190768a173e3c75e8fe9141e3ce2192c1a9064a11be053859f1c82179421ac96317dd0c960b581bb014e0c9495e848113b90c960dd80a71c82141c1b58771266a5b640d885510aae549423383990f2a0c921b5c9411a3a1e4477d85a921ae1d2c7e142eda17a09161b5907e81af188c5d940bb84ca4922053c16b014e069417640a791d205ac28580d708de1c7405381c1037614a40c690b91fe23e6c40d88eb0ff6227405d971b030502ee2dc80eb0a5217642ed854f21f243cc2b88dbb2dad029e28580d708de029ca6f90ff1fe23e6c87c81a71e8200ec15f90f2814f23a40dd824522c605ac38e90b9017611bc0e080d701d606ec21a8573034e36bc122850b06022acc0268303014e060a21ac2450a16035c23780bb038206ec2a785df009a13bc18193d32a7a451c28c4245837602ec23785d90a9e01340d48245089a10d423187c502c620460b38fca8f8b06ec05d850b0b7214a40c6871d0f8a42d47ee8f87216603d428e81ea8f8b1c744774245837602ec23785d90352153c02680d7038252ac4f0830305fe09148a3816b1021142e9ba846f82d60bb606b83cb1c820bb205dc8e908de035ca6f865501d606ec05d8dfd0a1502ee06b846f017606eca558529031a1c747cd8ff111d606a40d387f721be3d043f28d1d194e23cc17e87c527a63b2a237c0bb01ae23a4176c8d101ce0bb205dc0d71bda06ec06b883307960f4482c82fd27b604a42a7872d08de02ea419c1bb01ae4f6c094854f0e5a1dcc419871d228e454412f838b169120ce81888d721711b5641988c7071242e212ad0d51f1e060475e40d791d2035c0d286d48307095447c818503063a3a36ac16b01ae1c7436a88b526ea095447ccecb03023e6a45ad71b01ad1b5638e80d703761b5429485d90bb623e49ba8d330352069c85c90971fe222d487c8f9b21e60cc411780f508ba083a47cc1c3285123be87c8f9b21ce147435548ed9a2e2f141bc8c228a1706a40b394e707521cc428540d791d2035a463d011204d035e0b580d69067409c0ba8f8e81af06ec36a8e410e3a16e4294818d118e40c485c909711a23e6c0a380d7037e08bc4b18031106620242f390f3035e1a7c93c90ec918f06ec36a8e410e3a16e4294818d03622034419d031212e3fc46148f9a8dab23a436a816b0e391b5636a81bb0a52063485c9097045e06940d49375034e3fc486f8f9b1e8223ac6ff80cd1dde0adc3fc9213210220cca74826f05e51b560dd818d0daa5a3c99a92bd2d4241cc0d881b31a821c743a9cff11e8242e484b90ff1dde0c0484084af13b643b236ac8e902d6231c0c6871d2172425c818822f028e035c36a8cf719fa318c67d8cf9177645743509183049e1d4a463c8c711d305ac1e548c7837614a40c688e9034a06a49ba81a711da451c9e988c721bd23b647481a7035206eca55924b02d61c7465390de91d339042d08ad091af43fc87c85c30ca123564b188d091a7355c6268bec91a301c43edc7db1d5205fc7bb48c7a1723d047f88ecb1f360324040836511d61fe43fb884f0fca1bcca8e906f29d2420245dc5c10fa31bbc89f420f827a1f42097c12f041d05de7c2901902ee42aa45cc28b11d640b245acfa51daa05fc86f48b19c22426c83c82bb1e55228e0b98ee69123029cad395251691204686f96d71021222e346928c91031b6c5e7870a864b150c1924871a006422c86a90ab1dde3d4a28cc8710a321aaa438cf871d72060485b42f5845e0bd242ac17b02ee399241ec0d70ea5098e49082631079200e68e85a90601194667c8911177504663288e7d02310cb63ad876710050466196901a8177046405d811a9037050c40d482f809a100c4da481da84a153a3d0c0ad0f41206e09e8f5c853b20240df428d851a0a7434d481997aa3442285c54f009a142a3dec7250e52154231bcb310c6e2d7a107c25b0f7a0a8a0f6c1ed041e0782401c763189d1f663ad8b228fab39045f947d186ca37ca3c2c54311a51de62e0901488b71e143bc913108b64462001c031005e000c0918e74850b0a14316836c8f0b11743c247bda7461f5416c47afab0e3f32245c48b19111e866168b391572137c65483d517311e4662e8ccf1c62304a3c2c45708be447a3bcc45908c2446a3a8c2312cf50cb65218f6686570cb47bd832b1f1111ee244847a8e97043c355473798d60de4601471b9d5a2b32311ccbd06f23042180c301199d04a608d811927b604a22b8c45d0ae115965b38b8309ae2de223dc25f0d7a39dc744869a877343dc2998fee875f018c6dc41bd91e222440de434d8aca027458a42bf948256220dec7691b0d06ee0dd8ced02d622c40ddc311037609e438d82bf02d6168c2dc857717c206f490f84f31d5a44ba0dec5a317c2394472687590ede0e1c86886ab075e2344216831518cd06ee13c871b0b46) (q (ReplayFast.packedGroup 6 0x17fc55391db149d199e24096728bef0edc63445f39efe2a3c5408f4714e117c66e5890122963e749d78c168a9b153448987c30ba75d4c3a38a8e8a9b2a348ef8a9086271b14a6e854d23a10c2e189810f077a0c2a2bdc6a515f1154e2e98afa88570edc215454d8eca29da20dc41b23ea5374627448d8332068448e8f0e89132a241ec8a7c890f1d6c3b28ac688132a6c2ae8a9086e716cc1f28c1686b72a741de8a64869f0f94598418f9576263456140578276063a001c05700050a962d292ba84f752ac1b9401182760042081c10312c102a638180a880b3141c02c423f8b4e15ea0c8c5d71b4505262ee92b681e30c744ea4085858e03c2008c1910021016e3b4834e80b3102424340338d2a00cc032805900c6021402d803280b300cc02c814880b7154c488804d009601242f9805a82932444026804b00921cb439985f10be61fb42bc891f1452287c5118a250c7e394c69b405980662444026804b00921cb439985f30fda01642eb805b923e34c202cc0330e661cb43f6806500d215f42f340338066122411f8ded029201641ad8489047e1c14246827b00b505260198489047e37b4019848912f601641ad823f00b750c46558cf880b30d6c0198489047e199c7348e4f1242016a019c033054a122402c835b047e366448c865527fd01660a4805886b7122411f872d0e6615dca7e846729ee155a0a4c68f0be617c433186890e1630d403c942f091100ce2fb803300b3122411f868f0d121c1c1ad8e131b4639847318e570b8635f2019c5f10d1200cc2f9866309121a3c47e870b12ea30d2019c4891b5217cc2f886630e4e016411f868f0d1223f43858d511b46052434b8689054615341e8832718a2395c22c80328e4f1fbc244c4890bef08fc4b444898bee206c48784888e0b1a3c344870506b517de32b8488891b08fc4a24489847e12342fb84892b4e2f2a2fbc23f0b41123634786890e160d6e87a8e611c96171470942a58d121c9c3cd427b92e209ea11fc23f06b6199c2eb80ef054a20c427791bb28621a24944956b1bf253dc48f8cec854b08fc15285db1036258c11f42a58b3e0d6c11f86670d1e0a941c485db0e5a1ecc4908889079a217c1fb91a309190d6e347823f0d120d6c41884ef0e0e23f44c289750b3e0d6c4df835b047e1a24418868f0e0e13bc4c2807909e221aa1adc23f0a9a1a3c34b87350be21a2415284ef0e0e23f44c288610482258c1518de90b3e22241e742a58bae0a9211fc54d0d1e17c434485f3047e0d6c4a08ca50e0a398c7258ddb12aa12444ed435b847e549c11f8689138e1a3c39a85f10bee27249f38ca506b61c14469823f138e27242f885f727ce1cd41ad8a449393250411f49c7847e0e244a0c68f0d12518c41842a58a9a104464c8d570be217cc6c489c6847f0a942f386890e4e1e6c24493d30e5a08fc4a090c30b721ccc0d289d70aa201aa4a0c07b193a1992152c5e72ac627742f389211112250415289c8847f1a3c2f886890be61c2c48c8663047d0a9639a82a51c5603ac8d5835692831cd41e683cb128203ac61f91ab06b1250634b8689128224624eed71b0bcd276e6a28d46939341c471e49c78be217cc6c549bf8d2e1a247208889069631e24bdc24327fd246634785f10d1217cc3858663188250c4688427b9d4615342f88e3d1cc6376c13d8e1c847f08fc34b86890546153420885f1123125d639a807912e9016602c8e0501a6371a11fc54d08221a242fb823f272900ce70e80331c4525de7678a94829305245fb8e0e831f063c0df497584820d5408d4969924207224aec5a50b5228124acc51d022125162d084892b4d05260a581491c0d25061a082a2927b01a403184fc924f00640328114923b3bdc0bf8e66923334946288afe91fb1a3c34488fd0e0d244603480671309243e7098df702e60e246ed48fd993e1c2a47cd4351f4e0852479c6d90e9523be315866291d31cc41ac48d795361eac54748b5813a3042209c413199d22468068f8102e63ac2438d3cd142519fe39e867e8df31be467f4245996a0d9412241e583ca46c242ac15f1ee20e32423d051108d209674c8a9883ff39dc14f8e89104a07fa419ca6515360de4538440f881e1d843b38adc881f29f43ad8a7e86f70dec20745558f2e1552418c5f10be6198c2fe8e629037373c6e38e0902fe379a3ecc36514e10f6e6aa8c7485db0bb46f9426180423e7c0ca819b1d220f6a010c83110aa35b200fc021002e007c13087ca8fa311944f140e98d6e1b64b0680e923151f1684190251fed1e862ad8c448ea72ca4535474b8e1a5194385472ba31e443a366c70b0e1a1b5c33445719c5e21c2285d0451a923db40c08e9e89ff17cc24093ca89b3074405e405b81d6016a237c46f14122b1a237ca531555117e3ad93eb0ef90f2651b88eb14650e5e3e89132814f0e1c053436b8d6a24643cd85d90f790c963ec8d1c8383038c51e41bb88be115c89340e59f52410a053c0a701ca06ec0b583c9127906ee1928b1d0376070425180e5014e14a40c681a526ea069c9e9850b02d60f2436695230d56465421396a8864b07040728e41064a0dac27f88d086d7563cad391cb11225c2c3288dd721290c9619281ed873e0f220e0c1bb03da5a840e04325ab8223420f6c1b3036203940dd818d03825a3c99a94ab20e60c241e486cd0ea5) (ReplayFast.packedGroup 6 0x18847b5802919da30846858b5f0cc617f410e8fd684e7111c4fd425193760d8453941b59532061e39e86a114ba5d4c48488cb1eb61bc204cc187013205ac1b7418781322a7412885e7013206d40c3896312d609cc150418792c62a740c394f7054323441af934d239d09460da8099153a345c128913d19de157467042518b6633ba108d307058506d668d8099842206d42f3809909d216240538d1d095a05ac2c287910da2094429385ed0542300c60a8c111a421ea44848b312e5e25a471f42a18e7a1e0c718873f18b631943568479258a240c35989091682595c36e82490d35094666f8cbd184231ac3a386ad06d108462f3809909d208441fa896b1272203a108c5e70132347427482111c82258c1c388c71e2a20cc2da83008423179c04c81b51a3a0944ad3850712aa1dcc18e84e909a216144b58211063253dc98087db118e0d64150919b1272473c538836311210c662c482c30ea64ef416bc90910e62a345458a470d5a4762150cfd5074e1bdcb6b421189d225ac28389550ee60c7429484f10b72277c15094f7254e152c980835700f204dc9a683a3042233d492486f71c66386c5308a9b1bde24443a88ecc85430b0c54d41b58b7209e40da4273a9ee0b0a108cdfd0df506d62f3809909d234742c48963036a08441d5875c8423102413941c1a4020b0a0dad201031f25ac161418ba57e0b5c4c641619d8a063a04cc0990bce162468e8507031606d47208963014e07dc0b092a7061623742a787bd0aa2419c232953d0ee613dc222831900ea00a4a9f95fc836b07dc2c48963285e3c543ed88d1121e242448088731186232c8a581c1095a05ac1e6872d09a21b14746841b05ca0f4c05681b5035e04ba0e0c1f70a0e0584953934d081e2a6c2a7855108ca1dcc22282112ac21a8454693410bfd06d62a781c10369062e68e80990bce1624275896303160e6472087db121e24048a5890911963c5419e80a70a0e5324268832d04221a84b578a670c760f2c1e883870fda0a840cc92ed184108461088d108317141ca6484eb031627f4688890122960844189c16b1165084660f81e9041a4ebc91a8ad28317141ca6484d10d421b140c5816b0856242448088cb22961bd420d82e507a602b45c882628317141ca64818b085624048a5841b1e3a203a0c5c6c50d42141ca64832d09a205b40c5873d2ea6242448088cb2296299c37a841b244618ec32083d32682084497f92ed03322a5a108c2e50a9e061c25e84bb105220920c5c6c509a22a6c0c394f7254e1f6c46880791d1a4d341d183c12bce2f5416d92ff19e9061e2a784bd058505864b592a7058502662dc858904f2347404c83730b12179c2dc82791a3a02643f789630b0605841c388331c82231a0b0c5b904f248042e9890122960c4c1e986a109a21b1448488cb0dea0b94378823112161ffc48388b7110e17cc275848712aa4d043ba88250ea60aac13282db042218bc62a846f026e1cf40c3816106ea10243be41878216061c0c58695013a20f21b9c54d0fdd02662dc82790bce276c68e85b904f2179c27384eb0b12258c2c19201058627748c49307006a0dcc04c4035806a4d344684373811a144c240942f01f601e40b8895504fa1dd431a95db26820eac13385f112020dcc3ce4635a69a0b4c4ad8cc70c69276e0fb89da93bb39041cc934d0069237635084d10c7611cc5338a0d11ba1f6c3e18e7e806b3c5401a8f0293b725ac09982c292d7038c96c494992c648041619189011a4124504817102e603ec7dd8af31f5d00d60cf91ce8067449482e913d1e2a3bcc019803508b253dca17817912d601e487f89490782579c85640339e2a53bc86b401f8066007a37bc0330ded1be601986f881d300cc07449d780665a6a3c2c0330f090a36019828c93ab00cc8d749c980665c4a4e3c033273926fe01990e0852f00cc14b498d80662fd24c2c03316410b2e01982ca853700cc14d438b80660e2a13ec03304f90a1e019828681e700cc0794089806602224bdc0332ae525d601996548f9700cc3e54971806648424b6c0332ca125a601995c492c300cc9014955806625b225cc03309710b1601982c4821300cc08442cf80660b3a37dc0330df525160199482928300cca344921806640da48fc033236d1a6e019869a8e7300cc39c491d876e31aa48cc3e1184924469838f24921f1e3c6e5937a91fb2adc5608abf14ea0d8455e48d38826304a444cb4316fe2cd40098b788f8f1d543a947ad8f8e1eb2435c3d72e0520c61b690629037029c1c388332b8204623f7c09915b117c62f880988fdb23441e083871066231a246c48d13fd1c86240964a8133026460f405b8e42016a128c6b704a11e0699e93b484a34d044c782508ebb2a3454e8a910f022a6a310c6211a2d10262048a8e8ea7291c1df8a9c8e6b18ec61c408390e6020a399cb470a5e1a92361c11f24023f421b0c73d2ea6241c45b87830d8619041b0897e8d4b1d74352472d9976307c634916f27691c9e2dc82788e0b464401980e11f9d17c66e585f11202452c91189f30ece29da352c6c32e451a5e34b8f13032e064c78246979e9a414a34acaab154a40cc551442b9b9610acba94099953227f4480914b22f24ebc04c820c8617029c60f8ad9157e2aa453587530615123624685fa8d1f0f3483890688d13337c0878bc28bff)))) (q (q (ReplayFast.packedGroup 6 0x3e1407a803b214a03b41c0807f1d5610ac83c82d90576254a03ec00f00ea01e40e790ad00fa40641ef8d971f0a00c4854814b01f2087c03a818d001e170c4e782e1035e3cac06581bf100e20243e9955f2a121174857909d214a100ca4d86611ab10b8603e90a92032170c17083df06ea003c7708c1885c3365c7c2807d2152003c0d481b1036640647ed90ad1e5600ec8528963201101f603c807d001e1602110c417214903e62df909f00f201d400794291d6e03e480c82e108a6113c85496a5213903e675b90ad01a200bc7ed83df043e063429a84cd03663cac25795310fc61fd41108d4f01f242a2266c3df1fb604f41ba821f21363b8451787f9014e213c26645bf80ea0a6480c942929ee4022170c3df05323f6c09e8375043e06340d381a91e563b8485680c90c9a12bc17044178b8a42b21efcfab212a0f7c1a1ceb7203240240bc8343212d0f7e007865487033e14226847108d61194854909d213e05141ff84af0a5e10bc43487eb12b20cde19380a6853306940bbc1c9001f0a640078176853b11cc11d400f801e04047ed4299801e3f6c2dc8299215217642eb94f7203242947c2869501b205041c084171e560cdc2a2909f08a20f7c14e4417835e1a3a1c0c529053242a419bc00f1dae3f6a14cc00f1fb601242ac8033020304040d29358801f16e408e800f203205dc34a8299214a175c85690a90a6200cc02380170856552c4978eb700d605e482c909685330a6400784d12a4e179a14cc00f203240247c28337215252040078177215a0e0429a909f009a14a480c84d10d2a04742dc8175212e0d7c82c80352b820a641e091e714da043c561435f80d655841af952e8703003c80c80d902761a542dc88ff11d50cde00784d1270102be057909e801f003c2df83371f0a549c2ef4337801e0e0485540afaa7a4272007d5631f0a003c84e85bf214a176485690a908ba02bc7958331127654f484f40af81be069c38082590dd23eb4aad400f8822558c00783370bb23d92007d5631f0a04e42df90a50de216e437b800f29023adc853818121561764856862f2151003e2df90a50dee1bc422b85b91e560cc4271887d10f6218c3ef8417001e02bc0ce90ac8def128c12c8f2b095642b2378c4912e363ada2dfc5db2156558c7c28381ae36060475b417daac63e120bbc011203103e6a938f84802342ac34a81b702ee05f40bd90971d6e0d0c07d801101f223247708a70802306dc0bb801129ee3f6a008c1b702ee42ac0be909706864254053834b1ba64194003832702f63adca408f2b019600441cf90ad0b7e01ac92f91630d16258c3cc90a50bca12ac68f4011823a42540a386951dc2426c1c08011109609bc40395a71c8606fa34ac6951fb6064c8564695831a42b40cb8f2b0d1f03e4a4090088ca704ec0a08fdb01f23e1231ac07b003f552cad38a1d13c61adc00f462f8a6236fa310c247132117fe2ff8f35219612a486245ff8bfe3cc42538f328bff12ac75743b987723f8a2f9c5cd21a117c62e285c3219117867798ea90b863baa126cba7049a2ffa2e9c6c90c82478c429454d917a363a29bc4f1231514ae1fc898f05b9068e3b181a28a272f7c3c944eb963229242da8b1089cf0eac59e914687af39241f283d718dd12ee28d856c822711d403f8247022512b60098d1089434af405e84898066178a243c52b10a511be320863d1941111643888ea885701249544135928a04d2062c4cf1c3e1312048c0330bc1023e04780910189106ead688430e25103e357878c838307045a943df819e12a438843b98a6614c486243998e7a535a1b9c6af09410d8e23a91b90e750d7e2a484c70dc23e3201ac033006a02f41af8a99006600d41af93351f2a550c7cc85d70f12487c19687312a4e1b64902836307e2389c1e6835710350d7e05e8f9926de0d7c108922711650d7e99a8f951f32175c9b787890db24814196835f06c7489c18386b70b0a247a1afc3f11c4e0b343474035806a00cc7ca954326de549c4078653118e3c0c468839f0fb2473a01ac03326de549c3298034865b4244479431ba22a40f40c98ff686331b6c75d430b800e573a16bc5271a150a8635b891e84ef264c452802a84bb12241ef8d931511094688691050a3a3e820eace2712d24abc92541c196822cc40098b5e8067167c019409181221a6a0dac3c31435063e0ea8c5a82cf27ac053416187e60972074c6d901d25b3a04cd42f12e500ce2f38099006605842dc806b0ee25afcb504161962e0fb4839952b240a059cac081f71e5900ce01985e701324cd42c4858512d60584ab09569299a063c9028e1907e225a41e690710d1e45ac62187150771063ea66896303ee50bc953818f04a245aa0b0c96b09a206d4a5586d9240a266c35b86b303822a743a982d702c106d6913896b266a13440fb92a705862a740da8a9a830f2a5c538820914b100ce2f38099266a16e427384e90dca13ac8d092bd2a561c944b18e1904ee00cc0c383eb2ac205c418d844701f6094678a90491e0614d476f4187aa360b0c54e4033a66a4af44b184d10b120a84019831911fa2a6429b8251152d00ce95e952b1c321b9499a84d10722489c4d8951b16da54f416181870616083401942a1a57a0a8454d831992924552150d2bd2a5638643729335102a489c4d8951b15362db4834953d088e) (ReplayFast.packedGroup 6 0x5b424086db0d661a6c13e884104d210ec13b8ea7213100fe083832302e100b658b802d0c4a008c0da86e5007e009c6358b5f1a160af430082e510ae471cbb2403f836a00b43128b17014e1b943dc83d30f661cc495e80230cfa00fc8a1884d277a24048bc809b26e22d0204dd3bd1212230c39e822118ce4a5cae3863b09b900fe05383ab007e4ba48a791430136319c63289d918d9026e00983b719c100fe35b8e0127ea0c2c0fc951f0e0e1204143402d82ce008a013c91d1a2d008e0168027037e05ac95e8b170045009e58b8391005a009c95e8023007e32fa011c481035a1b944598023266a1ee40d989bd098100fe0da8b07066a2d82016cb17036a04ec04d873d062e1e241b98625007e0f54838802c8137026c2dc802702761e2465e8b0528420ed412782671212208cb12413b8c4a1b943c48c5b079a41c40458b731d95009e013952a807f0dcc93290b115bd009e013862520e20fbc31281c107de009c102813b007e39a490f933504fd04ee013862506dd00fe31281b5007e180442d890d0b22063a01fc3730b72009c3128af105d2092c173803f2d82318201fc62518b631ac9638907116e242441389010e7a06d43b089a3133e1e0c1f783d3031a128c2b1864f0efa1d1431d837d1d06001c01f8c67039604ec62f403f8bda1b3c1048645119a0b043e9847d0551009e10282e50dca1ad413d85150e164a6c14c4023803a008c013802904da00fa14cc6e50f720fb42398b17257a4cd4240816912821304304826c840b06b410241df8ede077a0ecc46f18cd06b695e9335162e2b142408299017a1bac10b81b50dca39a406281d90d3a1ae43dc839d0562132c0d68b4885631bac18484d1001e2f5417585d3160103168bb80c483b31b9434d8e6901161bac05e816b02d2076430d8663031e32dc2fe8ee9223e02748af8370836b2c5c05382e10562085c6108c11182a1a8c04d9335036a137c281852685c30ac460f42d58b8a1de2158d21f0e4a0ac4b63859f243e1d643b882b10a9a1b943dc83d307da0eac35a93350aee306460181c1182e304460e8c15196e17b4280871f173e0f1cb6783dd15dd09fe37287b90ee209fa15dc40726ad0ac661187890562305213fc27f257a085c90293350dca13a415d92a110250aee2748f991f2a14941b18669060e1adc94442b1a57a0ac42bb82bb0cfa16342d0913a85771eac3d08cf885634af414cc5b90cf909fe27488970cbe06cc18c422184fe1e3a10bc03b040b1894459417d800e26a439c40a18c7a028201dc03b01374af433e403b813654ac1f7933523424af401d8c23166230840be8c1c80774af405e93352a560fbc01d8b611a2e33bc68682090c82158c8448ff3227d00ee95e952b07de0f4c04d862500761624849403b862e4cd41028d0b00762d6a102c20519da35ec5aa42058d420c5c05e933506c22d7c28b8209178603dc10285fd0cc621143bf8531227d08161a893570c763fcc8bb8845211a14d484240f7903203da04dc62501364cd495e8c6d180631ac1028c6706c23182102c6250b2a31b204dc1bf014e189462f862518d60814633876f17f62d0492183d30e7a1b9413c859b2d6e026c0148c5b15e258b451d8c64840b189462f8625180609e42cd968f12fe08245a041bf8c4a31b20bec6410d921a8439e817d12fe5d4c5ba8b4700860ac4102890705de158c2b58217116e262c50a8b4a82fb1cbc40b41779772305c1bc8cec82772b6c63241238902204c36d897b1f45041624884a481fb037c07584ed0db601d403b874b0882132207ccd03177a0de460d40f78612003a057c9d7139101f616689d4807f1ad43e5403b8d421cf41db802d81ee1e3200ad2b3001d004611283671be5003e0079019002205da007c015215200443298695001e549c7c2900902ea258ca409097215a429479584ab0b8a2abc44084c71592074426c936f06be2b2c7ed839f0cce426c52d810507c61fd4a8240158d2a004400790ad0b862a4a008c0f90076406405782210076406401f8fdb00223cac03e818d002a05640af8f85212a03f484d8ee1005a1fe442786f302ea05cc83290971ac63ada07ec01103663caa07cd0ad0076406485485c3015f003c734401180223f6c01fd0ad0076406400794f72012258c01f90a4802300ec80c800f002242541a18963214a42b401fc5c51cd1004601d90190276029c19380cb007e003c00880af2a4e42a407c90a512c63adc0bc9097069641946e99187287a5424229909d2af2427a07cc5cd1cd102be00883750076406409d818d1f0a4024018950512c61fdc85287e5015e03e442340af8d3e03f405740f9807640648048963214a029c03e818d11f20aac51690ac80230dd408e80a700764064008807d06ce3b8483c80f91f0a402447c817505aa425cae08585051903e6856803b2032003ca9390a90b8639a201dd0ad02fa069c79580f9214a12ac198803b2152057414c8fdb00fa0634007813901ea377c84f804d08ce274caa48eb72a621f8c3fa81230a52461207cc1a92136069c795803b2152057414c8fdb00fa03b42388eab00fe41e416c82bb128d00ee14c8fdb031a003c29881a71e5603e40aa8f8511d600ec3fb90a50fca06fc31a8eb6837f0634007953109462baa0a5c1d72a8903e6ab181a92136069c79582991fb614c42ac807d001e)) (q (ReplayFast.packedGroup 6 0xaf4116405180a209b425190ff0a8a43b4257896b1e8109b61168101057a4dbc1168101094643fc0d78f41095612bc87990ed08ca110c15e85d72ba10146080822d094643fc87985e7094e0142116ce69045a040481890ff0b8a170c87990f908e2382a116c4a3020240c487f822d04da43e42e18a932d5606642da90df1c8a4b4467e426d894643fc2a290ed094e12bc8798f4108e255da116c101206243fc73485c321f205160a281af1e81032e06880cb00da3b2a115c4bd21d9089eb5491a708d6356427a953d2131051687f84a3095e014602890ec807342e4115803920dd027e11590b880df176c0c1406da9023d02026c5c512c643ca01cd0b9044a08bc1199081212e0b2c88040098dba0b143834001a1e63b2c06a815b01d60004880862104f609b487690e721f212441a390fe800321948798ecb01aa01340ad800120de0dcc01c90f91f36543c70b8ff080033b2c879804d04860024036800080130024876406d868a4c72004c7e521e63b2c0ad8009218606340d395311e81002625184a904b23d02000c8650fba03547cd844d08ce118c87c90e72d5205142488001083a01bc04f85f9001209bca84904f044e420201cc86501aa013422680eb045a0dcc87c81452a1e1aa403684551fe23d0402190ed21020b2401c4373889a119c23690ed21ce0ffc248841886430c841aa436988a61164876840321cd0d863b9857c83bb100ca94946d2a8a18b40ee84b70d3507362ec81cc86bf06047d08f5f033a3be21a5cce50b6633f21a1d0bb033a3cba19ac7e12d4d016e25a811f0b6210b402d43318bbe178c158c1f71b79058e0b182b0864705bc07843078bb600ca181c2fd04b65bda17fd3db26ea00ca06ecdc926de414a03ecb17060631b463582ff060e27dc54085290dce4b3c0e4807d240239a42bb85630d2d01f635a807d01ba1c2a183c9f705fe14a419181c91cd20c1c99a945d06da19e45a44323839231ac17f8529266a3de46338641183e2a1c10686c2860f07247bc905e860731ac18182ff0a520c1c62e86e70f661dbc58b9093006a55842ed87210cce111c05c8fac860f0bfc2948b17060e302c549811f240207247bc8fd2860f2c5c17f85290ac6237c2d38a8086070bfc18184a30a521b9c3d9876f18ce10b489684491ec251449fa917a86070bfc2d88b1715010bfe9688c6085df15dc15242e98b5a4c5a173c8cb10e61a8c24e86f5012e0b949d2401b8036408480f85c120450b8e3b893572c5a0aeca9e841f0aae5d5496440dd81c626fa032c16f0a1a06d2025c6dd2bb60c7400382650d6e0a8417e855f2b964cfc025806501ba1ce471a82dc85c34d0451c42d5870e594caa1409b8d261a3407189208027004c04d403f802600fa0bec01302f9044e00981128583004c25040918026024215ec013091109de0098276806b004c01a4033802600ca158c01310210aa6009878a84c7004c13140a9802602a20edc01303b50a6600982fe850f004c181427f802618a213dc0131b9909b6009894a81e3004c078426b80262c32130c013138507ee009887483e3004c4da41e9802626c20e7c013135d06fe00989a8836b004c4d341ad8026268208bc0132a2d01fe009899c80d3004c4cd4067802609aa032c0130819018e0098994809b004c471404b8026264a015c01300550126009807e808f2e3c850401d971e428a00dc5f10be6432a00cc655163a19aa00bd01705aa404a009c017008e013400984c71381005e009804d008e2aca009c013127a005c2dc801300c601a40b5806b0856141c2eb916109ed005e49481ad00ca018caa640138026019403181c5002e16e4009804d008e012413c854f238236bc55989c0802f0ebc009c01b002e004c2ce859b13f1005e02680470db612042674013835a018c0268047009253d400b80190a9e249c58d80130a223bf44288c8d02e63b742548e708033019c2dc81ad04f224a200bc0670b72012c00b82791015005e0d6804b0036005c500893514322664356816b0e8e0da44db4017809606b402685070092155c00986d10ee61d642a78559003a01a42108b6f0036005c0b58933037e248c356873f07322ccc49840178e7a006400b8171134a57b41db81e907a641844c04013925a280c505898702d6004c4d54067a9ea012c49380671cd215e40e781b5022d073e4ae8e68835b011c02482c28097012c4fa4117a0a6228c7dc404b809a011c024804b0b7252ac8e09205022e3fd402585b92956013402391c1240a06b408bc3ed03e1012e0328063039e012c494801b1cd2165402380491cf23a044f289a512fa1d244a6404b808e23d421580490d2e27944e885631395006e4f680190036005c0b8804b0b3e0ebc2cf80670af239a403480630b0a1c3c27a8b4880cf0194026804900d216042a7404b814e001cb63401b80ca0064033801b014e0f0c1c6811512e5006ea6d94f504da019400c811700c6071400d801d008e01240338069172607ec025892904c216142cf870f0842123427a968d07461c34284866884db019403181c5131e1ad40318017074e0e7c34d80a30b0a1f52134d13d15e644b2133c4f90f4d004609e8010840b047c78341cba21612a4884404b80c6019c6fe83070096011c36e82e2837f16d449541b5938a156c4e541ad80ca018c0e2413b8d5a2b9c462409b82de) (q (ReplayFast.packedGroup 6 0xf0ca1f800f0296329c6eb91130b2600320a5c0070f321a3434382df1cd2001c3cc86b50296172481a85bc8297052c0e441538b9215fc2de414ba87e001c3cc86b5028e1a34345868712360f0c32a8eed057e497ca2681a705be329c3954147800e1e6434387b8828b069c0e4405f879e017a0a0cbdb03462fe209dc55319d504962cb813a823b1b7c0ef4111823a0ee2078c3d9129d039e3238bf281c70f0407840d98e860cca068c7a32345033e053835a819b06bc7de403b8dd600ea065c5d7060d03260ab838e816f051c17b409f848a1f12038d19513d62cf2030c201167a0182037cb3f0b362cda02bc0571fed01b685e910f0eee445a030cbc306562e0202fc3ad000101767688e6b033a3a4a02bc3672105009659e8115004a30f4190404dad42329a022c4bf131a026c25c403d88ea08ea01cc0df035631da00fd4eb0389004682e80d11de500060008011019640c2008c00100223d04066909701923b2c06790f300ba031c02690f9008a3fc40288f9b01ea04e487f91d72d3a00f43fd889d003e43f4ad385db052234e411392130889007e2dd84ba802352040d380011d960354879805100de0722000c04d21f2000400880b721e500460088f41000216e402690f9008a3fc40288f9b01ea04e400f803921da43fc8eb969d0b8600f481887f70ff603b411387d1113a111476580570ade0c9c354837f014e467485c403980223d0402690f9008a3fc40288f9b08a624ec87f401f80223d0402690f9008a3fc40288f9b094600e400f90ed0a665a747d8401f894600447a080010b72013487c80451fe201447cd80f508ca475cb4e803d0fee1f94a98801f1d9500e6000804d21f2158402b4011800216e402690f921fe17048798011089a114c11595768023013487c800121fe170487980e30b8640c402291d70b723fc40288f9b027200c402080392d5211aca8380112aee54f41fe87c10946321c8764039809a43e400090ff0b8243cc01c92af01c6170c818804523ae16e47f880511f3603d409c80310082096425184bd097e43b42a7805f086610bc4bc861d07fa439c00880c51c8e1f0435987f1028200f202fc04d008a475c87c8ff100a23e6c07a813900620104434886710de1fac44987fb022215bc01e805f21720dfc3e04039809a43e400090ff0b8243cc07185c3206201148eb8ff100a23e6c07a8139006201040c6803d0fe61fdc3f5805724520044873833728f50046235821f0072056c0244001809a01148eb804d21f201147f880511f3603d409c8057002201b410f80010ada07ac44a87eb02220c9c02f838520d1017e02f8144800301b40088057009a43e40228ff100a23e6c07a96a90a3643f4038803d106a1fdc3d580330bb643fc03080011e8101860288f9b008a3fc449d806080032dc4a409101000208c40074071808a017c0a2906880bf011402f8ff080db004402b804d21f201147f880511f3603d409c803100820d2444c87c10a361eac3f890fd007a00cc02fd0ff2d3a067c06f8d7521bd004602b804d21f201147f880511f3603d409c8031008242e4008908100be0d2444c87c1041e146c3d587f121be43f401e80332d3a037c169951a80bf42e402690f9008a3fc40288f9b027200e487396a90ada224c44a87f10fd61ac41bb947a80af013487c80451fe201447cd80f50272017c22e845908c2114c1b490f321ce440487688d5055242e402b81250ff21fcc42787eb285a484c50985670705015e0228ff106ce0774840404d80ae0134876405781b2014487f88d521e601c481880cb008a3fc47cd8ddf00d9013602880d900e2013423380571286039c0d6809f20dd015e026800f044608c411490812202052c837404d809a036481880cb0b7201147f880511f3604e4018804102a63d0446a90f303861f4c40380568387114422b90ed21ce100cadf4153828a0366026804500a2176406c969d2902060a06cc0451fe201447cd80d90fd21fc44758529009a16e413c815281b301147f880511f3603d409c815301b201340a981c30bb243f487f85dd21e605740288f9b0a3e439c23680490b36060c05381a727a6246c74e8f4103ea1ebc2558cd082a701342ec815d00a2467c0c1414580a2520403840d9866e0442026c0451fe201340a280d9206105167e4804d828a01147f880511f360134236846721da054c475853521fd054e87390f3008a3fc43fb886d29e243fa026c04d02ba1602026d03100a201c487f804d1cd105160288daf11a905060c680451fe2096438084bf21fe26340cf90de81b3064c87f4051aac6014205bc5c121fd014681890ff00a216e42e285c321e6368c87c4051aa4e02da022c101008a014405bc2bd1cd10116080903121fe170c87c85c521e611c402285b91c15014676b8045820240c487f804500a243e42e18c0521fe0404818805121f2170c0228cd680c354f4876405182a60114080903121fe01442e290f308e21602028ce69008b14a402881012062051487985e701b21514876804508a208b47cd8031028202dc030886f04d902de08081450bce15cc0a9821f009202dc08081452892179a05bc101028a179c2a285410a8e014405b80a703622554b50879084db555ca9d90e707fa56fa116c1450202179c2a380f2828b040415e810102a650bc46a4051845a0514028422d8202) (ReplayFast.packedGroup 6 0x3b498980830e9a3e0c65d402f803e029c0e280ed2bf655540e490c322521c344458509040e19a200fc11b0062029c0e295fb2aaa045c00f90c301da037c053800f005e09547c7822d219e3ce475e8c3b0f9e0f446a090d721a609bc85e84ab08ba0adc19a8e030922211c1188229217e43644b7906a805f003c06f800501da031c053822f047600bc0598f55016230ec89e8245226e302422e83d11a8209bc0e5911481630204017822f03060f446a0826f04060adc17980d310561f7c058813309262d32099c22f1f8244d40a184d3142102ce06380df01da08ec017800f045e001405395552bf609141e583d11a820e8c13780b31dfe3d2c0a181811ea630ec7a7845d2b52284493888671c221bac3778f570cd60a1430e8f49156614bc21940b3848a0f441d5800f01da029c0598b4d221644d40d082f518762a7c54d8a65153a1b1489987771b6d02ce137800f045e037c00280ed039216e425580b31f4a050c099820308ba30ec8874133805e031c51a81050dd60e840999106816708bc059423b801e3b947398ef3095608ec122c27b000108ee11783d11a8209bc76a80b3834202ca0e5c2b7142104ce3a694330d760a8a018c03102360a22018c0a7039227dc05390c3038a03b4afd9555003e037c06381170266046c0184133814e430c0e280ed2bf6555499a88f30cd6007c6888133072208ea099c3cb0e3a5b5a018d33511e619ac0e680a702fe0a2c1e58d41244e5a84a95813304360be4224902d006220cc180819f039500c609c80f5006217fc12281111abe190c1764289814e57ec0e280ed2186555499a88f30cd6045c61d8f83003e39bc12a427ba28e014438e406f9162027c037857084e322c404f8a5684db1a1c8b4401f814e007a0bfc28b1f8e05fc0004245a19a3cdc7f38a79218d08ee688820d22f508aeb8d805083ff29a452a8a6f0c16298a0e6d17b1d0a34420c3d0d30c46435a0c2c4050f4903265f58c010b6629b2028c0c900a206144b9872f08f63a24ab185872a4e00cc2d04185853e3d0c12f80510e620ea4b76847b030a09043368c53045606a4afd418584de3d0c12f96ed019201440c3829f06ba211c0c2800f0e620ea43978e891cee234408081a92bf60724aaa83f903fe0aacad2802901be108c2c38049039a3644065813701b6116c11d8a1100823fa211dc00f1cde1aac76183970a3a0a2a0c2c25f2dda11ec000937527b6046c15e807b00e613f45a4915080a30a7c12f96ed1cee3d0c0c2823b048a0d74194866300a23bd49ba817920bd091614f81ef048908ee12f96ed1cee3d0c14f823b06520d740eb824580ca255211dcf4304be5bb42fe4185853e3d0c73b825f2dda03244b9835d0652198c0c285fd21b108b60008ebd02fe3e3a0c2c29f1e8639dc12f96ed019225cc1ae83290cc6078c23d85fd11da03e477a8001030a3b3a115c2bd044f16848b240c988724d8c06488d0830f0a7c0f1825f2dda11ec7448e771e8608ac1f6823b0e5e1dc43b78e19030e089c21c9362844f48343808663039257ec11382450b12032c26585fd04da3a14816822d033a3d5a136cd1119d633346d88a98848b574471d8330844f07242ec8586830f097cb76823b1cee08ac3b88e1907da4834122818712e6089ca9382bc848b10e49f69543071a0af45208b4904222a4a0c3ce77045608ec12f87711c321dbc1f6829f241a50d4b768e891e86061c983807700ea00a40ff4077a60e4bc475380771da5061e33185fd1c5a20cc0c3907c847739dc3d9422d92ee2a72115d2092695089e14f920d286a097cb768e771e86482c50d9335242e07243318e190bfa417c8039145211e064c0c34025adf20092057c585015d088e070823681a7034c15b882d2d4d083e10781df83be5aca107d13b1f7606049e98eea8403123c65841ed86863f7a0f5c6b7054d077e28d881e83bb2a742cb8a8a8397072c7a241c3ab7e108423585de8357032c2c340db81b6034c77241a3806a17920a9c3d9062e1d9c20d402da3421dbc0164015861200520a5ccb10107020cb8d814b02a616f473441538bca052e4b180838296020c35e87990f3e0f1400680a7262655843fe8425034616640a995552bf6504c0d580632d6506ae35e8f111b59068e00680a702962fbcb1386ab04a9020eae08083036e054e5f7814b801a3902041c08302960274b65800d26ea02742cc93d32626003405381832bf6109caaa859303da123c1018e8f1db205244d68eeb195a3a5422c8531033e28fa0a5c4b30107416c041800d014e027498995fb084e052a041c28920b500360a3800d0b72001c3cc86b50d16246c1e1943f262632ec6808b0318d2273492f8d1500d633ac54c91671a46337442b867b0105051e00685b9000e1e64345891b078650fc4e6925f00d6051c57a8c5b196633044428a8a828f4c4cae88425287e051c0a5caff1caa2be20a3c91b078600342dc80070f321a2c92f806b2626574421289cd07560fd40a38ce31a0e30942cc841507ae440a0a3c6c5028e16640d1814b18ca054c54041a39522339c0a9cf1d2ce9052e12785011a462a541388a70828f317c66a8d23151d003600680070f321ad4345891b0786051c1fa81a924be054c7344147800e27343cc400da87e001c3cc86b5001a199407f891b071250bc5f7400d828e001c3cc86b51236))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe700838c804b019c18e816b018200941aa830b29e6091caae402582d60304086807300ce4a9c0b991bf07f2263c18e8007234e196416e807f01de53cc01240c180e61bec18e91bf00ce04344c783f9254e1a6c0b9826d020e050c185407382d609941fc8072813700cc92f407380ce01cc1c6809880e705acaaa806702d64a9c132809b0301019e0a7814d074e04ac18e800700ce1dcc132825f00e6058c0a8897306aa055406980c082a304ac3b9807300f2001c0ad93f92c420306615954708fe03020a6c14d02ae056c46a414d82a2053c132809b12e605340aa8181927e01520a8d347029f05ac3df831d00f2043436e96010616050c0a78151029a06020a8c14f0dba0d5c0a8818182e60b741c5854e82e70234218854e829f1b748f994a112d61c0c16e4143a37e001c16381d723365d7c3b981fd0212012a092d435270612dc2a7411789d2089a086c31d20f606440b5948512c60f6a083c239046a0d52077c2430ef5034e07794be81a3056c9b194f32aaa08e41f4947d05b1033e1e6800080d3126c68e8325019e1eac2c7806906de03443c885a122c627ba068c58f0da216a48778267072606dc268817516923f0c0b2950a819f126c68e8c6b184201a41b78747004e173a034c0cf1c7e126c68e806922aa15dc65b85a5031e02744c4879123963b9a067c0a70936163c68e8325078e063c06780d111a6162c36885a909aa26243d3826722aa245c2ac887310f22ab42588d0308520d440fc91bd0cc20c2a068c48112d2070405696b12002245461088b724fe2b8431d8a5106a2306a067c49b1a3a0c946358c030e821eac2c58791090225a40e080ad0da647f422f891514a222dc1408c6480d3063c24d8d1d0d6a38fcae0809d00d231ac601858b0f221b6c2408a7b04c61a6c63381c1015a0fcc44688d880d3063c04e8d1d064a0ecc77985a90f22098c8f081c080ab025c54780f1153a2a2c54d92c7120e22dc02a8069153235dc06940699516025c0788a9d15364b1c4848873151e07743568069151a45d448587c90b72235c26a85d5021a105454a8411120e22dc41c88870e8e1acc068927f0c765be430b800703c6033c0b9833914c9034654d876114e101a602a8069257a2a42034c0551516025c0788a9d15364b1c48587c91212230c2dc8a8f03ba01a454c810709be226a02aca8b012e03c454e8a9b0b722a3c3a381dd153e01546f880d0821b2a2c04b80f1153a2a6c9638907110e16e45478747024a1384068ca8d2d822a4204bca8b01e22a743568a8f0e8e1e0c0ee810d152a17ac20a8a9b0eae28ec54c81170c7618fc54b86d702862a7c02a875b258a254454889091202078c3b993b10cb621cc8a58631151a102c23c86d1119a127c8e882490e12025c523830303d6271c0684143821a2a5454d81170c7e034a08bc0f1153a043454a8a8f09ca2a2a086c10d150215a4547410d822e001c54780f1153a1d1c0ee8a8b124a1d545238753144e242448388731046230c4438a9b02862964125853922b2589454c81e304521acc30a94612ab2126454b84110c7617b4367810d2cb6257c8a64143800e1d5418e8a9b151e03c40ee8a9d0e8e291c5138907116e24244618a8b0d5a29c40a18a91130a52bc54f8a9723ee5ce454c86b312e205bc0b6848503f5050e54780f1153a1d1c0ee922700a9045e53280f1153a2a2c5478bd1120e29c46b48a9a82171f1c06740f181e22a4c08b8a8a81e32a3c0788a910ab62a2c2cc810b02862a6435184df1a7e2a7c05e8aa1151a545454d963b0a062a5454b86b909fe0e9c3254143821603c454885b9243e2a7c1778a9a82172a3c0788a91151616640a78a9902162a442dc8a9b00d215dc0a1414f95162a3c35184df1a7e2a7c3b7814e81e303c4545810b14f62a5ca558a8f153620fc54a8013101d04a64aa956102f903c65458a8f1532137c0788a65021e06043b881290b723ed495e84f283032a3c0788a65021e2a2c54c84df0d4616e47208181126e13cc7d9418194f6053e54b8503153503c65458a9909be1a8c54785991536140c54b8773266a2a7c362850714e225543b383d71502474c47b80f12002245c341824f0756296452386bd05cd050e1528a9e8217042c54641338a0223c4216855b10ed042e0858a9f151e2a6c545858b1526045e2cf808282172a3c4fb94ab15261f3499a8a910b462a5c0de8a8a80d32a6c034854d151e2054325406995361b643dc8a8f09021b6432582a100d20e7c5458a4723961d4c359809d152a18445954107953a2a4c2d28a9f15362a6439980d3a66a2a5a02aca9f153614a402a8577054a2a4a02aca9b0aba140454f8a9d0eca14a408b81070b5e2a3454592c51872242448389010c76230c443888f116e452c099898320661df454c841102160dd4119873323a62a5c370805522c2032c01a81b71876034c3c0913280ab1ca4397861900aa4bbc319842929d214ec1938dfe822f2a6c5858a94820f041c54f87650a522a7454d8117151e2a2c204873502671404290903308225be4003810f14c9045e44188872296241c9994107953e2a7454c82f113e5034e1d58f7f12e6033a059c405030a3382058c35712e62cf408386b31391018619b84448063053c74a402fa9261bfc359806d00c1007e05390c32bf60724aaa81c5022e046c00f802f0b3e) (ReplayFast.packedGroup 6 0xc28380210bb257ecaaa96a128461ef42a793ef26c654f42c29563007a00bc12c881d0052558410c81ed006e0d6446d83c1074607f4359861312e21be468e804111622d42020c5b512ae09445a940379a3a0c0435585b504a100be00180110bb257ecaaa850728464d8c01e95630b0a00dc017403d9a2219ac036402f97e2048c36d86b70aaa00bc3a5403789460044afd971b2ac6153ca9e8d912aaa4d8c2839423000616e467a803701fa048c36d80490d1a1d2c09b86f900da116c85e80572216445c8838ed5132e08cc0824037813e307a010c0110a0e497c8b195d10d321a4412c95632c265554afd881d00c6008400682df11f201ba010c575003d004602a8005863600147c9905c800b067c0cc8fd280071bac001868b24be00142ec8021002200dca9385750ae61a1c2cf868d11a200f402088e50c0e180c30280431a5e1f9a021c50706c2076c4e383ce80831d5c3319321016a52bc1b08639014e10fc01f403d811a05a404a4037ab82021c05186bb0e990046001868b000a549c92f85d90d0e032c00886572b823a5c145828d02ea0002008c0030d160014a93925f0bb215d42b980cb0d0e00842dc8529006e00f42518bcf2ab6004464d82231b223ff474a8ff91fb23f4c10f81bb008641d4082403d80061a2c002952724be1764343859f0042234414b803d210e025201ed08725b5004634384a3179e556c6ee80e11936088c0d6821f101a027c00886b1024e3f0c0cf8fa4802301043fb87fb10ba00f489b80112aa6449201ec5b7033e064c81e403780061a2c002952724be17640659062800b000c343868b24be032c2cf868d0042141c2dc852928461ef42a8854f27de00cca9e971b2ac600dc0028059205a010401e40598e02069cab1971b2a7a1bac6ee82c900b235ac04f809b18363afc6ec4005aac65c6c2a7953d0f7a1bac2948005007a048402cc8e5164a57f201ec45b1b22003c761828b205a036c1cb813f0a3a32c41a482311bb100deab1971b036e54f42148687242e1a3434586eb0c7611a433592f7050a471447788610482003c47281e100be05ac0b6816f04ee0964136803715d20cbc27582eb0aca2f5a01bd31b01ca00dc0878bc303fe2f343a086a5117e1f0c01e8c2f02822cb201bce8f1efa3e0401b8efe80070084375850700065c6c02c94230f7a15442a7804d0196558ca9e95eb11de048604d88491bb103967da911d0a3a44ca04dccb11a8a44fc7e2851d224d016602c80032e36008429485d92a4e17748b18259226a3d4c8a090030956067478c405980065c6c01086eb0b12458cae881c3009a30dc10080210b12458c026852300061bac61b857504b2497c2cc801f22c601640a38ab31a510136ae891630a0e508c2a795690bbd00f6291975280070af4a938003019610d2001c2bd2a4e15d42b980210b7217942c280032902195cae08087014638dc01e82c31c6e1bac283809b06da013499a836129d6155c3168627235209c448f83fa8137549c29488b9051640b474b87f10272201201ec18d007a029a026c0b506da4d5c1b08f74807b1bac29493ed01ca203405a88b911fe3a5a001c021013600f40b58169031a17942c2859f057a549c2ba85730b72029c0028f15207e234473686eb0a520f340729691016a076c0dd800309ae12ac6a28f56800740fc2db889f11421fd443f8003009a138a072d35703f20b544748f74816b5a440ed8662809b40fc831835129e65a4440686d502423d8a01ec09b02d617942c2859f0b120af4a9385750ae600840d996a10ab240fc02680b5058a0124831800f0c7600f412386ed013e30841b783250731013602691ce8137026c2f285850b3e0af4a9380210b7214a4072808d0a0e29ec37588d1025a0b3c21d854309860e8c0be897b00be418c12d836d260d04b637587212326563441840e5894639b426382c32a7a40fc78a80e50b6e115c44f88a10fea21fc1e484e2813717942c2859f057a15d42b980212a4e1bac28388d1012a1c1404692d925e2418c3a6836d0dc60d844eb8a830252017a04ac2c300a900860b1809b0362497c3488fff035e040404a868b02d657448b1812d0dd6141c053826b0ee604c42a5809112c653dc0fd814d00422c6c7cf850b0cc612bc187904703b10536a7b814d0915026e065816b0b0a04040d781b101365a8493c853f15661e420b1c10128920af2005c1a5090229ec90793fb0b72511c00780190caa06340d494550436002c04f81cd116222ec59d41578276003a0a8c31f2b9a07bc1aa82390615053e3808548829b2c6c01084af0a15050e1a0936d03c104460888fe31fca14bc7f0413d9e4a04f40d081991e1504f67948195202d04ae1f68054824b4f6c17f93750bc5045e003833b0e7100ae109802a803b007480b410d87ce2462083c34f16c501ee03d93f50131040e0e8857681f74af437284812ac201dc2a4876b13f5034e1b2813d03c901fe05e82bc80cf01fc03340c18a5a000203fc073063a0094386952706ae2184aa1407380e6549c0334073863a0d5c077954300cf0094048804b969239a2012c16b00aa536c086804b004a040c161811712d5012e07691ab04ea25ca012d4ab004a01cc02586fb12c65bb2025c0250eaa0c7403991bf00ce0434348809500fe25cc1aa80fb03ea012c1fc81b1024a07bca1a89b90d95)) (q (ReplayFast.packedGroup 6 0x2164b2093568047002c0b5801f031e002438b84790b26003445986c70d461c6c053800705ae140c0508d030d72125caf588ad1b0a4554b478771299a0b8c18488192b82548c0e880f31cf50036005816b014e002400f86b501d252ac4f5921f0aee32dc99a91550eb2063c38b85a31dce0dc404e81331601002e00f8e690016072498b80548017007c7348055009a002449b85a70b5633145da85070ee2304c4aa841300b10026006801f1cd2012c3ca87970756002c0e480230b12120401795250aee4ddc0818a7b00da1cec34d80af13ae09240848543098a133c2688eb3260e00249d0866900aa38fc0c784990b9501b600f85770ab21b0436d86e91d66344468491930852383441d8ab104222b3a017c01f1cd2002c0e48b4900da290401784bf254e0252036c6db005f0034025848100161e5c4eb801f1cd2072401183f51c2a00ba025c01f001607240258e691c82549ca178007003e1e6c5a486b51481012e025801f00160724011804d1cd25494a1485fb00da4bec08c824d0b5a20ca036c04b003e4ddcaa180708097012c00f800b03922352025c01f00160724025405f994e0fcc017d10f222a170c81e400b803e008c017804d062201b41e3816b001606dc734805f1c7e063c5a4809d2b4e1782017c16b005d01b60b5800b036e007c734804d0622001c4f5879b0d0e1ad4045805f000205e42f0400b803e39a4011848102ce00bc03686552a460afc776920f001e312c07b82a50276069c005406d803e008c0178167001a39a402f8b4920aa569c5208ea9069a50bc46a879704c6329c1f9903c80bf007c01184812a4a3accae0920f2a4e0582017c01f1cd201a4011c04d005e0c444f58022805f4af400f85771cd2013425181c9005e37ec5ee9053070e408403685a7106500be37292bd0902007c003802f078651cc4f5854d266a01ec0628ec125ba259c014807704e500be02a92bd003e39a465b857722aa169c89e400da126458c026801f005e05ac07881c900be00346fd8bbb176e163c82b402f805e12042c3850f22c6007c02a805f00de468c1fb911113e20724768817b207101be37484812742161c287801f02e201bc04686b5179e48f41fa809280df161c28789c880af46843b780fa809b013402b801f19f2346419380a703920ba402a405f8696169c2d68cf080af0cdc00f8055009a0c9c67c81b903920e1c3448e411ee63d9c2d585a700d9013619380a7003e39a402a8327070e01342d385ab03720c9c02b805f00db05dc95e830080bf007c0e4902680b3330c95e8cd4809b06e400f81c9064e01340dc801f03920e1c355902280af079c02a801f03920ba2026c327021e1eac7b993db20a500de1c38cb10d5600da024c4e9251220dc8e0401f93ee007a021c1df2d6645f489040379d7a435424a90be803f010c01b80490b3e003400f81250b3e57045f7401f8092081c2cf95fb001a4dd4213800d0296007c0ae820e8093167c006804901062eca024c59f0d7a1e6439491610f3e0f141d5805500921d6c0418c5b17ce32ba024c0831979010e2cf80831981010645b8839115e57dc06c4003800601fa010d5fb2aaa19aa009d52b0dca07a4849870101962f3a008c0110042032c8b1896302ca004c0fb8041009a04542ee8bee8083008400880cb02d6497c28380408027004401080cb24be09840b58507002601060d280cd03620af4763826b014d004e27784f124be1a4434c868b2ba2458c283804d0aea073c02080130e621974ab485568043004406580112db2058c4b1804d0292549c01083d301ce0fd2010c1630041010634886990026557414e8f90802709fc11b823d1a961cc40f040118022000c0098771243e41cc4594013802617942cf8011008605ac0208043002252b400985e5012215cc2cf816b2a4e01240b4818d000616e41f98ca700ae0f34137903d239e003c05180b727da42f202bcca707e60124386888b2a4e029c4ff81132b8201d435b89650d990126143803c8087004400183128027004400980378b3e00be00680a6802700440d494ad28fa5c6c0b58013006e063400185b90a520c140218d05005e00046538e270799010e01780ad0083389c01ed071019d00be88a910b1e8a3b5406a84ab010250aa009c1a50023058c283801100264b0c24092bd07ea0fe45bd83a702da05bc37486670e4209f413b82d303c200bc04887850c1a1d5a017c01100264af41fc86671bba1ba421b8a7b007a55543a540138022004c017803d8006344460f803707ea0fe471880d1041a558c5bd934d11b639bc86b40379b821764b6c402f8006004c0088507012200bc3b896c912aa0e441c38e6f041a435a017cd11183e0fd4718820d20ba0e7ca9380c08027004400994ab07f202442b9857505320fd41d3898f0bca389c385870d0b3e5704359808516f605bc3ab852b017e52bc03a874a80270044a5583f507f2263c06895551c4e004cab1934d0162451c0004013873e0daa008c0552d420044017803701be096424091932e365554a9e8d1d086e29ec00183e51e3a307c0098c11184230743348c1b0c7e376201bc02f2d4200440018507006e128c02083e51e3a0f9c60f816f007a041a020d6a11a3900f605d86dd04ca57ecaaa806324662074a118f8a806f34741f280370902304a01bc3e5183e4fec609402f8022) (q (ReplayFast.packedGroup 6 0x2bc764835304ae144c0644085831a00fc223806f0e7218ac38c8ced023e306c9a18084815303ac06f8880813b0a3c1ac409580ee458a047c595076e054a044c1c9205643c402a8199032e436c6ee8f3c810f16e40088278808f011c000408180164682031c7ad24ad01261cf803300ed010633f8c66803b0fc400e4033a59e0076b50801d0f6e01042dc806a803b481402a80332a5600742ec92f11271011600587b680671edcaf287b8803b54ac0c6801524865a8406580330f6e0104ab0844b2c1e1ff4559821d1162222200ac045279e00ca005c00b00821ec400e804909e2022400a82bd0bae0f4c0738159073e019c08d400b80921dc400e8041002a0af405e83ed0bae0fac005876f0e5e01548b0807e809301041f68771003a005415e80bd034601ec3b7801d00820fac1f68771002a068c3d880630092120c15e8075102a019a03ac38701824f6c023811880c701041f6801d0ee200540d182bd26de0fac3b78f6100c601d41c380c12b6e17fc0434075808200541cf806680c7402c06180750659005602083ed07d61ec400e800b0ede1dc439893d1002a5554afd936300c60e7c38080810e960c6407584492ace2acc08888db06010206020839f003a0fb42ed827512c6060a031c5dd00c61d2a00ac08100820fac380839f07da1dc49e8800b0ede0004aaa960f0436003c1158015077e2b7c1028aee810304ac020407f983e2d74684805b19990106913877102d6480402a952b25e224fc02083750ede4814aaa960f0436003c04f8e1116610106a958771244e05ac90092f100aa24fcb0990bd1e72066c7f4401d9cd205ac005801d008201fc00e800b0ac6308203fc1c91b8a29c2020c16b0ee2461494f80bd003a4dbc60f920507d60844538401d801600743b8816b0ac6072402a85a70372037200ec16b0016072454d85a7262d004e0b580548017002c009877119c9004e913877116aa1dc400e83ed00261ec43b7804115f601fc35b808f0542452404e80a908ee025404040a99e46421484684af1989025604a8ab3015233a41048a7701563d2430f8f56812b357c1048c3081031dbc3b88759001e5d94659863b01b60ad415982ad1bca3784070809504120202070c6ad0fae473460b929719d1036e7128f23210a423471082af057212bc0458d5f0d5a233a04ecff32332557203fc7710ede010457d809d00fe305c6748ced19d61cf435080bd090e578c15e82e502ee0f04115409d8ee22d52009c7710ede00743d883ed00822bec0248ceb00260b02024c6b70a6e2484024401d80821dc4a95801d013a4bc406d8ae314964c9458940db8ee24d041c38177217900763b889e9003a4d04053409d95222d541f08c1680831dc41379227003a1dbc3b88ce9244e2d54125807f0d5e1e0c0058ce5182e1b644f4805519661a1466284e9029e068a005c7710016489c5aa400b81b61dc40058afb0d5e33b439e876f19d2305c39282ab0496007402083ab081e242441188c3252e571c31d8ce72ab2078c141809d196501063b8800b01b62bec1df80008017036c3b88ced0ede33a460b87590e621c9412f922716aa08240708ceb0db21adc1508041001601540e9908d0b560bea020c3ab07822ee48368595120e27640208ce681c3190435088530ba60824461897f11f6171c10540db8ee201fa06cc0470176000206ac85f0079016e10486cf00b501a60668069000103460d493408137026c78b8b9e8013002408540c980120322067c00922a100ee004803a819b002438e40c58012139a060c00911d9009e0048026817f002475240bb8012451a05bc0091b6502d60048fd4816700246a040af80121f9a056c0091a09028e004929c814300241e6409b8012308a04ac009188d024e0048b60811700246b2408780122ad2042c00918ad020e0048cd0810300246d0407f801233ba03dc0091a2501de00485a080e3002435f406f80121d5a036c009016501a600483ca802f005c5494059801241c2026d60f0005012e77d8315076214043a7804b0ebe013433b86811a1d01363c18675073619c48c6404b9df60c541d885010e9e012c99a804d0eda016468785ed05ad0166350867311ce3442026c315189e17b43b4882080973bec18a83b10a021d3c0258c590eca1c8c053825c80973bec5cb80a710d62b72023c00907a1011695f93cf0bd100f6004803c805f002463083b719dd00b6004802d042d00560048014802f209400b4023aa4e2d2200fc4f3173500761848156802f005c00e85c3008d0036022818a80170fb49a54009805e003400587a30012007c279871b0046303c3c8400b80960e44017800d0f46002c00f8068809700340118c6b001231740178c5f0b16316a017c01f0046318c00f802f15fa059c005402f803e00346f580230f4600241d9824f19f238c461396c51865003600f800d1cd1008e0b5800a801b3474004801f001a1c6c005816b1166063c38b86a30046337c60a802f05ae19042e988c103825a3c66a402f98be305466f818f014e001c3b78bfb038214f452f8cd915f20aec9ab953d0239008e005816b003e063c2c980090e2e0034459871b014e001c01186df0ede2fec01787ab0096141c4c2826b023a0c7c0b4882f03b5012e45980bd15424552017c1c10d8e063c3518c6b18421e1c1298a5f0a0a2c1468186bd078e) (ReplayFast.packedGroup 6 0x16a012c00905c10036006815b1b7a06a4006c025001a4fd49f68088804b032c2f1815f22c60a4a006c00d00aa05ac0068055005a0fcc012803d0146096c4b64025801a015401680d507e50036026818d234a0b0c0c6800d031a0e1c02b83ab004a0fc4071805880af063403d930701c602d4000402ba35a10f4015404b80224cd4223404581e6152437080a4806b00cc02a807d13e2071c02e401780f24a9a006c0a30019005678d92af00f9004e2148af3289e09a2004c0a700120054008801702ee489c0094015802a002401a801307e24b440bb40358d56030432880151066002419e804502ee32dc2d3803506024ad406b4035806a000c0608481074e1a6c06b809315aa03e2022c01500120fac31b865110661aac060850701ae2f4448488790bde0c0403b9160802b0024b50800902ee0114009c6ab01823bec02587368013002405386ab10662f0c68e80c118422e5c1f28c6b00fe0c0400a8cf90b5a015c03180db002501fe5e180c1184201fc67c83bd00ad01fe0858bc28013347435580c1021a0c040048c05002205dc8ef89130f862f4406b40099a3a0c0436880c1100616346ea8393122603343e18649014e03e403f8008821b347435580c1002a33cc05388330b5a06e4453410b818200440bb91df12261f0cb7f4035812e000e3758002805300a401a4031806200d206ac0d500690426375960e820f1b3401a4025804a00d2082c6eb039902c6058803480cf019c01a4103860600d207ec12300690066375801881f7075401a40f79c4e00d2079c881006903c6445803481db1bac15f40eb8dd63dba074c5250069039e186803481cb196401a40e390be00d2070c6eb29c9037e409803481bb25a401a40db92c200d2067c6eb2b31032637593b6818b1ed401a40c3a95600d205ed24b006902ae9028034814b1bac33540a38dfa00d204dc6db0069025e36c8034812b1adc01a40938d6600d2044c6eb09f9020617e803480f713b401a40718dd6198a026c4e9006901263758070808f1c3401a4017802e029c00e8014802f029c18086371066008468e83f9002d008601983f1003f002c90f8002802f4bc44ab4015802205dc68e80a7106600542d9863707f2043488a40158dd21aac0088177018220cc90085b3002a401408f8c1b0c22449420a80d6802b12048b68046802703041dd8b0506f2026a001d2270006004c0b5804d0069004e0408003276e05b4005830902de038c08d816b2c1e004cac69443006a51645b580150112015406792a7037217d200ac29500923a1a001c035002a0fb41cf8081002e05b40019335045651dc9e982b1004205fa00bc01501020e7c1f583ed002600d42798b6b002e072481580a300ee01545038b56802f005404083eb002600d45b584f307da07241cf800b00aa01dc0b6816f1d42029403d80cf22ae3a6a00ac00b2a2a00cc0b581c9003e0054024803509b213cc9138b9b25e2005c6eb813c803f00541e080a7002a0124019803509b2004c00581c9244e545400f8b56802b025c9a080150026002c3dd86e7012a024c1de8b26812f489c0098adf01260efc009801500161eec04ac03500662d5c0c686e525e22d4406185ab09b649148784015802a029c02a4015801648e48df401382d6020400980950556015400587b7240239140624013812a05ac00580c9000e04d44aa8013234200d405e82ab002a025c00782eb01b602ac2878f5500f616c457d40db806a0c741558cc51e12304c1e08151023e238478340c98026002c8d08035012a02f4155816b002a0e1c06480c11e7202ac04140c98192011e482804681930aac01a8095017a0af404b8033073e08aa04bc035017a05acb0782bc812b004483992bd0556002cb50816d074a39140e48e6912ea015420082c30a8a538c27d8b4880ff163c5b4407d8a1e06aa03dc3c106450076040801c80c30634030405b831a084201ac03519b9015e92392f8806b015c02d839100f600d42c6807d1a2a17dc0a98c1e80fb00d403d805b162e2d741c8858d0e8e17dc1108c1e80b72c7c02bc05500ae063401a85b9039240ea02bc05719d600d42dc85ab012a333202bc035031a489403d80350ab6169c2c685d11156223c11f8c1e806b03246758035012e015c1c8820d1a2a01ec3a387650b364f7c01a8391041a345403d866f0d5e1a9c3d38b031a02244c3aa87c32dfe2f0202bcc1f18d2032404b807b10d633aa01accf70192025c0c6807b00ae166c99a8d9d00b60e449138081041a307c5c48d61041202ac03e80352aaa4f3c10d8f2080fb4bc47a8405b8192015c64a84ad183d015e04b807b00fe015c60f886b00f9015e03f8097031a01ec60f886b1682015c99a8c8300b6319a03fc0970102002c91388a900fd03260088cf6812f025c0438cf6818b072416140c3818a030c79f819521b903168148f0f034240ba061c1991e7502a66ee8050810b44547aa819b200901d603a801128a901d60ae8e2880bb0d7c02e4073833e3a12018c0ed015100a60c681230d661adc34e8813011a0c3436d84e900620244b71803526de0d8c03780532a4e3e542c1815f005200fc22387390c561c349f18004805300a4ab0843d03fa1494057807300e900c60c6808d036e1c04ab195552bf635cca3e80c502ba00c42ef85890b060624400890d010a00a4ab081fd244e)))) (q (q (ReplayFast.packedGroup 5 0x1ac12c93d100aa00540198e151365005e0ce8ff6802b00342dc801100d655549b1803d0ffa002412c806907ea0fc48d98395266a0864ad287312ac6027446d400d8022021c004800d12d64304048400d810e0154161800d1dae0242006d201019609847df85e28013021c00b800d010e0fe4014800d010e004402b8109001e36acab1870100aa1204aaa95fb002a032c2ee95d10386010c717857b001200d200ac04500590036008808700aa120490080150cce45fc16180cb2a7a00340368e2e801b558c2ee80cb0086258c00683f5269a25cc01b40158022021c014808d01720054012896d09020fd49a6800901b201244ad81f30c1e01940da837b0251005605c808729020234008920100aa00a424080052ac651f48d5815d00561c8406580152ba2070c021800904fa00fc0da80371ed20122015d555017246acafd808d006200240b682651ba200ac16d4031811a01a4ab0803d037e236c14d8358805b40b403983a0805301340438039012200c40e28087005a0364043802d009a00e4048956302b603f404980111b56026c03c804b01620e7c073953d00de02bc07280df29020154014809f116a2bba025c069014202c201cc0870022039c026803900a605742f2403981be00447cc9307009a039c046858301fa024c7ca806f00720b342ec8055009e001201cc04701d218ac21e803f0e7100b604a80fc804318ec1a880b6803f03ec00483f4802f00740019335002e0b0495e95fb2ac2111c84980cb0e41007604b801d0f66030c00f93350e6200e415e8f951f32550c02580212a4e1ff4ab0806904323e341ab80e701424b64016404b803a030c3934039803a030c393801d003e5584ab18021012e1ecc39893350ffa5554afd80690432012c46d80e701420964016c0812b49007605580771b1a39a400e85c8804b0b44a8d401d812e485c2bb401b80d2002406c4017805a0072004c16b0036005c02e8039004a00241c38055033e3fa201cc05d002e00241c3801b00b6015401c80630332409a031c0170036009202dc05500b60404031901d1e5d018e0d081991e19016e0f681a1033e3c0200dc0171c82005c1c38009014e015403181c90166016c08c95b7289239a44b1801a80c7005c0538055002e0e1c004805d00b6058c79c819d1fd1017600b8009070e435a02bc055057a4dbc02b405b873e520405440178782005c068805b1ad6430c0aa897280b70f04115801680a3025408340178782019c031825f237e016c1f4805100aa5204161801700b9018e1e08067063a097c8df80ef1bba01741f480c9019e026202ec05505864fcc69e897280b7000c72d40579f32) (ReplayFast.packedGroup 4 0x3aca2980a5001e3a141a888bb201d00060148d8d0022000c00980270001004e00080110052006c00a8e690026020c00c85a30022000cb50802e8033004400180692486008401480192289004e0088003076e317400892430025006e01d81c8802b006c00840138022000c7348595076e0102008c02901da00b40b5802900262c740084013805a00a40d381a9034a029c0c6944d00ea537c0e8803d0caa511494f812f02a2031c653821523690046734802d0052069c0d28025002a2acc2a7801100250096734802d005206940538001004e02b4152802f27de009200ac02d0052069400a840b284e01dcae840159cd200b401481a7179e06a40d280a7000e0c9c0c6965d0a92514c34986e10062143421d84030eea038408b8071002a061a018c02928a600b40b481a9034a029c193818d03e206fc0a1818700320052016c1c9005301dc014402b994e0fcc28c40299cd200a44b185bc805339a42e483db03a239a45f78d9f0045004e26380128037000c02c4017812a03c48b98050802b011c0078105205a0e841cb853101a5004e63f808b1862023c6b34011802609a47fd85312255003600080670175002600a816b00220034004805527a2096400b8015074a0e7c006801b004b558c46d4017810a303400b8f44802b002400685b90022)) (q (ReplayFast.packedGroup 3 0x4040348327000205140e4865528aa00f40c681a9017a329c47c91151f4a443c85e8ff7013e420c29880f500c208943d594368007000400180091cd200f400385c900be161406e4007aa4e000c0048e690002003c46a800d007a01a4003802b12c6040c071833f03ea07e4a5792f4801f00f4000802301ee00aa006c0030012215401e80011cd200146cf88d5017e09842c280dd0055001600283f5001239a402a81b9207a3854002c001000a003c0008005073e0032002c055002224e400294811f2d00460048076801f007c1fc4003803a00060048029002239a400084d9000601a40e48b1d0caa028401d8b17266a) (q (ReplayFast.packedGroup 1 0x2c003800100ce0e7c06240078012000c0b581c88007000400e800300d20004003815d1b5e002458e865501fe511400b803c800f000cab180090006) (ReplayFast.packedGroup 0 0x40038003014e00740024003800605ac00380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33191 : (runProg 6 (evenMask 217) (s33191,get4 s33191 0) p33191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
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
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h77 h78 h91 h96 h102 h106 h109 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R (R Z7286 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z916,(R (R Z4504 u102 102) u124 124),Z916,Z916⟩,⟨Z1680,Z5417,Z1680,Z1680⟩,⟨Z2585,(R Z6222 u111 111),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z176 1),Z3696,(R (R Z7596 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1100,(R (R Z4966 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5536,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2732 53),Z6739,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3873,(R (R Z7768 u64 64) u128 128),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1218,(R (R Z5122 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u57 Z2086 57),(R (R Z5639 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2901,Z6906,Z2901,Z2901⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4324 u91 91) u102 102),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1415 u32 32),Z5267,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5758 u106 106) u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3078 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,Z7439,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4599,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2634,(R (R Z6445 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R Z275 u78 78),Z3754,Z7673,(R Z275 u78 78)⟩,⟨Z1124,(R Z4991 u102 102),Z1124,Z1124⟩,⟨Z1950,(R Z5574 u124 124),Z1950,Z1950⟩,⟨(R u53 Z2755 53),Z6787,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z514,(R Z3963 u124 124),(R (R Z7811 u64 64) u128 128),Z514⟩,⟨(R u121 Z1271 121),Z5179,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2157,(R Z5657 u102 102),Z2157,Z2157⟩,⟨(R u57 Z2928 57),(R Z6968 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z725,(R (R Z4370 u32 32) u96 96),Z725,Z725⟩,⟨(R u77 Z1479 77),(R Z5316 u91 91),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z5809,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R Z3209 u125 125),(R Z7142 u111 111),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3575,Z7466,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4722 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,(R Z5475 u91 91),Z1808,Z1808⟩,⟨Z2671,Z6610,Z2671,Z2671⟩⟩,⟨⟨Z330,Z3787,Z7712,Z330⟩,⟨Z1155,(R (R Z5018 u106 106) u124 124),Z1155,Z1155⟩,⟨Z2016,(R (R (R Z5597 u32 32) u96 96) u102 102),Z2016,Z2016⟩,⟨Z2806,Z6840,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),Z4173,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u4 Z557 4)⟩,⟨Z1325,(R (R Z5222 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2219,(R Z5689 u102 102),Z2219,Z2219⟩,⟨(R u57 Z2949 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z791,(R (R Z4428 u32 32) u96 96),Z791,Z791⟩,⟨Z1531,(R (R Z5348 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2459,Z5954,Z2459,Z2459⟩,⟨Z3325,(R (R Z7169 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3621,Z7490,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R Z4934 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R (R Z5512 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2705,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z366 68),Z3829,Z7743,(R u68 Z366 68)⟩,⟨Z1180,Z5062,Z1180,Z1180⟩,⟨Z2046,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2046,Z2046⟩,⟨(R u117 Z2844 117),Z6870,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z595,(R Z4274 u106 106),Z595,Z595⟩,⟨Z1343,(R (R Z5245 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2247,Z5721,Z2247,Z2247⟩,⟨(R u57 Z3003 57),(R Z7050 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z859,(R (R (R Z4458 u32 32) u96 96) u124 124),Z859,Z859⟩,⟨Z1570,(R Z5378 u106 106),Z1570,Z1570⟩,⟨(R Z2502 u111 111),(R (R Z6097 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,Z7412,(R u1 Z11 1)⟩,⟨Z935,(R Z4543 u124 124),Z935,Z935⟩,⟨(R u65 Z1698 65),(R Z5422 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,Z6310,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z207 65),Z3712,(R (R Z7626 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1104,(R Z4976 u124 124),Z1104,Z1104⟩,⟨Z1925,Z5541,Z1925,Z1925⟩,⟨(R u117 Z2738 117),Z6744,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3877,(R (R Z7781 u64 64) u128 128),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1230 u96 96),(R (R Z5126 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2123 121),(R (R Z5643 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z6933,Z2908,Z2908⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R (R Z4330 u91 91) u106 106),(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5281,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2348,(R Z5774 u106 106),Z2348,Z2348⟩,⟨Z3158,Z7119,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,Z7444,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4612 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,(R (R (R Z5451 u91 91) u102 102) u124 124),Z1765,Z1765⟩,⟨Z2646,(R (R Z6490 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z281,Z3759,(R (R Z7681 u64 64) u128 128),Z281⟩,⟨Z1128,(R Z4998 u102 102),Z1128,Z1128⟩,⟨Z1984,Z5583,Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z523,(R (R Z4072 u32 32) u96 96),(R (R Z7822 u64 64) u128 128),Z523⟩,⟨Z1290,(R Z5198 u106 106),Z1290,Z1290⟩,⟨Z2189,(R Z5661 u102 102),Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z6979 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 Z734 77),Z4378,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R Z1495 u125 125),(R (R Z5327 u32 32) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2409,Z5838,Z2409,Z2409⟩,⟨(R Z3233 u64 64),(R (R Z7151 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3582,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R Z4911 u106 106),Z1023,Z1023⟩,⟨Z1816,(R Z5493 u91 91),Z1816,Z1816⟩,⟨Z2678,(R (R Z6650 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z3795,Z7718,(R u4 Z335 4)⟩,⟨Z1161,Z5038,Z1161,Z1161⟩,⟨Z2026,(R (R Z5602 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u53 Z2810 53),(R Z6845 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4198,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1330,Z5228,Z1330,Z1330⟩,⟨Z2230,(R (R Z5695 u102 102) u124 124),Z2230,Z2230⟩,⟨(R u57 Z2953 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4435 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5353 u102 102) u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2467,Z5974,Z2467,Z2467⟩,⟨Z3337,Z7192,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3644,Z7514,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4947,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2716 u124 124),Z6719,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3837,Z7749,(R u68 Z373 68)⟩,⟨Z1185,(R Z5078 u106 106),Z1185,Z1185⟩,⟨Z2064,(R (R Z5620 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u117 Z2848 117),Z6876,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4294,(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1353,(R Z5249 u102 102),Z1353,Z1353⟩,⟨Z2258,Z5734,Z2258,Z2258⟩,⟨(R u57 Z3013 57),Z7072,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z887,(R (R Z4462 u32 32) u96 96),Z887,Z887⟩,⟨Z1593,(R Z5387 u124 124),Z1593,Z1593⟩,⟨(R Z2506 u128 128),Z6114,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3412,(R (R Z7247 u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z7425,(R u1 Z15 1)⟩,⟨Z950,(R Z4567 u106 106),Z950,Z950⟩,⟨Z1712,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1712,Z1712⟩,⟨Z2606,Z6342,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z214 65),Z3721,Z7635,(R u65 Z214 65)⟩,⟨Z1114,(R (R Z4982 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1937,(R Z5550 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6749,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z464,Z3881,(R Z7791 u111 111),Z464⟩,⟨Z1235,(R Z5138 u106 106),Z1235,Z1235⟩,⟨Z2137,(R (R (R Z5647 u32 32) u96 96) u124 124),Z2137,Z2137⟩,⟨(R u57 Z2914 57),Z6940,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z711,(R Z4350 u91 91),Z711,Z711⟩,⟨Z1447,Z5297,Z1447,Z1447⟩,⟨Z2362,(R (R Z5780 u106 106) u124 124),Z2362,Z2362⟩,⟨(R Z3182 u64 64),Z7128,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3548,(R (R Z7452 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z4683 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R Z5455 u91 91),Z1789,Z1789⟩,⟨Z2660,Z6515,Z2660,Z2660⟩⟩,⟨⟨Z304,Z3763,Z7688,Z304⟩,⟨Z1134,Z5006,Z1134,Z1134⟩,⟨Z1998,(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),Z1998,Z1998⟩,⟨(R u53 Z2763 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4100,Z7835,(R Z543 u91 91)⟩,⟨Z1305,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1305,Z1305⟩,⟨Z2196,(R (R Z5668 u102 102) u106 106),Z2196,Z2196⟩,⟨(R u121 Z2938 121),Z6985,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z743 77),Z4398,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1507,Z5339,Z1507,Z1507⟩,⟨Z2419,(R Z5850 u124 124),Z2419,Z2419⟩,⟨Z3255,Z7159,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,(R (R Z7478 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u53 Z1033 53),Z4917,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1825 4),(R (R Z5503 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,(R Z6679 u111 111),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z345 4),Z3805,(R Z7724 u111 111),(R u4 Z345 4)⟩,⟨Z1169,(R Z5044 u124 124),Z1169,Z1169⟩,⟨Z2030,(R (R Z5606 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u53 Z2820 53),(R Z6853 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4219,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1334,(R (R Z5236 u32 32) u96 96),Z1334,Z1334⟩,⟨(R Z2238 u111 111),(R (R Z5702 u102 102) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2977 121),(R Z7031 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4444 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5361 u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2477 u64 64),Z5994,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3352,(R Z7199 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3674,(R (R Z7556 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1081,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1081,Z1081⟩,⟨(R u68 Z1862 68),(R Z5521 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),(R Z6728 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z384,Z3854,(R Z7756 u111 111),Z384⟩,⟨Z1198,(R (R Z5102 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2076,(R (R Z5624 u32 32) u96 96),Z2076,Z2076⟩,⟨(R Z2880 u64 64),(R (R Z6880 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4303 u124 124),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1365,(R Z5254 u102 102),Z1365,Z1365⟩,⟨Z2267,(R Z5740 u124 124),Z2267,Z2267⟩,⟨(R u121 Z3037 121),Z7078,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z897,(R (R Z4466 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5405 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6138,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R (R Z7256 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R (R Z7433 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R (R Z4580 u106 106) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1735,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2610,Z6378,Z2610,Z2610⟩⟩,⟨⟨(R u14 Z236 14),Z3729,(R Z7657 u111 111),(R u14 Z236 14)⟩,⟨Z1119,(R (R Z4987 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1946,Z5557,Z1946,Z1946⟩,⟨(R u117 Z2751 117),Z6782,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3885,Z7803,(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1253 57),(R Z5156 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2147,(R (R (R Z5651 u32 32) u96 96) u124 124),Z2147,Z2147⟩,⟨(R u57 Z2921 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z715,(R (R Z4360 u91 91) u124 124),Z715,Z715⟩,⟨(R Z1471 u13 13),Z5309,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u14 Z2366 14),Z5803,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7134 u111 111),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,(R Z7458 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4697 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R Z5463 u91 91),Z1799,Z1799⟩,⟨Z2665,(R Z6557 u111 111),Z2665,Z2665⟩⟩,⟨⟨Z317,Z3780,(R (R Z7696 u64 64) u128 128),Z317⟩,⟨Z1139,(R Z5014 u106 106),Z1139,Z1139⟩,⟨Z2007,(R (R (R Z5593 u32 32) u96 96) u102 102),Z2007,Z2007⟩,⟨(R u117 Z2784 117),Z6829,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R (R Z7842 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1313,(R Z5215 u91 91),Z1313,Z1313⟩,⟨Z2212,(R Z5676 u102 102),Z2212,Z2212⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6991 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u14 Z762 14),Z4414,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u14 Z1517 14),(R (R Z5343 u32 32) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2454,(R Z5863 u124 124),Z2454,Z2454⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7164 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,Z7484,(R u4 Z152 4)⟩,⟨Z1044,(R (R Z4924 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u4 Z1833 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,(R Z6689 u111 111),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z352 4),Z3823,(R (R Z7732 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1176,Z5052,Z1176,Z1176⟩,⟨Z2034,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2034,Z2034⟩,⟨(R u117 Z2834 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4261 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,(R (R Z5241 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2242,(R Z5713 u106 106),Z2242,Z2242⟩,⟨Z2999,Z7038,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4452 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,(R Z5370 u124 124),Z1566,Z1566⟩,⟨Z2493,Z6022,Z2493,Z2493⟩,⟨Z3359,(R (R Z7226 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3684,(R (R Z7577 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1090,(R Z4960 u91 91),Z1090,Z1090⟩,⟨(R u53 Z1874 53),(R (R Z5529 u102 102) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z6734,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R (R Z7762 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1209,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1209,Z1209⟩,⟨(R Z2080 u102 102),(R (R (R Z5635 u32 32) u96 96) u124 124),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2892,Z6892,Z2892,Z2892⟩⟩,⟨⟨(R u14 Z666 14),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1398,(R Z5258 u106 106),Z1398,Z1398⟩,⟨(R Z2290 u106 106),(R Z5751 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3073 u64 64),Z7083,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z908,(R (R Z4476 u102 102) u106 106),Z908,Z908⟩,⟨(R (R Z1604 u91 91) u96 96),Z5410,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2560,Z6206,Z2560,Z2560⟩,⟨Z3428,(R (R Z7271 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R (R Z7289 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z917,(R Z4516 u106 106),Z917,Z917⟩,⟨(R u65 Z1689 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2597,Z6298,Z2597,Z2597⟩⟩,⟨⟨(R u1 Z181 1),Z3707,(R (R Z7604 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1101,Z4970,Z1101,Z1101⟩,⟨(R u117 Z1913 117),Z5538,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),Z6740,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3874,Z7772,(R u65 Z427 65)⟩,⟨Z1221,(R (R Z5123 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u57 Z2091 57),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2904,Z6907,Z2904,Z2904⟩⟩,⟨⟨(R u14 Z671 14),(R Z4326 u91 91),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1418,(R Z5273 u106 106),Z1418,Z1418⟩,⟨(R u109 (R u77 Z2328 77) 109),(R Z5759 u106 106),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7108,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R Z7441 u111 111),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4600,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,(R (R Z6446 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3756,(R Z7675 u111 111),(R (R Z276 u78 78) u102 102)⟩,⟨Z1125,(R (R Z4992 u102 102) u106 106),Z1125,Z1125⟩,⟨Z1977,Z5576,Z1977,Z1977⟩,⟨(R u53 Z2756 53),Z6789,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z515,(R Z4064 u91 91),(R (R Z7814 u64 64) u128 128),Z515⟩,⟨(R u121 Z1279 121),(R Z5184 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2159,(R Z5658 u102 102),Z2159,Z2159⟩,⟨(R u57 Z2929 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z729 u13 13),(R (R Z4371 u32 32) u96 96),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨(R u77 Z1481 77),(R (R Z5317 u91 91) u106 106),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2406,(R Z5811 u124 124),Z2406,Z2406⟩,⟨Z3211,Z7143,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3577,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4726 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,(R Z5477 u91 91),Z1813,Z1813⟩,⟨Z2672,(R (R Z6626 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z332,Z3789,Z7713,Z332⟩,⟨Z1157,(R Z5019 u106 106),Z1157,Z1157⟩,⟨Z2022,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2022,Z2022⟩,⟨(R u53 Z2807 53),Z6842,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4174,(R (R Z7851 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1326,Z5224,Z1326,Z1326⟩,⟨Z2223,(R Z5692 u102 102),Z2223,Z2223⟩,⟨(R u57 Z2950 57),(R Z7006 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z793,(R (R (R Z4430 u32 32) u96 96) u106 106),Z793,Z793⟩,⟨Z1533,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1533,Z1533⟩,⟨Z2461,Z5958,Z2461,Z2461⟩,⟨Z3331,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3635,Z7501,(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R Z4937 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2713 u124 124),(R (R Z6710 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3830,Z7744,(R u68 Z367 68)⟩,⟨Z1181,Z5064,Z1181,Z1181⟩,⟨Z2052,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R Z6871 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u77 Z637 77),(R Z4275 u106 106),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1346,(R (R Z5246 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2248,(R Z5722 u124 124),Z2248,Z2248⟩,⟨(R u57 Z3010 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z864,(R (R (R Z4459 u32 32) u96 96) u124 124),Z864,Z864⟩,⟨Z1571,(R (R Z5379 u106 106) u124 124),Z1571,Z1571⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3385,Z7243,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7421,(R u1 Z12 1)⟩,⟨Z938,(R Z4544 u124 124),Z938,Z938⟩,⟨(R u65 Z1700 65),(R Z5424 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6314,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z208 65),Z3713,(R (R Z7629 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1107,(R (R (R Z4979 u32 32) u96 96) u102 102),Z1107,Z1107⟩,⟨Z1928,(R Z5542 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2740 117),(R Z6745 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,Z3878,(R (R Z7786 u64 64) u128 128),Z440⟩,⟨(R Z1232 u96 96),(R Z5132 u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2125 121),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2909 u128 128),Z6934,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),(R Z4333 u91 91),(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5282 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2359,(R Z5775 u106 106),Z2359,Z2359⟩,⟨(R Z3179 u64 64),Z7120,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z7447,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4651,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1771,(R (R Z5452 u91 91) u102 102),Z1771,Z1771⟩,⟨Z2647,Z6494,Z2647,Z2647⟩⟩,⟨⟨Z301,Z3760,(R (R Z7684 u64 64) u128 128),Z301⟩,⟨Z1129,(R (R Z4999 u102 102) u124 124),Z1129,Z1129⟩,⟨Z1986,(R Z5584 u124 124),Z1986,Z1986⟩,⟨(R u53 Z2760 53),Z6795,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z526,(R Z4076 u102 102),(R (R Z7826 u64 64) u128 128),Z526⟩,⟨Z1299,Z5204,Z1299,Z1299⟩,⟨Z2191,(R (R Z5663 u102 102) u106 106),Z2191,Z2191⟩,⟨(R u121 Z2934 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z736,Z4380,Z736,Z736⟩,⟨Z1500,(R Z5328 u102 102),Z1500,Z1500⟩,⟨Z2410,Z5839,Z2410,Z2410⟩,⟨(R Z3234 u64 64),Z7154,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3583,Z7475,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z4912,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1817,(R Z5495 u91 91),Z1817,Z1817⟩,⟨Z2679,(R (R Z6670 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z3800,(R Z7720 u111 111),(R u4 Z339 4)⟩,⟨Z1162,Z5041,Z1162,Z1162⟩,⟨(R Z2027 u111 111),(R (R Z5603 u32 32) u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2817 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4202 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1331,Z5230,Z1331,Z1331⟩,⟨Z2235,(R Z5698 u102 102),Z2235,Z2235⟩,⟨(R u57 Z2954 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4436 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5354 u102 102),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2469,Z5978,Z2469,Z2469⟩,⟨Z3339,Z7196,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3645,(R (R Z7521 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4948,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2717 u124 124),Z6722,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3839,(R Z7751 u111 111),(R u68 Z377 68)⟩,⟨Z1186,Z5082,Z1186,Z1186⟩,⟨Z2065,(R (R Z5621 u32 32) u96 96),Z2065,Z2065⟩,⟨Z2859,(R (R Z6877 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4297,(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1358,(R Z5251 u102 102),Z1358,Z1358⟩,⟨Z2259,(R Z5735 u124 124),Z2259,Z2259⟩,⟨(R u57 Z3014 57),Z7073,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z888,(R (R Z4463 u32 32) u96 96),Z888,Z888⟩,⟨Z1594,Z5388,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6126,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,Z7250,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7428,(R u1 Z18 1)⟩,⟨Z956,(R Z4570 u106 106),Z956,Z956⟩,⟨Z1726,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1726,Z1726⟩,⟨Z2607,(R (R Z6346 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3725,Z7641,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1115,(R (R Z4984 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1939,Z5553,Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z6755,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3882,(R (R Z7793 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u57 Z1239 57),Z5139,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R (R Z5648 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u57 Z2916 57),Z6941,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z712,(R Z4354 u91 91),Z712,Z712⟩,⟨Z1458,Z5299,Z1458,Z1458⟩,⟨(R u14 Z2363 14),(R (R Z5783 u106 106) u124 124),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3183,Z7129,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3550,Z7453,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4690,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,(R Z5457 u91 91),Z1790,Z1790⟩,⟨Z2661,(R (R Z6529 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z306,Z3775,Z7689,Z306⟩,⟨Z1135,Z5008,Z1135,Z1135⟩,⟨Z2001,(R (R (R Z5589 u32 32) u96 96) u102 102),Z2001,Z2001⟩,⟨(R u117 Z2780 117),Z6819,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z544 u91 91),Z4104,(R (R Z7836 u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1310,(R (R Z5210 u91 91) u102 102),Z1310,Z1310⟩,⟨Z2198,(R (R (R Z5669 u102 102) u106 106) u124 124),Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z6986,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z745 77),Z4406,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u14 Z1508 14),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2420,Z5855,Z2420,Z2420⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7160 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3591,(R Z7480 u111 111),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),(R Z4918 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R Z5504 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,Z6682,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R (R Z7726 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1172,Z5047,Z1172,Z1172⟩,⟨Z2031,(R (R Z5607 u32 32) u96 96),Z2031,Z2031⟩,⟨(R u53 Z2821 53),Z6854,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4220,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1335,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1335,Z1335⟩,⟨Z2239,(R Z5704 u102 102),Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4446 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,(R Z5362 u102 102),Z1553,Z1553⟩,⟨(R Z2478 u64 64),Z6002,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3353,(R (R Z7201 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3675,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u68 Z168 68)⟩,⟨Z1082,(R (R Z4954 u91 91) u102 102),Z1082,Z1082⟩,⟨(R u68 Z1863 68),(R Z5523 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z387,Z3858,(R (R Z7758 u64 64) u128 128),Z387⟩,⟨(R Z1203 u32 32),Z5104,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2077 u102 102),(R (R Z5632 u32 32) u96 96),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2881 u64 64),(R (R (R Z6882 u64 64) u111 111) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4306,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1367,(R (R Z5255 u102 102) u124 124),Z1367,Z1367⟩,⟨Z2273,(R Z5747 u124 124),Z2273,Z2273⟩,⟨(R u121 Z3039 121),(R Z7079 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z899,(R (R Z4467 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1601 u91 91) u96 96),Z5407,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6146,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,Z7260,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z7434,(R u65 Z26 65)⟩,⟨(R Z968 u91 91),(R Z4582 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1736,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1736,Z1736⟩,⟨Z2611,Z6382,Z2611,Z2611⟩⟩,⟨⟨(R u14 Z243 14),Z3730,(R (R Z7659 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1120,(R (R (R Z4988 u32 32) u96 96) u124 124),Z1120,Z1120⟩,⟨Z1947,Z5571,Z1947,Z1947⟩,⟨(R (R u117 Z2752 117) u125 125),Z6783,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3886,Z7806,(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1254 57),Z5159,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2149,(R (R Z5652 u32 32) u96 96),Z2149,Z2149⟩,⟨(R u57 Z2922 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z722,(R Z4362 u91 91),Z722,Z722⟩,⟨(R Z1472 u13 13),(R Z5310 u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u14 Z2367 14),(R Z5804 u124 124),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3568,Z7459,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4699 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R (R Z5464 u91 91) u106 106),Z1802,Z1802⟩,⟨Z2666,(R (R Z6565 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z327,Z3782,(R Z7702 u111 111),Z327⟩,⟨Z1146,(R Z5015 u106 106),Z1146,Z1146⟩,⟨Z2009,(R (R (R Z5594 u32 32) u96 96) u102 102),Z2009,Z2009⟩,⟨(R u117 Z2786 117),Z6831,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4138 u32 32) u96 96),(R (R Z7845 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1315,(R Z5218 u91 91),Z1315,Z1315⟩,⟨Z2213,(R (R Z5677 u102 102) u124 124),Z2213,Z2213⟩,⟨Z2946,Z6992,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1518,(R (R Z5345 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2455,Z5864,Z2455,Z2455⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7166 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,(R (R Z7485 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),Z4930,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,(R (R Z6697 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z353 4),Z3826,Z7735,(R u4 Z353 4)⟩,⟨Z1177,(R Z5054 u124 124),Z1177,Z1177⟩,⟨Z2038,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2038,Z2038⟩,⟨(R u117 Z2835 117),Z6865,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4262 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,(R (R Z5242 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2243,(R (R Z5714 u106 106) u124 124),Z2243,Z2243⟩,⟨(R u57 Z3000 57),Z7042,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4454 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1567,Z5371,Z1567,Z1567⟩,⟨Z2495,(R (R Z6026 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3373,(R (R Z7237 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3689,Z7580,(R u68 Z172 68)⟩,⟨Z1093,(R Z4961 u91 91),Z1093,Z1093⟩,⟨(R u53 Z1877 53),(R Z5531 u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2728 53),Z6736,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3862,(R Z7763 u111 111),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1211,(R (R Z5118 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2081,(R (R Z5636 u32 32) u96 96),Z2081,Z2081⟩,⟨Z2895,Z6897,Z2895,Z2895⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1403,Z5261,Z1403,Z1403⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5755 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3074 u64 64),Z7086,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z911,(R Z4490 u102 102),Z911,Z911⟩,⟨(R Z1605 u91 91),(R Z5412 u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2576,Z6210,Z2576,Z2576⟩,⟨Z3430,(R (R Z7277 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u1 Z9 1)⟩,⟨Z924,Z4520,Z924,Z924⟩,⟨(R u65 Z1692 65),(R Z5420 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z6302,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z202 65),Z3708,(R (R Z7617 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1102,Z4973,Z1102,Z1102⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5539 u124 124),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2736 53),Z6741,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R Z7773 u111 111),(R u65 Z428 65)⟩,⟨Z1224,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1224,Z1224⟩,⟨(R u57 Z2093 57),(R (R Z5641 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2906 u128 128),Z6912,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4327 u91 91),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5276 u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u109 (R u77 Z2330 77) 109),(R Z5770 u106 106),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7117 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7442,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4604,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2639,(R (R Z6447 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3757,(R (R Z7677 u64 64) u128 128),(R (R Z279 u78 78) u102 102)⟩,⟨Z1126,(R Z4993 u102 102),Z1126,Z1126⟩,⟨Z1978,(R Z5581 u124 124),Z1978,Z1978⟩,⟨(R u53 Z2757 53),(R Z6790 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,(R (R Z4069 u32 32) u96 96),(R (R (R Z7816 u64 64) u111 111) u128 128),Z517⟩,⟨(R Z1282 u91 91),(R Z5187 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2161,(R Z5659 u102 102),Z2161,Z2161⟩,⟨(R u121 Z2930 121),Z6973,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4372 u32 32) u96 96),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u77 Z1485 77),(R Z5318 u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2407,Z5813,Z2407,Z2407⟩,⟨Z3230,(R (R Z7144 u64 64) u128 128),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3579,Z7470,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4727 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,(R (R Z5478 u91 91) u124 124),Z1814,Z1814⟩,⟨Z2674,Z6634,Z2674,Z2674⟩⟩,⟨⟨Z333,Z3792,(R Z7715 u111 111),Z333⟩,⟨Z1158,Z5023,Z1158,Z1158⟩,⟨(R Z2024 u111 111),(R (R Z5599 u32 32) u96 96),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2808 53),Z6843,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4175,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u4 Z561 4)⟩,⟨Z1328,(R Z5225 u106 106),Z1328,Z1328⟩,⟨Z2224,(R Z5693 u102 102),Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1535,(R (R Z5350 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2463,Z5962,Z2463,Z2463⟩,⟨Z3333,(R (R Z7172 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3637,(R (R Z7511 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R (R Z4939 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2714 u124 124),Z6713,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3833,(R Z7745 u111 111),(R u68 Z371 68)⟩,⟨Z1182,(R (R Z5075 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2055,(R (R Z5618 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u117 Z2846 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4278,(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1347,(R Z5247 u102 102),Z1347,Z1347⟩,⟨Z2254,Z5723,Z2254,Z2254⟩,⟨(R u57 Z3011 57),Z7070,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,(R (R (R Z4460 u32 32) u96 96) u124 124),Z882,Z882⟩,⟨Z1572,(R Z5380 u106 106),Z1572,Z1572⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6099 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3386,(R Z7245 u111 111),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R (R Z7422 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z940,(R Z4554 u106 106),Z940,Z940⟩,⟨(R u65 Z1703 65),(R Z5425 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2604,Z6322,Z2604,Z2604⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3718,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1110,(R (R Z4980 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1931,(R Z5544 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2741 117),Z6746,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z453 14),Z3879,(R Z7788 u111 111),(R u14 Z453 14)⟩,⟨(R Z1233 u96 96),(R Z5134 u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5645 u32 32) u96 96),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2910 u128 128),Z6935,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z705,(R Z4334 u91 91),Z705,Z705⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5284,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2360,(R (R Z5776 u106 106) u124 124),Z2360,Z2360⟩,⟨(R Z3180 u64 64),Z7124,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z7449,Z35⟩,⟨(R u4 Z986 4),Z4674,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R (R Z5453 u91 91) u102 102),Z1782,Z1782⟩,⟨Z2649,Z6501,Z2649,Z2649⟩⟩,⟨⟨Z302,Z3761,(R (R (R Z7686 u64 64) u111 111) u128 128),Z302⟩,⟨Z1130,(R Z5000 u102 102),Z1130,Z1130⟩,⟨Z1990,(R Z5585 u124 124),Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z6796,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z532,Z4080,(R (R (R Z7831 u64 64) u111 111) u128 128),Z532⟩,⟨Z1300,Z5206,Z1300,Z1300⟩,⟨Z2193,(R (R Z5666 u102 102) u106 106),Z2193,Z2193⟩,⟨(R u121 Z2936 121),Z6982,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z739,(R Z4382 u106 106),Z739,Z739⟩,⟨Z1505,Z5329,Z1505,Z1505⟩,⟨Z2411,Z5843,Z2411,Z2411⟩,⟨(R Z3235 u64 64),(R Z7155 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,(R Z7476 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1030 53),Z4915,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1818,(R Z5498 u91 91),Z1818,Z1818⟩,⟨Z2680,(R Z6677 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z3801,Z7721,(R u4 Z340 4)⟩,⟨Z1163,Z5042,Z1163,Z1163⟩,⟨(R Z2028 u111 111),(R (R Z5604 u32 32) u96 96),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2818 53),Z6851,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4204 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1332,(R Z5232 u124 124),Z1332,Z1332⟩,⟨(R Z2236 u111 111),(R (R Z5699 u102 102) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2955 57),(R Z7028 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4442 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5358 u102 102),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2472,Z5982,Z2472,Z2472⟩,⟨Z3341,Z7197,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3647,Z7522,(R u68 Z165 68)⟩,⟨Z1070,Z4950,Z1070,Z1070⟩,⟨(R u68 Z1859 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2718 u124 124),Z6725,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3840,(R (R Z7753 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1189,Z5084,Z1189,Z1189⟩,⟨Z2066,(R (R (R Z5622 u32 32) u96 96) u124 124),Z2066,Z2066⟩,⟨Z2875,(R Z6878 u111 111),Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4298,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1363,(R Z5252 u102 102),Z1363,Z1363⟩,⟨Z2264,Z5736,Z2264,Z2264⟩,⟨(R u57 Z3015 57),Z7075,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z891,(R (R Z4464 u32 32) u96 96),Z891,Z891⟩,⟨Z1595,Z5403,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6130,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z7252,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7429,(R u65 Z22 65)⟩,⟨(R Z964 u91 91),(R Z4574 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1729,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1729,Z1729⟩,⟨Z2608,Z6358,Z2608,Z2608⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3726,(R (R Z7642 u64 64) u128 128),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1116,(R (R Z4985 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1942,Z5555,Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3883,(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1242 57),(R Z5148 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R (R Z5649 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u57 Z2918 57),Z6942,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z713,(R (R Z4358 u91 91) u124 124),Z713,Z713⟩,⟨Z1469,Z5302,Z1469,Z1469⟩,⟨(R u14 Z2364 14),(R Z5785 u106 106),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3203,Z7132,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3563,Z7456,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4692,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1793,(R Z5458 u91 91),Z1793,Z1793⟩,⟨Z2662,(R (R Z6530 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z315,Z3776,Z7692,Z315⟩,⟨Z1136,Z5010,Z1136,Z1136⟩,⟨Z2003,(R (R (R Z5591 u32 32) u96 96) u102 102),Z2003,Z2003⟩,⟨(R u117 Z2781 117),Z6825,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4112 u124 124),(R (R Z7839 u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1311,(R Z5211 u91 91),Z1311,Z1311⟩,⟨Z2207,(R (R Z5671 u102 102) u106 106),Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R Z6989 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4410 u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1509,(R (R Z5341 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2421,Z5859,Z2421,Z2421⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7162 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3593,(R (R Z7482 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u53 Z1041 53),Z4921,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1828 4),(R Z5505 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,(R (R Z6685 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z347 4),Z3808,(R (R Z7729 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1173,(R Z5048 u124 124),Z1173,Z1173⟩,⟨Z2032,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2032,Z2032⟩,⟨(R u53 Z2822 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4235,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1336,(R (R Z5238 u32 32) u96 96),Z1336,Z1336⟩,⟨(R Z2240 u111 111),(R (R Z5705 u102 102) u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2981 121),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4450 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1564,Z5368,Z1564,Z1564⟩,⟨(R Z2480 u64 64),Z6006,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3355,Z7217,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3677,Z7567,(R u68 Z169 68)⟩,⟨Z1087,(R (R Z4956 u91 91) u106 106),Z1087,Z1087⟩,⟨(R u68 Z1864 68),(R Z5525 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6731,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7759,(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R (R (R Z5115 u32 32) u96 96) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2078 u102 102),(R (R Z5633 u32 32) u96 96),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2883 u64 64),(R (R Z6883 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4314 u91 91),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1394,(R Z5256 u102 102),Z1394,Z1394⟩,⟨Z2275,Z5748,Z2275,Z2275⟩,⟨(R (R Z3050 u91 91) u124 124),Z7080,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z901,(R (R Z4468 u32 32) u96 96),Z901,Z901⟩,⟨(R (R Z1602 u91 91) u96 96),Z5408,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6153,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,Z7261,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,Z7435,(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z4583 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1738,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1738,Z1738⟩,⟨Z2613,(R (R Z6398 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u14 Z248 14),Z3732,(R (R Z7666 u64 64) u128 128),(R u14 Z248 14)⟩,⟨Z1122,(R (R Z4989 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1948,Z5572,Z1948,Z1948⟩,⟨Z2753,Z6784,Z2753,Z2753⟩⟩,⟨⟨Z493,(R Z3915 u91 91),(R (R Z7807 u64 64) u128 128),Z493⟩,⟨(R u121 Z1268 121),(R Z5162 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z5654 u102 102),Z2151,Z2151⟩,⟨(R u57 Z2926 57),Z6962,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z723,(R Z4366 u91 91),Z723,Z723⟩,⟨(R Z1473 u13 13),(R Z5311 u124 124),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u14 Z2368 14),Z5807,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7140,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3569,(R (R Z7460 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4709 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,(R (R Z5466 u91 91) u106 106),Z1803,Z1803⟩,⟨Z2667,(R (R Z6566 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z328,Z3784,(R (R Z7704 u64 64) u128 128),Z328⟩,⟨Z1151,(R Z5016 u106 106),Z1151,Z1151⟩,⟨Z2010,(R (R (R (R Z5595 u32 32) u96 96) u102 102) u124 124),Z2010,Z2010⟩,⟨(R u117 Z2788 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4140 u32 32) u96 96),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z554 4)⟩,⟨Z1317,(R (R Z5219 u91 91) u124 124),Z1317,Z1317⟩,⟨Z2215,(R Z5678 u102 102),Z2215,Z2215⟩,⟨(R u57 Z2947 57),Z6995,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z773 14),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u14 Z1519 14),(R (R Z5346 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2456,(R Z5866 u124 124),Z2456,Z2456⟩,⟨Z3317,(R Z7167 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),Z4932,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R (R Z5510 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,(R Z6702 u111 111),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z361 68),Z3827,(R Z7738 u111 111),(R u68 Z361 68)⟩,⟨Z1178,(R Z5055 u124 124),Z1178,Z1178⟩,⟨Z2040,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2040,Z2040⟩,⟨(R u117 Z2836 117),(R Z6866 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4263 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,(R (R Z5243 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2245,(R Z5716 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3001 57),Z7043,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4456 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,(R Z5373 u106 106),Z1568,Z1568⟩,⟨Z2498,Z6054,Z2498,Z2498⟩,⟨Z3376,Z7238,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3691,Z7586,(R u68 Z173 68)⟩,⟨Z1097,(R (R Z4963 u91 91) u124 124),Z1097,Z1097⟩,⟨(R u53 Z1881 53),(R Z5532 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2729 53),Z6737,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R (R Z7765 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1212,(R (R Z5120 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2082 u102 102),(R (R Z5637 u32 32) u96 96),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2897,(R Z6898 u111 111),Z2897,Z2897⟩⟩,⟨⟨(R u14 Z668 14),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1404,Z5262,Z1404,Z1404⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5756 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3075 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z913,(R Z4492 u102 102),Z913,Z913⟩,⟨Z1659,Z5414,Z1659,Z1659⟩,⟨Z2581,Z6213,Z2581,Z2581⟩,⟨Z3455,(R (R Z7282 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3471,(R (R Z7292 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z928,Z4531,Z928,Z928⟩,⟨(R u65 Z1694 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z6306,Z2599,Z2599⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3710,(R (R Z7622 u64 64) u128 128),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1103,Z4975,Z1103,Z1103⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5540,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2737 117),Z6742,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3876,(R (R Z7775 u64 64) u128 128),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1229 u96 96),(R (R Z5125 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5642 u32 32) u96 96),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2907 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R Z4328 u91 91),(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5279,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z5773 u106 106),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7118,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7443 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z4610 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5447 u91 91) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2645,Z6470,Z2645,Z2645⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3758,(R Z7679 u111 111),(R (R Z280 u78 78) u102 102)⟩,⟨Z1127,(R Z4997 u102 102),Z1127,Z1127⟩,⟨Z1982,Z5582,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z6791,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z518,(R (R Z4070 u32 32) u96 96),(R (R Z7817 u64 64) u128 128),Z518⟩,⟨Z1288,(R (R Z5195 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2162,(R (R Z5660 u102 102) u124 124),Z2162,Z2162⟩,⟨(R u121 Z2932 121),Z6976,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4374 u102 102),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u77 Z1487 77),(R Z5326 u91 91),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2408,(R Z5814 u124 124),Z2408,Z2408⟩,⟨(R Z3232 u64 64),Z7148,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3581,(R Z7471 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4908 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,(R Z5479 u91 91),Z1815,Z1815⟩,⟨Z2677,(R Z6642 u111 111),Z2677,Z2677⟩⟩,⟨⟨Z334,Z3794,Z7716,Z334⟩,⟨Z1160,(R Z5026 u124 124),Z1160,Z1160⟩,⟨(R Z2025 u111 111),(R (R Z5601 u32 32) u96 96),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2809 53),Z6844,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4196 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1329,Z5226,Z1329,Z1329⟩,⟨Z2225,(R Z5694 u102 102),Z2225,Z2225⟩,⟨(R u57 Z2952 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4433 u32 32) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1544,(R (R Z5351 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2465,Z5970,Z2465,Z2465⟩,⟨Z3335,Z7191,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,Z7513,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),Z4946,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,Z6716,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z372 68),Z3835,(R (R Z7747 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1183,Z5077,Z1183,Z1183⟩,⟨Z2061,(R (R Z5619 u32 32) u96 96),Z2061,Z2061⟩,⟨(R u117 Z2847 117),(R Z6875 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u77 Z639 77),Z4290,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1349,(R (R Z5248 u102 102) u106 106),Z1349,Z1349⟩,⟨Z2256,Z5724,Z2256,Z2256⟩,⟨(R u57 Z3012 57),Z7071,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z885,(R (R Z4461 u32 32) u96 96),Z885,Z885⟩,⟨Z1573,Z5386,Z1573,Z1573⟩,⟨(R (R Z2505 u111 111) u128 128),Z6110,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3388,Z7246,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,Z7424,(R u1 Z14 1)⟩,⟨Z947,(R Z4566 u106 106),Z947,Z947⟩,⟨Z1706,(R (R Z5428 u91 91) u124 124),Z1706,Z1706⟩,⟨Z2605,Z6330,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R (R Z7632 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1113,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1113,Z1113⟩,⟨Z1935,(R (R Z5548 u106 106) u124 124),Z1935,Z1935⟩,⟨(R u117 Z2742 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z459 14),Z3880,(R (R Z7790 u64 64) u128 128),(R u14 Z459 14)⟩,⟨(R Z1234 u96 96),(R (R Z5135 u102 102) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5646 u32 32) u96 96),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2911 u128 128),Z6936,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z710,(R Z4346 u91 91),Z710,Z710⟩,⟨(R (R Z1446 u96 96) u124 124),Z5294,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u14 Z2361 14),(R Z5779 u106 106),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3181 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3547,(R Z7450 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z4682 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,(R (R Z5454 u91 91) u106 106),Z1787,Z1787⟩,⟨Z2659,Z6514,Z2659,Z2659⟩⟩,⟨⟨Z303,Z3762,(R (R Z7687 u64 64) u128 128),Z303⟩,⟨Z1132,Z5005,Z1132,Z1132⟩,⟨Z1995,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z6809,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z540 u91 91),Z4088,(R Z7834 u111 111),(R Z540 u91 91)⟩,⟨Z1302,Z5207,Z1302,Z1302⟩,⟨Z2194,(R (R Z5667 u102 102) u106 106),Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z6983,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u77 Z742 77),Z4386,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u14 Z1506 14),Z5331,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2418,(R Z5847 u124 124),Z2418,Z2418⟩,⟨Z3237,(R (R Z7157 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3586,Z7477,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z4916,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,(R Z6678 u111 111),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R (R Z7722 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1165,Z5043,Z1165,Z1165⟩,⟨(R Z2029 u111 111),(R (R (R Z5605 u32 32) u96 96) u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2819 53),Z6852,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4211,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1333,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1333,Z1333⟩,⟨(R Z2237 u111 111),(R Z5700 u102 102),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2956 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4443 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1551 u78 78),(R Z5359 u102 102),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2475 u64 64),Z5990,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3351,Z7198,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3651,(R (R Z7530 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1076,Z4951,Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6727,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3841,Z7755,(R u68 Z379 68)⟩,⟨Z1192,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1192,Z1192⟩,⟨Z2073,(R (R Z5623 u32 32) u96 96),Z2073,Z2073⟩,⟨Z2878,Z6879,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4299,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1364,(R Z5253 u102 102),Z1364,Z1364⟩,⟨Z2266,Z5739,Z2266,Z2266⟩,⟨(R u121 Z3036 121),Z7076,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z895,(R (R Z4465 u32 32) u96 96),Z895,Z895⟩,⟨Z1599,Z5404,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6134,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,(R Z7254 u111 111),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7431 u111 111),(R u65 Z24 65)⟩,⟨Z966,(R (R Z4579 u106 106) u124 124),Z966,Z966⟩,⟨Z1734,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2609,Z6362,Z2609,Z2609⟩⟩,⟨⟨Z228,Z3727,(R (R Z7651 u64 64) u128 128),Z228⟩,⟨Z1117,(R (R Z4986 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1945,(R Z5556 u124 124),Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z6781,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3884,(R (R Z7796 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z5154 u106 106) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R (R (R Z5650 u32 32) u96 96) u124 124),Z2145,Z2145⟩,⟨(R u57 Z2920 57),(R Z6943 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z714,(R (R Z4359 u91 91) u124 124),Z714,Z714⟩,⟨(R Z1470 u13 13),(R Z5304 u124 124),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2365,(R Z5788 u106 106),Z2365,Z2365⟩,⟨Z3204,Z7133,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3564,Z7457,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4694,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,(R (R Z5461 u91 91) u124 124),Z1796,Z1796⟩,⟨Z2663,Z6546,Z2663,Z2663⟩⟩,⟨⟨Z316,Z3778,Z7693,Z316⟩,⟨Z1137,(R Z5012 u106 106),Z1137,Z1137⟩,⟨Z2004,(R (R (R Z5592 u32 32) u96 96) u102 102),Z2004,Z2004⟩,⟨(R u117 Z2783 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,(R Z4130 u91 91),(R (R (R Z7841 u64 64) u111 111) u128 128),Z546⟩,⟨Z1312,(R (R Z5212 u91 91) u106 106),Z1312,Z1312⟩,⟨Z2210,(R Z5675 u102 102),Z2210,Z2210⟩,⟨(R u121 Z2944 121),Z6990,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,(R Z4412 u124 124),Z758,Z758⟩,⟨(R u14 Z1510 14),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2423 u45 45),(R Z5860 u124 124),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7163,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3594,(R Z7483 u111 111),(R u4 Z149 4)⟩,⟨(R u53 Z1043 53),(R Z4922 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1831 4),(R (R Z5506 u91 91) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2691,(R (R Z6686 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z351 4),Z3809,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u4 Z351 4)⟩,⟨Z1175,(R Z5051 u124 124),Z1175,Z1175⟩,⟨Z2033,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2033,Z2033⟩,⟨(R u117 Z2833 117),Z6859,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4254 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,(R (R Z5240 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R Z5707 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7036 u64 64) u128 128),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4451 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1565,Z5369,Z1565,Z1565⟩,⟨Z2491,(R Z6018 u111 111),Z2491,Z2491⟩,⟨Z3357,Z7225,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3683,Z7576,(R u68 Z170 68)⟩,⟨Z1088,(R Z4957 u91 91),Z1088,Z1088⟩,⟨Z1871,(R Z5526 u102 102),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6733,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3860,(R Z7760 u111 111),(R u1 Z395 1)⟩,⟨(R Z1208 u32 32),(R (R Z5116 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2079 u102 102),(R (R Z5634 u32 32) u96 96),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2891,Z6886,Z2891,Z2891⟩⟩,⟨⟨(R u14 Z665 14),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1396,(R Z5257 u102 102),Z1396,Z1396⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5750 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3072,(R (R Z7081 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z905,(R (R Z4474 u102 102) u106 106),Z905,Z905⟩,⟨(R Z1603 u96 96),(R Z5409 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R (R Z7264 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,Z7438,(R u65 Z28 65)⟩,⟨Z970,Z4596,Z970,Z970⟩,⟨Z1741,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1741,Z1741⟩,⟨Z2623,Z6426,Z2623,Z2623⟩⟩,⟨⟨Z251,Z3753,(R (R Z7672 u64 64) u128 128),Z251⟩,⟨Z1123,(R (R Z4990 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1949,Z5573,Z1949,Z1949⟩,⟨(R u53 Z2754 53),Z6786,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z512,(R Z3935 u106 106),Z7810,Z512⟩,⟨(R u121 Z1270 121),Z5178,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2154,(R Z5656 u102 102),Z2154,Z2154⟩,⟨(R u57 Z2927 57),Z6964,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z724,(R (R Z4369 u32 32) u96 96),Z724,Z724⟩,⟨(R u77 Z1476 77),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u109 Z2377 109),(R Z5808 u124 124),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7141,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3570,Z7462,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4711 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1805,Z1805⟩,⟨Z2668,Z6578,Z2668,Z2668⟩⟩,⟨⟨Z329,Z3786,(R (R Z7711 u64 64) u128 128),Z329⟩,⟨Z1153,(R Z5017 u106 106),Z1153,Z1153⟩,⟨Z2013,(R (R (R Z5596 u32 32) u96 96) u102 102),Z2013,Z2013⟩,⟨(R Z2805 u102 102),Z6839,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u4 Z555 4),Z4166,(R (R Z7848 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1319,(R Z5220 u91 91),Z1319,Z1319⟩,⟨Z2217,(R Z5687 u102 102),Z2217,Z2217⟩,⟨(R u57 Z2948 57),(R Z6998 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4426 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u14 Z1520 14),(R (R Z5347 u32 32) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2458,(R Z5869 u124 124),Z2458,Z2458⟩,⟨Z3321,Z7168,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3620,(R (R Z7488 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z4933,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2704,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z365 68),Z3828,(R (R Z7740 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1179,(R (R Z5060 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2044,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z2044,Z2044⟩,⟨(R u117 Z2843 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4266 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1342,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1342,Z1342⟩,⟨Z2246,Z5720,Z2246,Z2246⟩,⟨(R u57 Z3002 57),Z7044,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1569,(R Z5376 u106 106),Z1569,Z1569⟩,⟨(R (R Z2501 u111 111) u128 128),Z6078,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3382,Z7239,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3692,(R (R Z7587 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1098,(R Z4965 u91 91),Z1098,Z1098⟩,⟨(R u117 Z1909 117),Z5533,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z6738,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u65 Z422 65)⟩,⟨Z1215,(R (R Z5121 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2083,(R (R Z5638 u32 32) u96 96),Z2083,Z2083⟩,⟨Z2898,(R (R Z6900 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4322 u91 91) u102 102),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1409,(R Z5265 u124 124),Z1409,Z1409⟩,⟨(R Z2293 u124 124),(R Z5757 u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3076,Z7096,Z3076,Z3076⟩⟩,⟨⟨Z914,(R Z4499 u102 102),Z914,Z914⟩,⟨(R u1 Z1663 1),(R Z5416 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6214,Z2582,Z2582⟩,⟨Z3456,(R Z7284 u111 111),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33191 ok33191)
