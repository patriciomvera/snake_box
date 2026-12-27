import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8523817073) (lf 8560009908611962896406) (lf 90117)) (node (lf 122608365592719) (lf 12214919222) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 1035927976699265078) (lf 68723570860085) (lf 68723570860085)) (node (lf 999917328870719638) (lf 1022439171941974048) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1812045835) (lf 3178789) (lf 7231916398394055458848) (lf 1812045835)) (node (lf 7046766629) (lf 819742000311353374) (lf 7046766629) (lf 7046766629)) (node (lf 4362543153) (lf 139646433263680) (lf 4362543153) (lf 4362543153)) (node (lf 1144036915530088654) (lf 972880880249536572) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1543675923) (lf 3293511) (lf 8191183127821809025072) (lf 1543675923)) (node (lf 1450033) (lf 113261241024556) (lf 1450033) (lf 1450033)) (node (lf 13758980291) (lf 1035947767908565082) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 8191147079233580695564) (lf 1941707) (lf 1941707))) (node (node (lf 12550660251) (lf 3391851) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407855654) (lf 954862082686713908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535523155985) (lf 1022439170734014478) (lf 44535523155985) (lf 44535523155985)) (node (lf 1728691) (lf 855762000700489742) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204359) (lf 3514795) (lf 8560117995003019984918) (lf 1204359)) (node (lf 10805829785) (lf 139647037456448) (lf 10805829785) (lf 10805829785)) (node (lf 16980091053) (lf 9298077849736501100602) (lf 16980091053) (lf 16980091053)) (node (lf 136354006204568) (lf 1022418281623388198) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 81000834017446539126980612) (lf 3359023) (lf 7969849211738563002400) (lf 81000834017446539126980612)) (node (lf 3020251171) (lf 117658348077086) (lf 3020251171) (lf 3020251171)) (node (lf 46734412161093) (lf 13691125836) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280612) (lf 1022435875822960708) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182981059645083369476) (lf 3342673) (lf 882802290162434096) (lf 10182981059645083369476)) (node (lf 11879678120) (lf 12080021550) (lf 11879678120) (lf 11879678120)) (node (lf 100344827939109294114947140) (lf 126451354222692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 5903633721598635327502) (lf 8389501029) (lf 8389501029))) (node (node (lf 12684894349) (lf 3252619) (lf 12684894349) (lf 12684894349)) (node (lf 855785096552431766) (lf 9298086853637220974644) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6107619411) (lf 124809065988116) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 855766396733407252) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1613957) (lf 3211535) (lf 8560289131788860375062) (lf 1613957)) (node (lf 55528894341157) (lf 1089636) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576082975) (lf 1144016568390123578) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956382669815962) (lf 1022421580829409328) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 81605370723245044590043142) (lf 3473719) (lf 6936804524210208047140) (lf 81605370723245044590043142)) (node (lf 33538124849165) (lf 6862999537914772619308) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630687899719) (lf 126457662455886) (lf 56630687899719) (lf 56630687899719)) (node (lf 1044962122311188646) (lf 1044959922079203408) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7895918115861830975622) (lf 3342681) (lf 8560136028093227171896) (lf 7895918115861830975622)) (node (lf 12282388643) (lf 13690830894) (lf 12282388643) (lf 12282388643)) (node (lf 52232238784583) (lf 1022407284762116108) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927727) (lf 6493974567954688507918) (lf 7449927727) (lf 7449927727))) (node (node (lf 52229017165839) (lf 10604306462) (lf 52229017165839) (lf 52229017165839)) (node (lf 136901614297241) (lf 98963563511860) (lf 136901614297241) (lf 136901614297241)) (node (lf 51132995510293) (lf 1022431474689376278) (lf 51132995510293) (lf 51132995510293)) (node (lf 16711876792) (lf 846773490995822612) (lf 16711876792) (lf 16711876792)))) (node (node (node (lf 335897) (lf 3326231) (lf 7969849208440028119066) (lf 335897)) (node (lf 88859811120682653817520134) (lf 1144040758250029158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356260921) (lf 116555749425216) (lf 35738356260921) (lf 35738356260921)) (node (lf 69825364418591) (lf 1022431476971077688) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 5435957261) (lf 3309885) (lf 8560081975002093977638) (lf 5435957261)) (node (lf 130303739076749) (lf 102266124582956) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 139652204838996) (lf 5436416071) (lf 5436416071)) (node (lf 16644907238) (lf 1044912086343385100) (lf 16644907238) (lf 16644907238))) (node (node (lf 12416393367) (lf 3424613) (lf 8560289153779092930622) (lf 12416393367)) (node (lf 101716973740197) (lf 138546787516462) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858267791) (lf 1022399588314824718) (lf 114912858267791) (lf 114912858267791)) (node (lf 974965) (lf 7010555459613533536270) (lf 974965) (lf 974965))) (node (node (lf 122606352326811) (lf 9060515886) (lf 122606352326811) (lf 122606352326811)) (node (lf 105016045559987) (lf 1135007169977516086) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038939215151174) (lf 124804905271322) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980590828) (lf 127550328897556) (lf 16980590828) (lf 16980590828))))) (node (node (node (node (lf 155655) (lf 8389599297) (lf 6789194535126662774806) (lf 155655)) (node (lf 8191210140627843104910) (lf 100064618741814) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311917) (lf 1144014369366868022) (lf 68723839311917) (lf 68723839311917)) (node (lf 12691760790363645214744) (lf 1022418281489170468) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 10403029131) (lf 3309861) (lf 8191147090228696973344) (lf 10403029131)) (node (lf 11342766245) (lf 9371783745845017919518) (lf 11342766245) (lf 11342766245)) (node (lf 4765294659) (lf 139646433361984) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915261587614) (lf 999902478013808700) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1812127763) (lf 3457357) (lf 7305757426680649449520) (lf 1812127763)) (node (lf 35737416622121) (lf 117659287601196) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698537163) (lf 16912449636) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 7674692288364302270476) (lf 1958091) (lf 1958091))) (node (node (lf 12550627467) (lf 3539307) (lf 12550627467) (lf 12550627467)) (node (lf 101717107957927) (lf 98962757910580) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396576851988690042896) (lf 124805307432980) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131061) (lf 936826793993306126) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1335435) (lf 3211529) (lf 7674701301061115166742) (lf 1335435)) (node (lf 2617548835) (lf 1144026463994478597) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244527) (lf 116560715481146) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909840411) (lf 1022424878693253158) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 11610988683) (lf 3522863) (lf 7674728328156437577760) (lf 11610988683)) (node (lf 12550774955) (lf 10604118046) (lf 12550774955) (lf 12550774955)) (node (lf 97926090784102505085681668) (lf 1135019264605716556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427989127239) (lf 1022431477910601798) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 84022336846697872777953286) (lf 3490133) (lf 936845485690978352) (lf 84022336846697872777953286)) (node (lf 97318323159184) (lf 1135007169977434158) (lf 97318323159184) (lf 97318323159184)) (node (lf 130306155323589) (lf 139646433362020) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 6936651389728249266190) (lf 8389500973) (lf 8389500973))) (node (node (lf 103364831690892) (lf 3219847) (lf 103364831690892) (lf 103364831690892)) (node (lf 31339772813353) (lf 9298113875234985246772) (lf 31339772813353) (lf 31339772813353)) (node (lf 14295916739) (lf 138004279394324) (lf 14295916739) (lf 14295916739)) (node (lf 113039213253971785714155574) (lf 792718200033984532) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 319495) (lf 3326223) (lf 7674566195271317061658) (lf 319495)) (node (lf 99517413499043) (lf 917509) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672815) (lf 112156897542208) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718556749) (lf 1130517867491098672) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 711647915559436422) (lf 3227961) (lf 846766896073637924) (lf 711647915559436422)) (node (lf 97318390292645) (lf 7822230229749414133804) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 139651802185806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1044959922616074328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 3473755) (lf 7674728341350577111096) (lf 1253401)) (node (lf 6863008549520194945170) (lf 113256409186350) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 61028331806735) (lf 1022418279878557708) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718439) (lf 7674566188674247294990) (lf 17114718439) (lf 17114718439))) (node (node (lf 52228882915351) (lf 810742494416699399) (lf 52228882915351) (lf 52228882915351)) (node (lf 1116994424628740264) (lf 1116991671688364084) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 118761551708356) (lf 1044959918186889238) (lf 118761551708356) (lf 118761551708356)) (node (lf 1040507) (lf 96763197653012) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1187975) (lf 3277083) (lf 7969930273233320935450) (lf 1187975)) (node (lf 819747502366670982) (lf 94568603549726) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356228129) (lf 117655261069376) (lf 35738356228129) (lf 35738356228129)) (node (lf 12913288357382577569822) (lf 124806918537272) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 9731956877) (lf 3547567) (lf 7674701309857208188966) (lf 9731956877)) (node (lf 8707655931444491223180) (lf 927836086473326636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286981) (lf 14362116182) (lf 5973286981) (lf 5973286981)) (node (lf 16644907176) (lf 6493947545257412608012) (lf 16644907176) (lf 16644907176))) (node (node (lf 14564139161) (lf 3359079) (lf 8560226106682844512324) (lf 14564139161)) (node (lf 103366442524850) (lf 8043600170231632674868) (lf 103366442524850) (lf 103366442524850)) (node (lf 122609439694991) (lf 1022408384407977998) (lf 122609439694991) (lf 122609439694991)) (node (lf 1007735) (lf 792711605917188110) (lf 1007735) (lf 1007735))) (node (node (lf 105014166282383) (lf 139646432821255) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911276699) (lf 113261912113206) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748167) (lf 1022408385615937568) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523604031) (lf 6789095455934860443670) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 7305703369191469744150) (lf 286739)) (node (lf 35736342749209) (lf 116557158711360) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685107381) (lf 954865381221597242) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043093) (lf 1022424878559035428) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 11476787339) (lf 3227943) (lf 7674674284960909033504) (lf 11476787339)) (node (lf 11879653541) (lf 86868130005022) (lf 11879653541) (lf 11879653541)) (node (lf 13624713411) (lf 116561923440716) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 1022425979815510078) (lf 811075) (lf 811075))) (node (node (lf 12013756563) (lf 3440975) (lf 8191201142220318539824) (lf 12013756563)) (node (lf 62126769446957) (lf 136350985551916) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043708269824413548682) (lf 138553901154406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056395) (lf 8560226075896518934540) (lf 2056395) (lf 2056395))) (node (node (lf 102815008776331) (lf 3457393) (lf 102815008776331) (lf 102815008776331)) (node (lf 101717107859607) (lf 1144013269854847028) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858316945) (lf 138000520839188) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852564565) (lf 8191327224318187470862) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597603) (lf 3326217) (lf 7674728322658879438870) (lf 1597603)) (node (lf 12013838499) (lf 14227767303) (lf 12013838499) (lf 12013838499)) (node (lf 35738356211743) (lf 12483067962) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584816600607743361050) (lf 124805710577702) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 13758734477) (lf 3309873) (lf 8560226086891635212320) (lf 13758734477)) (node (lf 837764100167843978) (lf 1035914782559731742) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115943860034904068) (lf 9372062994310682837068) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 1044959921408114758) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 118207768879251) (lf 3473751) (lf 999895880608481328) (lf 118207768879251)) (node (lf 3557187619) (lf 12482723886) (lf 3557187619) (lf 3557187619)) (node (lf 1062963875027697860) (lf 138001326563388) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906480301) (lf 675618015605342222) (lf 15906480301) (lf 15906480301))) (node (node (lf 18144022454295) (lf 3441021) (lf 18144022454295) (lf 18144022454295)) (node (lf 66524816023605) (lf 119858847760436) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430134419) (lf 1022408384944848918) (lf 14430134419) (lf 14430134419)) (node (lf 66528440295481) (lf 828750296124751892) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1368199) (lf 3277077) (lf 6789194537325686030362) (lf 1368199)) (node (lf 810742502000967812) (lf 16912523388) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551866551) (lf 1144026463994478656) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909938767) (lf 1022439173015715888) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 927828394254614662) (lf 3359035) (lf 7674728330355460833316) (lf 927828394254614662)) (node (lf 103915460059277) (lf 8486313016404165951532) (lf 103915460059277) (lf 103915460059277)) (node (lf 127008023044291) (lf 963886875201421396) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 5903597691702104670220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5972893719) (lf 3342685) (lf 7674701321951836094524) (lf 5972893719)) (node (lf 33538930286629) (lf 14227767342) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364644900102929465358) (lf 1022424876948422668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913457) (lf 7305649321597894688782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 34636696838159) (lf 11543830572) (lf 34636696838159) (lf 34636696838159)) (node (lf 1116994424494424216) (lf 102266795671606) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14497259716) (lf 1022413882771505178) (lf 14497259716) (lf 14497259716)) (node (lf 2089211) (lf 1044936275599491092) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253509) (lf 3522847) (lf 6493992592248802672672) (lf 1253509)) (node (lf 1035927981061849222) (lf 1144001175226794014) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592289) (lf 1135026961187029056) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099679) (lf 855787289937690684) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10805715085) (lf 3195205) (lf 936839988132839462) (lf 10805715085)) (node (lf 34637904994343) (lf 1144008871808335916) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047159881) (lf 139652339056726) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 8560009903114404757516) (lf 892971) (lf 892971))) (node (node (lf 50031738707987) (lf 3506535) (lf 8560289163674697580624) (lf 50031738707987)) (node (lf 1499191) (lf 837768491032854580) (lf 1499191) (lf 1499191)) (node (lf 8191291231262545068174) (lf 1022420479036063758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 811059) (lf 7231952417295469838350) (lf 811059) (lf 811059))) (node (node (lf 105014032031895) (lf 927840488345157684) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150619963546) (lf 117659958689846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441649815) (lf 846764697520144416) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204511707358) (lf 8559982887014198624278) (lf 140204511707358) (lf 140204511707358))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 8560081966206000955414) (lf 1204357)) (node (lf 1297071879269629976) (lf 1105984) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 16980091067) (lf 1116994970222854202) (lf 16980091067) (lf 16980091067)) (node (lf 136354006221012) (lf 124805576359972) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 7453250302387237781643) (lf 3375405) (lf 846764697050382368) (lf 7453250302387237781643)) (node (lf 15637815465) (lf 9298077834343338311710) (lf 15637815465) (lf 15637815465)) (node (lf 14161633475) (lf 119860458373196) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 972881979761164350) (lf 1859747) (lf 1859747))) (node (node (lf 46732801155093) (lf 3178833) (lf 855780692398161968) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 9371981911925203976236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132727140421) (lf 17046683760) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 792711602964168718) (lf 7584194661) (lf 7584194661))) (node (node (lf 8043618172539877081226) (lf 3424627) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642742935) (lf 113261777895476) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027423888) (lf 124807320944660) (lf 14027423888) (lf 14027423888)) (node (lf 8121147495) (lf 693636807732150292) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 303109) (lf 3260685) (lf 936831192039817238) (lf 303109)) (node (lf 1351717) (lf 119855693725786) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 138550948364346) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126021967331868874) (lf 846773493613166640) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 43433863667727) (lf 3522869) (lf 6936768495413189017636) (lf 43433863667727)) (node (lf 33538124898317) (lf 94562295332908) (lf 33538124898317) (lf 33538124898317)) (node (lf 954875284410613892) (lf 963883577471844430) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 124808529150032) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 100615985488019) (lf 3211609) (lf 7231970454783723536440) (lf 100615985488019)) (node (lf 12550840499) (lf 524334) (lf 12550840499) (lf 12550840499)) (node (lf 1062962225558880396) (lf 124803965157388) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523751535) (lf 6789095451536813932558) (lf 8523751535) (lf 8523751535))) (node (node (lf 18144022421519) (lf 3408255) (lf 18144022421519) (lf 18144022421519)) (node (lf 94300641436780481642561560) (lf 136351522422836) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1744981) (lf 1022420479572934678) (lf 1744981) (lf 1744981)) (node (lf 66527500640313) (lf 936838887815544852) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204805) (lf 3211543) (lf 8560081968405024210970) (lf 204805)) (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (node (lf 139650796044470) (lf 113257214492736) (lf 139650796044470) (lf 139650796044470)) (node (lf 52232909873183) (lf 1022420481854636088) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 3288473615) (lf 3506491) (lf 6936768496512700645414) (lf 3288473615)) (node (lf 103915728511117) (lf 7527091331768779194412) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575395639430) (lf 126458065109076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 7674485122781442850828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3825475609) (lf 3318163) (lf 8560226103384309628990) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 917550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609573945547) (lf 124803965747212) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584161841) (lf 7674593210272011567118) (lf 7584161841) (lf 7584161841))) (node (node (lf 86441664369572064459407374) (lf 100064618266670) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665754) (lf 963870381587300406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232775720983) (lf 1022421579353014298) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566557) (lf 1044939574134423572) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1384601) (lf 3277089) (lf 8560036935707285307424) (lf 1384601)) (node (lf 3825541159) (lf 810734801056595998) (lf 3825541159) (lf 3825541159)) (node (lf 35738221944865) (lf 16643981376) (lf 35738221944865) (lf 35738221944865)) (node (lf 140202699579599) (lf 891816086956720188) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14027071633) (lf 3162439) (lf 7010591507102250238000) (lf 14027071633)) (node (lf 91277957943850287122169894) (lf 112161729380396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107537483) (lf 14630649946) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 7010555458514021908492) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10404369013426501148690) (lf 3228009) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 31339772698647) (lf 9297996781644673400884) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092016033906830) (lf 936826794463068174) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056403) (lf 846754801445732366) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592731) (lf 98964972798004) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026805) (lf 12214730806) (lf 35738222026805) (lf 35738222026805)) (node (lf 122609976533143) (lf 1022425977802244128) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555359906676926) (lf 7231844335302459260950) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 155653) (lf 8523817025) (lf 7674584207470803320854) (lf 155653)) (node (lf 7010483411371519295630) (lf 100064484425782) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 1116992771199893558) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 1044959918857977888) (lf 1777753) (lf 1777753))) (node (node (lf 2885787659) (lf 3195173) (lf 7674638256163890004000) (lf 2885787659)) (node (lf 3825606697) (lf 9371765731446508404766) (lf 3825606697) (lf 3825606697)) (node (lf 4362543137) (lf 1135033558256894016) (lf 4362543137) (lf 4362543137)) (node (lf 1004422578034032798) (lf 1022435875286089788) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1812111379) (lf 3342663) (lf 8560118009296671146032) (lf 1812111379)) (node (lf 35737416622125) (lf 927836087949836332) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698520779) (lf 15435874404) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 8560081960708442816524) (lf 1941675) (lf 1941675))) (node (node (lf 14698143899) (lf 3441003) (lf 14698143899) (lf 14698143899)) (node (lf 93696104730989123407855638) (lf 963869282075672628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843434569) (lf 1044959917650018318) (lf 62127843434569) (lf 62127843434569)) (node (lf 137454121795762) (lf 8191210130727875624974) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 1335431) (lf 3547567) (lf 7674692293861860409366) (lf 1335431)) (node (lf 10805829777) (lf 927853682484691020) (lf 10805829777) (lf 10805829777)) (node (lf 1135011022429913260) (lf 9371864826031473524794) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1794139) (lf 846767996055027750) (lf 1794139) (lf 1794139))) (node (node (lf 9887797121270128132100) (lf 3408175) (lf 855771896305139744) (lf 9887797121270128132100)) (node (lf 3959791659) (lf 119857371365406) (lf 3959791659) (lf 3959791659)) (node (lf 55530505183301) (lf 136353133035596) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598382910851810972958756) (lf 124807723843652) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10182981059645284720644) (lf 3375445) (lf 8560172052492199690288) (lf 10182981059645284720644)) (node (lf 97318323159184) (lf 100059853537326) (lf 97318323159184) (lf 97318323159184)) (node (lf 100344827939107644646129676) (lf 1117019159478976612) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 6124994650483552600078) (lf 7315693645) (lf 7315693645))) (node (node (lf 103364831690892) (lf 3309943) (lf 103364831690892) (lf 103364831690892)) (node (lf 855784546461073558) (lf 8043735278220454035508) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6107586579) (lf 15234465812) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 936831191234035732) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3244303) (lf 6493974574551758274586) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 1106020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 954875276826345536) (lf 69823216705583) (lf 69823216705583)) (node (lf 51133398294605) (lf 1022424879364341808) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 81605370723245044522893318) (lf 3522871) (lf 7674674287159932289060) (lf 81605370723245044522893318)) (node (lf 90673421238059478307651620) (lf 810742495222071340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 56630687948871) (lf 13825343566) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 1130531063778312272) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7896026202252887867526) (lf 3359067) (lf 7674701319752812838968) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 112157702848558) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 1022408384273760268) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 6789122473134578204686) (lf 8523735119) (lf 8523735119))) (node (node (lf 52231030448159) (lf 1035914784774340638) (lf 52231030448159) (lf 52231030448159)) (node (lf 136901614280873) (lf 1116991671688265780) (lf 136901614280873) (lf 136901614280873)) (node (lf 102762974726248130400632900) (lf 1022435872735952918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136904768684216) (lf 855780690384781332) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 598041) (lf 3162395) (lf 8560145018799807512602) (lf 598041)) (node (lf 88859811120685952419553286) (lf 1144052852273938439) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 35738356260913) (lf 1135023662652096576) (lf 35738356260913) (lf 35738356260913)) (node (lf 69825364353055) (lf 972878681226281016) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 3288604689) (lf 3350935) (lf 7674674288259443916838) (lf 3288604689)) (node (lf 130304812884109) (lf 9297996777246626889772) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973286983) (lf 1135023662652227668) (lf 5973286983) (lf 5973286983)) (node (lf 15638249640) (lf 6493929530858903093260) (lf 15638249640) (lf 15638249640))) (node (node (lf 14563877015) (lf 3457381) (lf 7674737355146901635140) (lf 14563877015)) (node (lf 103915996995749) (lf 139646433361966) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609573945487) (lf 1022401787338113038) (lf 122609573945487) (lf 122609573945487)) (node (lf 958563) (lf 7231916388498450808846) (lf 958563) (lf 958563))) (node (node (lf 88521357582479) (lf 126452897726510) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559979) (lf 1144014369366474806) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038939215151126) (lf 1022439171539320858) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980590780) (lf 1044957166320730132) (lf 16980590780) (lf 16980590780))))) (node (node (node (node (lf 155659) (lf 8389533761) (lf 6936768487716607623190) (lf 155659)) (node (lf 8191210140627843072142) (lf 1144014369970962486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 9372062982216054931510) (lf 68723570810925) (lf 68723570810925)) (node (lf 103972048106303450790821912) (lf 846766896543399972) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 11476770955) (lf 3326245) (lf 8560081971703559094304) (lf 11476770955)) (node (lf 11879653543) (lf 918821190502973470) (lf 11879653543) (lf 11879653543)) (node (lf 5033730115) (lf 113263388508236) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1044938474623098940) (lf 1859683) (lf 1859683))) (node (node (lf 10403111059) (lf 3490125) (lf 7674692308155511570480) (lf 10403111059)) (node (lf 35737416622097) (lf 119858310889516) (lf 35737416622097) (lf 35737416622097)) (node (lf 13893197963) (lf 17046683748) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 7674701295563557027852) (lf 1958059) (lf 1958059))) (node (node (lf 14698111115) (lf 3285391) (lf 14698111115) (lf 14698111115)) (node (lf 101717107957911) (lf 1035926877187342388) (lf 101717107957911) (lf 101717107957911)) (node (lf 101553901283135817486237712) (lf 124805575901204) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 8191291195521168441358) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597579) (lf 3227913) (lf 7969849206241004863510) (lf 1597579)) (node (lf 87650737709102135901454371) (lf 1144026463994478599) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356244511) (lf 117660227125306) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961290) (lf 1022425978204897318) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 13758472331) (lf 3211569) (lf 7674737335355692335136) (lf 13758472331)) (node (lf 11611234443) (lf 136350046027806) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 1144026463994675276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427989127207) (lf 1022435875957178438) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 84023517438318590189256710) (lf 3359063) (lf 8191291214212866113584) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 1144014369366392878) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 1135043453861691492) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 7231799294908138962958) (lf 7315497005) (lf 7315497005))) (node (node (lf 12617728140) (lf 3375485) (lf 12617728140) (lf 12617728140)) (node (lf 66524279136309) (lf 117659824472116) (lf 66524279136309) (lf 66524279136309)) (node (lf 14295916691) (lf 1022401787874983958) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 936833390257324052) (lf 2039929) (lf 2039929)))) (node (node (node (lf 581639) (lf 3178773) (lf 720660608948895770) (lf 581639)) (node (lf 6641602578041397330052) (lf 1089648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216672799) (lf 1035940071326974016) (lf 69823216672799) (lf 69823216672799)) (node (lf 1567303803656110156) (lf 1022435874480783408) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 7600770206283894702214) (lf 3277113) (lf 7674701308757696561188) (lf 7600770206283894702214)) (node (lf 103915728511147) (lf 8043591158634331406380) (lf 103915728511147) (lf 103915728511147)) (node (lf 98531217821735768226848774) (lf 1135020364117344334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 124809468690524) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1677910037) (lf 3490139) (lf 936849883737489464) (lf 1677910037)) (node (lf 1482805) (lf 1035941170838618158) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 846753702403866636) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 720654011879129102) (lf 16040911055) (lf 16040911055))) (node (node (lf 34636696870927) (lf 810742499986800684) (lf 34636696870927) (lf 34636696870927)) (node (lf 1116994424628740248) (lf 1144013269855240244) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14497259730) (lf 1022405086678351898) (lf 14497259730) (lf 14497259730)) (node (lf 1007707) (lf 999895880608120852) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1253511) (lf 3326235) (lf 936833391063072794) (lf 1253511)) (node (lf 1035920284480454790) (lf 837756396002197534) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592313) (lf 1135024762163740736) (lf 4362592313) (lf 4362592313)) (node (lf 12913288357382309134366) (lf 1022439173552586808) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 10805715087) (lf 3359043) (lf 855775194840023078) (lf 10805715087)) (node (lf 8707709976289488486540) (lf 981879282807078956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028805) (lf 14362214486) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 7674539165976971395084) (lf 893027) (lf 893027))) (node (node (lf 1269787) (lf 3408231) (lf 8560226107782356140102) (lf 1269787)) (node (lf 101167217918116) (lf 100067638165556) (lf 101167217918116) (lf 101167217918116)) (node (lf 122609439662223) (lf 1022413881966198798) (lf 122609439662223) (lf 122609439662223)) (node (lf 974947) (lf 8191147080333092323342) (lf 974947) (lf 974947))) (node (node (lf 122606352326799) (lf 139647037456430) (lf 122606352326799) (lf 122606352326799)) (node (lf 105015911211163) (lf 9298086854736732602422) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748119) (lf 1022413883174158368) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975227999) (lf 7231817313704694988822) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 548899) (lf 3195139) (lf 7674638250666331865110) (lf 548899)) (node (lf 35736342749201) (lf 524293) (lf 35736342749201) (lf 35736342749201)) (node (lf 139100906021045) (lf 981886979388473402) (lf 139100906021045) (lf 139100906021045)) (node (lf 119311441764505) (lf 1022425978070679588) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13624270987) (lf 3260711) (lf 8560118000500578123808) (lf 13624270987)) (node (lf 12416524453) (lf 1035914782559436830) (lf 12416524453) (lf 12416524453)) (node (lf 14161584323) (lf 9371900864724097204300) (lf 14161584323) (lf 14161584323)) (node (lf 811043) (lf 936853182742134846) (lf 811043) (lf 811043))) (node (node (lf 14161240211) (lf 3457359) (lf 8560136023695180660784) (lf 14161240211)) (node (lf 62125695672337) (lf 138550008840236) (lf 62125695672337) (lf 62125695672337)) (node (lf 1679437) (lf 139653412798566) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 675618010907705358) (lf 1663147) (lf 1663147))) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 112162266251316) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027440332) (lf 124806918242324) (lf 14027440332) (lf 14027440332)) (node (lf 7852564533) (lf 999877188910809102) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 7674737329858134196246) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 14228185172) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956087) (lf 126456320278586) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825607806998102042) (lf 1022439172344627238) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 7527046280383705464964) (lf 3375413) (lf 972865486616985632) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1144001175227334686) (lf 1417261) (lf 1417261)) (node (lf 117111747289283) (lf 9372081008709192351820) (lf 117111747289283) (lf 117111747289283)) (node (lf 108202919607636519910162470) (lf 972891875365814352) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 100615985504407) (lf 3490135) (lf 1044931877553274928) (lf 100615985504407)) (node (lf 3959873587) (lf 1144016568389681198) (lf 3959873587) (lf 3959873587)) (node (lf 936861435992506508) (lf 124807724097604) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 138554371571884) (lf 8559964868217642598414) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 18144022454287) (lf 3473789) (lf 18144022454287) (lf 18144022454287)) (node (lf 94298575369917379513745432) (lf 12080414772) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698569923) (lf 1022413882503069718) (lf 14698569923) (lf 14698569923)) (node (lf 8121032793) (lf 936836688792256532) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1630343) (lf 3293461) (lf 6936768489915630878746) (lf 1630343)) (node (lf 810742502202318980) (lf 16912539772) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140200551866527) (lf 13825065024) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451415) (lf 1044959919931719728) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1187857) (lf 3391803) (lf 936838888621211684) (lf 1187857)) (node (lf 103915728511141) (lf 9297969755648862617644) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023109831) (lf 119860995244116) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 6493893502061884063756) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214797333) (lf 3162463) (lf 7674728343549600366652) (lf 2214797333)) (node (lf 33538930286613) (lf 14630469678) (lf 33538930286613) (lf 33538930286613)) (node (lf 100949364644900102929432590) (lf 1022425976460066828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 7674584203072756809742) (lf 7584194641) (lf 7584194641))) (node (node (lf 52228882882575) (lf 94566926385196) (lf 52228882882575) (lf 52228882882575)) (node (lf 1531963) (lf 9297996782744185028662) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1022418280818081818) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 936852081955274772) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384581) (lf 3178785) (lf 7674584212968361459744) (lf 1384581)) (node (lf 1384489) (lf 6862999530218191224862) (lf 1384489) (lf 1384489)) (node (lf 35738222010417) (lf 819264) (lf 35738222010417) (lf 35738222010417)) (node (lf 140202699612367) (lf 1022421581634715708) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11879456909) (lf 3260741) (lf 8560226090190170095654) (lf 11879456909)) (node (lf 26941189316623) (lf 7600977387255553949740) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877828) (lf 1035945568885309526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811083) (lf 6936714439023520940044) (lf 811083) (lf 811083))) (node (node (lf 50031738707979) (lf 3539303) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930791) (lf 7600896326860307644468) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781587041621250719886) (lf 1022421578547707918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 679987) (lf 7674674275065304383502) (lf 679987) (lf 679987))) (node (node (lf 122606218076311) (lf 954862086109429812) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224218816401005428890) (lf 8486466144289054965814) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976631495) (lf 1022420480244023328) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204511707326) (lf 6493974572352735019030) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 6936804516513626652694) (lf 1335429)) (node (lf 1297071879269629968) (lf 8926298176) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12685058221) (lf 1135009369000771642) (lf 12685058221) (lf 12685058221)) (node (lf 119311374647448) (lf 1022439172210409508) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 1155085) (lf 3440941) (lf 8191201133424225517600) (lf 1155085)) (node (lf 15637881001) (lf 113260301500446) (lf 15637881001) (lf 15637881001)) (node (lf 8338874188302428700867) (lf 9298140910026889052236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930430971941) (lf 1044959920871243838) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10182836929063844724740) (lf 3211601) (lf 8191210149419573297200) (lf 10182836929063844724740)) (node (lf 91882494649641645491159056) (lf 1135001672419770412) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 44535388872717) (lf 138555109113976) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 855761998686879758) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805797005) (lf 3473779) (lf 10805797005) (lf 10805797005)) (node (lf 855785096552530086) (lf 927840485996347444) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728595) (lf 124807723646996) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 720658405899026452) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 565253) (lf 3293453) (lf 8191291199919214952470) (lf 565253)) (node (lf 55528894275619) (lf 119855827943514) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576148527) (lf 139650460008506) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021967331868826) (lf 1022420481317765168) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 81604190059559036492267526) (lf 3359031) (lf 7674638258362913259556) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 11543101484) (lf 33538393350181) (lf 33538393350181)) (node (lf 116561924366468) (lf 119860592590926) (lf 116561924366468) (lf 116561924366468)) (node (lf 128108608413863) (lf 138002668683344) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 118209782145171) (lf 3227993) (lf 7674692312553558081592) (lf 118209782145171)) (node (lf 12148170915) (lf 6711410734) (lf 12148170915) (lf 12148170915)) (node (lf 1062963875027648652) (lf 1022399588180606988) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211023) (lf 7231817309306648477710) (lf 7584211023) (lf 7584211023))) (node (node (lf 34636831121431) (lf 3473791) (lf 34636831121431) (lf 34636831121431)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133264076869) (lf 1022424877619511318) (lf 51133264076869) (lf 51133264076869)) (node (lf 136904835801273) (lf 1044925280483049492) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 204817) (lf 3227927) (lf 6936804518712649908250) (lf 204817)) (node (lf 56628540203047) (lf 126452763508836) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298398) (lf 1135020364117164096) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825364451359) (lf 1022421581366280248) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 5435957263) (lf 3522875) (lf 7010555472807673069606) (lf 5435957263)) (node (lf 130304812916909) (lf 100067101294636) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575865442438) (lf 14227996756) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108807751488355205487591464) (lf 738667307118788620) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5972959257) (lf 3342687) (lf 972881979291402302) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 16643981358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858300559) (lf 1022439170599796748) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 747675609643401230) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521357615255) (lf 9060220974) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550600218) (lf 981884780365217846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106488855) (lf 1022424877887946778) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566525) (lf 936856480001851412) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 756688309946728580) (lf 3326241) (lf 6789194540624220913696) (lf 756688309946728580)) (node (lf 7046766631) (lf 9371756724247253647390) (lf 7046766631) (lf 7046766631)) (node (lf 4362575921) (lf 16912449600) (lf 4362575921) (lf 4362575921)) (node (lf 122609976598687) (lf 1022425979681292348) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 14027202705) (lf 3211591) (lf 7231952435987167510576) (lf 14027202705)) (node (lf 91277957943850287122169870) (lf 8486421102795223040044) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107553867) (lf 136354072559706) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 7231916387398939181068) (lf 1958125) (lf 1958125))) (node (node (lf 10404369013426501148682) (lf 3309929) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 34638307581975) (lf 9371783757939645825076) (lf 34638307581975) (lf 34638307581975)) (node (lf 1712209) (lf 1022431474152505358) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 8191201123528620867598) (lf 2056371) (lf 2056371))) (node (node (lf 105014031999119) (lf 98965107015732) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738222026797) (lf 136351656640566) (lf 35738222026797) (lf 35738222026797)) (node (lf 999917878962176198) (lf 1022431475360464928) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523849849) (lf 7674566193072293806102) (lf 8523849849) (lf 8523849849)))))) (node (node (node (node (node (lf 548869) (lf 8523751489) (lf 7305658333195195957270) (lf 548869)) (node (lf 8191075032088930599054) (lf 1035927978779656246) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977645) (lf 9150620988537844842550) (lf 35738221977645) (lf 35738221977645)) (node (lf 66526426882133) (lf 1022408385884373028) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1812062219) (lf 3227941) (lf 7969786161343779700768) (lf 1812062219)) (node (lf 7046832169) (lf 837756396404949022) (lf 7046832169) (lf 7046832169)) (node (lf 4362477601) (lf 1144040757645852736) (lf 4362477601) (lf 4362477601)) (node (lf 1144036915530088606) (lf 103360737542204) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 3422724115) (lf 3490121) (lf 7010609521500759752752) (lf 3422724115)) (node (lf 26941189365777) (lf 8486430109994477797420) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980235) (lf 917604) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 7674674273965792755724) (lf 1958115) (lf 1958115))) (node (node (lf 12550627475) (lf 3457387) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730988573316399126) (lf 981883680853590068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 62127843434513) (lf 124804636262420) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131109) (lf 7674728318260832927758) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597575) (lf 3383707) (lf 846759199492243478) (lf 1597575)) (node (lf 88521290481808) (lf 13691297868) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 113262180548666) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 1022420480646676518) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 9887797121270329483268) (lf 3440943) (lf 8560145022098342395936) (lf 9887797121270329483268)) (node (lf 3959808043) (lf 10604019742) (lf 3959808043) (lf 3959808043)) (node (lf 55531042054213) (lf 138552156323916) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 1022439174357893188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1237015) (lf 3424597) (lf 7674737344151785357360) (lf 1237015)) (node (lf 11879678096) (lf 12214255662) (lf 11879678096) (lf 11879678096)) (node (lf 114912724082829) (lf 1135033558256894052) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 6493929531958414721038) (lf 7315693613) (lf 7315693613))) (node (node (lf 10738679948) (lf 3449251) (lf 10738679948) (lf 10738679948)) (node (lf 1515577) (lf 116560312827956) (lf 1515577) (lf 1515577)) (node (lf 14430150867) (lf 124809468690452) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 1044917583901540372) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 122887) (lf 3260687) (lf 6789122479731647971354) (lf 122887)) (node (lf 88255274378863047984037892) (lf 15436128358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 981896874993221696) (lf 69823216705567) (lf 69823216705567)) (node (lf 68725718605909) (lf 1022425978875985968) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 113810124972175) (lf 3178809) (lf 7231970443788607258660) (lf 113810124972175)) (node (lf 90673421238059478307651596) (lf 7527082324569524437036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98530627489893313900199942) (lf 136353267253326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 124809066020952) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900678) (lf 3391835) (lf 855785090444673080) (lf 7896026205551489900678)) (node (lf 12550824099) (lf 1144026463994478638) (lf 12550824099) (lf 12550824099)) (node (lf 61029271347279) (lf 792710506875322380) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523735087) (lf 6936696425724523053070) (lf 8523735087) (lf 8523735087))) (node (node (lf 17044242358287) (lf 94567060062252) (lf 17044242358287) (lf 17044242358287)) (node (lf 136901614280857) (lf 9150620987438333214772) (lf 136901614280857) (lf 136901614280857)) (node (lf 102762974726246480931749908) (lf 124804636835862) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136904768684216) (lf 891809487940616212) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 598057) (lf 3195163) (lf 7674728324857902694426) (lf 598057)) (node (lf 88859811120685952352403462) (lf 6641602572536254922782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356260897) (lf 14362001472) (lf 35738356260897) (lf 35738356260897)) (node (lf 12913148743045081579550) (lf 1022435875017654328) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 5436088337) (lf 3375425) (lf 8560118003799113007142) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 9371783753541599313964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028807) (lf 1144030862041284692) (lf 7047028807) (lf 7047028807)) (node (lf 136355080093864) (lf 7674521151578461880332) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 12416458905) (lf 3506533) (lf 8560181070686570725444) (lf 12416458905)) (node (lf 103916265447589) (lf 1144052852273938478) (lf 103916265447589) (lf 103916265447589)) (node (lf 131405666967695) (lf 1022405085873045518) (lf 131405666967695) (lf 131405666967695)) (node (lf 958547) (lf 7305703364793423233038) (lf 958547) (lf 958547))) (node (node (lf 105014166282391) (lf 8926396462) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559963) (lf 112162400469046) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038389123694614) (lf 1044959918455324698) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105000063164) (lf 5903651740395191353366) (lf 139105000063164) (lf 139105000063164))))) (node (node (node (node (lf 286731) (lf 8121098305) (lf 7010555464011580047382) (lf 286731)) (node (lf 8191210140077751713934) (lf 12483354682) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11658900736126696718380) (lf 918836583665762362) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 12691900403601495359512) (lf 1022420480512458788) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 13624254603) (lf 3162407) (lf 6936804522011184791584) (lf 13624254603)) (node (lf 12416524455) (lf 954849988058808350) (lf 12416524455) (lf 12416524455)) (node (lf 97322144410151951708749891) (lf 9298086866831360507980) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 827491) (lf 1044959920737026108) (lf 827491) (lf 827491))) (node (node (lf 12013723795) (lf 3359055) (lf 7969840213335401267248) (lf 12013723795)) (node (lf 62126769446959) (lf 11543543852) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698504387) (lf 15435956326) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 8560145011103226118156) (lf 1859787) (lf 1859787))) (node (node (lf 14698373275) (lf 3375473) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091751) (lf 98963563216948) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716465226540187664) (lf 124805710135316) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566549) (lf 8560226076996030562318) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335443) (lf 3260681) (lf 855766398747000854) (lf 1335443)) (node (lf 11208532131) (lf 1035941173053407310) (lf 11208532131) (lf 11208532131)) (node (lf 69823350956091) (lf 119859250413626) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961242) (lf 1022431475763118118) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 11611021453) (lf 3244337) (lf 936836689597956128) (lf 11611021453)) (node (lf 12550758563) (lf 138549069316126) (lf 12550758563) (lf 12550758563)) (node (lf 97926681115941660810297348) (lf 9298194953222417596492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 124807858061382) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 84023517546404981246148614) (lf 3408215) (lf 8560226095687728234544) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 102258876825646) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 9298276032309361573990) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 7305586271203111387150) (lf 16980484301) (lf 16980484301))) (node (node (lf 12617777292) (lf 3391869) (lf 12617777292) (lf 12617777292)) (node (lf 66524816023607) (lf 963869283820683316) (lf 66524816023607) (lf 66524816023607)) (node (lf 14698602707) (lf 1022405086409916438) (lf 14698602707) (lf 14698602707)) (node (lf 8121147497) (lf 1044919782924828692) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1171591) (lf 3195157) (lf 8191075029336124031002) (lf 1171591)) (node (lf 774711505958748292) (lf 917511) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216607263) (lf 112157702848576) (lf 69823216607263) (lf 69823216607263)) (node (lf 1567320846287667276) (lf 124806381666352) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 927820697673220230) (lf 3309881) (lf 855774095328395300) (lf 927820697673220230)) (node (lf 103915460059301) (lf 98967589650476) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217821735768159698950) (lf 9298194954321929224270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 127558583386204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214797335) (lf 3539291) (lf 8560226100085774745656) (lf 2214797335)) (node (lf 31339638579221) (lf 113257214492718) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232104501263) (lf 1022420478901846028) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 8191075022739054264334) (lf 17114718415) (lf 17114718415))) (node (node (lf 52228882915343) (lf 94566925991980) (lf 52228882915343) (lf 52228882915343)) (node (lf 9150418326558640242840) (lf 9372062981116543303732) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 118761551708356) (lf 1022407285701640218) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007675) (lf 1044931877552914452) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384583) (lf 3408159) (lf 8560226083593100328986) (lf 1384583)) (node (lf 8486322021408760414342) (lf 86865713938462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356162593) (lf 14630469696) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 1044959920468590648) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11879456911) (lf 3490115) (lf 8191210143922015158310) (lf 11879456911)) (node (lf 8707709974640019669132) (lf 11543248940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973352521) (lf 136353804124246) (lf 5973352521) (lf 5973352521)) (node (lf 1007725) (lf 6493974566855176880140) (lf 1007725) (lf 1007725))) (node (node (lf 50029859659795) (lf 3424615) (lf 999913472794525776) (lf 50029859659795)) (node (lf 103366241173668) (lf 9150404814656219037748) (lf 103366241173668) (lf 103366241173668)) (node (lf 131406606491791) (lf 1022418280012775438) (lf 131406606491791) (lf 131406606491791)) (node (lf 974899) (lf 8560081961807954444302) (lf 974899) (lf 974899))) (node (node (lf 122608365609119) (lf 819754097153851444) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224227824150620029098) (lf 8043735279319965663286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110881991) (lf 1130500274231050272) (lf 122610110881991) (lf 122610110881991)) (node (lf 115457101795695841518534718) (lf 7674539171474529533974) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 792716003963699222) (lf 77978150488493595035746308)) (node (lf 10625612834976808763408) (lf 1089600) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12685107373) (lf 12482773050) (lf 12685107373) (lf 12685107373)) (node (lf 136903762043033) (lf 1022431475628900388) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 11476885643) (lf 3309863) (lf 7010609512704666730528) (lf 11476885643)) (node (lf 15637749925) (lf 1144001175226941470) (lf 15637749925) (lf 15637749925)) (node (lf 13624729795) (lf 117661435084876) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1022431477373730878) (lf 1892579) (lf 1892579))) (node (node (lf 945853788618670227) (lf 3490127) (lf 7674701315354766327856) (lf 945853788618670227)) (node (lf 62126769446929) (lf 139649520484396) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921925) (lf 16643981424) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023323630321834) (lf 693632409685622798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 9298077846437966217268) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912791199888) (lf 103360737280020) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852433461) (lf 1044913185855602702) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 106501) (lf 3195149) (lf 8560181045397803286550) (lf 106501)) (node (lf 12013854883) (lf 116557293060180) (lf 12013854883) (lf 12013854883)) (node (lf 35738356146207) (lf 12483166266) (lf 35738356146207) (lf 35738356146207)) (node (lf 122610245066907) (lf 1044959919260631078) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1171471) (lf 3424565) (lf 999887084515459104) (lf 1171471)) (node (lf 26941055131661) (lf 819749693805674540) (lf 26941055131661) (lf 26941055131661)) (node (lf 112163408068740) (lf 116562057658446) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563297027211302) (lf 1022435876628267088) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 118208171548823) (lf 3539287) (lf 8560289146082511536176) (lf 118208171548823)) (node (lf 3959840803) (lf 112155286831150) (lf 3959840803) (lf 3959840803)) (node (lf 8707800064226900869260) (lf 124808529403984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 5903651735997144842254) (lf 1957999) (lf 1957999))) (node (node (lf 34636831121435) (lf 3539325) (lf 34636831121435) (lf 34636831121435)) (node (lf 94300641405253634983526424) (lf 126455917625396) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698569875) (lf 1022418280549646358) (lf 14698569875) (lf 14698569875)) (node (lf 8121032761) (lf 1044923081459761172) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 139271) (lf 3326229) (lf 7674638252865355120666) (lf 139271)) (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (node (lf 140200551833759) (lf 113256409186368) (lf 140200551833759) (lf 140200551833759)) (node (lf 52232909938719) (lf 1130531061630828592) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1140973581) (lf 3440955) (lf 8560226089090658467876) (lf 1140973581)) (node (lf 97318390243469) (lf 9371756731943835041836) (lf 97318390243469) (lf 97318390243469)) (node (lf 963883583311200390) (lf 981901273710936148) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500738633) (lf 6789041407241773760524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3825410069) (lf 3244383) (lf 8560226102284798001212) (lf 3825410069)) (node (lf 31339638464533) (lf 819246) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 1022431474018287628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194609) (lf 6494001589552452780046) (lf 7584194609) (lf 7584194609))) (node (node (lf 86441664369572614550798350) (lf 1144008872278605868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638710399003) (lf 918834384642506806) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232775721031) (lf 846761398985261082) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 936853181466918932) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253521) (lf 3211553) (lf 6494001599448057430048) (lf 1253521)) (node (lf 2751782949) (lf 810734798640676894) (lf 2751782949) (lf 2751782949)) (node (lf 35738222010401) (lf 15435874368) (lf 35738222010401) (lf 35738222010401)) (node (lf 122610245034143) (lf 882808887701962812) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14026940557) (lf 3293509) (lf 8560289140584953397286) (lf 14026940557)) (node (lf 34637904994319) (lf 7822338316140471222316) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663051) (lf 14630551642) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 7231862344203410636812) (lf 811051) (lf 811051))) (node (node (lf 10404224882845061103626) (lf 3178857) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638441930775) (lf 7822257255745224917044) (lf 34638441930775) (lf 34638441930775)) (node (lf 8781650092566125297806) (lf 1022424877082640398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111830139851395718072385586) (lf 8560117990604973473806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014032031887) (lf 12080685108) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227823600260169882) (lf 9298140897932261146678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976631447) (lf 1022421579755667488) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204511576254) (lf 6789122477532624715798) (lf 140204511576254) (lf 140204511576254))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 7674674279463350894614) (lf 1597573)) (node (lf 10625612834976808763408) (lf 9060614208) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 139100905971885) (lf 1144016568389730362) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117012018962530456) (lf 1044959919126413348) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 9887652990688889487364) (lf 3457325) (lf 8560136014899087638560) (lf 9887652990688889487364)) (node (lf 1400875) (lf 8043735266125826129950) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 9371927886321861476428) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1022425980218163268) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182981044251920580612) (lf 3244369) (lf 8560145030894435418160) (lf 10182981044251920580612)) (node (lf 91882494649641645356941328) (lf 1144008871808729132) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 51132727140365) (lf 139654620758136) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 936826793187508238) (lf 7584194637) (lf 7584194637))) (node (node (lf 12684894363) (lf 3506547) (lf 12684894363) (lf 12684894363)) (node (lf 855785096552530070) (lf 8486430114392524308532) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 5839167571) (lf 124807857881108) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 792716001010696212) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1155205) (lf 3326221) (lf 8560226081394077073430) (lf 1155205)) (node (lf 55528357437477) (lf 1035947770123173978) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638576148511) (lf 1035930175722520634) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126021967331803290) (lf 1130506872374657072) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 81605370651179753903570950) (lf 3408183) (lf 792723700545093668) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 1135001672419229740) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 9298140911126400680014) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999238) (lf 999913473130086480) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 118209782210711) (lf 3277145) (lf 7969840217733447778360) (lf 118209782210711)) (node (lf 12148170899) (lf 138546787123246) (lf 12148170899) (lf 12148170899)) (node (lf 1695823) (lf 1022401787203895308) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 7674539167076483022862) (lf 7584210991) (lf 7584210991))) (node (node (lf 52229017165847) (lf 3539327) (lf 52229017165847) (lf 52229017165847)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133264076821) (lf 1022425977131155478) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712007896) (lf 1044926379994693652) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 335889) (lf 3277079) (lf 7674674281662374150170) (lf 335889)) (node (lf 88858040197222780681601030) (lf 126452897726564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139650796044446) (lf 981901273039798336) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364418639) (lf 1022424879901212728) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2214731789) (lf 3244349) (lf 7674638259462424887334) (lf 2214731789)) (node (lf 103915460010125) (lf 9371765739143089799212) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489704943750) (lf 136353669906516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 792710503452540940) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5973155865) (lf 3514795) (lf 8191327250706466537534) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 16912449582) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609573945543) (lf 1044959917515800588) (lf 122609573945543) (lf 122609573945543)) (node (lf 7583965233) (lf 6789194530728616263694) (lf 7583965233) (lf 7583965233))) (node (node (lf 88521357615247) (lf 119855827861550) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178115550791936065562) (lf 12214337590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65427317907527) (lf 1022425977399590938) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389369917) (lf 114355383959572) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1138699) (lf 3359011) (lf 6936768493214165762080) (lf 1138699)) (node (lf 3288670245) (lf 6863008537417445982238) (lf 3288670245) (lf 3288670245)) (node (lf 4362575905) (lf 17046683712) (lf 4362575905) (lf 4362575905)) (node (lf 140202699579551) (lf 936852083230507068) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7674638256168252850316) (lf 3227975) (lf 7674674293757002055728) (lf 7674638256168252850316)) (node (lf 91277957943850287122137102) (lf 9298077842039919706156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107521035) (lf 138553095848026) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 7674638245168773726220) (lf 1941731) (lf 1941731))) (node (node (lf 10671579283) (lf 3342697) (lf 10671579283) (lf 10671579283)) (node (lf 65425170161703) (lf 918833285130879028) (lf 65425170161703) (lf 65425170161703)) (node (lf 44535523156041) (lf 1022435872199081998) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859795) (lf 7674701296663068655630) (lf 1859795) (lf 1859795))) (node (node (lf 122606218043535) (lf 1035926879268028468) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311931) (lf 138550679928886) (lf 68723839311931) (lf 68723839311931)) (node (lf 999917878962176150) (lf 1022435873407041568) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523849841) (lf 720658409925640214) (lf 8523849841) (lf 8523849841)))))) (node (node (node (node (node (lf 90119) (lf 8389599345) (lf 7674593214670058078230) (lf 90119)) (node (lf 8191210140627843104918) (lf 1035927978913873974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 9371981917422762115126) (lf 68723839311925) (lf 68723839311925)) (node (lf 48934106603545) (lf 1022413883442593828) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9597722763) (lf 3260709) (lf 792721501521838112) (lf 9597722763)) (node (lf 7046897705) (lf 102265185058846) (lf 7046897705) (lf 7046897705)) (node (lf 96716463925156082222497824) (lf 138546787516480) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1144036915530023070) (lf 124807186972732) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 5570207763) (lf 3375437) (lf 7231970450385677025328) (lf 5570207763)) (node (lf 62125695688749) (lf 116559775957036) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893198019) (lf 16643981412) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 8560117989505461846028) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 3506539) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091763) (lf 12080119860) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843418129) (lf 124804904730644) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131093) (lf 7969930266636251168782) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1204363) (lf 3178761) (lf 8191201127926667378710) (lf 1204363)) (node (lf 1335331) (lf 13691314252) (lf 1335331) (lf 1335331)) (node (lf 35738356244535) (lf 927843784531230778) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398212635) (lf 1022421580158320678) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 9731940491) (lf 3457327) (lf 7305793446681575456800) (lf 9731940491)) (node (lf 11611234467) (lf 126454441230366) (lf 11611234467) (lf 11611234467)) (node (lf 55531042086981) (lf 139651667968076) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1044959921273897028) (lf 1892455) (lf 1892455))) (node (node (lf 47832447049751) (lf 3473749) (lf 891809489417191472) (lf 47832447049751)) (node (lf 11879645328) (lf 1035927976698888238) (lf 11879645328) (lf 11879645328)) (node (lf 112713566560397) (lf 1144040757645852772) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 6789077437138304417806) (lf 8389501005) (lf 8389501005))) (node (node (lf 12617777306) (lf 3187075) (lf 12617777306) (lf 12617777306)) (node (lf 35737953558581) (lf 954862083760619572) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698586323) (lf 127558583386132) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 720660604922314772) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3293455) (lf 7231844337501482516506) (lf 188423)) (node (lf 88255274414891845003001860) (lf 15436144742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638307647519) (lf 13690830912) (lf 34638307647519) (lf 34638307647519)) (node (lf 68725718605901) (lf 1022431476434206768) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 113810124955787) (lf 3211577) (lf 7674692301558441803812) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 7600869300864496861228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217785703672605851654) (lf 138552290541646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1022439175700070488) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7896026205551422750854) (lf 3440987) (lf 8560145035292481929272) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 13825065006) (lf 12550824083) (lf 12550824083)) (node (lf 52232238784527) (lf 1022413881831981068) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449731119) (lf 7231844330904412749838) (lf 7449731119) (lf 7449731119))) (node (node (lf 34636696870935) (lf 810742499852582956) (lf 34636696870935) (lf 34636696870935)) (node (lf 833265998702641304) (lf 9371981916323250487348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311307530437) (lf 1022439171270885398) (lf 119311307530437) (lf 119311307530437)) (node (lf 1024123) (lf 936845484885409812) (lf 1024123) (lf 1024123)))) (node (node (node (lf 79791760605869320014184452) (lf 3244315) (lf 7674737332057157451802) (lf 79791760605869320014184452)) (node (lf 127005875298467) (lf 774706001621647390) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356228145) (lf 117654455763008) (lf 35738356228145) (lf 35738356228145)) (node (lf 12913288357382577635358) (lf 972878682836893752) (lf 12913288357382577635358) (lf 12913288357382577635358))) (node (node (lf 5436219409) (lf 3522881) (lf 8560136018197622521894) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 918828887084367916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416069) (lf 119861129461846) (lf 5436416069) (lf 5436416069)) (node (lf 136355080093864) (lf 8559964867118130970636) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 14563942553) (lf 3539301) (lf 936856480807256132) (lf 14563942553)) (node (lf 846777897163571364) (lf 7822239241346715402292) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609439695047) (lf 1022407284896333838) (lf 122609439695047) (lf 122609439695047)) (node (lf 958515) (lf 7674638246268285353998) (lf 958515) (lf 958515))) (node (node (lf 122606352326807) (lf 139646903238702) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399648923) (lf 8486421108292781178934) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110882003) (lf 1022407286104293408) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089087) (lf 6493947550754970746902) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548875) (lf 1729451534465302592) (lf 7231916392896497319958) (lf 548875)) (node (lf 1318945) (lf 112159112134720) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 927843783054721082) (lf 103916399665325) (lf 103916399665325)) (node (lf 12691900403601361141784) (lf 1022421580024102948) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 10403045515) (lf 3211559) (lf 7010591498306157215776) (lf 10403045515)) (node (lf 15637749927) (lf 10603724830) (lf 15637749927) (lf 15637749927)) (node (lf 13356277955) (lf 7896161338824648720460) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022424880303865918) (lf 843875) (lf 843875))) (node (node (lf 14161207443) (lf 3408207) (lf 846773493143404592) (lf 14161207443)) (node (lf 62125695688721) (lf 11543642156) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698504331) (lf 136354877866086) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 936825694481678348) (lf 1859755) (lf 1859755))) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 1135006070465888308) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396716465226405969936) (lf 124806381305876) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566517) (lf 972855591012335630) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597587) (lf 3293449) (lf 8560145016600784257046) (lf 1597587)) (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (node (lf 35738356211759) (lf 9298140900131284402234) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357895706) (lf 1022435873809694758) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 13758505101) (lf 3260721) (lf 8191291205416773091360) (lf 13758505101)) (node (lf 12550758539) (lf 139648580960286) (lf 12550758539) (lf 12550758539)) (node (lf 97926681115943859833552900) (lf 1144026463994773580) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108203214782563847118798918) (lf 1022439174492110918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 84023517546408279848181766) (lf 3424599) (lf 972874282710007856) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 918836583665713198) (lf 3959857203) (lf 3959857203)) (node (lf 130305886822541) (lf 9372081023002843512934) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 7674521152677973508110) (lf 16980484269) (lf 16980484269))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 9150548929844295155764) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430134467) (lf 1022407285433204758) (lf 14430134467) (lf 14430134467)) (node (lf 66528440295513) (lf 792721498568917012) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1237127) (lf 3227925) (lf 7674584209669826576410) (lf 1237127)) (node (lf 810740302977712260) (lf 1106032) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 105015911309471) (lf 1135019264605519936) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 138000521199664) (lf 1826911) (lf 1826911))) (node (node (lf 927828394321764486) (lf 3326265) (lf 8560145024297365651492) (lf 927828394321764486)) (node (lf 95119232770189) (lf 810742497637990444) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007486173379) (lf 117661971955796) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 1044959923018727518) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3825410071) (lf 3195229) (lf 1044936275599786040) (lf 3825410071)) (node (lf 33538661834773) (lf 1144027563506122798) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465414) (lf 1022421578413490188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 8560009904213916385294) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52231030431771) (lf 11543814188) (lf 52231030431771) (lf 52231030431771)) (node (lf 1116994424628641944) (lf 7896044233139708969014) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14295908548) (lf 1022408385213284378) (lf 14295908548) (lf 14295908548)) (node (lf 2072827) (lf 936849882931986452) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1187973) (lf 3490079) (lf 8560289133987883630618) (lf 1187973)) (node (lf 1035927981128999046) (lf 10603577374) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362592305) (lf 119853479051328) (lf 4362592305) (lf 4362592305)) (node (lf 140202699612375) (lf 1130531062167699512) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 14026940559) (lf 3178821) (lf 8560181054193896308774) (lf 14026940559)) (node (lf 8707709976289488437388) (lf 1135001672419377196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 138552827412566) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 7674566187574735667212) (lf 893003) (lf 893003))) (node (node (lf 50031738740763) (lf 3457383) (lf 1044949469739319376) (lf 50031738740763)) (node (lf 103366442524836) (lf 9371765743541136310324) (lf 103366442524836) (lf 103366442524836)) (node (lf 8781650092566125297862) (lf 846754801915494414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 6936804512115580141582) (lf 811091) (lf 811091))) (node (node (lf 87421577519247) (lf 98965106720820) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 116560447045686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610110881943) (lf 1022418281220735008) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203773386943) (lf 693636812161368086) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 8191147084731138834454) (lf 1138821)) (node (lf 1297054836638023696) (lf 524295) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 139100906021037) (lf 102262098100282) (lf 139100906021037) (lf 139100906021037)) (node (lf 136903762026649) (lf 1022435873675477028) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 13624369291) (lf 3326247) (lf 7674692299359418548256) (lf 13624369291)) (node (lf 12416589993) (lf 112160789856286) (lf 12416589993) (lf 12416589993)) (node (lf 14161600707) (lf 9298122895628379537484) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 936853184352747582) (lf 1859779) (lf 1859779))) (node (node (lf 46732801122323) (lf 3539279) (lf 7969849220534656024624) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 94565517000748) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 42336231399437) (lf 16912449648) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 720654007852498958) (lf 1941613) (lf 1941613))) (node (node (lf 120409073868939) (lf 3391859) (lf 120409073868939) (lf 120409073868939)) (node (lf 100617327796375) (lf 9371864822732938641460) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027440272) (lf 124807186710548) (lf 14027440272) (lf 14027440272)) (node (lf 8523817079) (lf 8560289127390813863950) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 172037) (lf 3244301) (lf 7969930271034297679894) (lf 172037)) (node (lf 8338730055520019054755) (lf 14630838362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823350956079) (lf 136351925076026) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245001371) (lf 1022418282294476848) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 43432789811215) (lf 3473717) (lf 8560289137286418513952) (lf 43432789811215)) (node (lf 24741897609229) (lf 837764092583591980) (lf 24741897609229) (lf 24741897609229)) (node (lf 116561454579844) (lf 117661569302606) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777095) (lf 114355853819984) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 118209782161559) (lf 3178841) (lf 7010609525898806263864) (lf 118209782161559)) (node (lf 12282405043) (lf 113254932676654) (lf 12282405043) (lf 12282405043)) (node (lf 1062963875027697804) (lf 1022395190134030348) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211047) (lf 6493947546356924235790) (lf 7584211047) (lf 7584211047))) (node (node (lf 52229017165851) (lf 3383707) (lf 52229017165851) (lf 52229017165851)) (node (lf 94300641436780481776779288) (lf 12080513076) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 8043744303020015894674) (lf 846759199962005526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8120901689) (lf 882795691481792532) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 204807) (lf 3162391) (lf 792718202986954778) (lf 204807)) (node (lf 30239321546787) (lf 17046683655) (lf 30239321546787) (lf 30239321546787)) (node (lf 105015844192414) (lf 1035941170838618176) (lf 105015844192414) (lf 105015844192414)) (node (lf 69825364451407) (lf 846777891659677752) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 2214731791) (lf 3473723) (lf 6789194543922755797030) (lf 2214731791)) (node (lf 130304007577765) (lf 6863008545114027376684) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035941177349128326) (lf 14227898452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807456308923179341512744) (lf 7305550241306580729868) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5972893717) (lf 3277151) (lf 936853182272372798) (lf 5972893717)) (node (lf 33538661720085) (lf 15435874350) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300615) (lf 1022435872064864268) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161873) (lf 7305658328797149446158) (lf 7584161873) (lf 7584161873))) (node (node (lf 86441664369572614550765582) (lf 98965106622510) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 94905178124558541550665770) (lf 927841584031465526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 65427317923927) (lf 1022420479841370138) (lf 65427317923927) (lf 65427317923927)) (node (lf 2072701) (lf 104459779162132) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384593) (lf 3244321) (lf 7674593220167616217120) (lf 1384593)) (node (lf 3288670247) (lf 98966650126366) (lf 3288670247) (lf 3288670247)) (node (lf 4362575929) (lf 917568) (lf 4362575929) (lf 4362575929)) (node (lf 140202699612319) (lf 1022424880169648188) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 11879587985) (lf 3342661) (lf 6936804530807277813808) (lf 11879587985)) (node (lf 34637770711055) (lf 8043699245025388494892) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 126458467762266) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 6936768482219049484300) (lf 614443) (lf 614443))) (node (node (lf 10404368998033136959498) (lf 3211625) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 65425170178103) (lf 102266661453876) (lf 65425170178103) (lf 65425170178103)) (node (lf 8781650092566125265038) (lf 1022425976594284558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056419) (lf 7674692289463813898254) (lf 2056419) (lf 2056419))) (node (node (lf 122606218076303) (lf 12080701492) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548349) (lf 12214632502) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 1022424878290599968) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555359906676926) (lf 6936696430122569564182) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 7969822184643240591382) (lf 1138823)) (node (lf 1297071879269580816) (lf 139646903238720) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 16980091061) (lf 112162668904506) (lf 16980091061) (lf 16980091061)) (node (lf 136354006220952) (lf 1022413883576811558) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 9887797105876965343236) (lf 3522861) (lf 7674701306558673305632) (lf 9887797105876965343236)) (node (lf 3154485291) (lf 116558836432926) (lf 3154485291) (lf 3154485291)) (node (lf 55531042021443) (lf 13691027532) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 1022431477776384068) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 83418980840614172431630340) (lf 3260753) (lf 7674728336952530599984) (lf 83418980840614172431630340)) (node (lf 97318323159184) (lf 98960341893166) (lf 97318323159184) (lf 97318323159184)) (node (lf 51132458639373) (lf 139654889193596) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 1044913185855012878) (lf 7584194605) (lf 7584194605))) (node (node (lf 12684845197) (lf 3539315) (lf 12684845197) (lf 12684845197)) (node (lf 828762948696850582) (lf 9150512901047276126260) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6107603027) (lf 124808529051668) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 828744798566531092) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1351813) (lf 3162383) (lf 999881586957320214) (lf 1351813)) (node (lf 55528894308389) (lf 119855828041818) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705591) (lf 1135009369001066554) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126020317460381850) (lf 855780692867924016) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 81605370723237347941498886) (lf 3424567) (lf 8560081973902582349860) (lf 81605370723237347941498886)) (node (lf 33538393350157) (lf 1144008871808188460) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834058006599) (lf 13825245262) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071984270166999206) (lf 1022439175163199568) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 6715326495144419672198) (lf 3293529) (lf 8191201146618365050936) (lf 6715326495144419672198)) (node (lf 12550856883) (lf 139646432968750) (lf 12550856883) (lf 12550856883)) (node (lf 44535523139599) (lf 1022405085738827788) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927759) (lf 693632414114856974) (lf 7449927759) (lf 7449927759))) (node (node (lf 34636831121423) (lf 3309953) (lf 34636831121423) (lf 34636831121423)) (node (lf 136901614297257) (lf 1035926877187637300) (lf 136901614297257) (lf 136901614297257)) (node (lf 48933972254741) (lf 936831192509579286) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712007864) (lf 828759092217905172) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 598033) (lf 3293463) (lf 8560117997202043240474) (lf 598033)) (node (lf 88859811084653856798556166) (lf 1144040758115811430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650796011678) (lf 14227767360) (lf 139650796011678) (lf 139650796011678)) (node (lf 52232641437727) (lf 1022425979412856888) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 3288473613) (lf 3277117) (lf 792724800056721446) (lf 3288473613)) (node (lf 130304812884133) (lf 837764092986343468) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528773) (lf 138552693194836) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 936825693675880460) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805780631) (lf 3375461) (lf 1044939574134669374) (lf 10805780631)) (node (lf 103916265447603) (lf 17046683694) (lf 103916265447603) (lf 103916265447603)) (node (lf 131405666967751) (lf 124804099375118) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225344864161882050265136) (lf 6936768483318561112078) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 105014166282395) (lf 1105966) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124557991190806554) (lf 1035927976698970166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232641372183) (lf 1022431474957811738) (lf 52232641372183) (lf 52232641372183)) (node (lf 114852565098911132447113276) (lf 1044949469739221012) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006739467) (lf 3424547) (lf 7010555469509138186272) (lf 1006739467)) (node (lf 3825541157) (lf 100066161770526) (lf 3825541157) (lf 3825541157)) (node (lf 35737953509409) (lf 126450683117632) (lf 35737953509409) (lf 35737953509409)) (node (lf 140202699514015) (lf 1022431477239513148) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1204243) (lf 3260743) (lf 828759094633889840) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 9371864818334892130348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893214411) (lf 139652607492186) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 792710506405560332) (lf 2056429) (lf 2056429))) (node (node (lf 10671579275) (lf 3359083) (lf 10671579275) (lf 10671579275)) (node (lf 93694038668630720082395158) (lf 927840484519837748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62127843434573) (lf 124804099964942) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 7969849201842958352398) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592727) (lf 98965107114036) (lf 122608365592727) (lf 122608365592727)) (node (lf 33539064504365) (lf 139650191573046) (lf 33539064504365) (lf 33539064504365)) (node (lf 972895731106496662) (lf 124805307924512) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523849793) (lf 8191075027137100775446) (lf 8523849793) (lf 8523849793)))))))
set_option maxRecDepth 524288 in
private def p40227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b361ac896392c6264c45b52cb85460fec92652c98f261a343928303053e101435082c3258f25844d2889aa58b0cb41d38380a587229c46b519fa33e1dd2906c33725850bf63a087a504b6483417e52c3877a0daa960c2411c194afe13a8e34a5374a6c03352bd80ce4a6c05252bba33223924b6c96d134a244295cc6110bf54ade4c98962907f01144d3883f017920ae4d0882b00cd4ad6490821711c621ea935d26b00cd4ace536844315094ac64b089a513614abe0b0807aa55b17b42f8820aa557110c59c5277926e215e4d38856935f059493b4997935e265c3ba52a9a54e2b7c2008ac2a54f100c2058b70a54b085c93fd27f10b54a8e071821ea54300ec2df929d023a4a7e49c884d9352213294ec4e90c1d4a6e41a8828a53321dc10f529799a6192464c52958c8e19146485293820204aa65bccb7199219446784cb78ca6195c65b529199761974673528f98da191462f528d99fa32943218cdea517058c09f5289934a22fa943c793133326944cc87749277268449d528590e64a0e4d3883ea503085c49d927f934221da93ec96f11ad480e43b82168d5f1e8c2f092030d5d49ee48d8835935220d293cc16724ef03dc03d527581f201ea939c1690f7d28ee0238859025528e651d8a3900f549c65208a4300f549be0338245110620a2936d189117920b6033882d127949ae41589a1123922164d08884a4d303bc03d526782d201ea3f2c7cf0fc949961ed88db0c6516d6923863f0e2a16d42d982ab054e00ca931c497091e1722930c0f90b2d460e0c084152305236e46d88e91299497e3e887490fe549163d392448fc31f4c3f0525d8f9e1f8292dc0f7044924be4d2892ea4b3169c31c49818e7615fc37c89810a9d24564ae8914a4af03ec03d525591d2236a929c8c112df264c4b751fd8df247f446b51f98f9a10fc8fc525186060bea927d199135549363e6842723f1492e90a8714921b26dc48652058d1e4812924c0ed0195491e386877d0c7d49160938384a487130c3575241896600ca91fc29707a148f628185a70c7d45ee3ea917907e645ec1a283472431218e4d38862a47721e491cc82d00cd45e63ea8713055a0abc8bc523790ee23264d088c8930326044d7890e919b256446652358b42178a412c825113126164c286f8a4671f5431d878107e926b605c8f7a903b20744d6481f867e207a914c181245148be398922ea4630aa420a922f81620baa4a1c9b71285463e20c87d5231d48b605c8f92a457042c0a351fb8faa0cfc8fd52298faa0cfc22783eea3e316a42d580328fef1f543fb48a1a3e22282192c0c5063d0c86192807706411fde22987f6a44f1f5422987f4a44b1f540c99212a44704f41d152218a16141c019521f89a615e42b780ef01911ad634786b4a43b1a5434c826a92ff20944bf86f892971be417c8981135e228a410c8211295486e05882ec928b26bc4a252198a1e143401952178a0a140401952158d2e1a6401952138b5a19c4320490993262422908c18f032200ca8e4c7312391234e2cf86430c55207e09e839c8a971a3c46988d7103a207c451896b130a0bfc2a586b491531e04300454b8a961be2411c8231151483e2398380a41b1ac4905c8a5241326944b65207854a0be21e5c3cb0df1481626186b4a40725bc4c98930a40303cc19351ff8df225248fec993130947ee22783eca3f30ccc1eb51f7854a0ccc1ef51358eba1d5c89a51f5854a0c3417c51f3928647c64db89aa914f264c45351ef81a2033c0138075028109a60288268a3db119c1d951eb876e019c465882d931620b28f4c48f09ad1ae602886b904d5479e01f8289045a093a8f2c38f078d478e028828b04d1478642689a910e905ee2d6863a82f305ec0058178a3bf037410a51dd86720fb28edc337073947662f38782a3af1d742c651d58226171c31a85b6a37f1aec8df51d3845a0da412551d1845a09328e7c2950dc94736029849509fe1352855c697096942a6145828905cd429e85384e109be42a2853d0ab09ce429a8e5cdf909c237ea8bac3eb04660ac22b3c56709b613642ae848f0a61159e2b39174a3931f541548714a38f05a48e151c58e9613fc38a51bf80a246fa8e1c051051a01ea8e0c28308e60eca8dfc26d006213622f9c5f30f0546f6029807aa1631d643ae90b0a3770b6419451b98d2a46de3e88782a36b0db41e351b383420db2441c9a9110546be14491aea363059411251af80a208b413651ad81e603d484151ab80a20a34136801b00f546a6028828b04dd23e64d388f8a34f234c4d7886ca34b1f1c8d1862f07b2250c3b3882513561f7a8d1c7c711a2236441288211356252c316862f0eca1bbc3ef41d5888202e40ea444b8f921e8422587eca3431bac3ef89ab104a23444ca83d70dea1dd2375c6eb0de21dd41eb919f9332269446a519d80ea186a8cdc90b0df220844c35199936e23428bbd1770c81461634687930e4a46128cbc33906d9465642d89a11085464e3e985030c7d46463e7918f8e5a1f92473c82311cd46360b783de8cdb1f4c2d6866d0a1218e28c5c9b9231326bc4695187865e0f5a8c2c2410d49460e15483f0a30320fc4d38918879726bc4c043c9879601e41e4517f8f96167c322862aa2fb1f2c0b783daa2f718fc3c083f2a2f318fc8bbc5b30b6a00ca8bac49509b945ce03a80790651) (ReplayFast.packedGroup 6 0x47de15283dea3df1d343f851ed922224bc2f051e581da033a8ebc29f12f915c63848570a3ab123c26c51d3879625aa8d0c15923d54636408881a91a713e446951878f264b922a5c7470a9545de3a5921e937f00d495e45b58fa616d24dbc7cd24c9260627b8980849f0a4c12749af8f8e46824d4c04d26251abe34786ae934f1f4c8bb46ed807e474a375c6ed0dd50bf634782fc934b1e8c92149a3850647b22b3c0530acd268627691d6933f1f348c6499d88124a9a4cdc7d325dd26563e691869327011c9494991852e26ba4c5c16123c9262602791ee930f1cc490d4985887647da469c7cb11a525e62f391d492d303cc8dd46b38d1e1aca1edc7cd07b51a7e346869e823700dc08d424580720912123c039048d090e01c8242895f00ec25744ab807612aa254c03b095112b601d84ac814300d405040a3806a028a04ec0350139027e01a809e814b00d4052412d808e04b2095c047025504be023812e8253011c094411f806e047a05dc045017502fe02280be817b011405e40c3808a030a060c0450181097e024825e84c30124130425d80920972132c04904c9048e01b8122896300ec25842638092098a090c0370241047601b811c898f012c26344c980961322262c04b0989133602584cc8997012c26546b18d1e1ac2475c9b711d520c64db8830905f26dc417495d936e25a2495c9b7125522ee4db88ba902f262c40b48f3931623ca449c98b1125221e4c588869073262c41c48af931622ba422c98b1089247e4c5891e91ff262c47f48159342205247ec9a112f122464d0889090b7268442d484f9342213a474c9a111f9230e47488c2917323a445c489f91d2227a438c8e910e113ce4ae84f2891b2574246493392ba24ca494c95d1251242e4ae890a90df2574437497d932626124b0c993132108ae4d2822a916b269445a4925934a24924adc9a512c1238e471895a92a3238c4a848f791c623da4acc8e312f9250647189409243238c490490391c6240a3d4c9590f5125ee4ac897a91c3256447048b192b222c244ac959112922264ac8888930725644df48139352204a4a7c9a9129d23c64d488f090cb26a44324811934e20424a9c9a712a522364d3888c8f53268c3d44775933e1dd2482c99d0ee923b64cd877491d726543ba46f993121be243fc9870df121f64c186f889e72414279448d91da1232418c8eb091908ae43f822a905f21f411540679062019a414c82f00cd209e41480669037209c03340159036005240bc8170029206640c8014902b205400a48139026005298dc4a70e461e44291809b05da08e43525319937a1fb21ebc7cd07ad0f7e3e683de87b31f341ec43dd8f9a0f723efc7c70fbd1fb63e487ec8c5f1f2c31746338f9618ca315c7cb0c5518b63e5862c8c631f2c31846a18d1a1a82351c68d0d451a9634686a4892b014c24a528b809e4a2a924c04d249148c63989230a3071f548c146b985161ae298bc28904d147a602991e8a457013c91552138fa6484a0bdc7d302f547763ea91dca3a30a248e85175812a45d28dfc28f237d46b607891ac84d70144135426d80a209b2138c05104e1136602984d889bb014c26e44d780a6135a26ac05309a9136e02984da8feb1f443fa47f38fa21fca3f8c7d10fe11fe63e887f884df0144137424d807e093231ec7d30c7918ee3e9863a87eb1f541fa46418fa6190231cc7d30c7118fe3e9863ea4b31f4c92c47e38f9e1f8a11bc699046d126e34b849a819b013406640d1809a0342361c6950d85050602781408287013c0a14147809e051a0a2c04f0289033e02680ce8193013406440cb809a032a059c03d016504fe027813e8d831a5436046bf8d2a1afa35ec6950d79092e01f824a84a700fc1295315807e093a128c03f04a112d602084b48973010425c44b7808212da25dc04109750fb63ea83ec87df1f541f743f18faa0fc21f9c7d507e530be3e38c2ea47b1f4c91e5047807e411a923c7d3248d4876028921ca1570104855481190220052989c0c90122024c38a4b6180ce046c426882896371d643ae90f2957b2c6c55e8b3d060e2bba55ec30d06222af258dcc8716c20c0c58d531189b21a5c24b8782a61f1e0c08a9306a61b1c3c15782ad26171e0c984c5af0b6200ca983c70f260d4a860ab92a0a60f1c3404c9214a60b436487b837920154c0e981908d090241f2981c483090a43da2abc1ad034e022405944958aae125426b4c2f8f961f3461753018e4a090416152ff867e113c91152fd8d321c3c12782e8a5f7185c3e052ed87824bb297cc6110f814bde2d285cca5eb142c0638098a5e7058c0b087c0a5e31ef43df8169078d4bbe2d38782a5db0efc03d4c6b9906130c635504780da008c1274ff9809e01441d14f479e8e3fe40e29046a097412c7fe81c51e954bae34787410f4a096c35848d182aa47aa412c82511a14ba62f587c0a5cf482c17c52e58d1a257c45986a106b21b141d287bea5c71e2c390868d0f8e257c45989ab0d4a0d742e087de917f1e9c09389a5117e0e0a970c8b7113b264c44e517f89f645fa96fc03f232d461e1529186a5bb3fd47a181c520894b6e16587149227264c48952d98bd21e0a967c241259d4b2612092c8a5af0cbc1ac52d586921e0a969c7cd054a10ec1eb52c5a4a64b12968c5a70b9d4b3e392868d0f26101419683a70d42)) (q (ReplayFast.packedGroup 6 0x982a72c1af0191538e01a80e11035538629484b4a9bf520441354dd8e061c4c29b54db82ca03ac5bc54d988fa087a937c23f095915de48188608ae315c42bb48b18e921fe218cc82911620c62440c049007208a4937825f111a220440d86d30489528ea5188808dcf1b9c03c861ea9af03ec2cc54d580ea187aa69c0f50b2d52dea5b8598a84701e4a1154d18252004412e54cfa98a0472a66c327052e532e14c87c4a993140c92c54c78df61c2429b54698c4a51a2a62c8f710a9530e0b3861ea4df00e436786c724dd530603b8596907f021441f54bf89ca20aaa5ec0fb0b2d52ee19b839a915304f44549222a9731c0438982e6a96f14942968714a96b0a6c3dd86e8a967055c08085db025952c6114805b00ba2254466888904c20ed43648246a95f171c3c154ad829604040e9811d293e02f2a55c96f11d952a607494a7810e0332a52c343067a0f32a51c88d04bd52863ae848118ed51660749458a93f213c421549d82221e0aa4dc56101995266080811ca92f08c498a483b80c6017c03282431112214c41d94958236524e005809ca9231eec310548f87161e0aa46c4810771522ea13811ca913040c08e4957908a255aa43c55d0bf21352a42c99329072164a40c84d023951fe312946ca8fb002c04f547b9112214aa3cc37904520982a3bc5df19d633bc3fe8cf0a8d701fca355475906a21023fdc7fb18f551ce08d9439025551c61bc8bdca8df01fc05f546b817a51ac420546d821205dc095885b10cd51ae41a809ea8d3020404e817710c620caa33c08701d2032aa32c77f073d518e1489314a8c30da41b6945f85260932a2ec32d074e0d62a2dc0f723612de6020807a95a72de41fd8ad2a8b3021c0594cf799b2191467b5457a33e2652a2ac27704ea42eaa29c0d901ae420aa28c0850179513e07280db1e81513642d81289f6f00dc01d80391f6d512e13b8262a89316f408e5447871e051236ec82912f61b72a22d3090bf9510e15282faa88308a412152a985aa0932560c0ed063d2676954899d07fa101c56051a788820a940ea91a707b550fe68b943f1a3150063ea9400a87f1ffc63b543d82be0512a1dc11b2873213442c54378e961c52a1ac44d28671d143f6543188260ce43f2870307e5506e218941aa85f16749de53338f1a4ccaa03c33f08a2501ca04542d87e21c2c3f9542b867e11441f754298e464f6aa13c83910a1509619783f907b1508e03a8326a843125c2db541f89f2148aa0ecbb71a0a0904587541b824e1e9ca0a44178e5e105c3f2541982160502a0bc7ff1a3150561d3832d0705504e21a9411853e4ebaa07c3bd27e55036154841507d9502e0938382a81311443f954078e160fd2a02c2a522f9500e22b87f2a8030cfc3c153ff8c064daa9fec74b09a61af29fdc2410f261a829fcc6f707bd4fde3b687eca7eb10044ca53f3866e0da29f8c4250fe54fbe39787e4832f065c3f253ed8f3226629f5c34104d54fa622082a5133d4f9e1de87c0a7cb1bc43ef53e3866e0ef41b353e181ba02929efc16f07b94f761208358962f1c843948b16a7b7129c35253d9882247729dac41127694f5e19c930d23b94f561488326a7a713ec3a38554a7a30f9c3c153cf91861dd29e6c0b909ee0bfc9e5c8230df14f2646483b8a78f4c341f953c58d2a1e0a9bac74b26e94ee63c7872927714f0e3938ca0a78310943fa53bf810e00ca9dec1270c0a178a9ddc72723e5494e3d2825b25d6494c1c053b988161f7a9dbc68f0f4a26629dac33907dd4ece3fd8d18a3af1d1c8eb53b1855e0fc29d7c0b90e8e0bea91dd23b04294eb61999244a75701e431053a9a6ba178a9d3c71305d548d609387a724694e9627d80b90e8e15429d1c33307b14e860b18144a73f0d649cec8b90ee94e6e27f8682a4970a3413741978df61fca0cac197032a0fac92553998dee18ca9cbc5a50b954e560b283cea72712cc2e4539180ea16629c7c33906d14d0620a9340a71b0b7c38a538b82be04fa9c4c0750c414e1e281936ca70b1cbc9c1c4210fc94e061fd82a307b54dfe19c8782a4d749ac2c5537d812203429bdc2a923b94de615682af23e14dde0b2807aa6eb134c2b75373a4b21c043f05371892612e29b7c7490fe14db639880b10a6d4c9e27c816f264d17863de86bd0c0612f42f0536b8d8a1ef29b4c18d22f54d9e118824aa6cb12f43615363891e1352920c33b2482173a9b0c4a70b8614849afc909124d4d764998904a6b71e142d08605269d4d663a486c30d7a0a3c3745357896a17229aac28f04d14d4e11a8268a6a312a447b8066a69f129c921534d811e03229a5c41308ad4d26085934782c204fa9a2c1690c414d0e14d86e2a6830aa41f9533f88220fca4b8c297078d245627d85a112d625c44a28915126618cc2aa81c50bc918be8f9862ea67b1b8c3de533b8482461a99cc08f01a14cde41488b10635486e391921aa487190c92188d2a66b26e44a288d2a3e747cc3ef53338e521f7a998c81310814cbe20c8456a65b04b442b881aa657023c06553298e024972993c2a3136d4c9634f93238b864c864948964a63f03bc067531d92262522989c5ed0c3d4bbe396925ca5cb168432384f90c554af638487f0a3d70a0c8f552a785321b8a949c59f24cb13ec31552438b8624944a3521f821604fa18ec82911620c7290dc4a70d3d) (q (ReplayFast.packedGroup 6 0x48ab35c51f013d59a603a8077070e0d7c1e35667aa16589ab32c0f90b29598e24884b4acc3265c4b586b4acbf15742f684d4acbb012c2449350acb70d8498a565985361b92b2bcc9f19ea191c6845655837a56d2b29c48f23aa1354b28c74b0d7d02360a994888117022c0468714ac9f17bcb1c564d82c617bc30d564b806e087c43a8877109a592641580090239591e2a381c10179591617b80baaabf0a24aaf56438a8602f2b20c1c505e602eab1fc1c528a1537e01b94deac7b122435684c6ac7707d49a640a180fe146c050563982c65062b1bc5a50c01159601e80f100f5156e2ad85650e2912a626f8489098a12a4b1ac8f111f558ce3a687f8a52f0fe42148994a52b19e48f7528da52a4a5c9465295a52a4a32b18c1032c5f1704a77562d83e65062b15c5db025558a6081835502352f0e13c8bc2ac4f058c2f78140ac4b08a402488271052220c44a88cd0486097418183b2ac47012427286ad1052588644a8260ac3f053408481b1254a04a2b0ec10302ae16f4b0dc11d253f4a7c30456198bea043c0a0561782164a2ab0ac56b09a9584e13a8229048d58462b5932aac1f169430885ccac1b052c08081c92909001647f9239000a1312b05c21723c20472b04c56b26c5581e04280baac0b36343568d9cac03580471d847f1cb1580e63986c718e9580623a84791c6d57fe0479214abe31c3caf855fd877a560aafdd5f7182957e60348326abef10fc2168bdcabeb10b42228a749c1b38347048e5906ae364aaf9c0d71af557c6176946305d557be3568d0cabdb1ab45ce55eb86a6055408d55e98296579e080812897870dcc1d94bbf8d2a2efc5e186cd1781579608a9214aba7574475384e71d814afeae992bf1c39578e1ab9440abc3214408e55df81d2021c06455dd807e00f417655db81ba5766040809ca8c71a64a314bc981ce03646bd4bc597922f12aebc357174d2d9e1bc8b669c1b38346cb83511b1538361a983551c1957561b683c8aba70a0413d8e04aba313bc2758e9eab9b573441355cf81ba03946aa5495909a5252ae6c84d02450c663ad8318ab97572c72982771c69572e142827b1c3d572642e812aab8f36742ed8d84ab8b25f446b83dca5fb01bc97e55c38c4a3712ae0c12b24ee18225e4c6c717912e065c08b89094e2df2adfc3ad16d5560e34c9582ab7b56f468186d11a1956f636486cd1a0956ee8cc88b29ba7374c6e683551b0d56e62b084d6ab6f1a746fb55b5829a04aaad9c16907a156c63be86950d2e17fc2fe855d09ad56be2e08ba69ccb56bc3d987b51cc956be73687b71d9156b637b8630ab571a64ad4c2952629569e14a82e8a64b1c8c2539324ab4b158ca3355a38b4218b2ad0d2ef2155567e34a9343254e55faacec97b1051566e34a86970bda136218cc2f306314b163d2842f25d6096c962559986f236b2acbce1d1b4e0d54736559580ce23dc258559381ea14ac2cc55918d2a01b43714a258d2a01cc01e86e314492916736847f1ca52906704869d1cb928963868695008229145208a4b0a721b1c5128ecd1aba147c753558f8d2a291c52186c7149d5636760875d1ca556260b4807b052e5622ac5c25b1c4d562614982e8ab0f201452755858efe1a5434c807902d209ac1cf558385264c52948c7930d3a0d6265bc7e7196e4a42ac0cdef1bce0d546c4557faafe37bc2408deaaaff120c2428e369d8f3abc76385db1b8d55f64028c34aaf70a2c13555798d2a55de03c86e2a5fb01dc07b80f125f955d64a6925507b155ce0c58187006555c63a6867f0ff120b64168608aadf138c24485bf0992182c47f893caadb08d41a4556b82c617c40a15569891e12daab3c5f70f05559643a884d0235558e43b821caac30a34136555f845a092aaaec28b05321b021f6c345055a0fb2aadc6c326aa1af2aacc0f301f614d2aabc0eb2699269e027804d04190abe38982ad055e269aa9bc4a72a6d55562818638aaa70a4c12955518d2a553e2d28782a7774b9432393baaa9b09049ce49a58d1e2692aa5c15f028155263c0863522f20fd2aa3c7570a9d22061408880aa8b19bc3fc5543a106427c2339090a53305840a2517b8c6a45ea912c82b2531064e91281930e260fd28e2c6952389550618882c2a5af0ec496b553f867e0fb2a9ec97f113154ee4be88eca73b5174196939caa734adc4a455378d3e1484a9ac90b12c91d9e14a82528ecb16a425a47618ece1d843b29289125e0e0c2f19533874a180c3e0553189861abaa97c7d12a5b0cdc3c1552b85460f5aa94c5a50c3d549e07c8224aa4b0cf41b4552386760d9aa90c2ef05d609241558032aa3f169c2e551db877a476a9ebc7d527ad4d4e36f93530d855476a85816302824a2ca8dc5eb2a330e543c15517828211540a15515960e2c2c3228b12aa27164c2cc80ef0af151160e2946a826300b40138131288954460318065076a53c408f550f85ee0972a1bc3550485473626c84d5239a50daa86c1432a17043ca84c10d0f05541e4818848aa0b00a4a81c0eb2a03078c06454ff82c617c40a054fd8b7e040408f54fb8d861b8a29dc53b0e0214ca95ac0e5256a1622a7cc33b06820f1aa7bc345055a0fcaa7ac11b29e70ecca78c8cd10a553be26f8489023a531425454ed8d5a097aa75c031096953a60728877123a085c2c481af0a7a519aa73c37b0d5a) (ReplayFast.packedGroup 6 0x38f40b487bb2d9e1b94a529550849f5afc805802f049e4424937834b2daa3f0425b9107253e44340b49490a53f176c032806129fa16fc94f460b8776182a937c3bb04e600b4b61824f22120eec13996c7221a5afc8058273005a00bc98a90b904ea436413686a71f8249bcb6856c782d21eec1e6526f891201942ed84c911f62134478926e8c1709ccb61424f84e60eec01696c32da61eac1dd96bf201601940308273003200b401787bb2dae443486c8fc104ea42e425b91070b7e093cb2d834b29fa212c42a928312825b1c30556d78d7609b2b6ac3bb04e600b4b61d11304f65b0ab69c3bb2d7e402c030805d04e603fc71d8e3d1f824e541e4907d06960cf43c1811320a606c4ab2d565042d5b1eb5f900b00ba00bc71d8e3d0ba6176426a91110a7a58543c18f5f022658fc82943bb877642e413a90d9071a4414140911306860dc4b6987bb2d8e4432b69c343004e008400c802d1c7638f4b69930b2d9d5b4e8868371077642e413a90d9071a44141a196c6a4df019403094fd0b7e49bab63d6bf201638ec71e87831f82044c82981c72d8d5b4625b9106ad9f05a430f56cd82d2186ab63d6c72d9716f488756c7ad7e402c07f948287770eecb6356c982d21eec30e43bb9c7638f47e08371005e0d2cb3783bd077616c42d58113096e414c88396c90c3a4432b64d6bf2016018407f802f29fa212c42b812d296604a42ec9109038a4444b0a8f5ead8f09cc0169314ad8b008400c9274a903182ca408938ad8709a486c56c18236478410a56bf9c7638f4a8556bb81963d7ab5cc1b90366402c0859052aa13123c25c486782ce38ec71e88672016079cb0c95092c4d219e0b38fc110ce46ae8d5861a90cf5ae443388370202052c2e9899310b2213408e85bd0b82443488381672d763d7c07596bd83d60892b5dc5ed22125adcb5d905303363bdc06a809f2c8602f4289910b0a7a5992b5dd6b70bda44240b581770356190c07896bb01b6442c2958a970cf65992b5dd643017a442c29e852b0b295ae6080814b109e216c08e812b0b7216f42e9910d12af059c30d466981b6151c31280bd12ae19a2b5bc07f010a3bdcb5ac19b20a55ace070851b013d5ac628e809ead5f020404f56a782a606f4b4456a38cf258cab4dc4e109895a463128aa2a54b05340d892a5025559ee14d807aa35759ecb4890532d36402c08491ab2d4607140e48f5f222203ac8d890f7029e5aac88596a701915ab62d3863ead4f01f404396a71ded5aae07596a98ac6033ab53c5b901c25a9404f8837109e04747e056a3a3565a44829969b20160424b3d96a301a603e407580f122163d7c77b80852d4a027ca3588330a7a151c431911102ee188c34156a58a3a443ab51d1ab2cf65a860b38224abcf233442f51abad36402cb4890532cf606bc11196a1222207ac0f68f5f010a579c882837521ee0dec86c828d06e204240b385b9298646ac0ba87bb10ce4bc44278fc106960482af3d69120a606bcb4d900b021216e47e094838296520caf351aba20a0dc41ba837b084e10fc87b90d9238646ac92f8a1ead4359ec11181af2d22414cb4d900b0212059c2dc910f0c4a5a8401e8fc102960474425885710c6579c0bb80851ebe07a4882837506f643dc8e190d8ad435a440d5569d8a7a165ab4dd69120a659ec0b385b91f825a6c77b80f1221e5a74112569f81923d7ab4ec103035e079c0f181e522223d7c8828625010a05dc4338869109e2114090811d0696016c0aa964521ee43641c8828d078d5a6eb48809b03555a5e06a851b0a8e51aab48d67b02ce066c77b969120165a560ed9418ad233f0488785b90202052c08e885110725a4488580e10a3a027c03e807f1ebe03ac0ee80c8ad233f040a58101221e16e4b489697220e173c28f85a929de4424b2f84d52d2a4442b4bc14b0b72040408e884b10ae264c07c92832d2e44442cb853d0ac63d7cb4cc07f01aa02f2b4bc5df22124d8cb4ac53d0ac23d7c03f94ad81aa52b2b48c0f91f8206bcb48934d1ebd5a4607c814b0b72040408e8851107201fc06a809f0a261662b3ec0ef0b2d59ee83e967d2cf644440d781ad034e0224b27900b03723d7c07480c8ad1b542c0a0568790ea085ab3fc215246e0edab3ed691220a41f4887968d222259f42dc8e3b1c7a3f040d681a7007a5a5410b960b2d1221cc07f800b20164a0c0b181432d0e3d7cb22964721b2442c1cb80f5295e59fc883569581a6035c7af96872016040408e884b10ae04a41ba837b21ee471c86c5691a0fa5a34888969101a6037407280d71dee442c7af8087034e5a1c0fa900b1542032c2ef856122115a4683e967d0b7241f47e081a72c165a2407f900b02c607c40a0568da0fa59f483e969122165a3406980d71ebe5a4e2b18596ad1b16e4b465691a0fa16e4072968cad1f14f42c4568da0fa3f040d396892c9e402ab45c875043d5a26080960aad0f07bcb1c56858bbe1312b41c3870f055a0614a91bcacff00ec43a884d106a21cc9418877023a023407f800900160404829966b20163bdc027814103e200f403d81ef220a09cc7af964510564364275828f222559ee0d781b7037a59eab3ec1531f8159ee805963920a559e62d3863aacef0a6c1e85675809652fab39c019004201eab38c017003e01eab37c3610f05593e0f9964ea92b20d4a4a566da9e2)))) (q (q (ReplayFast.packedGroup 6 0x4c24095885d108a51fc43381eb29361802433c1af041a219c88754a781aa027aa3fc1af03d207b47af9111010a51fa432c60f20fa028403b80ff294e44148d881df03d206bc0f68f5f10ca4a940954865a0a6021488880ff10b221940bb8625221d529e050828d21b20a4c85c82290536444c5b0824f005e0deca53885f112a0984a73950f0d4e4424adc8f5ea94f03fc952812c96c3442c5b092a582963f025b0cb611f810b3e167871496c3028403b92a516c2038406d94a6aaa31504b4d4b61806e011c050824f01fe5544ad2828d05120a3c87b90b922260d542778b60aaa3216442e884d2aa1569601b8047024a028412780ff025a590c9828837053620ac2779112aaa300dc12795a5247255448835643a54a183c83e80a100ee009c4c981af01963d7c0e296b720a6066c77b96b1221d554605080ff005e13bcaa852a5806e011c050824f01fe00bcb2a92a52c86569491c8859220e13bc4269551a2260a5414d90b921ee0d5408f85b9096d4a96307907d01c23bdcb5a80db1ebe14f4307907d01fe5544095886111c64a940f59111221e19963128664aaa3036caa88f5eacab2174b21c993248606bc0508077004e0714b4f5551835e4a960508077004e0322307d243029a03fc0d895b510ba23fcaa88f5f254a442c307805f2c8614f42b1856122224424262800f28ff51fc8875643814201dc01380cca54b03fc07292a4ab4b00ec2739238aaa3035c307c0ff254904c60429642816f072cb2140a1816e44347e096cb0142444c05b910d09e204c47e080ff023a21544a087b30c1d53f60fe95a4a9e3158426a54818ad607aca33530b9206019a94fc4d50aba585488580db1ebd4a7608581a285df48e443c8216816f0bbc05b81a6a487414c05bc113022202da71ec6ad04c538ee0d8821685df5afc80580470142444c985910b09de059c30181311f8200dc12780ff0042006471d8e3d0aca01ec77b80d301d6538c91c88271ebe4a0c42b886310a220d4a7e807f038a58fca44811b013e5acc09581770ca21e542ce924282633f040a584a081433f0401081310142054c0ab907d0c164432050c6e90262028485c8fc105de59543d5824f01fe008430587bb260643dc1aa811b29e20ee2177c7ab0262028485c8fc1049e03fc010811d10a62334177910d0c161eec98190f706aa0ee2177c0ff1f82047442a89410f5604c401782ef220e183c276910b24df14ac25a42ef9f8203fc08e885512821eac94e41319f8238ec71e813102960bba098cef729023f0407f80210032047493780d301ba038406a907d22163d7c985807b221a057c94f813122114a7e805884b10ae03fc01394e52c5504c60138021003200bc2b084d5019607ac098526f9dee520407f8fc1253e093c0138021003200b401794df2aa2144cb43860309d2441c93784b8ad0f3f0477b94812aa24434b52910b261606b2aa8c0ff023a214441c8e3b1c7a5542b2ad6cb2219554604f808129f94a7e023929f201552062dc8fc1005e443c2e096d085df542c80542e585ca1c0c177529f805a00bc0258049253e442486c813b0d76136294fc04b00924424b6b90d881430284250d6bf201502de71d8e3d0f0502867e080ff004e00bc71d8e3d016e442494f9107014213a4273910d2216597c888930b20fa1284a40814b09d2443400c80ff005e139c885965f22224c2c83e84a1237a5ae442e884500be38ec71e85970a7a58fca7ed053293b044ca4e44a1837a139c885805f029603bc07a8f5f1dee01fcb43805f106a213404f84a102394c2e0b396c4814338f471d80b722124a7c8838fc10296011c01b824f004200b498594fd00ea034c40d882b10ae20dcaa8965520fa159407c80eb1dee442c7af80a1056654941255551804e008400c802d1c7638f43dd95512d9e0dc4984966f079953f60a58047006e093c00c91bd2d722174a7e9238ad73059c83e81692cab049407f802f2caa44442f684d92c2a1aec7af93052d7204a2b2ac125037a595409485d306e246fc98254fd82ce41f407280d722163d7ca4dc5610b2d4c2e985910ca903526c7af530b9c7a38ec05b9109253e441c7e0814b008e00dc127802d262a0d2c19e94fd10a248e41b4801901a646f40169315005e38ec71e816520fa039406b910b1ebe59bc2b085b109a94a7e0138021003200b401784b723e24c5419e8782816f3f040138021003200b4017929f2616443405b9107096e49be8f885ca816f052c01b802d091249bc2ed8047049e03fc013884b10a223e442b9239098a58ac069853d016e06bcb5d530b805a38ec71e931529020cf4985529f89c6137c886929f220d529e77b94a71ebd5546023824f01fe05a43dd96732d9e034c2e9932ca6174c2c1b454a5825a52462bb84c8a6170cf40138021003200b498596c8a9030cf40138021003200b471d8e3d23e21e0a94fc02d005e38ec71e84b7262a0cf4a57526fa9fa0d2c98a43bba32a04a2127c24f21ee09fc85c802d04e60eec98a460b82ce15921ddd525049f00b43058021003200b4013824f23e20eec1398e3b1c7a3f0493791092dae436413a90b92cde4c52937c3bb2d7e402c139926f06965b1c88685db04e60eecb63910d049e16e4032806101fe0f243d59480a4df093c2dc96bf20160194030827301fe047c42a894124de44342ed8608a4df) (q (ReplayFast.packedGroup 6 0x5d6e07980b2a3ff47fc87c5759a75e5d44babc94511455d56395897ca16b0a5c18f509b9e8a3fdc0e9909aa04f042c8d54f7b9e963ff40e990b49e533dec81381c11e513dee0de81b91ef54dee207937aaea716f47d757518b3e196427d8632ae9f1964469574d837a5d2e0e08f24ae9301dc03a83cea20344047b591ab0372405a86dc25b21b534b63688d2cae87149c2978714adf31a3c3d2825b2df14c6e3c884a72e8643e62cf90f8a26f4adc484931aa1f313e4318508fa26e43e423c908eae8f23ac4af5743aa721a92b9ec6fb0e1214c284cc297079d40960d680f30aad3de67bc9099037240927e1c4910971302e88c8fc30b7a445a5e6d7432e7a2c72050c4ef01412dbe5b78bcd074e302aa3fc40528fd5d160b18140ae870c441818b6296df0ec41d68b6eae83167c318573f81f60ca224cc4990b6d48ce91987130c795cf61868abeae7700ac0655739805616da499c7cb0b3e265a482c7a70d1e130cb30890506f624cc2f246b592de1ad2b9bc33f089e0fd2b9ac2a506665cce12d838105f25cc645388c0a5cf1d0418692e6ae5f4ce4068809107e55cb63a38303053e5c6290cc781067a4864320426784ce08dab95c5b30a1a18e2b94c7310a715c9e28191c8ae4b00fc0398071236a0dbab91c031092e5c4ab90c1812e3f0ce49a0571dae3a1e0431c571d8c7a18e42d98367049255cab8cc4fb27974f2c9d752e784b64b9cb8c55c58f9a5712b8dc3f9048254acadd92d6aa7b0fe438c953d104a54aaa9fc40506060a7c9805409a8121c2ca9f553d84820a8caa0462f89f2191c31742c5860e0a7ca9e82c4ae331b1c97553659226229c39e80b9275e0bfc3ae825526ca154aa95c32f07fe54aab8bc79311ae235495b88b50d421ed41ac53cd8e8e4f32b30c68f2cc1592e0a9964aa96f03d4a5b53c78faa4f1a0cac7d503295c1e3889706ac8706fcb215689829a5a22b8ad59b0f05597626f965cac4709ecb1155f980da57e2002c04b0009582e0a9960aa9eb0554a7a49158cb224529dec7a727794c363ea930ca623014c98849818e3a2602b72c4ed2dc95b8e27896e2adc3138cb7056d981aa5b621ddc1c50775219613d8864816f036c05b4669810a19a2b20c0852c8138ee0a68e3aaadf055cab7544581aa5112a17c7a7285d4d3e3c8934e8ddb0a2437657138e92556ab78c4e32de15b6e0aa96daa4db013c936562982aa58a2098c0db0261591e06d9646ac7b13acb1e562b82a258aaaf1c2752bc5289637e8a24ae23054c08e546b81aa51aaa6dc29b29b553b613d94eca86f09fca1b47fb90061feaa0bc80b282d20c6348883084571a4c115482f8d2620ba246c6910919268607389a085ab03cc16a56ef8ac65bbab87c41f0fc9477620991dcacb70a4cb2d570d852a1ba2b63c29b2d8d5b5e14796d6a88309d4a2052fd8dfa4bf2af8c6fd2be158460fb9610ab0b058cac2570b877a52ea4d2c73f134951be06a946ea5530a44954545381b6514aa27c0e7289d511e0b09446962f1c6c58b49938296264a4c2c7cd130925e6249897892d30a5c4b4570988aa55c298bc22d262d474601f91d0ae0f527404b8198aa7f1144a9f56b1867a5ac2b82c8d9104218c29c1c71719b61c7c583871b2706337a96bc78925ad586e0ab961aa74b19649d242218446088403d57038a0618f2b80c8db07b95bfe116826aadfb19f44585267852e499ab7dc4b5005602ca16ac29105aa0ca2b7cc997117a0e02b7bc4ed01ce206a1adc3f906b55bd62ae84daade707bc9a656f18baa150426256ef83fa4c7ab76c27b0d3a09161148244add7003c05f56e98d76135ab73c0ef0ac607dc99554498206055ca2456e58a8e1622b71c28702bb057441556e18baa1832b6fc0ed269946068c08588adbb1c2c3898578adb70d5409156d98a3e51aab6ac5130b295b4e9ac86e0ada3158c98f56cb890a087ab62c1b32c0d5b0e241821ead7f1bec38582e6ad7722bc43c56b982ce03e45bc424f81ea093ab5bc29924ad025604b80950e291ade07c85988abf1adc2af84d6ad6b184437056b386aa1d745db56b1867600cab52c0f903595a7e018824cad3703ec2ca568781de16521adc32f252e56ec1ad52758e4e13e43238520a4db057c93a438586660e1493683d6a6ff1f549bf56558312061490a565189ee1482b21c0d710ee210c10e843701810eeeb1f810907751da69418857017a002c09442fb8e7a0bea37cc76b0ed21be2ad2c44f27695676347873712fd47768ee87030fc9539e92f86e28a6755a429954a78d2e12daa4dc0eb265552662d6866f0c71520e31f81e10c7151fe12090b88d5f130c36486aea54b19dc3fa529f8202520a921c14b293146ae0b0838f027d38f691c893d0c19334634e8cd0975f1ee41aa8bae894352bc30d424f8a5602ca010c4a1254a0082050d59d0db1008601085d3014201e412791ab22192d8626a965109b1219e28e860f80fe529a127d2430042176488885db221200bc05085d309aa157488584ed2c2a3d7c29e929f008e049412780ff038a5144421885b105604a401c90b905260a2498240219f820084886815101fe5b2c08e884b10ae008488681510c1e41f4050807900ee03fc09581af0449219617b8e3c8043219487b814f0c1e41f45b08125014201e403b80ff004e008400c802d044a05f48d581af20a6) (ReplayFast.packedGroup 6 0x2b6c5348b09024e181480f4bf19c7e4af431e4935ab7e38fc327867717e22a1c5bb8c2b17a210c4093942f065a1e6c1c188c312692fc671f86770c9e0a741fb878716d62b6c5348b090f3a109c199942f0b3a5f844964b6b8f5616e430c95bf0792463c3c38bf10b3a181473198292f122dac96b8bf697e32fc421397e4944b0d8c3c147f78d2e1a649238a252ae51bd68c486f507951eb6c10829d8fc60a72157c31130310a76c0487f7301a1eb471f818d267e1c4c14e833928565c94be4905b101211ec5298bfd16ba2ab467782af0b3a193c33993bd198e24c489cc8a72f39416e2d6866f0c813f0ea4c87092fc51fdec04982b0f5616e43fb8619285620245ae8bfd19de0c0c1d68605221a5f6489e47f78f5a38fc0c6942b0fa6463c3d585b90b5a19bc32087010e261c24386933f0fee0f24adf913f20b63f0cbe39817227150ae3f1942ab0572024589542b8f5a38fcc04818d28551eb640187acb0532f9464a98278b3a5e22c12c7d30b5a54b2befc03f06d91eb64068d19101a5fac9e58c35101a38fc8c787870f9a2c3c5fc8ca11a0a1cac19992cb094e1eb42ce8ceb0fca1becbf153cb901a38fcbfd97df186a38fcbfe880d231e1f345878ca11a0a2aa45ac8cc30e560a8c27b868d06061d1c9e558238ce658cac00d1992a555f7ebef98009c7f200c71f581d8d1a327ac0ad07f201a06e47b04e3f901a34644068e3f302a5facbf99823082e6072c11d7eb083238fac0ec59f0f961e1ca048bf9176e3414a0e8b0f0f3a1a34202939cb02b38fcbf597f988261f8aa09c3032825252e347874104b6252a71fc8031c7d5fc63308ce69c7f38fcc0a5785a52e2d7a3d6c68d11ae235495b89990f5a1a7a71fd7ef303a5fac3c387cd304638fcbf9859f2f0a5fc4197880d17f2108458792cb11aa23649f688211a1a5fe44695785a31e609271fc3f7231e5fccc1297852fe2108427c87cd064220345ac8aa9161e10a494b830308aa5c2439588d71c7e475c6615825901a3282c11d81d3043107cbf55785885605bc87c88db2f09607e46c882111a56076bf597ef0fca1cbc37d87870f9a60744068bf9161e33e4682879d06664b2c2cf868d233d60768c787f308aa20345878cf919425c14554581b961e60661818b58b02f2a5c2538aa4a453106491457e18f9a4624bf0580f8e8a603ac0ac80d1a31604e21b8b30b017602cc0986630cb632eac09ccff0cb23322c08c20b040e023c066580f8e862d1ac06d80d17761014589580d880e1024566580b955e2a8c32b8a9aab4b0604ad258098ff6202468f580782fa0452c02d4a90409600e216842916bd60065988435150d5ffe33787f4affb19cc8f757fb88aa4a92bfcc64f26dd5fa633e87f4a31f5fa4404880d1a2e463c61a57f783021a0abf7c80d18695fa640497ef2fd21cb43f28421101a2c3c5db8b591a0a10a4b8d57f5901a2aa2bf9c80d19f15fc64068bb6afdf5facbf6c72d2e1d5fae40497e9901a345abf3c41126d15f965d58ce92e362c22bc2d785284a2c82bf1c66f0fe15f8637a8996afbf10a42158a6e9f2302e432f8f90afbb19dcbedc1832e05428e7c0902d0372428abecd74921695f5e27d816f085619644db57d588aa5f32be9c16f21f15f46188830d157550ee080814b2875178e09285e2af9f109cb8d4091812215e2bbcd7790c4159463a486bca337466cb284a3b9026052c51d57cd8cfa1fe2b82c2a307f610acb8257cb8cfe22c2be4c45327695f1e0db81cd211a3dbc07589a8af8b114c8c155bf876256fa9a7c59f269d5f0e05681acaf8310a453857bf8a0614da9f6c68f27d9559e02993092ace0452bdec84f12395eee0c0845ea76b06049da4c9d8c92191464e5219a4325ee63868782935f0ccc3c689aeaf6f0ce4986933ea4330cec90c57b5ad621e0abd9c78d0f8e1674bb846f58dea1dc41eb57b18a1218f24d7c59d135d5ebe4088832af5b1a7425557ab807a0692ba0c6452e814cfe19c933eaf53129cb28540b8f4e502abd3c0b106415e2e253978aaf4b1d1c4be49af8f4e26ba449c89310f15e8e02880530d855e8638982e8af3f0974449885caf3b10d49d7527ba4f61622bcdd0f9036e234a358c7370d9a1e643585799817a5e5e9428216a87750ec09455658206054cab25795a3c2085abc9c03700761712bc8c66b12a62462bc7c16f2ea15dc63479770a5ab00bc01892d4af1b15fcb285321a6421a92bc5d41f0136068abc4c7cd06664b2c3d3919eaf0f129c3c8868d09f2190c38e92b7121225f490d874f0a41140628084b6af0b10a415283daa9bb106c05894dd245d54d6a9a941ea5af1cac1fc87870482129c96b89630d495e0e376836eaf0316b43c1541f8c86507abbfc34300655df6318977b8dee0f6abb7c7872edd4276239847f21395de603c86e8ae035c0487c577791aa18c4bbac6f313315dce2149104aee31e8c4cc520b85f2482c358576f8d1e1e64499576d8b3e1cf415287cd0e3a43e48ff876b0ee25da2bb5c7490d7d5da63e68947129a266492a86f507bd43e632190f8aecf05bc4db54e9905653a248ac4c3122a26928ffc64309f247fa85bd0b71e9e074c800576582de13ec4db5739ae720662bb1c03f007a0b92b82c59f02de190c27c970522f95d860e08f6099531c7438c8ca8aebf00bc0cc575da93a066298dc6432635))) (q (ReplayFast.packedGroup 6 0x3b4105438186660e0496958338df61fc28fec2a523fa4b4a9dbd3b710f934a6640880d1a5129b621d8a6c875b0eb41d58b90b0631fe437d87e4b05f2f2c4068b90a73f1a349cf582d8eb238e2c15c29506dd60a62d69554b047115c3fa535fa6be148a8cdc4f723355f6604297d8b043542c09f4989887a2622969c33325a54e7e120939eb03332043688c88a8e70404a395817854a0f5abf5c48f09694fe68c4894527f15f9606280fcafb30714a3657c9ad760852ae0c1512b814fe69fc8632af6308b4ad4578f896a173abc4c7090a715dfe3e682a30e3e25f299ad3350fd95dde24e85ceaeeb2e3c20d8aeea94708a4a518246a9572004994c80318ed195e3a186570fd918f6994863c85af1d0c32e87ec85930b2416b8714a8231a3ca5592ea8c0b25bc9754505860e504214ec0ab0a0a14da048c29d012218145ee571d8a065c72458c0b927a5181614e97891162181271fce3f2fc51816bba83f72f120a7460a83330c0a10943c38421083e2bb45c383ab2a56235445a8359048231cabbac7e32f11065631b8194aedf0a9492757558d2a5e02ad6d19913292a9e3668aa693130ccc3e5816f2eda5ddc4c4524f87ae493c3ef554580525c4a9f2c2a515754f3615395a8a77b22d41ac53b38b2e531a4cfc4470d1e267a8ffc72b23fd4d763fd93b31a3d4af6027804d04050e0612d88d525120e0293ec16f1975086e5e884491661086610c805b0435241639f8904a2c310ec5af515daa16051a35ac6b5126120768c4881d27ca0f5a4c2c98524fa4baa876c1830ce93e0e0b081429d330a94bec499f84b64f324c4d5ad07bd22c61e990a08c0b0a7445886052f1210640cb43f1883206041f84605853a1814458c98918f91ac63e682a309ee5d52302c29d01222f7460a83330c0a193c4588c750d623194bff8b3918da31dc12d976f25791ac614e86050c9e22c463a868f01222f7419987cd0f3a1e1c2ce88ed12de1ac2302c29d01222f744cf8e9918da181433b96fd167231d463b843b04b61b348b090ed051e09ba74cc29d01222f74199925f18ea5dbc4b586b198ee2ce412d86b0933f0a740488bdd0f3a1e1c547843d133e31b430296a32a8a19bc6298b390e1202e482d93391f0518163e6829d0f5616e430c860518c9267e21e83330f9a167c0b7976d0c661bce37b86f3233e267a302c29d01222f743028e99151e19dc8ae843b16713a6619986050b3a1e743c3843d277a3a649ae576d887a0ccc0b79768ae2f11044ca5709a3a20e7aaddc719060e4feca1ad2c726014fb64008c7ca6b75ff4629527f865e0a8c12083dd2b760d728e2c4452a5545de32d93352869428660a906188321f8a815caed1d671c947594f918e3e1c7457c4eb3865e0ffca9582412e2d26264008c7681230244400977e89eb46644af4091853a31f4048845509ea4a9463644f5853a5e240488c7709ea48a460a8b39054a5c24629873b0f9a1e1c3d585b90b3e13ec357861918ca18143cd865113125fb45c3832f1af254ea4c4cc7718a6311c2c9857f11a63acc93f46af88aa5fa227ac71918e50246bc4829d0f0e1eac2dc8a8f13121094be48b390f9a0a94048861918ca16743cd84f518da31dc3d68b87065e1abc0b583df11aa26646bcc68d18e51abe35786732f611abe14e8b390e7a1e6c302859d084a2a3c3c38c530cbe35e43f78c730d1a1abc476936518e935e67c8863d0a1e03423d6c41f0fc513d63cd859d053a1e1c32a84f5065e2e1cbf68c4726b631ca27ac16f0f9a4fa4bb488d52eea18ca048c29d13122ce4be482a50f9a10945479789012231b433785ad0f5a5264336955502f62e1c27a8c5318ee311c2c9816b26720cbc3a380b90afe1c741ef8d7923f902463e68425053a2a3c50c87cf0f0e167c0b78c772f1e5db46298c470e9a19e4bf684ff0e5a2e1c19793e911aa4fb463a84d322ee02448e24989853a5e244c48c151eff1064a044989853a2ce463b8a8f0f0e1eac2dc84412fd6186463286050f365f94636982318a602e47bf93391312033c830902b01d606c485057e58b3a11040b786552fca5db41978c472fda2e1abf5d6a318a65e3cbff8c6caf1f11040b7978f2eda253462392552fda4fa41978b86afcb1f3474c9769133218cc46a93f8af130a74bc48c7aa767201c9d957d98e8e13dc4bf57c988a2305293fd7a5129126d60b7864522fa236492a8821136a49fabd2c4fb2f495f1e3f987f52f3b1d343415789900e5dfe14e8c76a4ff1f7c3779740825f49fc09755dd8e160baaadfc18b0a1e1902a17c6531541340e3688d02a857140ca4c54058e3225f29efd19927bd4f2e0d381ad0112066296bc0eb01954af64b586b0a31f1104a02513f994a331c2bf8d1697e32fc45c9429d853a4e14bf5513d86825dfa80fc18316d524d649a97e3030638fa20ec72f083a1f92733c7130a1a143caee80329cc75ffcbf183e51c7f1c2482d4bf1976e15fc5cc493588ae5ffa33ac5090ce91eb6c12870d29310a7614e918f0f5a24d420c841f100630ec58a8ca7177a4b5c68546758cea18f25b5c67102f524d6c0487ad8f5a0a7420c97ea8f5b0a741fb8e3f0f0e1eac2dc93cb0f5a0f24adf8fc30c3224d45708b7718562f442ce86050f36399c731939d048230c249ad3cb0f5a38fc3d595bf1f8624d42dc861907922fc40c1922b16d6) (q (ReplayFast.packedGroup 6 0x2c44683872516b6328c5dc87932a56090446b92b727b61a9466e849d25a12ee6c3293591a352d6ec3292ef1a3521fe31a87f08df33d14c458c368ceb44f43c1463d8cea18f468d878b1a0d18f63588cfb030618f463c867710fd19d633a8bb90df21eb468d46f9b1261ac467d81831e8a30dc33b97fb2ffa4dbc5fd8cc516b6343c19987470f4a096c37c893519d91be63588cfb1e8a30dc3e684c32cc2166c31d46758d6233ec7a28c3718f20fe433a8d1d0cee5fec9e0936f17f62d6c68783a707031e941c046758d6233ec0c18f45186e1f9c21686f91a36407c9c2867519da2c446628d15aa56462c16b487fa0363472358d43130ca346c7a28c3730121cbc3968b111a0e3454651868d09f21ac4662887f30c62aacba497832efe235ca9593598f5a2ee243fd8730d63619468d98090e5a328c27c8d070d1a3d1461b872f16220a8c68a86fb10fe208439d86b111ae4d646769845155605bc32c86330ee6622c1ef5359b012619468d8d070d1a1cb46518f45186e1f343978b11054634543288981097a130c9ac8d0ea80b1a34a02586f854a4ebc961917cb0c733b42d0887f10423d1461b816f30e218cac04d86524ba346abc1c73d16b51f5e05585388df31f5cc0446578df2195a372c6950dc948de91b821ea72b1cf4975825b0eb20be243fcc7930de236463c8f45186e621463c887f11b23d1461b841d16220a8c1fd988c90ff4e5468e8d1510fe618c68d487f9a2a3d1461b8b5b0e7a0a941978bb90ee21f3420e8b110e3e21fcbc197ed19455e0e27c84f72f0562165dc929716b561b632387deaf0761b46625749884a55c2b97c43b25a6096c96182f8abab0a5412642ad868a0ab41fa54319a3a4e5663c901b900a34527a2cc7930de406c5fd8c791e8a62445888419272a53dc5dc83c91a0e094420283a7048243029cacf452861406e63c8f45280e4184c044f459e8a063467d4f4598f23d1420c986e9e8b3d1463c989d31222c4468a831120362ee420283212209406ec488b1118f23454188989d27b20c84381910508121f9468d4f45830a060463c98951a3a1f2cc4e989116220f941f4845117f62d6c14f83031a2a0c8438f901b1e8a10142048bb91a365fb465184f91296343c3a498852baa0d9a80dcc791622406c2028bb906da0da41499394a0372fec63c972f00ea5d2409f901aae5f31e48d8822521ee057c1d393052f062ee280dd30521ee5e0c1d38bb89e8b2c4463c8b5b06062aac7a2901b269a5b7cba49302a037406c8d5813f22e64c0a80dc4831ede5d2485a8ff7a01606e47af4f6f9ede06e480d4f45962231e45ad830317f62aac83e91732dbe04fc7a2909b1fee02e40938cc50cf233b24d6d72f135962568309894b13b62745ad52058e7e4812c4ecc79086a2aac21b8d1d085e2fec0c09406b1371b1c96458998b3618cac4bc28f0741624ec498d1cb12b346cc49c7fd1a296246c3284171a3561bec378d1ab11f022401957818fa65e02c46c3d716b610a463c55478e7e130c347887d0796482448795471349622e2208b5ab11300fc1b5533f83024cfac43d52528be465ac42d1d12e1a1afab96c67d26dd489e33e9226a15342a4137522d8cb248b24a2c7cd12891b5621a972c894b129436a869ea7d316840b78632928b19640b784fb30ea235c4a4886da7d21dcc31941d582de13ec0ea886d128a4624319877323ed620e30289489d331f3474c588181223382a4dc1dd293561fe1b89316b0fb115492f587b858e037c161587982b2087c91b83b2b0ef1964bb442b78dee0ada8cdc4a7233561d615297a4b0e74a5466258718caa33b2bb4d17f0c8a47ca9fbd7690c650ed646683b48b8b167c25386430b8926ee3e4874309ee25f446b89bb27ee0f5aa9ac4a72a6a50a2465c887119547e609282550d6b1ad42f2519f8f920ccc8cf91f8b0df202c68a586daffa33eac35c6c705f9618636389a4a7531f3419981270f4e4ea248ac7a312295d3ec30974eb0d305bc87c8949256e242493a58678c92486c95887deb0cb3454c31c80b18f15b060a996c0899f133caad5275894e486c3ab9274b0c34c749d2585fa2e6496ac2ec0eb01912d3e39d873d169d34ae36686c71a550ade15b8522b0b7234ca9c9428b0b314243398638b0af15ec9c358558c221a0abaec0952eb9614e07b8328b0a3509c921584f811e0662c26c67f23dd612e22a87f4b09308cc1cf58478b4a18442fe58458cfa1fc2c21c9130aa9534642d889129a1610603f80bab07f0a5c1935809b012346c3ff8d1cb07b010402680ed24cd60ee2f58782b0730d1c1fa583781e60ca2c1ad21b094e54d2aa6c4052a99474e8e992ea990b096c642582f902e21a40ba53bda772102c12093bd13615f3e208938ea9574a6caed4bc18ca24eea1d6d4ab075a31f23c2d1e102450eb6c0497cf101a0eb43c4878517815f3e3d69808af5b0404a6f56e589f225f2b55caf104822e42a51c27529454f6e3c893daacb713acbd6564181b65b92b12c1eb2d5502de04280b68cd3073433454db81b2590216bc79f05ad50a63c89428a4371e4490d4ca98e3632a2133c34104cd4fee39293fa9a530134a6d4bcb8462596a58ec0392c490eb6a558333270a1f8c1fb841f1a520eb4c178b1d0da24b344068af0963b52ac6448bcb2f9e2c72966c72527f609049665811b022) (ReplayFast.packedGroup 6 0x1a5434c96451c1309c47144e0581c65f2418b4d7381ae038c6b54d13a75a1efa538c6c90c7928860dc8d62943f344c4f3c1b10366358217cc2f92c02287c5388a1f05f210944f34a1fb1220be4212870f0efe10ec223842f152a30745108a1f31420fd2693c431084e2a2217cc2f9312109b634a8699051609b24f5c9eb1bdd344e6d681c51ac92f8e151924e978f46648c34b6f83f60452595c6950d320a3c1364b19ac0e2b56941887304290be617c8b5e94bf36c46e486ad1b7927aeacc8de885f31a54b00869904e20be422c8e2704b6344a17cc70f0efe35cc4f583f32b76297c17c825b0d2a349c3bf870f07e62cac2089341178e2c64452c3a70482382217cca5f0efe1c3c4f583f31ae60c0434a86992c0209c45958e21074e10449a08ad5178e2dbc14f874105f2229490492eb0d8a1efa52fd6010e1e1dfc4f58d7307e656ec34a869904e232045f18e0508224d04b5549eb8d2a1a64b00827113d6288450f8be33142117c71349eb8d2a1a64b008271165627ac7108e2708be0f940ef8e2508ea37a24f5d6010d2a27ac12d8a5f2ca935ce59596010d2a62bcc3389eb04b6297cc5898a108be396c720955705e635cac58c6952c02619c595870f0efe0fd422f98b11c6e0de46d981e52afd62c63bf870f07ea1a5412d8b2b05e60c0c58c971f178e0e9c6b681e92afd62be34a86992c0209c470f8c7d0d2a1a64b0082711656120471057358f7e58d634a92a6ac0b1e943a0843b2e693226b028da6979b2f34b1a8c8896576274ad08b2ab15b62a475458a7b14e37e2c55c53d23d162a676086ad1c59629e6f486ad1c05629627584f11d41558634a86992ac1627e26b8e9c94c33a7434e8e12941735446ab85bf1a7127ae5058a6104b627aa595c69916560a4cc4f824cb13b625463e57b5852e5cfa595cd192f6a31f414b8b2b2c021bf4405880d1a3e18f4b8792f0af6b31f4c4e8b2b179a394cbda8d0ab14756dc70158a1831e064490a586797c62cfab7ec79130cd3216b7e8e4a97c732145f1589f98fa62769c29894ab170584b3991aaa67f07a48d84b2ba67e1a54b008699053609b4ac54a7196562cfc2188a70a423307421d8be293cf5804387877f0d321a5c4f38b2b13d62cfc2138b3324220fd299fd6010d8a4cfac48d60117fd344e34a8d12a67f116422f96010e1e1a5499f9890ab1731f46898b5f17fe10bcac55895a82e347ac49c6952685624663e8bbd1a262d7c9628bfeb11b1a5437044f5a7f613d4a95588b85321b92ad2c6992b49621670a8d410a363842c40cd510a3a3a7ac33c72130cd61ce69f8deb057a379a72cc47d1cb161c6145921cb0cb01dc03c8224b0c7057cab7580989ea1a7a72cc4831cb15ee671086ad1cbd5ed6703869d1c855e6634a86970be21362bc1ce050d3a38a2960c40b25815dee34a86992af65192adbd5b71bcd2c7606f8b1caeab0d54a7a5749807209fc91247d78e1a1bf43eb5737852a4994a7d56818d321a5cb40573181c661e2b97c32f11d55bf66c785bf1c855bae37e81a10fc95806b0086952dd61b84afe83bd261a0a6c63e8d191a162ef44058d1f270a2c5419483110482381ab75cc7d2c02346434a8d0b1a261b1c405880d1a3e18f49c283bd2bfa2c545de82411c3958063bf96012af24c349d6839b073e55bcacf8c7cadd31df43bf877703ca077c98756018dfa4974b005681aae6491ab1acb3f060e2bc2522ca451c0558063df8a0eabff58046f98def08e637aaaddc69905a65696148824caadf079411254ab865e1e4c151824126024b841ac54319c321a7475153db9bee35446ed80dd02a652aa9ebc00b2e2139963e18e650c794f0608595fea75b1a5414786e29cb7396c720847f1be94dd66c18e9b05ee38d29aecd6b038237aa986c69525ff01dc37150c986a60d54864512fb10218f23fdc7fb0c79445e14f95ba9a3b5f7c9eb4b1781ba28460a98214941f4d7468e49e58122317a4e9c0f721692736048863c903f31dc3fe8c7a889f1694a004193867e113c0c98ff9261a1c4e0c09736832706040c943d188e2445a0c9c07100de00f400d801d007e010497f844f103e0a3419f81930ba60fbc1fa826b07ee1c0c385871305525bf485a84192b4a0f4429c960f251a4dd42cb89d32dd2273450a89d5226644a485e87572839274e3d5806f216a1a9c35e86c50f7627344e98abd162e27545088a0f14361e34c3349d586060c444f249d3808244bc8938fc92ade44824e6c9cd13aa20144e953758cf6134ca899374a6b318443de53318b5a44e2968c7492f45306660b8c1b100e3062932c03f2d014946ab585f1005e135290cc28d04d1047e08f8011048d483e675865319f1481614f9250a273013c0298600a0b74cc405e501b8b5a1f4c3c197551e8b1a5c26b4d1b901218f2687c07f2f31341e2a3946a92d71d1c19984270f4e096c555896b12e6462441188c325a6483c9034cfba48a5cc417f4ced83e2585a412d297104a54fa66ed77b23493316033882b1206210cb7584c6994710ac32c81d509f60a940b797d70c6611e489c894898f31d04b974c3792861dbc9324bfb873607c41cf4bb9887a4eb25add63509912c462d3985895571e8c90246f98fa61c3428797b48c831f4cbdc86408d631f4c2d6866f2432416a31ec6b119f63d1461b863d15561be4c328d1b270a))))) (q (q (q (ReplayFast.packedGroup 6 0x54cbe48e1104ea20ac43b8217037e3a3c0d79725036636ec8138dda93a70a5c07991bb0d324aa470884c11c52004c441884d1cee0d5caf182b3296602246ed81030236054c4e98df6a9671c3437e85312eb551be08198669807004c44184c11c524874426804d28de38446018df702a652cc01e8087242a03fcac58e772b330d5c08d558b8e1a1bf416c98aea9671304714801311064874a378c031bee20d46a894b305664f84a87d8811d4552ce07690b4a8df013414b8013106a1a6401f9583049a4aa41a582b31aa25254aec814b1bb64f046dd4c038026220c2608e291c22300c6a89465a8ca39dc16095e2a8cb35440098883098238a490e8835033a376c75198812d5d300e0d098b1180639da90ece9f0d32039c06d80e101ca390c6ba8d511bee068495498b11cee3844601c2b32bc5004e00984c1851a4872009c859006e38a402484c1002636ec0a594651c12209c6018e9f01c251bc6a84c039c52004c6dd814b28ca00dc02488591c12209c0698c031aa2037cc1f8e42a8df1dfc34c80e701ca390c6fb8297255206840b291b4980700f471480131b76052ca32803700922164704882702021df43bf87770d2a300c75095b126223a74a59962b06f63a3cb928e4301c603646fb8d75009a021c0cd95e4980738a40098dbb0296519401b804910b23824413877d02d2300c2e9944b8b9e186a601c1690202052c4c9812d035e0dec74797251806390a704cdbb0d2a1a5c26e88ab15823a9c2728e9d09ae13642ae85610ba63a946ba81d313252b0614d87bb0dc922ae3bf87770d2a3a8427195b12d55137634a88ab1d3d117e14b83c71582115cb1d971e802721040098e8f09ba117c7218e09052e0584027958b00f606bc0f281fb007a37dc6ba8d5131726102704c6950d2e03b407d80f31aea3a7c6a8946f0a7a150cc4f4c0381c608946fb445f80263a3c22f80d301be038c06c8d511bee35d404381e50191117e714827700263a3c0b08049006e117c601882702a655bc6fb4c038d2a62dcae8445f9c52004c7478161098200dc382930d1d4e62dcb70815302ae37dc75081e5028a117c2f787f089bb004c7478161098238a402480370d2a1374721827705e635d40fd813f004e032406980eb01de37dc74f8153104e22ae27695d328963a8226ec0131d1e130414b898b069622ac26e87050fe122ae22f81af180607c46fb8ddb31725592009c4c11c52004c70482f11aea390c076983e802738a4455950f1c8609dc0098e9f08df039c237875d0635004e714950f1c861c14212816109821a543f982f90fd23a9400995d09cb7078c1124013b16e223c42088fb0d2e521cb778e9d1aea1ab4a7680d9001a004c72d84c9035e174c0a2550f884a1c14a8787f305f1543e3f48ea509bb0a5c0b084c11c5201244bb8037078e0f3ca878e9f09ba5664750815709da519441355999d3e1eacacd87bb1d3a3a9cae986ad04f61d5c36d550f82c20a5c1e7989301f61ef4b3985ef028513763bf869901ca03846fb8d51255246ca260ce290e0a13041c78e8f09ba5662432c0e5042d13761c78e8f06e2223c3be877f0eee1a5426e815302ae37dc750971503ce589c74e802710ca3a9ca25c7bb2cb12196432985d1ae913761c78e8f06e2223c01b869928965194b088ea7316e5b84a8782291c2200fcac18293049a0d949bd8e7709ba35d406c80d52bf9137602786950d2e4f046ed83d518661ab474e856b0bf21372a87d50f04c235d435681fd019e15ac74e5611a8960e3c7478161009e0dc4447829b2c223844114950f1aea07f4b3880c8ac230a6c01f807aabfb35449548e42a8cb1a6402e827504ee09ec7088e431d4e56ec95494651aa1512e34a944b04f65742a25c0d3071e3a3c1b88049111e1a5441398b71d4e5964afe87bb1c223a8411484ed2a1e3a7c0778d7489830dc47148049111e216401b877f0eee1a546dd83a302960404af4812d0ba65c94721827731163a94c5f961101a662f498888271aea3a7417984c1289558460d79611044a35d40dc8df6b17f052c080812d0ba61dfc3bb869502d24c4475094b31d3962f63bf87770d2a034c0779311317e209ab08c1af044a37dc07181b1104e376cb738e9f2c2262f2c45c5d30d2a1a5c2ef84d91d395c960d797251aea03b4b1d8ddb036246c46fb5725835e06e4a2d8df6adc3012413d8826a9b301240238e29072236eaa32ce7728ca0a5c43a809b29b237dc07b96e12be20ca2b70c695077a1b82a32c297127221d473b877f29b237dc0b280f7078e46d4b92909924ca51943d587bb1d3a3a84b708ea50c1a174c2ed8dbb03ce0512a32c2930d2a5194ae8d3431d4d5196ae884e501f646f474e4b6d81ee2db41bc83731b76618c7474b6db1162db2601c1e503c63a3c7048d7496db03dc1d282550efe6304b1a8b6d0f7e300c1cd956f073d300e7538695180a29c65388c0296db38441d2877f02ce057c3e18d9b06d651941aa8b6cb1830e94c4858bf9d3e62f62708e9cb177622c1dc58b981ae03746ba8d5103f6021c06980c8b16f629427298b5af323a72c48c77f2b760da4a31588bb1221eacc4558b3834239dac58c70d0dfa62be2989458b1231ed4753586782a6046abe4d5a505660272b55d3111d3958060bf9214ab333a94904c7f9230f1fa417c4e098d2a1a6417b8e089cb7) (q (ReplayFast.packedGroup 6 0x94473b8e291d4e0acc16e96e11aa220d43c34ac989ba21444e48e43020e3a7c45584a5009e004c72e8155006e0d54b14811b1bb6002400893c1104e00f44418d51057a090a4e4c0131cba624470896291bb607bcb6f48ab81a6036c07080e51aea35446fb883b810e540226ec1071d3e221c26e80e7243a390cc388e2889bb00dc0838e9f094a004c72e81552472012c74e80090d2a1a5c26c97990ba63a84b0d85bd1d45129627684e1316a3a82083c0131cba055401b877f0d2a12940838ddb020613741a5836b02366244425885110a6390c94188cd107635d402280d924721204a7a83b906e21eac8d78e2929b636ecc4698b71d4d20ee009877f09ba0dacc488e431cba120407781071bb6040c0098e5d02aa13741a5811b10a623343bf836b094a1a54a7a8371235e38a45e183791d1e36ec41d98631bed20ee0838ddb0206004c72e84dd06961dfc1b581550236213443a98912546390a26ec1071bb6040c0098e5d02aa137408d884d10ea20ec6fb88ab1c8611fc0718215036e06c40d98ea51b765bbc6ba48ab907637dc0098e5d0906004c0838ddb020639740aa84dd0236214c46684a5317520ee0098e5d0d2a1a6441d8b6d2af638a241dc83b1c22041c6ed8103002639740aa84dd0236214441c8e43115635444e3c2bd0f0d22ae721883b1c22041c6ed8103002639740aa84dd0236214c4668851110e12944e388ab057662ca455c0131cba055434a8acf15a251040d088ab1c5239dc75391c106e22caa4e3c83b0e1e1bf40d082e69157004c72e81550d92523241dc1071bb6040c0098e5d02aa137408d8853119a214441c84a50d326244ad582511c863a9c15987871aa20b7473b84730f6a0ee23c3c08101be027226ec1071bb6004c72e84a502aa00dc3be877f0eee1a5434c869706aa0d4c7088e77007e6244ad5904704a2479c16e8e431d4e0acc7148d5101be0124aec8837105659d4c5b8e9d2b724c3a083c0131cba041c6fb84dd06a6067473b44dd80261c343be877f0dfa1a6434b84dd1aa220ec708836b0f0e39dcaf882c11396271cab98ea30b9e14e45658ac90c862b1241dc1071bee1374009870f0dfa1a64c48883b04a20674175483b80261dfc1b48787820e22aa26ec107033637da083c0131cba055408380e301ba035c7218d511aea624401e819f009a5b9c9e08e0d1d4a36ecc4581bd28e5041e0098e5d0906041a252c69504e60a1c3718ea6820f004c72e8155020e087a237c037057a0274a4a89c9001a20ec4134107802639740aa8d330d161a5443b8879119222bc0828e113122390c141810706960ee43d587b5239e3a9a083c0131cba6244721828302aa00dc34a86990d2e56ac12891e71d4e0acc7149675062e3a7417984d70ac235d2082c877119221d4441884d02aa00dc13f83552db6046c1dc83b30012004408381050f3a1e1c4158243048e23ac392895f0949004e26e8e43002637dc23784850efa1bf434c86971d46173c92e8a1918be285463d95730c8a31b24e9c53d098922b607196ca86370a14b3a401389ba390c237831b002620d4386877d0dfa06740cd8e771aa214e475185cf0fca0afc06f809d00fe35d4b738639251913762378013109a1a6426e8d51007a0224954819f1c2239dc1ab819b1bee054c08d80ff020248540278dba89bb137423780dd01aa37dc6ba816503ba496a455c19d1bed137618d80fb08de004c41a870509ba027403f8d752dce3a943f882f90fd258ec74744dd91560c6a237c013106a376c2378d51115a137472148ad81be300caec44dd89ba37dc18d80f9307d22ae15997b489bb376c2378d510636004c41a95db0566300cbda8e4288df376c08188ad0026213426e8df702a6046c1a595831c2222ac237828131263a9a455c31b0d2a1a5c02f88ab15823a9cc5b84e51b76382474e885d09ae211429e85612c7e35d2455c0f5007a3a84c5288ab09c63a9c0b08e9d053646f2456c04929b2558471444dd89ba390c45698b30206004c426811b06960d5cac18e10915b059418d80f5007a004c441814b1b76470c9368e29052638440d08e770576578a26ec31b007a040c009884d052e137408d814b24da36ea26ec699255238441ab98b288df376c0818013109a37dc0a9811b0696560c70883571cee11bc4b48e4288df37dc0a98ddb006e038c415884308de35d4b6282f305ea38a4747838d2ac111be01b8df702a6038c6ed803d06361df43bf86990d2e01340438033022a53f475281b7090a48ea18dc013110600dc3be877f0d321a5c74f84dd098238a4024921d13a6390c13b8c871bee054c2378e8f06360bcc6ba804d115a4f6c01e80e9010e00cc5b780c8a7b722b464384c11c52274c72182770092137401b8d5118064f6a456c9d31c86130471480370092004c441921d04ee321c6fb81531d3e13742378e8f06360bcc6ba875d105624740fa93390a7a163218dce9f0eba137441588ad090a0c6a237c277009220ac45682f108dd46ee28e80a4990f274c721801311061304714921d1d3e20d48dd8d512dd6068473b8ea308f61d743ee8c86a377026c601950f0149300e34c82b3057a517c70849d38026220c2608e29243a20d46018d7513a6354403f91bb1bee027415995a528ca38428ddcc031aea274c6a8807f0026220c2608e29243a012426e8835006e) (ReplayFast.packedGroup 6 0x1c1405a8573008a39841438155145a391c5e482f508ce331499b86c7169128b67308d9f1d8201043bf8695312238541b58355173a2e6c4f898a90d920a2c5cf92790f85270e6cf870d0e0a02d42b9877f0d2a1a644e1957b315a28b473098911c2a0dac1aa8b9c945b1a5451680411321270e7608045016a391c5e482851386059438686fd0d2e529c25a85b90a6e2b1c078956f1b81270e7608e610eb2120462c40bf8efa1a5c07c94a7096a144c05f946b035e353205fcd75008a357427289c31a8e036414280bf16e6057c0ed952696e7529c2dc8d751a7634e4563c14b2f5902fe06c94a70b7235d40208d3d017e34ecb1f8843109e2e8205fcd3d010a0a1406c84e501f2011405a804f24da057c98380ff1a72537c0aa8d4923860a4c6a18d4105e608a405f94ed108f225442349c39aea3574a5385b9016a01045638d3d010a2dcc4e1805b017a210c4278ba11a76013c4c88d4902aa34e24e1cd751ab203e40208d9b30e2350c35682f71a9e618c69e8b73010a02d43be877f0eee1a5469d8d331ab607b44e1930e9a6718942ef946c958f35d425e87050e1a1df4563948303b607840ef85791ab61fe46994d9ba94e16e46ba80b5008234f45b980850186210c4278ba11a76013c98380ff023a34e25b9c0f9039607146a798631a752b1ea5380f91b35057625e815d01aa03645638d752c6a351a0aec697096a144c25b84bd02ba20dc421860f158e03e46ba96351a8e2dcc06081af1b371df46a6c22502ce172a5b9c2f3275a350a563c697096a02d45b9415d8d2e12d428984bd016a1c14386815d035e51ac6a68ac69743490c69c415d909e1a5c25b85b9097a02d43be870f0dfa1a64b1a815d001601fc0428ba11aea34f40ce85cb1a720bac56081212baa38320aec0b5097a057434b84b50a2602fc4208835013e2e846a6cd75109e1a5c25b85b90d2a1b8c9a182951a923504b6d8d3897431a5c25a8b738e0a1c34563c5731aaa1c34387877f0d324db40cd96eb034257541f9836d1cfe367c51e8e1482bb1a5c25a93ad02ba38b41798e4705321c3437e853701e24db418f415da75a35d4b1a815d006a350c1798d4682bb2b1c07c93ad008a387c5b98e2105060574b508e2e96e703e48d84ac7909e0bcc563415d89c60572563c697096e16e434a86e326864a9c14a8e371c0e5b6c6c7494f8d2a1a5c6fd8d75294e12d469f8513006a01fc06a809f28d620dc41981af250602fc4a793ad1bd20bcc9538dea929f213c47485b9008a380c2728d89248636b44a78def02aa0a1c415494f929e28fe1c89560929f380c27284bd314e37a426582f70ba6511c6fa416d82da37fc0b680130e1a12f438280b50af615cc51c870d0e1e1dfc34c819b2dd606841f98e871b4642ac9b694610d32094451e8e1882db1c3425e8705016a15ec2b984e100261c3c3bf869902da253c51c819b2dd606841f98dd71b0e42ac9b6946104a2373451ec35716e62e842018ac694731c3437e86970a6e12d24a7cdcb129e036c69f807f0a3a49ec04f494f8e1a1c1405a857b0ae61bf40cf87e5198e067c3ee8df2923717bc341416d8d2e05b428984b482db1df4386816b0c7e12f438280b50af615cc27080db0e1e1dfc2c48919250604c405b816d07ee0fcc93e8c2482db036c042858912324a0c0e6891b106a027cb1f894f123a213c3868705016a15ec2b9816d147237cc6a68db91ce603c4c314a398e1a1df437e8697147214dc2e584b8947306846fe94491b1105b60d7816b0e1a1bf434b94a7096a16e429b864b02da05bc51e81a1143e37d47008d890bde0474a238a38947b1c3c3bf83f3184928e60aa8dee907f1edc31e45f981b602d4382870d0d2a47a48ea853d0aea16242fc8919143e20fa4eed59100a201b434a8a3f13ba28e451e86c726e935d634b926e9aa33b2c75685df1b8934ce17c877d0d2a47a43008cb699ef3afc2a18eae990f3b1c64385d50bb236f2643ceab0bbe370a610c15f2d29300e027810b15952b467018ad11bf92dbe2a3854d1d512db6a3a809c9533326c610816f15312b463de87b30c79004e0098d9a959f33dc6884ac9894a18f24e4c38d0fe522ae3df861e89bb01349df44a58d2a56f218ec6fd24b90c660a6821685bb1a5434b84d8825b20d4aec41078c1202443064013820e004c72e828304fe390cc488e10820f041c74f80131cba055418c8dbb02020c746a882dd02362144096888701ce48747218e292ef609b216ec0131cba1a641a5835506a6384473b82dd04a10c7618c8dbb0202011c0838e9f002639740aa80370d320384096811b06960d5470898912b5609447218ea72ba60acc3ad8481063904b608080471d3e004c72e8155006e1a5434b884b10a2215c91c95d309c23a7426c85d3025a0dc41bc8b2b1c510c660838e9f002639740aa8037009e129426e8851115627246ba8045104e20d418c8e1106aa58a408d8ddb01fe2b24565c6990d2e00f4c474319820e3a7c4558037094a004c72e8155139235d40228827106a1374428804f0d321a5c01f83190696046c07f81030066376c0448ac99aa2543c30743198026624472180451cba055401b869923ce56ac1288e291d4e0acc18c49c9820e3a7c45584dd10a2129402780131cba055401b86991392390c5648e11007e4f046ed810302360d2c1a991e72b56))) (q (ReplayFast.packedGroup 6 0x35d405f80411b3e365c07289fb009e058cbcc926700f636746c98273009613840ac8475244927ee05f80131aea367c0728d970d324aa46c58d8513f65dec7068d9304da09fc23a8d8d06f261e24fdc0bf029a004c0ae8d751b3e03cc8558513008260f49338d5f00a606e46ce84e113f52e6e34c95cb25524afa4c5ca3f257e56ec71284651c4e06bc139870f0efe1a5434c957b1316409c1c792bf06ca0fcc22b4b7381da58ea5b7c873042d2d3608194de969311fc10f4b1d85362de24f0c1b313c104c60d98130960b21d4abf821e9607087cb5d831695a311fc9124a3d81c603746a34a3999b6201c66f4a2d83665e5cb6249ff81ca57ca4fdcd5f1b3a367c4f0c5432569277601b80391b15276e66c86c919ad272e382870d29520324100856e88df37242728dbc817f02fc009877d08de359402689cb1aea03bca5389db13c2172c4fd8e0300821c3c37e958913b927ee7018699049a0a4c4ee49e19396276c7018d750efe379c4fd89ff30e660f46f787bf2b020dac3da89e093ff362434b84b50a26529c2dc8d3f008227fc4288839110e029405180df001a37aca1b983d1bdd27fe6c4804d248636b49e081a493f7272c56889dba94e1df42e58d752c6a276c69f8deb01be1a5c25a8513294e16e45608d891bde05540528837109e048c1a595ab2b01276e34c82b32baa61ca4e5c04d00821c3437e86950d321a5c6fd89db096e62344e584b50b72184430b87bb23aa37bc6c485371bf2472c0aa80e9010e012c03d8033254e09cc07f8deb01ce537a4edcdfb009a010438686fd0d321a5c7018ad10eae529c6c490ab0a6e16e40748087006603fc4ed8deb307a27766f787bf0f6a18f24edc5131bf6380c277869501ce163c48e884f023a490c0a481551b5a01ec6f79799051a629c68649cbb11a1a549a187c0914b1d5cac6446f80260104387877f0dfa1a5434c869702ba529c0b395a108de229407c8d7513b618443df91d50b2e08944ee807b2b1228b41e181ab25ea108c01983f513965ba24edc8a501f211bc0b394c3044a276c3be869503d6078c30089ef8ac247a2452c46f2156010438686fd0a6e229407887050e1a1df43bf86990d2e530c4ed804d010e00cc4f780cb03360454bcc85ef0add27be3be877f03c6077408a49cb809a1df43bf8225145a078c08a48a58dfa42ac386853701e2059ca5387050d2a18444e591d50ae65af42b7446fa156529c382870d0dfa1a54237988d114a14dc30880f123aa15cc2b7808703d60322237c6950dc22b04b1a8d7501f2529c2dc95a102ce0104387877f0dfa1a543d5861123aa56443718d132d0209cc14a836b05d211bcb128e5b0e1e1bf4174877f06d627bc6da8daf1b66361469d82bd06aa2b324f7c77f073e1c143f889ef13f6397ca3b8e6a93f71c143f882f906f227ec1bc814f1b4a356c7288e1b06aa0404a888b1c93f7483c3fe8bfc93df1c143f88e2b28ee38ca0aec15d0025278634a8bc5177d11be6af8d371ada35ac6b381552db60d5406f942708dd277634a804d00a235dc6c18d690d5a291a4edcac91b05272e37e90ab0e1a14dc07881670d2a47a402087bf238652a46bd8d771b0635a43ab95ee914b1bf4855870d0a6e1a54c4687bb254e1b8c14a94a90efe0dac6bd8d5f1ada35acb598d6682bb1df42e594a6817f004c05f815d0026529c00989db0efa172c34a853d23d22dbc67b80410e1a1bf434b84b50a6e066c452491b9d82150c75848a58efa1dfc29e870d0c7e246c08a86fd0a6e03c404d8167016a1c3c34c8697053a4db40d096eb006651841f98c2f141a5a8434c806d262a1dfc34581ed13ba3fe427d83c71c1a22944e589ff13f627bc3a3872507f60b124edc53d24c1276621f82f893af0de494f47fb8ff60be24e2c14b28e522964e289e113b6275c45289d8945b162c11249c38a7a32da4a7cd530a9a356a48dc1e7123505b60f687f282bb1a5429e91e91bf2150c2a68dfb1c021a5c25a85131aea34fc3078837109e529c2dc877d1b12172c0d292432c9e36b205fc0130efa1a5434b80bf02da37e48f49569096a144c0ae8d750aba34fc700946b03a636b4bcc85ca82bb55a434a91e9016a1c14386877d02b91b2e38686fd0a6d05b6009869702da35d4a5384b50a261b2c6a9946b035e16e407c894f1b7a057c112494f8c1e20dc42792431b391b2ea538d750efa1a548f491d50aba1b2cb5a85ca8d9716e43be85cb2f321844365807f15923572365cac91d9e35746d394ad1b91162e0be960082db02d400987050e1a1df434a8697096e05b40ae91e882db004c0b680b50e1a1c142b98697096a1c3c3bf869926da28e46ce95d503360684b758e13236639ec1f98a3c82db253c05a87050e1a1df4387877f0d2a05b42b98eb11b3a28e48558513033602c40d096eb0c7e377473d83f30d96162c6668c3308062c12365cccb1606100c613458b806e13bc06d80450d8e1b2c2c5926b1232052c0ab92831b7a3aaca2881af039a246c757416d8e0a1c343be869502d9253e05a87050e1a1df434a8ea902db47a4ab4815d8aea566c2e540bf802605b44a7815d017e3b04272870d097a1c1405a85730d2a270c74a8a2d02ca2d2407b8b4d315a38b417b8b4a969b01048e14b499d2a3b0434a8e4705ea2d245a586c7169928b674a8d9f006e3b04272870d097a) (q (ReplayFast.packedGroup 6 0x11bc0a994a70b720104382959b0aea021c90a80ff023911be009815d294e1a5423791d50c221b84009815d294e1a5423791d50c2218f42528da688df004c8558513017e04c46c780e31b3a11bc6cf84e10bf2163c490887b0dfa1c3429b864d0432087c0a68d851806361c0d981b51abe366407480871395193605f8131090a363a2fcc1310eba363a237c0bf0262004c0ae8d8f01c642ac28986991aea34e42378da71582364c0ac847f043e21d441a80a505660af4aea8d8a88df04c46c786950bf2364c260846f1b1a03bc3568d5f05e62d5a2fcc4e50262004c6c782851aea34e401a80bf0096038c0ac8ad088df1394098801302ba363c1428d751a7202fc02580e32156144c107804102d211bc6af804d24d20a4c6c582bd137e06940a693c11b0911be009815d02d201048e18d8d0d5a34e40988d8f2156144c34a860f05e620dc4f1889100f653b414982291b1504c6009815d2156010438686fd026214dc07d963508de369c3268d9d0bf20a1c13d8d93238e3632326c131002611bc69c86fd21561c3429b8513017e1a548f489ef13ba14f46af81b928d517e605f846f002617e46c98159026234e406e80350dfa42ac38685372c6a369c07d851300961394b3a9225106e11a430796af1b32357cb1d8d868bf302fc098801302ba11bc69c80dd006a1bf4855870d0a6e58d46d380fb0a260104c1e92671abe013c02180530c1e36146ce8837029a52fa237c01302ba1bf4855870d026214dcb1a80bf0efe1a5423780dd01ae357469b89ef30e260f46a98d4331220dac6a486ad1a820d545da446f817e054c009815d0dfa42ac38681310a6e58d407d94a70b7201042378837109e048c921834b28c617e4acb8dc9009e499a2fcc01302ba529c2dc846f017e054c41a8875043e085c0d7898b2156144c41e89510c96188c32687050bf21ffc40482f90c7a61543f845f980260574a5385b908de20dc427924313ba02fc0a9811d01fe20d443a82170e1a04c410780410e0a1a6434b958f094a0694019863d011e184430b85792c5a17e46b049dd80260574b1a94a70d2a4754bcc861115923722237c01302ba04c4a53869513e227842378d53109347543088ac888df27c44f089dd017e054c009815d0dfa42ac38681310a6e58d428994a70b720104424860f013e01f4003800b29be27ecb53846f009e5e6490a810b1bb911be34a846f13de35824fdc15d00261a545ce89ef13f637725cecd772b3636024fdc69513de5b9c75749f180261bf4855870d026214dcb1a8513294e16e405f80411aba21243078de51b060134b7393c113cf3b3cb538dc893c3012c05f8153006e1bf4009815d21561c34098853701f6144ca5385b9008213944ee8ac7104e537c426800b0246027c1a58d3b28c6013c6a092672db635224eec6fd00260574855870d026214dc07d8041050e09ec4ee8d49238e350a4eec013215658d428980bf27c20accad29871257d262e00990ab026258d428994a70b7202fc6d18d591d9a27740a980dd1d5a012c272898b013e4f8400582b330e2537cad292be9317004c09896351d9a277475684e5017e356406e8da302a600dca5385b9106e20d4427967510ea5b849218287042e087c6e2898b1cd12776009815d0262356437e90ab0e1a14dc289869523d227bcacd97990a7a35fc7658dc503a651aa424c0dd011a509cb5745f9817e035c0a98037002642ac09896350a261a5434c81b91a7611bc6e4860f2af620d4b708db0826327c40cf80f30d324aa40098d7502ba42ac28994a70b7202fc020877d0efe04c407289ff1d72367c70a8ddf009a021cc38983d011a48547168e6110a6215408a835512a2058c325807b0c4a0a6475f8ec10bde07f4a588371028904c64f8819f002635d48558513017e083c4f08d9f1b0e27746af81b302622124941892110e6085c03185890bf2150c6ce4131817e06cc009869502625144c558d9c93bb1a64954801302ba27846c58d751b3e27c40cf89dd2156144c05f80410efa1dfc026808730e260f490a8d8d1b260454024827502b25e646ce84e129d127860798013294e16e405f804113c20134043921501fe5394b0549e193e2067c07986992552004c6ba815d294e16e405f804113c2499c4f389fb144236ac34c92a900260574079804124ce27c40cf8dd31aea377c3bf836b0e0a1c3434a81632f3201ec2b982990516373c6ee8de50a8657b2510c1030366582a4fdc0bf02a6004c0ae94a70b7235b46b18d7b1ace358413f97991aee012c2708b4c93cf004ca5385b9017e04944f349e1817e054c00994a70b72013c0298bbf13c2279e080960b13ce28824f0c0132156144c05f8dbd1ac236ac27089e093e303cc34c92a9002635d40ae80bf00821c14386877f06da27ec5ce983d24ce27fc027805100a615cc5df8bc51b7a35846d78db90a860d5c4f84bc5817e054c00990ab0a26529c2dc81012486582c4288855109a06e4443895110ea35fc6b38d691ae2578c3268409043d2efe05f89ff0026529c2dc8d7b1b8206e4b444ba189c248e25cfc4e524712e7600994a70b7227ec05f81530d324aa47068123109a21d40798d75173e03944ff8b9d010e539410c4b9f8026529c2dc89fb017e054c34c92a91c1a048c42688751cb2087a5cece6108ea39fa4fdc01302ba1a6495489dd01e6) (ReplayFast.packedGroup 6 0x1a543268a3f12d235a46b883f32c7a1ab447d8c331106584c1ff96ec8c9b035c05f81312c6a360c3e18ac8896314f406b8d7701ae35840098489026258d46c1869d00be12c46be85db098a23ec47884ad0b7e357a258c0d71ac2004c34e813100ba034c34a84a51ad258f4356890114ba225493394791ad91296028826d24ce5dea0aec05b00be0572237c0d301ae04c405f80132c6a360c34c92a91ace1a7416e84a50aba36040298013093a1df46bf866d08de300cbcc8d631afa172431285bb19a911be6c0803d041e1df46b085fd037a499cbbd8d6d04da35a41bc8a81040a05f456540bf817e084e2b084a4817f1bf4098846f033e1f94009849d009a1df42e7870d2dce18e4601816b007a021c90a80ff30e258d434c92a901ae016c34a86010c9a14f405f8213096236146d28d8b1b1a367434e86ad0bbe33ca109cdc51d9606f410944b180b6017c00985c1023a212c42888f911e6212466a8ce30c8e12c2424c013093a2984b1e9782817f372470e80bf1b4e3a3475881bd0bbe20f61ab94728c9b04c4026803d010e48540be92488bf3004c24e8a610d5a5e0a237c08701a611bc06644a58d2a3d12237c46f009a00f4043921501fe04c4b1a86992552034c382853d0ac6158425285f91b921a2c3fc91871d3517e634c81312552021c237853d0ac6158406985f930e2004c382870f0efe1a546e78dcd1b563774b1e82290d161ab448087f907ea3764619889505f2110ca7645f98d3204c49549635010e013401e921501fe11bc29e85630ac212943bf877d0c8261c4069864d0d1617e4064468b83f60322326c0130d2a36bc52f869d2b8634022fcc69902624aa4b1a8087009a00f490a80ff08de14f42b18561094a1dfc3be8641041e1c1438787f9040e0fd417c81390bf21fa474845f9809a00f4043921501fe04c4c388699255201542fc87e91c4d17e600984890d2a1ab4b1e8c3311f617e47078443087e2c9a2fcc01300761a54114869d102605cc68044a58efe1df4320813130e20154069801300761c3c34a8e331c36378c6e38eaf1d9e08a4a7284890d3a1ab4b1e8ab11a0223ec0fd881307ea05cc61e446f810e013401e92150efa1dfc092811482bb0574095431baf3e04a2109c12500b6017c009853d0ac615846a88ead025612240aec85d11fe1312098c0e31c9a038c00981310b82363a098c013093a1df42e780e3147a35cc0728e4701a604c418d815d04250c6e0d781bd28ce158c72842138262013401e8087242a03fc1098e510ac60332109c21910e6215cada85d30bbe0b74722415d81c635cc51e80e51c8e04c41098a9f009a00f40439215024a1df43bf98068263013401e8087242a004c24e877d0efe363c6d98c0329fa37443208e51036e04c4046884b109a218c43a82190b9e39343128a9d02f204e40fd8bed084e3902098cd8f0026170472640bf9bca360cb738ece802702fc2378153006e04c400990ab0a26529c2dc84a51aea28f4326815d0d1621d443b85f91a8e0c6c6a9468b817e004c2528d75026228f423781532156144ca5385b9043e085c0d7883d109a17e408e92431a8e1a2c07f8d3b08da46ac6a7483d817e11bc0a98013094a35d40988a3d042e087c41e84c1090a24720aec64d00260574a5386951091247632680bf0262004c2528d75147a11bc0a9803702ba083c34a8e1f2dc21394722959b13de4d74728483d817e11bc0a98013094a35d40988a3d043e02fc10781312afd1a2e09880bf1a8e11fc6a4464d817e004c2528d75026228f42378153041e19343458b05017e004c0988a3d08de054c8558513294e16e442685f9024635241a583552b563502345c64d017e004c2528d75026228f423781532156144ca5385b9041e357452285f92d15193605f801302ba12946ba8131147a11bc0a990ab0a26529c2dc8ac11aba394c2fc88752d9517e641a884d27ae027a252c131002642ac38686fd0a6e17e441e868b094a3b04729891d050639b2252c68b026212944908287050a38da252c68b00261a5427784e50c9a3aa443b8053094a47a2490c68b026217e4009846f294e16e405f820f2afe592a345c6fd107a17e400990ab0e1a14dc49089cb0d1624764c5804b09c224724e5c1310d2a1a64139826b2b95247605f846f02a6004ca5385b9169a2b1c6f28c031b911a2e490868b09c2012c0ae81690dfa04c441e85f9002642ac3868537017e11bc0a98513294e16e402080af23862e6c5a68ac7123a37446018db28d171a2c41e85f91592262e237801302ba529c2dc80bf1d62566cbcc89e6923b00dc277875b0b1e2474427964892431a2c41e8ac91d811a2e41e85f908de04c4009815d294e16e405f86950c2247543458e471d823aa4242828509ca592a345c69500260574a5386110dfa49740b48131107a42ac3868537017e010434588a519d634346828d17149e1e8c3c587c7015e02c4b40807b25da33e41e18bf918ee168423e8bb7283a4e7241ec15d158217e4009815d017e529c10786950dc21b8c3088273052a567c8ea8921017e11bc0a98013294e16e410f964b10ea1384426883c924317e4237868b1a6a398470a81050c9920f62378013294e16e470996db1cbd19362fc80bf08de054c0988e47169239822fcc131017e03940718e46894b213c37e801302ba42ac3868537017e)))) (q (q (ReplayFast.packedGroup 6 0x58d43bf86fd02ca46c43de9099247e0e8cb8784550ff512a619282f92c6a0574ad882dd017e035402a80d30efe1a546d68d6114be4cfc8d883a303d6321c5f9432582ba58d473242f982ba02fc06f80d501c201540698dfb1af6391c17c8e611d6a1f0441f42f9b0e238b475a8dc10e0a1df4387877f02ca4cfc1128e95074607ac0ee837b1d7e17f43fc83f50bb22f645e7842d05f1057605f80df01aa038402a80d30efe05746fd8d7b1c8e059c0269871095212c414b9267267e089401f83a3236a0c9420d83c6896302fc070815d01be391cc388e2d1b823984bbd83792c6a3b0425887bf0f6a29c2254c15d017e038406f8e4701aa35ec02a8dfb01a612a2258c0bf01c2037c72398711c5a3704009849d0e1a1bf429a86951cc25dec1bc8c0117ce1a74c489884895361c4716804d02ce370400986950d2e135c254926700f63984bbd829105320de470a8ec1315a1a74600415d81a605742cb44a9802e03320aec013096202fc06f80d51ad6084c7228db302ba059c3be853d0ac61804728861b0bbe16e4254851f1c9912c60ae8167017e035406980132c6a15dc02982131ac2360c2fc977b1ada09b46b48379096246f41488d670d3a2fda258c013007e12c450145f982ce034c009829724ce00fc6b3869d24e115dec1f85772c6a5dec1368a5f0bf219046c18d770d5a35a22fcc26d0efe00fcc44864d0bf25ee44fc8a03074e286a326c77f311200fc71a95971cda0de44f64577ac6a1dfc34a9871307e5dec2bb8641007e296cc448a0513fa565c009849d0d3a5e0c52083791b5d190602696350efa49e43df94c30c02158ca604577aef6004c34a8d611b0635a46b68379140e3004502869d24f20a446b344b18d3a359a0aec0bf01be035402a80d30026127434a8d651bd60134109963530e237a4c53815d24ce00fcc518a5a82bb380c6d686951bde5dec3df83790f6a3012098c51f0b76323a05fc0bf1aa6015469f813102ba566c0f58d3701b6355418fd5b105b9057609881af017e354c0298d3b00aa34fc06980130d2a1a6416e85d31a72264c42f8889096234dc06c8d472c6a35740ae96e92af601cc01f8d431a825bb4159831e82bb356c382815c8963356c02a8d3f0e0a07a40aed2091a9d04c605f8d5305ba1df4009849d017e354c0988d5b2b3617345058d391a76174c08080551a7e016c009849d0e1a1dfc37e92431096215c095815d1a7a067429c8d590fca4a34336901a82bb034c0e28d370ad6033a098c0bf1aa6015469f80d30efa193c16e96a10bf902fe69d80130efa12f42448d39020202fc32785df0c0204c425885771a6e074c2a6815c8aef0154aab8d3e896304c42ef8d3d03922a82098c5df0c9e004c24484bd00aa34fc382877d0efe06bc0ae894f1a6e07a40ee87f90c82270c17c40bf80aa34fc6ad80bf1a6e07ac0988d5501ce351cc388d43096234e469d8013093a1df43bf816502ce62446a4977b141617346a0836b06aa2d9a258c0551a7e034c11241319ab6015469f80bf1a6e07ac06996a8817f34e400984891a76015469f805f01a61274386877d0dfa036c06c8d551a8e58d46ae80bf0262173c29c8d5909621a746a095a52b764e14112928d030606aa258c0130b8212b447b8855248504c6b1a8d5d1a721dfc0b281672b6262446a4836b0f86355c5d78d40817f015469f8013093a1df42e985db1aae059ca25405580be034c00980dd01ae04c405f95cf1a6e58d4c388d5d1a86084c6a984890d5a015469d84b11a7a04240d8864d099215dcada464d8426354c2ef96931ab512c600982131aa61224b738d391ab606f42ef846fa922264a02ac0dd017e04c4ae796351aba035c69b98711a86084c6a986ad08de01349e0805488df004c34a803f14b61a746a0405581ba02fc69e813101ae34dcc388d432b9e58d46ae82131aa61ab402680d300261c14387877f0d2a11bcadd8d410d3a015452d868b242a353c1fa81b518662ac40fe81390ff227646004055817e037409880d71a6e61c46a18d410452004cae796351aba1a7469c81030426354c356848900aa017c01d8695004e01f42588d4f036a005440b8ab1120621a40fe963d099205dc3288d5a8963004cb1a8d5d1a821a7469c877f03f65bbc8d58d5b1a920dac0db835514f111be10781a2817f04c407280d30026127405f89ff2b16021cc388e7f1c5a11bc34c92a91c2a004c24e870d0dfa367caf182b30a6202ca237c0e5017e004c34c8131255238544ff804d007a021c90a80ff093a562c02d888710a239fcacc8d9e817f1a6409886952af6035c05f84b11afa11bc6bb8013026258d46c186992552359c34e86951ad21ab432687bd1a451936b1a87b31b0512c606b80bf08de35dc00981312c6a360c34c92a91ace1a7401e80d30d2a12c46b084a51ad21ab452e92672ef635b41bc8c00896312c400980d7017e11bc6bb8489026258d46c186992552359c34e803d01a6013c0b1926700f635b41458d690d5a0eac47a96d52cb50eae114805f00ba2254444897b04c2584c1d586d88963004c06b80bf08de35dc24481312c6a360c34c92a91ace1a7401e805f01a61c14386853d0af212c4027864d2c9a058c2dc807b095a0a2c4778d6911f258f2326c03d017e1a6409892a901ae359c23784b1180614f46bb80132c6a360c34e870f0efe) (q (ReplayFast.packedGroup 6 0x49543f6862907bd211606b8a20898b035c516410582aa037408291de801f211447f80bd001e13121d9c15506aa0eca52ac48909be12b2528c03501c220a2525c1c1042d291601a80d5103529062b080ca947f0efc1cd4a3d8b4a4ae22fdc5fb0bfe04f4343496d92da153a51ac0170f7a1f0414d9376873b0e849f5839c945f139c2779164943f0bd417990ea94373da47ad82f11f01285638f829f060e0b0a505c38f3041281e0f89026940b478410f4a0382a204aa4ffc57f184927f617282eb045e4c524fdc01700f6499c14c87be93f3005c02792ae93eb036c2a180c093e717c4ab5802f09b1278e1ba95e893ab1e3432291f32e81273e9d2931d2ea1193625b85388c83005c1b495250f024902302c6fb0e160bb200bc017142912c67b6911d05ee4382038c78f00e101ce20093f513e2235c3ac860480e31004bb7406f900e18f2020c1bf03a23fca00bc0171016292a01fc35520e1005e00b8a50807b54ac1208bc6802f28540378073064e00fc00b89cf13aa0104a3f89e3007a1f9437d87f30fe227d4258864d08ae07e40f681a2808301c4037807324e1005e20f80170082005c32049f1854a31e24e1c80d0c79217e84984852205005e20c801680370cfc1d1401793c6006c00b801988aa27b200bc01b13c61f3c038806f0032005c11289f10d2a1d2492f925d2f561c040cc887f2932217cb4189c293e301c403782250032005c4f881992f5527c64f1807100e6217c7e1861b267927be37187be93db1fcc4f5c6fb24b900763c993dc8037278c03992f10036115ca73401b93c601cc03883c70f824bc400d80190692613437189e30f9e006c00e86950e924dbcaad91d909a9278e4f18a5493cf096c55549e3942a201452549cf939e1084bb149e186ae42ea4eec51d223d2766322878d0e4e47cc46949d38a9a51aa4c5c4a70c92262a4a7c7a1129d272e09e83a09387186c3e0498ba7724ac48c2494f8546467a490c047158d2476023932c910f4a448c2404180e201042e895290b9d217e2d380410b9d212634692868c5f1c9c31741cd839a07147ff483f9e9a0724790483d8f02173a2e6c7810b991feeaba862c8ec31d844a3464d88264b7a320c9cd145d17f63948be28bf301fc06a8b6d308115de3c8932489af135c3004535a7f60ffca1a44dd894e4612258c3372fbd12a624392bb28491296307854324f50fce14786bb0dc50c96a1b831fa8f658a218bc2f3062d0be60e5960685bb09b459f842b166509b622284391659084e0d281a705c602ca0aed1ef26de136a098c7a5282102fe391953680230154009849d0efa1dfc34c8011017e36b40cd81a11b8a36142e781151b7217040ae8d6101b204c46d98dc9255236bc8d9869d2bad04c605f80d92c6a36ca05fc011007a015402d805f002612743be80bf0336067c6c48dff0b9e04042e0811d109623e40988deb01b2039c6b28dfb009a084cb73858b1bf23804a3384890bbe274a098c0551be636240088013093a1dfc34c92a91bce0db417c40bf817e004402a8013093a1df43bf8699022a05740988d651b96036450f8deb255258d4c5180d3002200f425280551b12004c24e877d1bfe173c2e08a35253e499c4f541318efa1dfc08a80bf002200f402d80d300261274386869902ce0684b7585cf0c7e04c406c861b0ba609b49549635094a46cc16e8da31bc23a1c70c81c510790b76009849d0efa173c34a8acf251a144c3eb921500a63224029801302021704a7789f31cf60d5c709426d802637447268d8f021207142e0948482631df4386863f002612742e796eb02ce057402d8d5f1afe358c08085c1251a186c28985d329de58345ce40bf802200f4009849d0e1a1df4387877f0d321a5c2e680bf255209b418f8115064a0684b7591b30c7e0fcc0988d7d1abe35fc6b88d670b7e0d5c4f98b7517462ea401984030c8e02a40558af482631dfc00880bf04da0c7c19281a10efa1a6495491b32dd6004c24e85cd01b60b74b1a81311d92368470b8e831d8a1a741ab95ae85bb1df4386863f0026127437e8531251a3ae2098c69900224aa43be8013093a1734ad882dd2c6a04c46d18d8b2b8e369c2dd8cd08263004c24e85bf02623ac473d8e1314c2575a098c10102610c9602a805b002637f46c48d651b9616fc08080db143e04746fd884b2b620b7442b962b1bf10c7e34c92a90efa004c24e85cd00aa1dfc0cd819f1bfa36246f38df306da16fc17cc357174e58d4c51426d802200f4069877d0efe01340ae81150b164d3205fc055017e37ac6fe8d8901b2039c0808d651bf6084c6fc81318bb604c205fc0110efa1dfc0cd811502ba02fc17c8d7d0bb609b217cc5d301b2392c16e85db1c8909b66b58d77063e2f2205fc05f017e03646af8101026235f20aec03d0d321a5c26e413180be004c2df961a817f004c24e8e4b1b1e3214080961a8023004c24e877d017e037c0ae82f92b620b740088e451b66392c2ed85c90026127438686fd0a7204c4726401185f20574ad882dd017e035402a80d30026127434a9635064a00441b8826d096236b46b28dfd1c0637a4c538df906f6176c6fa8cf32b6e58ecadd81a2802361c4008405d9282041a008c32505f258d40ae95b105ba015402d805f00ba034c00984a9096237f46f498a71bf212242ed84c9294a240400896208963) (ReplayFast.packedGroup 6 0x610a6b8c04d1ae1003e06a800e9c432f2c3c194af1b5d12860b491d90941387e27096849c371c3438285728273009c09c80c8816f150c05b9507098d047e0aa8355023d385eb4f84b49c2b052cb1740bd808e1da405e80011035384e07581eb2c2a15acb9d4e1197961e0c2d28dae9c1f08b435c805123a20b2469196629c13542caa54e079b3a2c320e6c1b30399380679b904303723f9a6dec68d065e1f343d197471b7937f61209301258e50a26fdd0cd228a0d547eb4ba39746235a6fac65311a511260148df4887f10fc2244df994ee2a1c53484f5154932ae092904b036206e479f4b97a02640cc8188fa301c6012c26f8b4c95cb32bc5a28aff172e445c65547e18fc21c04b56444988922b926fbc0ed00f537a66f48aaf19e2195467f49a78c2e5a32103c9a7041a081c075807a9beb009c1a44df38482129c8684def80a20a3c03d4131865a04c21efc33307bd08c611882509bd70cbc01ec3ff00792d2e39e873b0e6e2d2a6f4cde92fe22a8a6f4c65b285d221e1ff88869bcf2d642bf8b469bcb0a1c0ac92370771378e2bf8b0092c700744b191849bbf30d44ffc9ff183d37766ee875d0eb241b26eed0550eae41626edc14b07752b5e3ac912a956f07bc0d14ab5a06240dc9508fa288932adc2248ad6887f10fc55a4dd9807600e401a8ef48437086c61d916117fd086eafb821a9baf1b1c27a4d7d8e4a4cea56ec6c51af9221e19784f52a561b1446b88d50f8a4adc45a83a5110d2afe03c861a956b2b7421d8abe887f110c21f8ab49ba7143428780329ba334f41b64dcf8b5a46da6e6c3bd0f7d372e0ce87e29b8f15fcba74dc388a21fd2568c28315a1178636285e08b931e0c2e4849d0025370603a83c6886310c419687cb0b42049c4cb88bd282936f636393fa87df3b8c0dc8ed2831f0d1c0c783ee9b7709a4146828f0f7d36e62539323285127be92f89ee9b6b0a5414d836a9b670cbc4244db1900a207a62ec2212f8601ea622c6110c79310e6228c5d0c8e310a622c6450c9231126d7c493096d36b614b829305c936ae08197549b4b0404af54da18a5612e26cfc0d52bb105460a8860d24ee280a4c0c68f098626020e5c1cb0bf13136b51957102812d0e5a18311060e2cd25a1cc4d06062d0a6cec56d27fe4d3a6cdc03702a6038c40d431b84ee534442180bb0016003418d4d9983da496a060c5470181365e06a9797179d364e22194329b1f1dcc1ec4d8d8d1a0d5c1a797470d49362e14496fe9b0f4654b4c4be397c6211c12e4d858f965b926c0c293078d35ee01a803b0c8613e438e935f1af535f61d287c49af7167cbc94d7786ba4b841634129838e053c1ba81292bce268a6bac2f517c535ce1bc943a941705840f28a0a8b17037c13b929b0f0d153e3d184c30e7e194427d85a123da153a00bc0170b1535c600b92689adb005cc504d6b802e5952358c0170d611be600b86f88443005c1104675802e19d26b4c0172e39065600b81949acf005c89e4d65802e559a6b1c0172f6d358600b97e69abf005c8124d5b802e49b26acc0172d61355e00b92669aab005c9b44d53802e55ca6a8c0172d6d353e00b95889a9b005caa44d49802e54826a3c01726f1350e00b917a9a83005c9e34d3f802e4c2269ec0172481155e00b85569a77005c9874d39802e4bb269bc01724f1264600b89909a6b005c8bc45b5802e16d2693c0172441348e00b92169a3b005c8f84d13802e4852680c017238533de00b91bc8067005c019407b802e01ea4eeccf713ba44a428d912093bb147c4ee4cf79dfe3bf428c8efa99e709dc14190e299c7442c88485431ebd025e04b851099ab1df4bbb801299a309bc925828f0f8933363be877922b9332e3a4826a998b005c92b4129829e04a2162c73d0589103e025840e862f036418b4071865e01c218cc0dd063128e60488a38996f0ce468e445f81da117a647c44130dd075622081d499131c8cbd44c8782b25b0a642c78d30ed0ade37882b698f300b4c434c598f9661d261ec78f277911363c6976884db11341364535854614d2613c3ff295522962bd88a4886710cc6934c0581d64cfa2e2c7910b89245639f891498071c8cc1a4c018e4654d25f9c65524690e0621d8380975f0ffc5d74bed8e464c6a5f3c76526e1046e0a5811a948303bc520468b81da1a2a5f1c0d72d892d3e39c8b4e979f0354c204bc983ba555a5e3c66f26612f160d79100977f1f2cb8c42c58e3e0b124dac78d13691b563e586d4976b1e4c9664baf8f2649fa5d4c7011ccd2e8e3e597a497431c7caa04b9d8f965e1a5bac41b06dd2db621792e696cf1c34b834b4980765972599c71d2f192c9e00b829924f12c16b2392851495046e080811a93cb1aec988440f81ca2e82007c1d3029604042ef800f2b91062600b971f081e06248cb824923e1200e40189e495eb1ff45294acb88321f92563c1b31e612b06400863c9563169430885ca95571bec3808572954306fc0e88ffa953b1704080814b29dd2a067c481b9207129e652c9587143115b6469953924350c9611483248ad315b42b4871494e3035c4268875149529862f793a094bf4a040834a5d939a2a7a52dc1612c32523cc104a2d802e44f49114a21866e553a2aac0b90e7a15542a986f70eba4eba499c2bf0f0d1fb600b967a87bf167c3d08739087e24cc3ba953b1372))) (q (ReplayFast.packedGroup 6 0x20e41c2924310a623344288839029e0a0c72583751e1a1e1c15e90cf062a46ba591c1250019283e3ae8f10870b0c442338786862b392c1dc925f141d04a67ec8fad021204a20e5c283001a0d2c2dc81cb06e20cdc1b58369051206840ce831502aa048c7258e5110a20c4441c878707320e123c3cf0d0f0e418a18accd500a236a47d28a21044238220e5c283001a0954be781cb024a120418a43859dce1e1c7f84315883e0fdc2dc831502aa0d2c0918853119a109472583b90f561e7460c8807070a0a8cbba4ac18c16172a18acda71b523e940af81e53041072e141800d039612042dc81550696048c42988cd2f9e392c1dc8315083e283c92f91af06d60cec1384a0f8f560eb460c431586de46bc92f93ec83973e947ec8e5b1e3e0bd409281a1033a3b847d681cb038f0af498b8fba824b4c5c1b7400d862a049418a8a0f21ca16e47e8924310964a0c1a583011c5e00348a381c72f9e115a0e3c1df03d2417ca6d8f74801b0dec006943b2282071c0ce905e941f12042dc8315141e490c42988cd029e0c04717834b1cc1283e2408a0f1f7a51c418a4a0f862a04960928337073d0036921884b111a0dec178943b04ba071c006905f03363c1c15f80df138d0e6e5608a0e862b0c547e88fa507361204591439b862a3e946d48da7066e39641cd4e538eba3f7a591c15f1f7a36a46d38e5b1e3e0bcc2c58fd903ca051472f813e8b170dcc5914315869616e42c58e53062a3972729c4810b17394cbe7834b0b72399c81090e51cba0bc472d8f7501b22cb421e858b03b6417c0819607293e048272dc15f01d6396a59fd5fb167d399e1808e2f069616e40aa812310a62334730ce61077139964038c7a9cc3201c3d68c7a9cbf0cf4aa74e53860238bc1a585b91ca639742408e4a9cbb39b473791472042057c0f298211cb307945108e089ca70c04717834b0b72109472890e505e20c54a5d8b22862b0c442318315228206840ce8f0720be57640818837109e0482728c4671c970554a7981229c8b011c01b8921103616e442b861b0ba6264a721c61f0c42174c2dc8e41932650e49214e338a2616e4a844e2f9c5e38cc142827721c938ce71790d704f6440a717c279050e0a0c8704e15871e3e0a6ecc7150c6e5d72666d4c514a917d62fa8ccc9b970564ba44a6da76200ca368c6d109e920fe27c97668b17109c536431b85e60c6a1ddd2ff0f7d07361dd81cd107d0eee79a8fe503a64132157c483090a3efa05acc5317d202d41d38b9884cf4bbc04c40b5998230945a3838117d102661578dcb0b16099c0b380b5077615ec3e7925d0fc61bec37e87010e061cbc3f887f302da599c6cc81a1156a01dc03480eb0f5a376420c8aab0132094c4e489571c66179c8ec87bf093653ec6b38235069203fc7178e4113ba3da478c8f251c2a3d8a720c75d294232847b8851b1da938be7a88f65057a3b5a05ac3bb0af61f3c05a82af02ce099c6e5858b24ba1f8c37d86fd0e021c0c55587f10fe605b40d08ab5013227244ab91d91c6601dc3df92ff29f60e4c9a94e13877a4d2a157c7cf0f82497437e87bd0df61fcc0b687e307ee1b147258e451c260eec2bd8ab52cd21eb43c18be7055e27745a08ca1193e445c5c942af8eba0abc63b4e139c862ad407880f71c2637661dd93850b163762709cab500ea01dc3e08e130f5a0f1a709cab50f7a27b41dd87c1312603dc07887cf071a5a0c7208497270a12d46ecca65161d2ad68d8822502ce1f02532c57b0eba277457c49c9ad5a61524e3d85101390eee1dd826702ce1f3c92e87e30df61bf4380872f0fe21fcc0b696671b3208946e5807701f203ac3d68aab04a6162c4e391d912ae5ab434149c782ce089407580f901a606843c096690b9e255c2e989c9138e3f3c7ee8fb91fb63f1c76f8481057a147c57349c7956a271c89490d31e1e41ac7c4914b06aa0af40e28a64956b452488f90651f0a434424081c506aa29d24e3c5c12486212c42888571072264c4e3904f1dd6415415e851f0149271e0e28f671ea6271c76c49c9a06640747d190311dca3fb481c81550a3e58c22c5d25d0df61fc40b3816d044a1fcc37e87e30f9e38bcb3484a084cf5fac029816724ba1f8c37d87010e061cbc3f887f302da17b40d08dcb044a255c709809900ee1eb42e785a91a3a094c26c8267265d0eee3d587cf0f821ef40b2829b1c8a392c4e4805319ee034c07c80eb312649743f18e5107e64d0c37d87010e065fac9b7925f02da282cb348783046e17cc24b84d50a7a372c04c932f00660dc407f8ab51ca6052c72c80471bb20eec7c28f671eb23d4c76c8f87057a13a42c54e59a0d24a848324e539fba3f6c76f8f1d1f56147ca224e51a4ba1f8c39783650ecd392e0d087e293931ef472087c10536059492e87ad0df627241e34e458f821ef414d80f724ba1cbc1944e4393d605b2720c7c10f7a0a6c92e86fb29f538de0e2929e801f1534007416d82da1fc2719c06900ee46748ec85e70bda0e1c24d8d59078d38be3e081671b96497437d87010e5a5fac25d87f10fe65ab497c81ed044a1a0c07c80eb155526fe27384a7137d38b625980329183096c32f84c311811cfe39f95309c5705bc4a19199273245f2714d36f24be389e0fc84569c4b1a54a964cfb9a4647223f6c16501f21fb2460c0b90e8e491467d88c10dee) (q (ReplayFast.packedGroup 6 0x575215dc7ad0129022e9688749011600ca04ac06f138631ea006c301001a025414d82bb0f761904746c41b0b9617442d485ab096a1b8c058922f0e621c2cbd18d489c4f311c3238c6c9187230c4a64a0b835a0db40578e16849f03d412742bb812a282c2d296cf001a389c15d4a0b801a0254a5a85ca9267023c0d14095941624ca045c08b012a0692499ce2712651be64e4868309221be237fc6ff0e2214da741c1e50c0139fe3a6984d280539ee19d8337067a34f40a0802b034a354c0bf8e5e9cef3ecc7d181b91e392cde6f18af892670034be787ad06020da41b78337052a2cdc49986410dc639cc110845713de2e5a739c0252f461c2c917978e9cbf115c72f4933801a0dbc14a8369066e5f3c3d686e31266068c7148b9692670034499836f052a19043718b370c2e0da419d83370f5a02b467b8e6fae262e5a72fc7f32f3a608a6f3cfcf1e0a3dcc5e1901c9b6311ec9814b979b62627259bc00d2e1a0dba574cc7b08062bb2499c7c11265282e3c08e2706d124ce006970d1c4e0dba1dcc1552cda0ee2470cf151f4e06e47cc440d8afe314a1c2cde716810c4e06c8f48857f24847fd8fed02a62e5a15dc5cb0f025c341b6417d82fa2b9c2bf8ae882fb0c1c5a1857f166d050619e8781015634f2006c3010b7200340be82bf1bba05043ac834b141e394c06f81030242214441c95d912660af472f83650eba45520a0c759070a06840be82bf06023774006834b0b72394c08181211096214c94188e102821d748b79155207a1f7423d82bb081905063ae834b0b7205f472982bf06023774081812110a623841c281a122de45543ee847b081a0c4c0a048dfafda4e14059802904990aee0788165057643541498d010aca43cc02694db1f190506027817d070a06848aa834b0b723f7c15f906d0206048442592831d863b040068165060e0aec86a829314162b048ac85ab0b4a0be40a081e31f190afe1c2817d033a066c3ac82be91bb30840ed810b11b90afe1a585b9141e394c3ae82be91bb288409f42bf81be45548b787dd08f60afc20688dd11be213c41c949302410e160be85b90eb242c41a583851ca539ae79e8e6783723fb2732cfdf22e25a9c81e4e6185260db272fc75d21a939760fb984e814b0af40524e5b8b4220fa72cc0451e59394606c80df1da105f60be8e27883619026e8c36315620f3a320d7d10c8136a60a997950245306611b8d1c870b12141c24bcda6c6135424bc4970b9d2cee5868311060e2cea5e1c07f138d2e7e0e081b920812c8e0dc81bf1f4122a60dc81bf205d05f600683011646059407c87ad163206ac5e18d010b3246c40ef81e102fe05f45cf85a5156222a403682931ba122a667b88a9079d2e7e07c859703560c042cc91b103be0784b19816503ba530c1e18cf72dba48bc5cf4bc3963206ac07c81652a3e172c2e887810b5616942cc836d1a02165c29482932ca659c403d804d0046093491882eb03320784b6e4b9f957a1ff45e64b1981f22c642cc95930162173c3c0836d28c20a4c011860a849f59c41274b23801a06b407a8b2302d204942cc878101620db4a308293004601ea591c1ad1633172c2e885a924dd281634c877f049a0daa455c1530f0a2c5a42fc04b173d190657683071671162e66a87d1293a169c4cd818b30b2164c2cb80691a790e160a9812323c24a8a1b1c10b0285072ebf693852df5071e1b487810b96059c2e780f92b2608942cc81ab03c205fc3209139115500363ac800c825306ec78d4125835a564c2e7400d86020034092909301c6217c2dc8fd102a60d2c1d64125890204a40a78283024a106c20f800d069616e40e58fb5038e490a0e5c14f05064a8c43b81cb279104a62408283024a107c1a585b90252055409181c790a6233473283b88253003409282832f9e0d2c7d28fb501c605641b181291f7a071c7d68a051fb2162c1c24a0582b228145e14385870a115a0e3c0e305060d2c2c58fbd01c636a46d382830696071c7ec837330f1071eaa781c686c71e041b181a50b9e564c729436386c63eec20d819f1dc20af45764129801a04a41b54a05919206d4ab1478781ea16622c5c37130f104a61a58128870b038c0d781fb070a3c7a0e3c1f1245504a61418fb501c661fcc3c4125801a0d2c2dc812521263f448a080e302a611e41d6412586d2003409281c7029e42741418781069616e40d685cf0252564c2c580371c96490c1bc885120f243bc20790f28b170a0c7de8fb506f25cc20e3c00d038e069a1d6ca0502450e161798b18838f00340e381ac862b389c3f841cb900e2af20e3c34b0506003484e8125039605542dc812310a623341dc88511c9600dc1b483370f025f3c2e585cf02520c54b0b964f03e21eb43fa81c6862b400481a840f2b2640f2094c0530251072e1b483370f0254947d281cb2516172a0e5cfbd213a07c47ec82f10b1504a60d68129034d071e1d68c7d0ffa306a094c7810112173c2478d58801b0d2c2dc800d02523f4409281a1033a3c1c82f914f01be040c090885110725abc289851d0d6e4532092c369066e0492094c00d02520cdc1b58369045a0a2420d824c825312041a582830396053c2dc97cf001a2c8c20f81a1033a04a40e3924310a623341dc841f1cc9071e7708fad1fc204240e380df08ae06bc0f694691fc504a6094924310a2) (ReplayFast.packedGroup 6 0x20e42c58eaf1632071480940c3803e008c036807700f2161c06181ab178a1e0419e82250b3205fc69e40c380460674208841f07ee007c2c3832100ee009400685b90b325304289923d185e030c75a8094818714f403c8077044a06bc1a580c328d63cdc78c8f6902060204090884b10c605dc3128f6b0cfe2e5a061c53d035e0d2c7748ed31dba3bfc6a28103010a0484425928310c6030c0bb86270c4a0b1478081e70cf607b433f861f23b610fc77c458780f2007c011802519aa00342dc8ea303562f143bd878111ba172c2e78781035609cc03c807700da0d2c11281af03c205fc6ac848f0c02187c1e1836f05220a242c38ec50ecb3f1c7e4851d0ec93b1676187b51eaa3c946b98f5c8f6b214401a80d51d7e1ed2761d243024605548044ebf9096214494188392d3215fc3074eb587861f0a2c3c5871db93abe7b387571ed91ed6809814b0f692c663ab886722652b0678187571df9161e7698f031dfa3b8c06d8ea08b0b161c2c28c8a91bf2c640e3401f804603c40d081cb1d5e5fb446f80b306da007c3c08ac09d5f008c0e580f1004a3aa4755c7bd01293aa60b382251d2208820e5c02301e206840128bc50f02173c0e5892a915722ac06e80e51df922ae77680e1210505064558f4101aa3bb2011c141035a107c6f680229d4f3a9c7558ea89d2b3a547a44eab81c2036c7684ea99dde03547a44ea781ba039406b8ed89d4b43f423491148c9718943254ea3883e37b6012892a8283009401181411b23107c495c09507861efa42fcffb0eae400218acf490eae3d3a0a0c07700da2f140a085568047009466a8023035a069420f8411062a023c04a8b970fa21efca4e835f133639740cc81f50fe91ed6896885f22490c5601181ad083e2f9c18a80950c2e0c8407e81248b172a3c4058aac862b008c0d6841f17ce009466a973f012a0c545cb87d123de1fc43df85930df61c241af94af0a710c561a5800d004a06940d6841f1d46025418a8cd50b163d048438eed1bda3fcc06a807f023621443df883906be59ac25090808b1700949ac8411083e00341a585b9172e162c6e6892b035e397a18ac02526b206b4208841f034a3354006834b1b222e5c748858b0f6a37341af83650f060c5472f4ea382c6042cb278095172e4d64a8b87f49d4313bc4904e9f9ff6074c8574e959542427a747cf731e5e278c7be4e8d837206f47b54e61a20611a488e4e3b9f661d5c7da4de59e5e5a9c7c549d382b205347cf47b59f9a3b747d78fbf01ba0abc3da8de48047008c5f387ad1ce6185c04a4023801a00945f387ad306e33541a585b91cf605a4011819f06be274c6ee8d03012a2e5c6a3810326b20ef43e881210f0621342d588750286092425e87571c76420a4e9c0f5024b3a4403d402397ce39ec0b483a5001a00943d6983719aa0d2c2dc81a70046340c04a8b971a8e4d64a0787d106c652747308125101647bc3fa89d3198e3d048418547211104966a38e61101633bc5fe8125155a049c805847d1fe5049640581af030207e46d48c3920fe10a45ae4023824a03d43c0802300f539ee01287ad0f7e02524e9c9d31b5139ce02680e900f539be7d48fc91f8e3c643348fca9a07514ca278f668d9b1b34681478582a61e1410a4e619a8e0eb470bd0830eae422a1d6c1530759351e7e687571f8d2f9e0128b238f7a0aea094cb2302523c4a5e2ce6106d124ae0a9812323c224aa505cf411fe6074c84449d3ae9a2f124d3c04103724032495c2171157037406b8ed28ecb3f2c76e8f1913a63f1237cd08b1f9a22ac78144bd9f3a3fcc4228f248493422c7e68f6d108a4162011c02328c1009615d84bd270a106ca078025035a1be43dd836f06d20a5412487810dc6173c3b28b272d725374bf58e6e8ecb106c03483271ce51be620d8025035a172c3c08db51d1a1a8e07b94cc804b106c05880ad0bca1eec30b836f06d20a543c0807b0b9e009425a45e58b961d942e844bd85762ac43628cd5001a1be414d83bd078a1eec3d6951f0b9617442cd87790b5216ac24e8143134e614c5cb8e91146a08842b280f91cbe10448cb8d470472385c98b9343298e4dbc361864f097a473438b8a0b1a122ab46778bfd0d46049c3d3895f12561792505c80b151e31945ee812720161f7480a49c38a26183a4d3c2bb15621be41de83c50f76172c2e887812a3e1eb414d8b971d222c74505841106ca397c18a81a5015e2f9a18ac7811c5205fc1378d1d046e1c2c18a87f28df30aec55897cf13860fdc20f8e8f1cf606840ce89a70f020cdc19d85cf172e3a4473f8bcd2e261be4111816d0e124ecca418e9e8df31be4c1149a7938639ec15d8e8f083e5f3c5588cd51b6a266c1b58b971d221f4411089a72e12397a73dc2bb1386107c1fb97cf15622e5c7488e9500ee36d436f8781066e173c73d8e7f2df6069475098230c9e3a6a750c1831d3f2db44058c7318da311c6328c531d3b1e2c5e04e9b9d362db661c8b1318f634245fe8b5d1a220a8c5b64e9b9016260457682a3182926063e3880b188e31d4632898118a53a564e1841f05763a3c7488b972f9e2ac437187491d2a1e0419b833b0b9e556c73d97ea9d2b1b8c3a489ef0fa2185cbe78ab119aa1e0c1b585ab23a2545c361839f1cfe2f321dac85306f20ed2748ca191016294a747c7c10575270e1b783690676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c3c8359039010a271a5ecca8f18f631b460a8c650f1e19540b7862e85c33f4c94f9022859f0b841674bd79f8e41547b38e372025153e5ef8bdb17b2153c5eb4e9d8e025e825c1d0551ece0214737912920aa449480990fd225605546994b7f971e2dfc5c18e9d17093c861c2830d00e53c7e86391550d3a454a63fc5c71d8612d2637c7930d3e56b44af4c6788aa0e7262acc7f18ce31542a78c6e9e3b08dc78b4f1b82c60f2409e861e9e33054c91d4f178066347424d4f15861a0fe4bb94f1389d613948b14f0da34248ec0a98fce9e0f06940d380ad084531ae6358c5a9ddf00947e391251dde4152782c397046a09c2778ca1123c202321a8c3511de23f4c1aa90c69e070d548a54f01834a0b640d34efb9d8604f476e4d2d9df63eca01fcfaf007e41ea1a8cef106a60d447dc4d2b9f8e43f41aa90ba9a4b34ac6968d249df742441aa90729df314e429880af0b2d0c961928fb29ddf012c5a6c153169917e683b8eef213e17e47a44ef582b259fa778d0c31f9e0d5c89d4ecb809601240228f569cc300a47654df7a62a525c6fb48ab91563982775d16b09be45a2774c1bb03723df2773d09104fe41ca72cc04b1cb1050606996930281161e2c38f9b029e3ec2490d07b20e23fcc8408faf04fe24823c2c3712ada0dca10ac2150f0a40741aa900295b3378c56c4375a0f641fc7f98f411f5e0dd40e8929e9dc7012c0239032915322a47ca46f98df244740dd90189dc31ba4b69807926253b7e92196db200522ae07188aa9cc322ac07380df1ddd1be673086f9220642fc1aa8fcc9db700dc01c80351db53b76015975e82fb0c340be4d0793ba420c77690891a0e3d0276bc41903592d0e5a18ae698af5dac8dc8c4b846a0e4c1a44bd597aa06c40db904097ab3fc40de906e80e72f542bf8bd718ae316c5bf8073181d2f5659a8c4f17aa30345be807318953b4e7a78ed320013b5681e81bb22b13b4e0e890a4945f13845174aad91523e321b9c373228640a41bc90e886e72ab480e8373200d2ab61ba837b21c52a8e54b8aad15453b46aef867f29513b2e0168198955b191c5564ec79cee3a7c73d8de503723b160e0903a9d3f3a7c7a445578aae01dc12949e18b56169c9e548dfa2163f1c4f088de9a273f5494f9028822b04546894ec38d2e4b5275fd1730c3d3ad65348311151d2c0e23f8b029243139c49049d7a0f63fcc83a89d71f5d2f9e0238be69ba33cec0dc8fea864b41dc8489049064a41ca23ccdd1227611e487e4eaba0863d04843866921113aa6841909108e6425a751c0e5042e21dc43c882b081e28ba62ec04718b93a3e81981b120cd39ee0718d0295a726745698b8e86270c4c6814b0381c62c0a10ad2431096213442b8875042a039406b8e8e93a7054c4e9412f829a04bc10a4e5582d259da189c0e706250c660de83189c93389c63d4ded9dc6405480796d91e4900966f680249c7708c41288df78d321e0a6f6c4e709de448a1dcc27f06aa0ee26e8c47508fe442a16ac2d5163206b26c8c44903312e2e5c486c71715351601c869d09d6565269ed7eb091e473262ec04b009240125f3c049008a3c8a5e2c883048d2c8e028828b00f52c66169832094e305bc67e49898b4226224f1d08320aa06c4809492b88fa31ea470ce01036212f246fcd031f8e3d9c4d3878491bb5faca7d485f852e480200fc01f11c1213e490884f008a3c82427c0372b991b363e080948d83023c0fa819887ab416488983d52239189e0378aac8bf30bdc2fc460f80fe591a2c3c15502a6052c7fa43ef87de3bb218aca7128dd0b0627384ac8577183c7e34023804638ec18a807f138e217a0e5c04d1bed071e6a388451d5d0596b3880b2804b44b4275911e80473bbc3ab8ef0803f007c0d981b11e25007e7cd81c51e2d0036012801f0836072c0068023038e36b415d400d8396007c20d800d0b9617443c085a9178a0da40b282c129ba12d2160c41b24b657e462e400d8396059c012801f083633540068627109e351c46f81ab1582161c11280d301d639ec1608dd12c72042c46e94ff07221b0472a86cd1889161e0068025109e237c560801f083606ac6a381cb19aa07740ed87b50b0d237e31381cb003e4e140788ea8909f189c0e5876581ee0c9a0e5c01f083606b40e580b10bc9189e00f93851bd9072e00f841b035a02b40129385125639ec0b481248047068446f401f804a2c8c011801f01d601340b3807b0396008c0b3801f01d6009411281dd1b2206aa307d0fd202635cc86e42c5839234ca061cf671eda3a84792401f8046030c00f82bb857603e401285992fda3aaa15dc0f902ce166403d97ed1d21007e5f38023003e0b140d5860f18422ac415d460f801a008c0619853004a007c16281ab15821ed40b38cd5069616e430781af044607840ef8cf70eca0b0431347b581aa03847b346279d86189c4258f251eba3d8442b89e28c4f3b0c75f87b5225a0a1c87e460f801a0094011801f0186614c1628ac102ce335411280d31a8e161e73d82c19d5e0d2c2dc807f0b0e404c885811b138e214416088392176183c1b089dd1c9252ba2c3cb19106e213c921875720310b1601180c330a6007c162841f004a3aaa162c2c50446107c75442c5833a107c012800d15820b1404a8ab11b9a50f2162c41f004a00341a585b91bba351c081812110a2) (q (ReplayFast.packedGroup 6 0x6c43ae8f2e8a0f1d7416844f39c0205960b281b303623c920b2cf41038a3fca04cc16501520264a2c81a5097b03acb50409982ca13ccbfe97c701521f442838c3f2ffa5f1c29e8099097923866819015210e5a247e444bdaffa5f1c2128641034a1e1c00685b91a0612f492e841915565fac47090831f8e278cb44901291c31d5c1248df911c21eec3b38920897b162c70088e1097a07147a04099801a1f4404c81a12d42108c07c83e1295e284c3208eff202a415c7b489dd2889284e724864113af2774422c80b194914563b387be8a0f1dfc3be8ea90b321e1c98680690f7e511c69d44138826384c7c142d19ff63d240e29048844f0f8421140a982ca185c05482d924b60692054c16509e6089cbfe97c70e9a108420a800d0c2e1f4466a8f07034a30fc05482e305a21c5428384570a233a4469c8d670f7e37bc1cf4227affa5f1c3a68421082a003415985b907ee1f440d096a125fa01a406980f901d630fc22b884506e214445ed8bd70f0614542d485ab0f760e346ee8b1b16c209dc2b98d27044e2724186825d111e20d4aec87591e2127267138a9917b22e3a422cc3f01a65ff4be3874d0a7a1f4422b83710a2252bc28a87bb1bba2114724875d1f9240546ed8f68908b37743ae89dd10162a6228ac7bf073e479c74e83f30ae5144603b883d2cd20e4c46e87be89e7059434185a70b9e598c4e444b18f065a0c1c98d670f7e01b4a7d43258b160afe7a88cab158e412a0b2c6170b720fdc0d7984d0b26003419284b1084a07b410081ff08aa114c3f78321084649745e681a50e2e396401284f30d8a1eec3b385871f6e14540b28def04e61b7c28882bf1cf6161459d848513ad161669582ba857f0c4c15f45118642161428845158642164c03b94fb04aa1454320884493af275c7028b2d1bd62c7a4ebc307061a2b0c56f923b1686128c63742bfa14e3ecc77382be908b46b47b38fc7108a415228ac38513fe2fc439e817d132a4b0c90344f39cb20c842c992f11c2e37741398e7b09e512c6c2684b103d61452288c587070a2fc4791817d222e275c6f18ad914363cea279c4f30c823bba279c593070a28bc0be84f289630c943f986fb24ba1c1400686170fa212c410185112a1912c63f986fb24ba497cc2685930b720fdc0f38423280e0ab46dd8a13070a2fc425886c51e46445c6f18ad915ce286e9628afa94270c84320837b97ae404c88a837b21b912c6190838502fa1d5c2584515a9520692288d40708450c960068677309a1f44be28f99064a07b422a87ef034a02a417182d119aa1c5428885a91d85122e1c289ff054a122a279cb4d1a8d0c96c2686170fe61bec3858325009a52a428a4325b09a497c26d87f30e0a1c2c37d84212f8a0acc0068593035e185c3d583f70fa2180c7cd92bd040601ec4fd950b04e6050c1b883bf0f7e1b146f782951d9628fc65487810b9e12747ca8af1064a284c62a8a7d1cf63c343c98d2b00c61a7c7028965143613cc7138c6a9f2b32a41c289ff1f2a2fc47918c6f085239227cdc4210c2e068474885149f331084be2800d04463c1a7b1c6df00f5287e1c28a1b943e286c7b191189c8f542c6b38142914b563445287591c8d145603d89fb1a9e0ba414a87be816b15fc05a43c7878e2f2c1d1448b870a27fc5f88f23302e1f3438c88d718de5014273851509164d427cac38517e2287c50d8f631bf5385e8588e1686374d4c18d4f5396ce15ca7a5cffd03a23d2a799c53b09fe12dc247856e973f2e7c7a98f329b4b3f3480c91131b4a440a18dd31706d5053e81c914b21e23e240a7831a9f173da477f91212d2e44c27c3c1f12c713d867e48f6120293e1604480b28563115c158834130910c5682a8fc71ece0c548954f8388ae483419b97089efb529c7b24f758a7600ac25b4f7386a22e1a752c18d2fed2bc6aa18af11d493dc65718bde9ed71b0cb89823523713d9637e870d0a613c5e233907c9c5b1bf438685389a47348c7168f16971333545c44a6d87da063c5364f6385ee437a08ac77f0efa04527b0d0ff1ae6437a7aecc4718f6192462f4f5b80d6186a1b7c36906de1dfc1674a9b952e15fc54d431b86f20c6a79dcf3b0b06314a7abc1ad03563d560b381e1044939660238e589e273a8c78982ee9ea706f47cb4e2f9c5e31744154f5199563fba7a7c16306c53d36b28976b09aa00c41344f45845a332a79dca1324753cde16d92da879b05a41e64c3f82c630fa77ec2990395287e50f8a1a9d53566c70d4d4989fe5ca2549ca930d8e2a4223cc4791d512e5621d8bdc867b53042cb859329a601a439882e5172a0bac29c822f295e12cc98a833d1a9100963e8845508a631fa007c02522563f1c7b38efd224a003c8094f3580524c52176c6fd0e1e0bb2796d40f292e479c1cf4f23997e15fc64f4c818dfa1c3c1754c3f8fa25a325cac701274d274e37d95dc8b0f274c2c342cd859a4e325c4d4af0a752dfea11861e95e311fc236914295071cc429b40d18126034253ecb8916fe2df229acb91183a2bc429a8c80886710cc53e842d15052bf6b39967103312bbe4ce980d18f52b1657e8b7d158a10245ca4ae3933a2bbc61f8ae328fe306a57ecf2318f6101457e4f23880e102c5734e379a4e15ca170d0231eee45440e882e095df26741fc83ff15dd2f7e85c90f706aa3f025edcf891fba) (ReplayFast.packedGroup 6 0x44540e8901286533a8c1778f131dd50abe24985b6807f00fc3ae8d2c8157120c470402b8a761cb42808536803f00ac0558abf233a0abcb26859712ae6134bfe8563187e14b492e959301620ca42c5801f09e60afc49095150b820c4462f43238a064e6a157c0ab233a2afc19382af2d4200ac9778c3f1da20c8a18dc3e10f050abe05596cd055d0aee23e8ae317150abe01580ab25de30fc76889570cee19fc0d7864f15321fbc0ff845508a602c48ce8abf064e0c4c30c8ddb0a22069c1a583f70c820c6c15d8d730ea60aba18dc26f237e0c6a6edc7bf0c3130fe0558c3e855f374424182af2aca41426e8cc7b18a631b42268c5e9ae73fcc83d90751ae63eba18dc31b0d8530fe4ab81a4844f4bbc31340ab805608c4055802b247a5f1c11380af01620034341874d25de1f4455a8c3f034e108c66a83e3296d30fe1138ed1005648f40558683044e02bc55a861709fe1d349778ea90ae630fc02989fb13c5089e006802b247a02ac34192ef0fa2089cbe34d3b9642375c5aa422789fe06940d596a10b224db41138b88828305040718e5096db3f743ae8fc88a23376c0d340ab805602ac11843d5ae7a1fca1bdc73105d508c6977809483db603498141a9982a31d46398aed1bae2e1a055c67f0056003469d81a90c2e4bbc2dc87d1034e06ac66a816d03ce07ac0f680ab0162303437d87090e9250b477c94af096608c41bd87bb1bde0e841ea8d0286f7165c3df8d0106f614441eac80b16d90dee3208c1506f61d5c1ea41a9815e088c0d44d3b8c2e19fc69d859725de33546e881ed08a6376e0d280b1084537463e887f30df61c24a638531053a068476894af09664af472382029a7702bc11181a49a571cc415382e89a4f1becbc443139cf60c4a092c2950249340e3208f71170d338ea6387f2995744a40a780d91f110b461688cab0366399a655cf3d03623cba440d029200e3e8c797900305ee054c06b888098e309e4873440d881a311a191c32313c50886939861a805708844ab802b034d2a9e553863c98d712144704c638eba31ec5ee930515da102c5c34c578f7e5a0c9784221844200ac627c7e3012908860158221034d312623e8c4388ee41ea110c02b04425a8407881aa844300ac11081ed034d3036079920100da27ea495ce172cae3c7c3ee892a97b7164c4ff838517e2392418683f9220e338c28c8c8a84431fccc26925f005650b40d386170fc6193c11181e7044227ec03683268443088c7488221181a1efc6f7829507422f6a606c3bf05262f6eb5f8e9a974727fc1c28bf11e2a39225bfcac10eba41ac81c81c51f112b067b49015038a415a0a7c14f2251283ea3389e3864a162a0e3cac10eb2283a015c02b16fe00ac0e386188da3278c85641c7974600ac12485b924ba1bec5ed87f31dc2071c212861f02c64974397800d034a1064a2c83250c7a2a945348a770da22a1a0e3c1af0402071a5edd4d502da5a82124d3910c3d071e6ee8e1704921d640e342499c2e39ec6ee8249090a3bc47294bd79a8e1d647294ba3805602525c7d25d0e5e0c825a6cb7d1892303427a8ae69687310c6318c4f0c8631c259dceb90f052cde6398b8715da2cb627a8c1495ef1d744ee4a1ba51a284e50d8a1295e70e145f88f2313fe02d43468deb054a265457b8ba315e5275e2c9830d13ad278e3ae908692433d1c6e881b303623caa192c4f3165a0c92470ce1721061eec24090908a0f1d5c24185070b82351c3dd8fbe8a0f448c3dd90fa864b141c4908e6a82cb385c6ee81b315f502666ee81b31d5d00ae04c8abf233a0c9c04c8abf233a166447081652ffa5f1c3a6832504ce4974210841f083206941918701042651642b9802b004e13642db8c570d8a278a58dc6412105278e212864109e637e2192c09902ca5ff49468abf233a16644f188e12f8e5a840d295df0fa254741924a1b8eba286a56cc7830f7e0d7c9784a85861a0bea4f1c6950dc62292191d62702c659ca0b2c8e10132467455f8a2f02ca3c041914165813223843418a2f248e164c55f8ad924ba30fc37d87010e2e1cbc25d87f30c7e10942d984d516363b8c0d2841f0832519c1298b370d8a1eec59d8e7b13c6121454281651d1e374482e904f09be372a542ca751522299c6f58a8493c7278c6fc4b3ba1060b4475a4b37a4ba1cbc70b8ddd25e239ec1b886412c3e404a58dd25d0e5e1c5c791841f08322fc44ff8deb166d2b6604c88e10d0628bc923859315b21eec61f81a528ce2cec58d8b43090a3d741924b4393c6162a59dca9b165b1d742794b1ba10642b484884811eb92b6604c88e1145e164c70b8ddd034a519c56c8afb0366162a57dcf670eb23e3256cd4670d06491c2c98a9b187e05964908164945f4674b5048e181322afc8ce8327145e238476881a4958f0e144ff8bf11e4605f46138b3691c328bc04c984d0cee06bc54c81ff08aa114c212919d034a2b1c3dd861b11c24e140599577005600a426a971291c310942c983f7251a23843ae90391f123f74856906b2296042406c8485029e5b0498b835521a523862c988e121fe44a4843848313fe31ec5ee89af18c92b1e55f8f4d1586107c9784ac38b264a34509838514363c8420d817c9533080c51fc1630c3528be04c895694371d5c8994a13a2521d648b740a9a1a63c0c7ee409981520c8404c49218366))) (q (ReplayFast.packedGroup 6 0x343dd964f0b0e1fbc21285b9016a1b1466a81ad293a0fdc1df86350ce6266c2e78bcd0656312c3618c5d18fe53ec97f92a706e209cc14a934d11562d2c76d848b07aa02ac36788e10f0b121424190fc815722ac2c387ab1bce02ac53443d59156161c3d582b3270a379c2c580ab9cee3b7c42988cd01560eda1dfc215035a0fdc011801f0fa23354a4e8073076a00343f784250c2e02d43dd86c52c9e193c30186830d820efc76e975d0dbe2aac25a8afd07e620f42e780fd073e166c16d83d51bf11b3e5c38b2d18e50f5659b83d50d9e2ddc5c9932717611b3e2a785f909ea4b3c5e845f999ea4c9c618454f993e13d460f43d5961a1a3456d8ae116122b343c993a8876b0f940d6421580e602d43e8821506462e24541801f07d2008c3e88cd5293a185c6cc82670b721eec3d5964f1eaa01dc0ce800d1896525c1cec64105c33dc45698fc121ee2f7c80590d9217209fcb6d81550769085601182150dbe007c3e8807319aa52743f7800d05c218d44cd818d0b9e312c46e42e1803e06740118617042a1b7c968807b01d6034c0398cd51b32099c3f780b50f76593c3e8868305c239fcbae8f2d05ca1cca170c00d19aa16e43dd87d107d21144a5782e123ce0b941ce82e515ee2b141ea42e185c20acc2a78de70bf211dc3678f891e1e40e45e18fdc8d9f1f7463d45f99e123f4c8118bc31eed153e57b83c70eba124e7e490151dfe2f0c7b443d5878e1d7488743c7908a39221dfc3bf0d0508560118215003d0efe76e975d09b22aaa170c2e1073b0dcc32089dd21fa3f1c1a98b9287132a8c0a743738c82442a170caf7158a19049828be480e702d401187bb003e1f44be387f319c618d437d87050f064974a4e801f2c9e0b54339925f042a3a9403942d5a4be625c1ce4073a67206b41fb8ea70b7201cc00684230f0a0acc53f8de71d2a120c5ee4073801a01ca10ad2ff1ea905f61c282bb15de05f488241d186e62bc42a7412983220d1401940b5803e07e43f986fb03c207dc753925f0cee19fc0d780230f76593ca63925d016a2afc8ce928d073a09bc1938128816b007c0fc87f30df64974a6380230e1607840fb8ea70f76593c2c3925f0cee19fc0d785b90c2e06040e8829906420e7413782b3001a06b41fb8b1900e60dcc6f385f91a2611ac10a8e491fb901ce1c280b50576211403942bb93fe0e142148b9483a303f40068f57084604941744129943e053a061c4471181008e11087bf003e008c044849303a21f4466a80c3033e0e244f085368187007c3e88cd5293a1efc30b82bb25de16e4011808909260744b2797c70fe60f5431a86fb0e16577c69e8e21181a385c189819f05ce3a4469182d50b1609cc0948641134e030a15dc2210f7e007c2498023033e02240e887d119aa527415d8389033200344f0899b0b9e5a0c17043898fa21efc1f4845107d61e0c00692f100da0a4c1468c188577007c3e88cd5293a124c011819f0fc61efc0e8964f2f8e18d4339899b0b9e3a940068e9105760efc170d4eb06910aee00686170fe63034aef8cd524be1efc3e882d525e201ec66583711c2e1f8c1d285b9015a0f1c2c58ac705c22ab432082ba8047074400f87d10046338c1c48abf035a14ec7be897912410e2600f84930046338c19181d10fa24bbc5c48a830f7e0fa40d6835f0845008e36783890046007c4408635157e3d6c3e887f712431efc46fd68315b12206011801f07ca0e248ce8abf0fde124c3e886830f7e2d9c0b48cf70ae62dcc36088a529390e261c486cf83a206b21c4c7bf0046124c00f87d107ca3354a4e83890c6a14deb41845687131efc3f786830d822d9c76e857316c213641c68e28804707440d6802304410b563df878302d253e2011c7bf003e124cbe386350b9e12743f98705133616e40e8867326723a9c37d925d0e16593c1fb83e706be108c15980231d22353c03b80fd25e20b541c48ca90b1614dc5568ee9110114de1c289ff1e462fc43ab844118dd124e249867f003e07e492f84db0fe607dc33b81af03a2593c3e8853703024bbc0cf80b12e7a0c844bc83131c2e284c3208d47006e054c10b887510ee213446f8abf0c362b3c0b4839d1b4a09bc3678e2e91bf16e40068e3b0aaf5a246d48ae3201514de249801f03f2338a249c01f092607e43f986fb0cee07442ab8abf240214da2abc1f90fe61bec92e870b03ee19dc33f964f0fa2185c3df8c0d1c2e284c0c0800d033e2e8c46f89210aae24aa490c0ad05ce340414983c691bf16e43828e2118fe5afc1b8864105c211f446f4493803e07e43f986fb0cee124c55f919d064e14de92e8a1a89271efc30b801f03f21fcc38586fb03ee19dc33f81af03a249740c0800d035a0fdc2dc8ea724be007cb27816b0c9e180c21182b30046124c58c897106e214dc689847114fa315472490d322de40e47ee823f0da60534722453799522d2c1c289ff1e462fc4152868d065e2604ae28cfd09f6331a249c0fd1d22353a0e8c01f03360744671853712ad074600f81d1092614de00f81e1033a059c6cc88a50fde1f4400687bf1eaa12f403b8c5725e216a431a9409071a2d847a9868283a3007c0e88493a33a3d520e8c01f03c25f1c339949b0fe61c2c37d863504ce593c3e885b90b9e1efc1d2945b1d4a0674006819b05d631fc1b8858b158e2bec170899d157a) (q (ReplayFast.packedGroup 6 0x7a045c01f0046022c10a81410b223d540d64141a4c206b2045c17d084a022c01187bf00e65ed41d285b9003e5b9c2bd964f02d6193c3e883f707ca06740a0800d08463354977925d0b32164c38b80772cd214f4339855d1242094c97884a12ca2166c76d837103da0954320826f05624e0415188d723322274453896111ca2e8424382111a762d5a108c2110e7a48148fa875f037208a4b119010856330cc6188b7731362cc2137cae115f22aec0948b0a84ab0954b0186ce84ab2ae45738adf02522baa0f6c64114d237b494f8a77150e2ebc552417d8116008c3df8617003e1f44be387f30c6a19cc38287830b26165ca608d2729f201a42598d528117008c3df8617003e1f4433f81f90b26165ca60925f0fe601a4b7a8705293a022ca7c817f1a45022e38284a11a4d01ce0398023011602d607d8299064d022e00f802300e61eec3e880b50c6a19cc31b85cf0b2653049308cd50a5212cca4e89ef067a1b8c3f782cd1a56022a05ac01f004601cc3dd80ad0fa21a0cbe3874d0aba02d41728c81052a05f4228931729f505f6a4e8199001a3cd205ac023003e01cc3dd80ad0d061d34be3864f0fa20fdc1f28edd19aa00349c2975d0e6253842e7858b0b365f1c212817d188e2f645c340ad8cfe07e4a6089ee80e71efc011807301f660fa039ccd5003e008c3df964f00e602b43e880b505ca36b40f689790c6a1a0c6a48215ad4a16620f6c7bf2cde315a05ac01f00461efcb278073015a1f4405a86350ce6530449040b58046007c3df964f00e602b41f283f70fa21fbc212864f1dba5d7400693850e6212d42e7859b016a162c0bec80b194a30e467e812916b902d62c58c15016a2c7c5be8b8502530a9441f40b597b2311a056c7d12f8e1fcc31a86730df61c2c3828783297a2f2c17440738f7e19fc0fc8593297a53043f9873113a61c2c1748f4506ca2f2c1d192f0804701cc056919d003e02d47c292ef033e04a401187d10c3655e44ab8abf0f7645cc4f782150c6a06343c18457066e07b49b38d02816b04a4039801f00461f44056861b2af252744ab8abf0f76593c0b580b50fde067c05882150c6a19cc31b818d0f06519c167836f0656312ca118be727de10942c386c508ae0dc425d8fb72aee1a9c0be847906a23d745c0916682fb32a41898a9b13fe2fc4791817d070a1e4c273873d23ee235c95b88a70d4208ec11f881b111a09848fa83b4842b1fbc3e8949d01121a0c0cc83e9077e3b443c19311093215ca05ac7bb13dd02b63e8801f004601cc09480b5033e1fbc056819b01121eecb278cd50fc6527410a819913c218dc2e7825505625d0a12accd50e660ac438a42158046007c3e88cd500e604a405a819f0fc61fbc0568617033602243dd964f07d211441f5938f1da230344cd87830d06085419180af0ae61d9c6f780531831085610a955f03a21d740f68e49170e43fc8648fc8842b085423c86411c9244a210ac1ed18c502d6056801f00e604a430b85b900461eec3d5964f0fa25f1c3f982d50c6a19cc37d87050f064974a4e8c0d033e3a940068e3b069208d41ce40ad80e6185c6068023003e1f4466a8073016a067c9f787ef084a066c3dd86c502d602b431a86730c6e266c2e7836f059e0fa424e80b103a20cac654817c83a311e47b9417d870a27fc5f88f2323ee1e4cc0440ad8046007c3e88cd5293a01cc09480b5033e4fbc3f7861701121a0c0cc80ad07d24d340be93110dbe33da0bec573024a52e205ac6170f7602d2094c0230f76007c0fc8129157e27ba094c01f00461eec03981f903c21fcc38286fb2c9e0b5492f86770cfe1f4430b8c0d042a067c3f2817d04aa007cb2780230f7601cc33f81f903c219dc92f82d50c2e303410a87f3033e1bec3f2817d0fe61bec3f285b90fa21c14a4e80890f5620f425989ef00da0a3c14a81291ab20e720bec0890c0602cc0c0800d00ee05f413781d084ab52bcb9e42158c2e007c0fc80230f7601cc05acc0d0fe6067cb5f829513dd02ae31a973880e7008c00f87d100e6186cabc87bb12ae2afc05a816b042a18d431b8783065627bc21287ef07d202ac9778533150653ec12a8393035a0fdc2c583f3182a0f6446a928917ba2ee463240ab80e6255c0d6801f00461f44039861b2af2085431a87832c9e1eec05a8abf233a255c4f783e90ce64cac31b86c507ee12ec05591730826124e20f864113ba2e4c5a08c9f222e2be2209c4232a5e162c1da83f3901630e466f8d0919de2c4c5fe868d0f22609a1dacf5d0da2103454040ab8fde1f44166938505661f44a4e841b19520fdc1f484252656312c5f383270156202c61c8ca519be34245dd8b5d094e31ba055c5871eba02ac5b691672296434c1aa8b80842b007c0398957016a5f1c10a853b076a0fbe76e84b6877f1f44a4e83e908a21e0c16fd7230b6d085605a97c7084a1a0c3a68023003e1f44039861b2af252744ab87bb0d8a593c1da8edd16ce5d7436093cb096e15cc1f9821522e61ccc20982df077e2c6c3c28425169a0f5632089dc877f2bdc1c4c54f17250b7e5328b1b0f0a2bb210acbe71d4e161c159938505b60b7c5ba928d0da202ac540838881573a9c57b8a970eba124c89083ef217a327c5c9823f137d01ce10a8073016a007c00683b501560c8c9778a83084606b2055c7d1003e008c0398215076a) (ReplayFast.packedGroup 6 0xdba0e8c01f23de06540128227032a53542ca808b004a519c00f936f032a050418986190dce2a6c2dc8e17154e39920cac08b003e47bca69801f0fe21bec8f7808b295205040ae832506de067c3dd87e5032a0ac43ae86411d8e02c42dc83b482bb007c01287f10df649742c54141804a022c07896a0804b0094118802501165e9c00f808b23de534c00f87f102ba022c8f794a9040a1f440e886fb0fea114c012936f2e7a497405780b1033e19040a087bb0f5616e430b85c7001a37bc71d82e083a32f5c0ae8e17003e022c8f794a9062608143f887050df61fd42298025035e1f44b9e925d044216e4a5787bf033e2f2c058800d0c82155a0aec9570116066ca61801f011607441068453004a4bbc2dc80f102ce06bc3e887e70f5647bc3f8815d0df61c24606859703423be4058800d0b8e38ec13587bb1bde0e72135ca1317ae377432083491d5e4494809912b010a0cf2012c08b004a6134a544025803e022c012826b233a08147c28183270a0b3400f936f157e16643718a1a84d7255c012c01f011600948f794a8829f36c41354025804a007c0a78205011653547c2819f27de02520e8c1e92c6652a20a7c025011606846274025803e1fc438287d123de022ca548373040a527404486170fea3034a6983130e121c2c37d936f09b6114c212984b035e497492c819f001a00943dd81ed08f2074498b8e49029d00963df92f1004a492c149806d107a3c721b9c617003e022c3fa8c0d26de47bc26d94d308a61094a5487f1035e1f9c13381df03420034b3c83730f763a440f6856517060a54b5f864086e7007c3f8936f23de136c3fa845330961efc9788a13004a0a4c5ed96bf15de0dca1a8c74d276501be03786271a4a0d421b7c2b10eb20d465cf90b686931d5c3ae91350cd23db219ec14b1a650ba606f87b48117007c3f886fb24ba022c04a42d58f760f0c6d78ad885a336bc512424b8c8230945a38cc113e22fa2045c08b0f76092a045c7bf0116007c9b78140859f150470f42b18562282a166d4230c350ac6746974b202d09ae624930284a70a54371424b81160882124c1b703663e5a10ac593143507360e682d10eae2f52092d2c32885022e00f87f123de022c09282150359049600f936f0fea47bc3f8808b0fa204949d9966907750856a6380f92765049638294af1a4d022e006808a804727fc1c2802307b6103446b880b114e25bc5fe93951a21022e125801f0fe21bec04587f51f0e049492e91ef0e0a1f44a4e8709035a164c99c8ea70b7210941f2842324b20664159807d0b1607b474f8e77042a37944e38ec483db1d4c0f682490afe202c663424b803e1fc4384808b0fea3e1c0929259033a1bec92e91ef2672164c30b85b90e164dbc26d87ab2d42496c03b82eb04a63b74730826b0496190417083a50f7612d4563800e84a7007c3f8870b0df60bac384925923de1fd42c9870526de1f446e183e925e252bc362858b0c822774129826f9016311a092c08b003e1fd40ef984b0c2e4dbc0d6812512e24a9c3df4125803e1fd43f886fb24ba114c21191ef0b26022c0ef81f53096185c38582e901fa0494158408b801a185c00f87f504de173c2d59517107a1fc437d925d2cf247bc2c9936f059a06940d596a1097a03dc1fb82cf07761eec5098ddd1392275c04542cf8fe21bec92e91ef0b264d042c5864113ba0f1c56042cd8c2e007c3fa87f10df64974385984b08a606940d5822308460ac474889fb2b4e01ea158c7bf25e201b46a7426f801a007c3f887050fa252bc2e386fb24ba59e438587f504de06940d596a101ee0f842118e5f00ee0ba41a095a918ad09be00f80250fe909567fb907c84a7323464b8c9b122a32b2124ce4918f6305459c8071170d07b64228e4918f6305459a807116f9008e4ff82a50709007e011801f03da067c62742159dca06e476c41ed83da008c11840ad842a02b20f6c1ed0046092400f861929aa16e412993851eaa3afc4558ee11c2e27b42128bd70c7a203463983ad20563052129c023012908563ae87591da902b605689a71d5d08468ab8aa11f1107b600f802303da06b420c809483db53547aa4195a606065423d8c42832b120c23e8f6e82fb3b343ab8eb8815b3b4c3ab8e94807f161c368803f214e42047d785c1109d01ce57b8c6b13b9008e00f87d1004601cca69984d0e9a19cc3f9817d02d2186c66a80ac82fb007c039802329a66134339874d0fe61f443df80ad0d2a33540a0cabf0dc502b63c3852d296e0facbae4073804601cc8ce85970e9a1fcc339984d0b32186c00f87d1015a115cac292ef0c3605a455f82110f7e5274bae80ab0e621b8c7128422815b1fcc1f2821081172d745a98647168101ce04580730046007c3e880ad02821fbc0be86350ce6173c2c98597298233545e6852900d253ec0ca91751bb105f601180ad0d06157429e801f011605043f784250d8a01cc2dc96e72c9e05ac32787d1064205f413392ef0b3201dc98694fb1dae115c76e800d0fc60dc41c984b507ee1e0c2cd81ed04de08541298b39166254f45904253a22e0a7c5c98b77107e2ec210ac26f0bf2327a0bec0ad0d06008c039817d001a108c108d6a51ead05f6039801f0046022c05681410fde1f441f283eb0ab2335438a87330b223d5a0a0d25f2f8e19cc97f8596815b022c3dd8023015a)))) (q (q (ReplayFast.packedGroup 6 0x54c0c18181001e4ab41038a1b06ea14ec37f8d3904060b5421142079d961eec50983a5060e4974977841f270a2aac56395530c82437488f90bb13ba44b4a2a85c11a89003e0c0818300461eec0fc81f1001e286c241853a801f008c3dd83a5060e4974977841f270a1bec38098450aea11645638d3900a6003a00bc0170f0e1494a699295033e19ec06282050bd617c41dd84da802f008c0b48621040e0d4412581a50302060c01181690c42081c3dd8425172e3a443e8984b26de6134c228017158653046938daf1241092e33e802302d218841038b96842b164c104d295172d081e3dd87cf063a497497786fb0e0216642c980770cf615e42f488df255900fe04a92ef0a3d008e0118611012a0854011c023007e0252011c2070342185401f820700462dac0d785d304121f9c3e8867d2fd2612c9b7984d308a114ca54980529a61bec3848705062617ac2f8824b0da21e0c7828b6d0562054c10b887310f2254c457866b078e1904242875d19e60acc7c4831721e1092ea69804f06260fdc94683950c8214c405785111cde01ec1a582d106d609cc7828ecb04963aac841424b806e054c12582ef0b060c52104cb97007f00fc053c9eb308900fe1f382070342081c977851f0046031401f82050bd6092427a403f8046081c97787870a3e0314212831304121efc362925d05c61c0437d84bb0c2a0c743e781af0ba60fdc2f385ed0bde476424d85871cb20cac1f0841f1c762d3c22c837109620e4c053967104e6122c32083f3007d122e655875d09410fce7db87ab0c820fcc2c285070915147e210945889b707ec12485790e0a1e0a250d0ff1f9242f41aa8f6089230b34622447b89423aea1ead845172d0eee38387110af109261f08248875b19f45cb4373a94e38b2103c2070c22025410382158c22497437d98450775082633d85710be20812103c207252a0f9c10382090cf60eb494a84bb172e0fdc1ea925c840f081c10a8023034a07a41a84207842a008c10381a503d25fa41f3420784120c1c29d821500462dac0d783f70c2a49743df87170e5e06940f481eb03c603ac1038def052a1b7c20f841907420dcc3208584842b11ec04a847b0412008c5b581af0c2a124410a928d034a088c6f78b970cfa5fa40f2848319561d747c5449188f6082401194c7034a05b45cb447b804606940b38621004608240d283070a760fdc92e826707ab1efc39786c5083e0f52104c0230412069494a80f908f61662104d261034902a60548208890712dcab485af0c01080e101936c86eb28cc5298645146d08267ee89c52071080e24884b6818b080c2f782088047067c01181ef03ee03141ba92ef09b658da062c02303ea0fdc29480c506ea5fa4241851e8a53008c0fa97e907ee59f41ba851f860e0f9c9c287ad0a765fa43df86c507ab0f54284cae5100a311a1bac02303ea0d46bf48b968047008c30883510ce23f0c9b9839a86a3067c011835125de497437d870109b60dd433d857886eb06741ba44db8b4a5fac2e7437580460d44977859301fa4bbc2d285cf096a497439786fb0f9e184400681811df60dd43f883bb859a18f21bac4b50062094430886130b7219f40fc8c7f0c7a0e84320880d100260646f786f906e90d46011802b8c220252011c19f087e00ac33e87f10df65fa40f883e503be10947e1984d26de612c0b581af07ee185492e83510b26085494680fd1bde008c65543518cfa1fc49b783bb06a100ae0c1802a89074bbc2cc402b80560f9e31e8803225d065677f90151f9206547b4402b805619ec5cb820b8f7e497497786fb0e0215d42bc859909a64bfa0e8d28f18f506566c38992820b32943fe8ca6805718542418195009e076c0f8813d25d2067c0d783f701fa01ec5cb87bf24ba00ac39783e70dbe0a5438b841f06e62bc458d81d1020906560ce819f09b6082c1f284830c2a1eac0d785d301fa2e5c3df925d00560c1c39786c51bde1becb9b8459241a0dc41cf87810c0233dc13986410626341c4ee819507e5136e2418615035e179c2f681f9033e136a27ac7cf24ba1bf43c144db87ee03f45cb87bf24ba00ac3978def0df61bf438b83a10d865cdc20986410f5a0dcc2c244a18eba393a241c59308f74bbc5cb4479877e2d4222dc57108b64b62007c641001d04167ea8e931d2e3c2c8a181052195116e38687050ae910fe31e89cd101a317a209c7d527a10f9e3ea83e71ada1e0a1f9c12f1dea40221e3cf690a9a449a1dfcb530c8a2d721d6d4c71e650e766a492ef08450e569c280b125190dce15d8af286df457c3ac911886932bd452c433da26a2b5c8b84307805612ea170c6850d121424b5642cd901a4fb2158d1310eba45b2135c437085a2cba124c209040a0e5422c42318c4a31b44028cfe844f4c5ca918270841b0fa422d41d1967e10fcafd83072c0614d20e6cdd32d59065660f8af9194e327c5c9842d09e9059601b88d082bb1c6438f8b0c828303bc9a64099a102147c776408b86de162a012ce171bba059404c875b0491007e0128163003e1f443fa87f12a2e1c14a85406f85b20c82012c01f23de05040e8801f26de022c3708025032a4794977806e811705740e8808b032a0504012801f23de007c9b791e52d361b9c0e6819f0fc601ba0e8c08b032a508c6064195803e022c0ca814103a200949b786e72bbe) (q (ReplayFast.packedGroup 6 0x179c04540b38b160dbc059875900823da2059c8a91da502be00780170fa2026401187bb02ee022c3e88099252a1eec30883f70c9e179c49084790b1602bcc0a843508823052057c30d0eaa3742056c023172d026630a983b07166082011c0170f76184400787cf25de0c7492e87010976008c2d6866d1f8618e4bc0863f0b2629e452d85ed1796067ca4e819d17ae126c76d818b0066385c45580af0cea08d40a9807704e6083462e932b015a0ca2011c611002e4bbc25d925d0e021bec18e87cf0f76003c04c80b30342147c0cf802514b6179c2f691d909361af4555835f0046106410187f28167005c3dd809924ba1bec18e87cf001e02cc0bc84190fe21fcc2f385368167026492e87010df6003c05984bd155617b42ba40b3a4ba1c0437d831d0f9e003c059856f03ba15d2059d25d063a1f3c2f385ed155606640d240998c22005c97784bb24ba1cbc38086fb063a1f3c3dd8615001e174c1fb95270b2616643c3853d252a4ff403b80d301de02cc3c1892115b20d7c1b894010716031404c8a93018f201455740b38bce17a4a8940af8cea2b62011c68709ad005e00b819f018e003c00b81a1016618440bd80af00464a34368820928ce162c15881b703823cfa011c0af018e003c00b81a1016618543e7831d24ba147c37d82e30fe2044419285eb032a547401f864100450446063925d0df61fc400b80af0a3e082c30884bb05c61efc059800f0342107c20c876708ba04ba057c0c7001e005c0d080b325de02bc3bc87810bd6283caef845a815f4bbc063817b001e005c0d080b30c2a184489c820925de3df4a3380250b160c94057807b02221e0cc108195066e1442012ca13067a37740129690818f005c2f380c70cde067c31f870124ba2e5a063c017033e003c05980170bce17b42f780c70342057494a8a0e82bb031c5cb41118faa1dec6da8510818f0684977925d0f7e13d428f86fb05c61b1455583250d0e1fcc21283e1083e37e200bc01702ba071a039c66f172d005e0ae82090166005c308815d251a11ec0078073018e0674368858b172e0ac43f887f5038206f438293392a3a3cc2063c611251a11ec50d861503ea0694112930d2a3a031a039c017016618440ae928d001e179c2f781f5033a3a440398d6b082501ce946858b08f63b7425c8073076a103472e8111167501ce039884483eb069425e8b7f0b1507762f481a5293a104cc274199a93a104c72e415d8f7e1b1492e872f01661844183801707ee124a097ca9b15e229d45458a67152237cc54640178166005cbdf942b0331005e05994c70c22003c09784bd002e13fc2998572802f02cca6392ef002e17bc0ae4195a802608200bd2ef0166531c00b815d8fe22e5a00bc00f025e067405986ff298e18447be85e7002e1fcc18d80b3298e003c097819d002e1fcc212864f25de12f430883f703ba05742c58b7f032a37444058a711871077629d8501150506663968b9682f31a1cc05833c825f003c30880b31efa531c7ba86ff25de0694a4e819907ca05e2059c0b301fa02cc10a80b3041202cc09781c79f862e5a0bcc7f3172d04be00786152a4e0694059817716ce04ba0bbc61106e6069420983e50bce031a097c611001e1854a9381a502d602cc1fb812f02ee14e469387170e621fcc3f884250c9e162c6e8880b02f22c4a0cad5151ba205e64058cdf1872331c67e975111b64e020bbc00f0c2a549c0d2861107dd04be0598b9681fb0824a6940c78fea2e5a059c00f0c2a549c30885d307ee1f3c18e92ef24ba1efc25d87870b32164c37d872f0d8a4bfc06980ef0a7a19b494a820b09a61b0c2f791d90166107c0d2949d1b22312c1b88099018b00fc3209814813319040ca8ded0a1237e404c8471025d02ce11a833f1b7500fe16e826d088210d460e4023a2365d8483f40178bce464c343400f8046003c00b8c05007e5fa4248403f804605a431080170046003c07581dd16d607ac60281a1009a05a43dd807b2fd20f0c01f8ddd142608c419e403f83d6078c0ee804d0d6e59f42b080c70c0234fc6d782ad0739005e01180170c22003c00695b31e360f2414680b3007e0692059c5a5009a05fc0fb81f50c0228b41d1848f1079005e0119345001e008c0b481af0ba61eec80f8017142603140cf808701d239cc1ca8ddd01660f0c977842307a60eb419e862502f231b4435880511c6199a062ce1717ae054c509901f009a06bc2e988ab038e06940c081f503de5fa410b887310ea215c41a8993018a107c5cb40c5818a4a34211851305664f82062c3a525de4e140628d390436190480640c5afca2b1c3209012802f003cb3e80ef002e1662007c023001e184400683c9018a612c24840c58cfa1242007c02302d21884011800f03421eec0628a1317ae067480f8ddd01fa4a34a6383d481fb008c3dd81c70102040c1748a13074a06bc2e9830725de107c9c284190c822774b5788371066216c431899302ee189419e867b0bde2b1c80940c58d6e498400bd2ef0411003e0119345001e005c01181690f762294509819f203e0e54062820514360dd4057807b0786108c3ea83e101f9081606287cf25de497420f84190df661141018205049260ea101c5e723b25a0cb348449042503f6c1d91d90409003e01181690c42069400b80fd0626008c0b487bb1a0222945098bd71c2e) (ReplayFast.packedGroup 6 0x141e2d285fe8a031e6460342d985b225a4a65983689eb024466d44db8eb6163a26bc40d18ed12f6276860c897301dc6e044b182be5432254c73113f91296ba185d089431ab4690449b84821c9416344978e52475a249c73909250d269f391db0c06178a16bc79f085a0b5c1a489b889271e7c329933489230a942148a84891724ec306448385ee4f4a23dc32f2ee10a063e6832f0f2a515a121c78d0e4e1f7c4d889251366242495b859d09ee129cb7e8c892852170c291857d0502090c303888914a111ce3d1970b23f2476a238c53f0ebd118e6c7977c841b083466c44618f1e18ba22ec5a92725116e06d918128a10d262ce834888b3317c4028cda889355f460a4443aafa30ea21bc2cd0c790f9e56e96f887030e0424089f085630ac431e43c987ce0f22166c2cd265234621a4c795069110ce1d3832d085e5be2209c7a7066626621f3c3e73006604a16ec64105b902a622180a913290e6e6c9918b07350fce3288cc287df3bcc28d90c487cf30549558c7c87ab31dc6758cc3186a2fe45ac896b1a190f265af8c7d085230ea1e3c4d923aa125a1ddcd4d0c7d044e9c895268157044c05543b58efe1df42e443b3807e10ccafd8a94872b0e548ad43ad8e364f0a1d1c1c101150c5618a90951e2e42321d0c28316050e7694294508497092c7a590a2817b2be46f18b0e80071da405e881b1086000ca26439b888647da1cacf8f037e42ca1c9c78703590e163c6878b0f1e2e9a1b9c2bb25190dbe6398c5f094e311a1b5c2b717390d4634687cd065e5d1c8c24349865e0fe4bf0433d8f9a36ca194c337077a5c249f1431ba7ce2e1a18bc2850db90b862d382e10c750c5618a846308c241ea18ad08f08e641fa183d42312e10ba65cb943e85bb606c63b42db85ba0b6c60a82e388022e1a16ecc3917760fe463d42db87fa101c5bb42d58cfa3a0c3fc42d1afaa04f43a48c668577004c24e80b11c590ac668b8275901231da136cfe91e7206e4822424b849606ec0dc8f80849740b40df8f308453004c27584df1d6108465198a43094e289a102cd05094e3282039cbb730524f0c038403d840a00f420c800f0c22398c66d8d17244e0fdc94a841500e508262798481090a4b72102c03d0c22003c61a8c7719b6081494a8cc304123f0c67c42098b3e08245548ca316b108262cf83f704121e5420f8bb6840b003c3088cdb18ee30d401e83f71a2e08441028cf88423167c3c69295198608245548c850de25f5a104d29519861f3433e984b2fd25cb45ac8bf9084a343415292d304b60ccc3d286eb0a9508167e1803c83db060c08841e9885a10dc535417f9916129c65f417d8852605a01ec00f007a1064a1f403d82fa003ca1f800f1a3231dc210841f186a32845db8b0f085a0cbc395803d1a0905f6977800f287d0336199832f16d101ce5878cc3155201cc67c40a9a316364a04bc7251bd5024e3a1872b054654ac4dd92550ed64c62039c7291909005e00b8c3508862d6200bcc41156611045b1400f801e2e3c04a800f002e092c38686fd002612742988b970d2a4a9c30887052fc64a340be406fb066497200bc017001e1084190402b94f657d45394017841200ac00b8073002e09b438497e3172d005e049800f00de092c00b85ef251a02a42c586870fa20c848f2841b082a0afc76e80971e6e1fbc108840d070a10d40f6401780de003c0548093251a2e5c8f287f50b16081400b4093812650ac5cb409380de024a054c16724b5024e125800f28460c8492d82db26da105438887092eba3c02037c06f049608a400780ed009a06bc2e9942316320c840668b231aae106c20a817f0126484c9468f0103c607a405483a117e20aec6fd422980de092c007901f251a0d4480f8321082a106c16c82b31632508c2128b970cfa4dbc22a91a912e207b48a58f891e1e43c4869807f01aa08a404e8837110a50dc7ee406f8496003c5cb984500de531a136c5ad0c71092e00794d725de092a00bcf7b002e40fc0dc8f928497003ca5e929501f60e6c1a4861513f50926270846e816f138405b42458c7a02446484235abf6484459f41f5810a07d2118c48909be1322113c2351b75031e0638a8e842b23e4264421390e621d442b883528fa04aa106c30d13e1082e3fb928c835328e431e400f801e025400781a90dd21b84bbc828f24ba1bec36185ed26de12420d4c41f0842106421f925d0df612443f987f10c7a10942f6880d2ca206a2103c5ad232508163e881632a16546c09f420381ae292a0fac0e5160902be27080ae8117054c04541dd9e52426a0eac0e12375037e9258226814b037c05241c78cb222c2060c0db018106660228a44831709fc1d9417b84ea51e20bcc65903a905de2088c7882bb1eec72a412f84ea0912088cbc70d6103f6391978a818b00b46b240b38e8e2efa057c0e1094902b61fc84a881331f2c8ff408b81ba343a020c41b1ad1009643b8c86804760540208f2503763d0200bc1bd03823cc2007c0230412008c0e380170f76022c011800f01320684a33819f004a17bc4f140998116005c3dd86110046286c45294c70a761bfc04c87f10fe6179c8ec968306be0f8476184b68133003c00b87bb02f2022e01180fd0046071c011861101160dcc10a408b801e1854a9380ad252a164cb3e94c1001e005c3e8809900461eec05780b31242))) (q (ReplayFast.packedGroup 6 0xcdc1de87cf063a1f022e8cc7d19fe17a468f85f319c217f42e886432fda329a2e8ccc92526253492a92cb0ba117f65de8427270a34642fccb152a7a342a2f9cab10c7917a663e880b1a3111361fe917f089a253437892552499178e3e691fc8ba3107458a45a38cfa0b3217fd3ef1619076662388051941071e6f48685064244420bcc65909f61d1c05c918f054a11040b78c8f02f2235c46c89b701c6229c489886f0b460bfc0e393a503b209dc270814d1239120e261868f0f9a168427d89972cc254ec48784830dd5173e2d086551c5517260c196788b771cec4bf45af8ef2172a26cd7cb2d4613622b7c4270add1666181829f1bf901b6346879300d9165e9e7941a8b1f1a3c9db458787fe024a1f3c76b1b090bee05c88a712264e943ae82fa82630cb41f381308b0b05bc3c6832f08021f7c4ea89ab0dee4f7a2c1c4db0f8115f63468723233515e6461941a8aeb4adc26e456f87fa26ba201c7c106be100a2b3c0ef2655159634782a523a503460b791a48007000c068455b80064b62258c0030961155e00195188a9f000ca96454b80063cda29cc0032a1914de0018cfa8a6b000c70445338006373a28cc0031c1d14060018e1089b7000c52d44c180062882164c00305911286001948e8913000c8db444f80066092218c003089d100e001978087db000cbae40c5800603121e7c0032e4d0eee001937e876b000c2ad43a1800652721c9c0032d050dd6001954e86e7000ca97436d8006542a1b4c00328010d9e00189a886cb000c4cd4351800617ca18ec00323b10bb6001871485d7000c3c14195800616943ea92f9308e05840ca42bb89121322129c4f7166615fc483890d0aa10936bc8858c848b000cb4640698ee601a20c8c3ed032108f699988a1282508a61529364843f0c84b8f8306842b13bc26d4211877648ca0d4c79306a1010e39e804282b31e5c280411f8f26363208ac15b14bd01b63d3843080d71e4c6de40698f461ad202ac0e5043d014e0ac83a0809b09fc08f4043885247d2009c7911b71004613f8daa8007000c0088167022a335431040118eee0ed408a831d0351000e08a869500aa014402985330006629c523400380aa045434a8535022a015429980691d9a0844b4e81150a66013c6e4804d1b0606e40a680511c6a3b340298229002201ac021806d00265b646ae8b9b00060dc41bc83cf1cd9081610a881a80ab0454009849d0d3208f410282450576335402a93ab0c423624129824d02d217047018a052b6e56045d34055848a08f42898205022a1a5466a853700aa04540098cd52756188412981631b4e37242e096a7153a3b3cacd8eb0848b0bac66a8205047a045430c93892756094c1228ec10b2a19b42ab4245822a004c28c8244840b081476682eb822a2b22129c1150dc908f608a86950eee0ed429b82050eee0ed4009803b0dfa1a547668e031d92015427485bb02b6335c51887f719a60c7466f928d06e6191ca8a823d05de20b45a486550ba63ac42b38ece847b1a64139823d049a3872108c04d00a6386c009849d1eca04542998ec11b06146448d8a22841703ec6ab4205b11a045638682050026127437e81150a72335410841158aca045410586fd24ba0814026804f03363354923895706ea174c7438de11b8a35fc6d181c5138a0d2c1ab90471c31088620185fc840b082c08a820502ce088407c86fd04a508163e08115044203e410242538fca094a110c1150aca088459387bf022a088407b820584161bf43f282048443082c2b282210dfa1f9408a81670f7e4c34129c7050a960892110c20b0aca1bf43f28115044203c410242218e1e1bf417586cb0efe1eec2a788a504a5082e2b2803d022a33544ab42058e0a152c8d84115840a5cd408a82050efe1a64105836d255206b2105c6fd040a004c24e870d0416556415d90b48417081408a8d5f040a0454a3182ed10be081608a877f040a082c11083670f7e1a642b74221822a0884105c5650dfa0814009849d1eca38b408a87e529a60ba494a820a844357fc38786fd0fca1efcad582e7170e31ec63992c115d9081608a839304420812129c36d0ae9088637e81150fca1594009849d0efe1eecacf836904a638345c08b8d2c1e007c1744115822a159401e8cd52c6a0882105ccd52d9904562b2803d19aa3d6c30d81630416004c24e8e2d033e1f5c08a420b8aca00f466a8f5b0dfa49741058e4d0d2a1a5c2b2803d09b23ab46ff8013093a15e42be8ecd0f7e1d6426083651c6250c4250457d80261a5434b84d91d5a137c02580550f5600ec3dd8e6902b247ac141837124762cac0d78e3127420de46e24205914a33541028cda8af337fc2428e4c840b081400942538d2a094a2bac013093a3284a0e98848acb15943e0457195d230521b2c77d0eee0a4c1b28df68adf0aecaea45698d06114c34045658d2a15669a187bc8aaf0c74946454f8d32517a2a5c16d05d114de31e809113b514d631e8a430d92291a299c06d0dc909ae1358b450852308a27ac63d087e13d2298d31505c9034638a856901a109b613685311e8607147fa4531836606c4793452da5de4d5a294c28304fa4302007c00f003d149617293cd05d5129666a84a4832329b40c880328a031e7428045238a461f92158c0950561148e01e87c08a3f1534a28451b850e31c2284c5a50b9d) (q (ReplayFast.packedGroup 6 0x6c58e467b803628d20c4c01b031119d600d8cc48ce3006c593404180360102336c01b1acd19a600d8ba88ccf006c6b1464180363582305c01b0c1518fe00d8d548c73006c6a84637803632da319c01b1a8518be00d8b788c53006c6a04627803634e230cc01b1a6d16d600d89908acb006c69a43f1803616d203dc01b1a3900ce00d803280a3006c03d404f8e46159200dca79149e013c00d92d11d221eb49c28a47141a27444fb8dd71485013e52790611d21006e028804f084a189c4ef83f10c32006c5044619885e28721f8c9df0c4e109430c83f1088e28021f8c4250fe61c2c4e083f11d21189e4ef8a0d08522862068c64701a1186619f8ff88c2f0634b3c460190122f722f9cd5905d50a9e39882a705d9179e0588d488b9319dc2e445a38e7613dc2bf85508b330e4c3e04483854a120a2cbc59f1945162e1fb93ef05b516260b591a68acb167c27c9360874705bc2d08333087a0e8c3ed87fa8a5b1694931852c844b069c0d580f10449156e308801e87f319bc00f43839552037e1fc85650ab62a1c2c48aaf019a4e14006838314d2037c53b4589900a2a3a1c1ca8f0ab60e0c5434565951e5fd431e455d8e8215922add06107f11526085938a8a7f333408e45338bd6153a291d6430cd50b1604082c482b7056c27882ee873b035c1ce820283eb054c0fa44c58a3a1624bde811c892f522c43344898aba4d8a1c5c38b0bd60baa238c0b105521054918898705221d940d6443f868e06149a044218f4e165a1c2c727070a1f7a1ecc7a507b110765ee845518f9105e25a94c9096d100e03d829b30550fe62c58aa887b31d0412d920a857f4a3415f43a38f4e26221b6c36d2515091694a8244867705bc32c84fb10d90bfe4c7875e848b007c3e0411194ba18f404881108403479407680c90ad600a4aad41f9a5e609120bec1010b8204720a7c547074504963e38496819b418400c833a80df10a4092817c803301bc33b864f00864bbc25d80cd029a108400c414da7de0532066c0910c7a4bbc327867707b20bfc33e984d04ce0acc1fd80190fca164c19082dd0df61c5c010814f0fe6385410081f901990f66048863d0627307c6168d9d186103361fd80cc85ff024431e8c6d188e05fe6ce8c72829b024431e8b0b05fe367457c40cd862638e483e91072216402c7af905302fe053429f8549098a178cb0f4019a5de61341fb841f07b200640668bf719ea2d5464f981f25a503360668b93188e2be44128b40819b1a34048863d1b3a1c8c5d880cd161632ec5a98e991af90f665988c15183e2ddc570859918610cee0219061150e2a3c3f1841f084229dc534833b070710a4537433b812218f406fc0971549010e0218c2908b2338406f8111153e0c762298181083250b2106c4050639044622c8ce1008630a4106845117de037c62f8b5102222c1c66b87ad174a101419683a7063b54fc970801c841b010c61480df0832317c5a88111160e0c0c21a8321220a10148ee8ba48223037c02184171851037e2d18cde8087180421f852317de010c54f843d0666336c1fc8ba518be0444667801f0f4e049c3e083a5070622f48c492cb01bd04462918bef00862a7c21e8333067604441ec88d910420c743e883f9174a0f4c94a9823041a1f042018cb50c9e0d7c66982eb09f6626219dcc5f07f22e941fe83fb19be1074583431d99b6003c106411180862a7c1fc8ba502d605bc0888cd2841b317c66d87e30be5010e62f84f50a462fbc66d87cd2706010c362820d160e0a8c965831111ae229c4b0984d16a232d439e849119ae11c4a02420d87f22e9420e831d19bd010e66d83f9174a010c06fcb07083a17ca021c3f9174a010c19d852317de336c1fd8dbb16a25dac106404381be010c3de843e80871b1424480432372148c9b7984d0cee5c8c16f84d5005a5c4a021c6c519b22d4466d852300862fba244c52317de336c5a8972d19b2010e12d92eb12e6208c0218c5e81bf1f4466d801f001e14cc24485e70ab6334c5a880df26de1b1466d873d003e14cc66984890bce148c5f787cd270633642b284fb23de32d206fccdb16a21cf42918bef07f22e943e693832ca2336406f825b0c2e26142b2862921e9185e66d86c719ad148e291860188b23382291ccdb07f22e941b985230c0e18049f3863c8c0f179c00f46018f5613d2291ccdb07f22e942d18cdf09ea0ef49f387f1003e1bec29145ff8e8e178a2fecd8b2419120e3d1848287f3336c62f845919c20fe42f9c80b19bd0fe662f83f9153e17cc46c88210bfa32d48f792952ffa193c6678cd30b4205bc31984f925de32422feca9f0bfa336a1fccc5f07f20cbc3e69383309a4bbc5a88cb5192205f43a382a509ee235c4be868d19ad10fe21f8cda8bfb17cc46b88a716a202e424845f3885654ac9c28b068bd346640b7842b1b1e38aa2d1cc5f063b202c66d40938cf60c742d1867d0c9e17a40498c7305d218f49778c471b3a2ac462f4093900a330c682863d012617cc66d4093885a1ffc68b8093176e5fb42fdcd9d194117a6338831d18da17464028cf881270fe49c28b0f01264bbc650431d8b4619ec338867d0c9e33fc63e85d117fe0c742f485fd19c2169462292f70bf6123c29645fd977a4bbc65388d3129a4954bc245e98cfa627218ec67d0c9e19c433d85a30ba22ffc63e863d312a) (ReplayFast.packedGroup 6 0x984711417186e2018c03086930d221a3caa594ff0ba639e42648901112a09840b8413980c60184348868f01d604e4aa594ff0ba639e42648901112a04640b8ce2302b30e4408fce5702aa365208cc6930d1e09841b880c9004e4a2a08bc3912a0a4862082d72d07023432061c805161d01a606181270cbe130c034409fa5ee47a4283409d8b7a490a041c44109f619640b789450ede1d8c3b5877127ed001617492ef0009013e3e584fb0b75004e3228584800b3384897809f0026013c5de859f0c861e4c253800501064ffc2e14083882a0aa49c28643094e1c8c27c859f05661b143c9868d0f96249c49192b7121244dc4a19429283e148437d90f9047208fc04d808101c205ac172809d268253dc41b832b067e23f447591e30d7e056404186c70f4a3022041c72309f2190c253852109de34bc93a86da8027004c61d404f813e04146574013813e00145de87930c46004c34d804f1356020c64993851966327420087de8107013c4d58923120e0014009869d177a08fc34d8039065e027c159879309f20464670859f0c86507c2e286c90b861484070835709e2045c41388352bb202740419700822f4e14531404f99c22ef4002809f0026329c27c89430d3a08ec34d8039065e0acc3c9868d0f96167c32188d321f223ac0b88173022e047c2ee85d71062013c2e18927124a24244d8941f02320384aec8a632f5d047e08b8bbd000a027c0098ca7128643e40b98171065e1e4c34687cb0b3e23ac469864309f21a7411d869b00720acc08f804f0b8613bc4938925121226c4a0f811901c25764531883711d2205441885410d52132a08fcbbd000a0cbc009869b0d3a329c4a188d30f261a343e5859f11d6045cbe9864309f21ebc08f8521121226cc0ba411f800a13c45de8013047e00e43c9811f0d9224944d881758232347a08fc60d126e254c335858104ad045e9c2809e8027004c1528b45022e004c37b86f1177a0cbc04f82b3000a1e4c08f8ce0825b205caf0411f8d1a1f2c2cf84a70c862fb4a148c0130b623ac35689650bae1ebc48589290a421b24070812d0979004e009859f0085004e5de832f0f261a343e58117002623aa08bc09f177a257c08b942919c1046632384010709045e6498117270a32ca08bc32f08024b8a009cbbd065e027c8cc8013270a32cc200811707ad004e4a180050d1a1f2c27c872312fe3384253864328523004c2d97d30026259427885d712161484070874f0a8a093208bc3d304d6314204fc005177a1e4c34687cb023e33842cf8175145628a457f8c230e4a090419783ff05460944115930130f60b1c1428117039e027c08c883706ba2ebc44888b7116605c495b919911d61a94a95849f102a20bc1be82f104c508ae1ff832f0482167c3628793113622d419e8359074a1ec43df8cb0822f0a8c1ff832f04821c942cf87931056206c41b888d04ba045c15082c7113622644ad88b5067a46641ac83dd2a561ec40b9837702ca209413186a50456127c40842638d56098a150c1cf013d097615183ff065e09043928793175e35dc0b9809e84a31b4c65741cf87fe020427e863082eb047c6708bbd162a30ec1ff86c318f9047e08f8ca681fb090426e8bed12ca05ac48580fc823f010c63e8b150c86129c39184f9177a1e4c4c5824109ba10145f68c0112ca259c0b5809b1216227c45c85212a7e51745b2841929ee09441f78bff26e20da2082d385020900160028ca6817f19549f4400582ea2ef43c9868d0f9613e4670859f1af6129c3218c030ada486c2bb895f12ca250c49490f90b8a020408b80050caa17542eb848d11d60cbc1988a57305d00165de817519c202443e5859f180615b432185770f2613e405f80e109da486c4af894321f2259449485c50d92129c24581170102259c44f857f1af61a34306893f126e24e44a0898311f2254c41a866b013a5e6c0e781c90482047c50a800511d60cc41a6825d099612344f4881084bb486c4b388e712be1c64ace82b5090e203a002c2412436259c44f8a150c1a24fc4c18895127a257c4ae87190eda2ed415c87a90e6e5674150880f075e001412e86b285730ea412bca571c79047e47c88bb0e320ae408f834f06a656743d484cb06fe1234024881104ae019a245c4a70e32262c40396fd2bb2047c41b85d7091505d66708ca70b3e2ef43c9868d0f9613e425386430e46300c2b6921b0aee02fc4af896509da250c49490f90b8a1b24040811714ae163449e8869020e19542eb972f02e916360708035123e20e42c6809d0a8a15044bf848d0542205a364c59f0c86129c2e281570b851b0e151832f094e13746fe896312be119cc0046318b3e0a8c1978baf07ba235c46c92b7104246142e086308b5716ac1a382ea8d83156c3e046bd8cb60e0a00dc5ad2b7e006a35ac64300851ac62d28557308d1a661e9803f2f821a620f4c03f03d21a62267c74b099d1ab63c893210b8507660ec8ca685570aac28582ec8d4f010c6858bed194d04b609689388d3300fc9598a948c531064314469789ee02e43a382a50f9a0c0c395941300de228c3b883ca86cf1c2c38180ef06cd17ce0b1867481530ffc054401b803617ca201c01b0805064600d81908417006c105469580361fb2343c01b1c6d1a1600d8f628423006c10841cd80360732340c01b14d914de00d85368cff))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0444b895901123a2c426883500ae1d9cad482b3006212dc25a85b90a2602c408e8d4b0016028a02dc6930d1a0d54123404d89d2016a008c011073239c41c88e57072e0024740837100ae36549f9804d118e25dc0448e8b051e5ec470583550316268c2348e391be2057c07b805081131a3c34687b9050e13c436c404d9b2a16e472b8d310d1a2134441804d1c1608b4175807b0b4a36547408e85289237546108089035900461cc8e710722395c0048e8106e2015c347868d00223a2c3dc828709e21b644ac88cf076e11a42338df11c72057c07b8b2280bf1a4434685bf095900461cb8d3105d60e5c69881190266017c71c8011051e047c73e80e70221047e6ad8df101c604460888daf1ce9046602f8e3900220a3c0048e8100ae1a4434785d30bee39e402584e3099223e46ca80371b365bdc6f88d5b1cf9017e08c813b027a04dc31c8e7d024617dc73c811f01b6038402f4123872e048a08cc3971a620bac1cb8d31021e046408f813393ca39e208ccd31023239f407280db1be235bc0f185348233034c1478d5b1bde37c40998118823f002474084e3009600441c88e5700ae34c4349868d022239d428c8e0b007236544138355178904460048e8109c6012c02b86910d1a00ec03388f700b712b42df8d9480230e4472b83971a62047c13f8283021e382c71c822d0d72016c08880110dd9044609e811080b70e4400487c080230b243348498801300440048e230722395c9f9827f23ce382a004c011001234c413c805b0716395a02dc27904f6395cb648e8a802300440048a3e8023016c1b886930d1e00447118261112e240c34885d30bde04f42f88e891cf255442668e7d0a7a15346b794670ace068a02dc3710d261a3c0088e2304c2225c481869100b6174c2f7813d0be23a2473c9551099a39f429e854d263e35ba02dc3710d261a3c0088e2304c2223c0248d95006e1a446108dd50206204c03e80852a0635ba008cd9506e20e441cc8e5727e639c402d8df1027211ac6108dd5020600dc69886930d2214d40f180111ade382c02280852abe0a2440882b30c1620cc6cf8d4a82730e5c2f581239a620baa090c28b0c31018e2f88e790096015c04884e52615016e1cc8e7107224fcc72b80091b2a058c1b884690242016c2f78e8903862844439887711f223240c58e0b0122018a02dc46902c6048c02d861c824706bc0da94191ba9048607280e31cfa38e414586748233037406b805f9a96577c6b7405b8f563bd2004cd9506e234c4349868f0b72016c6f880090b8e12842ab8e5727e639c408f84691c960d54705805f04c204e47118063af623a2a02fc88f111a2134439808d1baa593c74481c30431002602d8df10b7236541b886930d1e1a3473a806300120e4402f8e2302320984447884d11e25c4452a80ff29fe39e2004ce571cea002408f805b1be216e41b88d310d261a3c2ab8e7108d204840b180570d1a223c44688f1118a29541db8e790f5617c430f411f9a6209e408f400980b637c42dc816300ae1a44346810f0bd65d140d7805f1cae00241398065050612b471c88f10cea21d44328e7c801317ac087974500be16a43c0805b1be216e46ca803702c6015c348868d024612b447888f710aa0234b888dd5001207bc41380d71add048e1b8869309ce13ac26f8e7d1d1639e431c83c729e238e435d8d6f1c462fec1798be31ba9017e03181af00b637c42dc8d9506e21a4c348868f0d1a0e3c1c88e711c460464130888f112221344788843011a5c442568dd50016017c0f796451add046613d815d1d15018e2dc8d9506e2015c34986910d1e1a341a593f30722388c091884b10a22234479826100ca12b202dcd3100c6503c02d40638b7236541b880571a621a4c34681191d1619c471c814911ee018473a85c700c612842ab8e0b0a52395c7388355048e232c4d1414982323a2c2dc8d951a621a3442a888b0292375461085eb029639d403184a11c16013472b414b8216076ca7f8e791842174c348868f00c2137c5ad4119823216e46ca81391cea018447788f710aa052447c8dd5012230820a4c057291104e61b88d310d261a3c2e384a11cae0a1c090c261023f388c1cb82ea823316e46ca80571a621a344478897109a220c478890300c239d42e384a11cae013470580631d1602446108117a9123752048c6910d1e174c2f88e7909ca1322031c6712b521d9c14a8031045e182c1bd84b480c31a4434684af0582144c35b8e7c80b71304a61405780ae37c40a98d9480af016c02b813900b3076c2a44057823e37546ca814b1b6e055c740810300b6016402b806300c2052469886930d221a3c346811706960db40f182231ade100c0428e8b102620444bb884b0db2024409041179baa36540a58db702ae3a04081805900ae0184349869102b2352c078815512ea223440880851ade078c08b81191c45055602d96c71d16018c030868f0d1a05520acc05b1baa36540ab8e812d8e3a2c081805900ae018c03086930d221a3c3468081102625dc0aac6d90dae1eac1e682973059016e02d8e8102ae365202dc05b027336dc0a58d9480b70dc402d80610d261a3c09c81af03b607940f18dd51ce235bc04281591c460984423964482730dc402c805700c21a4c348868f027235bc0b880ff021637546ca808502aa204c72b888f0722) (q (ReplayFast.packedGroup 6 0x174c04884c9099a3a2c032854d007235bc711828f1ae1009e02b81af042e21d4426887311f2058c00486910d1e582c04680ff1baa050cb2781ef0ba63a246b7854d099900960008e81001234c4ab589f3021e04349e24001801638e402b80251be2009c04d800100ee058472b80790a56022cbf58e788117038c02584e315a101e60058e39004a009c04d800100ee058472b82831be2038c02b808b1ade031473c804b00f21754b688e88818b022c6b78025013600044998a408117352c0058e39004a009c04d800100ee058472b82831be200240718057008a04540a385d300f239e424794871d1207041c140798d221a3c271820480ef0024028921f01ea068a000c0011d1613c40058e39050a06bc01380251be2038c0458e79091e01dc09a805101de35bc022815a80ef015ca788d6f008a0bba000c0251be2002c71c80091a6201e40008e2300ee39e404d808b050609f472b8e0b02c2140429c409b806e3652045c04b035e038c02b86910d1e48e440d887911f213242ea8e891b2a07fc738846d142101de247855f29c201da000c277000101e60d7800b1c7200946f880e30012015c698806509c639e4247855f29c201dc7118039111a2dba03bd6d70d7608cc24a82ec80731a4c347808a804f002c71c80251be2038c02b86930d1e01dc03c8273004e06bc01c8e8b053637bc72b8e2308fe0874439888d0117097c17882f31ce207ec6b74039835e09cc071805709e20004711828d1cae11fc04488fd2ac500060d780e300ae1a4c34780011ade07ec73882f108da097c449821c80030124349868f05e6097c44688911036210c00080ba804f09cc03c8077004a37c40058e3900121a4c348921f027e05146ea802701fe04346ca8039006e395c33f8d011d16388c27880490192366c6b78063810a2042012c00b1c72002402b86930d22057c6ad805901f209cc6ea8025287a4e2c01380ff021a365401b80391cae19fc6808e8b1c4613c402480c91ade0364042918c80733654013868f0d1a00e474582951bde382c711835529460bcc0648d6e8073009c2e98d310d221a3c278808912ea23e426480c51cf1009600480591baa09cc0af800b1c721a4c34781e503c639c46b780d905ea0be4421889111fa097c711828d1bde395c0448e8a8017002c0128e5700c637c40af8d5b0c7209cc1488e8b1c1600e4740808912ee220c043c05b1b2900e66ad82911c16002401c93a1298607944ab8d950f5639c42dc846b0771018e005820f2b2606b201cc0fb02c617cc31c8b2304e60a447458e230222382a012c297023d004602b81068017002c72b80d3007200442e98df11cfa3a0427680e51d0237c402b810712760092008c0d31be239f407280570d261a446ca8037002235bc022808701fe042c6ea80850366018a043c0111ade01140048d95006e034c6f88e7d00723a0427680e50016395c02b8147035e480c02b8d312dc620ac745827f04f2382c28c8e228023022c6a580091b2a034c6f88e7d00723a0427680e50016395c043868b1ce2026c0a380111cf2123c9b184d90322086a04dc469006e0024016810b23c6375471181b5009209e478c408b8012034c73e809b011635bc55b922b0345022e6f880091b2a04540a381af011614f42a193631cf1045604d929c81e71a4c3488143028a03fc0d7806390222dba01cc0d31be2002c72b8e7d001234c40b180391d160a6477e862f1ade03cc6a585390d22174c2f785f11d1239e430795072aa100e60b180e50012015c3498691050e13bc01c8e0b052201440e580f31ade352c022803529c601fc031881101fe050a01cc287001200e40318f4f1baa365418f805a81a7002c72b80090d1e1a340698e810ce218640908e8b0a360a447118e0b02224e840f281e31b2a39c46b7835505ee528a088c0390d1e1a34048806307562402069c0f702be002c72b8e7d00ae13b459180511c4609cc14c829100923a2c7058089007225644bd806714a2036c6a5883b1add002e14b800b13f100467408e7d01ca06bc0fe8e890baa0452005c0f31a9603b46b780f71be2034c0b08e7d001236540a78e8912e234c41a584db035e07ccab28dd48013015c0088e23001605841c78e71022239d4004827304ee38e431780f701da03cc6f88d6f1a9606fc17b8d968013365401b800b02c20044711804900123a041b880570d261a443478261112e223444a8903022e0a4c08c8e39023e39f427694e31052352c06980e501b633dc6f88d6f1cf2078ca33853d098d047e07d89f88233002c08b829306e21a4c34780111c46098444688731b2a00dc1c78e710092002474080572dee39f46ad89f91be203d4077846d1a9635bc0df8b16822f0dc4349868f0022388c130888f1106044473a800b02c20024740868d1c1604bc159811709da13c473e8e8b0c720a6c71c824f057a352a08bc3710d261a3c0088e2304c21a34005889712b222546ca8037022239d40b0804900123a0402b882901a619fc74587b30db104466ca80091d0213a4005838f1ce20044711837100ae1a4c34785bf00be23d447b889510aa0984132827705ee38e46b780ed2de6045a005c0111c46002474083710d261a3c72b827904c2223c4788d95001639d4051c4e900bd002e72b80111c4609e41b886930d1e098444788831b2a016c70593f30012) (ReplayFast.packedGroup 6 0x46db8047006e040401d8e89004a174c2ed80391cf235bc9b180db0a7a013403f80851a96066c6ea404d8d261a4482d4025800236dc2768024807700046db810109da002473a86910d1e1764ae0899302a211bc2dc885d1cf2542448f85132c8235bc3db87b31cae34a4745400b9cfa13b40008db701ca36540058e890bb206f401d400b806e01346a5800b00b216f4742405980025a246db403b800236dc012c99300762182005c0011b6e06bc0dc80251ade240ca33800b0ad639e2026c0011b6e00dc0268059037235bc01c803a80b300046db8101006e011c02b86930d22085c43988571022264c03f80391add013602b887b004a085a01dc05700b900e60048e75000236dc2e985db2c1239e2005c6910d1e176c264400980123a04346869100720132004c0390d221a340058e7d007637c400484ab0a261ada004c00b1cfa00ec6f8816701f201441398d9509d6137c0048e8b1cf2223c34a92651106395c02d8e0a8077002c73e803b009700040258db6807736540058e7d007600046db804700ae1a3402c8e5702d2082c7218e390f561eec0718e8b0eb213ac18b40599b2a00e40008db70d221a3474285c1095a295494f8e4109d639e41b883790ba63a2c8df8e228017365401c86910d1a002c160404b836206e40de8dd51ade5b9c744403980723652022c6910d1e150c263403991ee21540008db700ae05f4742402f9a620a0c13b828504fa395c7118e8b1c165b1c11696c906c201ec1754025800236dc0238057036206e40dd8dd51ade39c45b98e3901c6019c1418277050a09f472b8e231d16382c116838d26a900560808d94801300046db868f09d2139c27584df1d0239f47458e7902ce03e46f7869524ca388c72b817b1c15001e0008db7008e1a4c34881e103d637546b7810900c500066ca8009000e01646ea80011cea00ec3498691020600940f18d6f008a021440888ef01463a0403085b912ae000473a86910076002400380591baa040c01281e31ade01143498085102223bc0518e81002a240c34785d30be208c473c40258012001c02c8dd50206000473a80570d1e50f42e9802511f608c473c85f11d0216fca6780a2804b001c0008e7511e20184005c5c11d09001e6ca8007004a37540f98e8903de35bc0008e7500163a042748df100ae017c4788875040500960008e7500163a042748df11b2a16fc02f94c50119002e0038df1000239d401d800900ae058c00583631baa009474481fd1ade011406b808501e500960b1800900160d8c6ea8df11b2a050c07f802f000e06bc0008e7500ae009473c92510a7a0e746b781fb1ce2063c01c402580ae1a3429f85b90c35002e00381af1be2000473a86910d1e1a342e985ef0be23a2473c84df057623ec47488f1108625542558513001637540128d6f03f639c402587e90cd5012e73c853d0a825a1c73e402581ae147a005c0011cea137c34782bb11d2255400381af1be2015c0f781f11ade39c42a68522800f37c400480071d02585c5308dd51d1206dc1c14007801236540008e7500ae13a42df805f11e223dc49c88550c1202342e9922b1ba90006003800900024e2c086943d1a6216c41754001801638e402b8df1000221e44564001800e000473e80090d2223fc01293a114c2174c2f88e892aa239e2012c8ff0012001c6ca8df1006e000473e800b1c72015c348868f1d0213b40128e790116132472b85d3253100960008e7d1d0213b448f8025001638e402585d326c614f44d0404b9d0236546ea8049ac3a3a12012c009000e365401b800b1c72000473e80e700ae01649a49617245637c472b8e810ba60a0c2768011127e24f4444897b081e48e402d80891cf201247058e8b1c4608b4b6b4007801638e40008e7d01ce002402b81af000e01640f781f103e637c46b78e711d120bd42368ad50181001e0d7800b1c72000473e80e700ae37540038e8903ce07f40ff8df11ade39c42368ad51ae9001e6ea80011cfa001c74084ed035e002c71c800900ae34c40128e79009607940f18e711ade0bd42a380c108b6210c289893b2a1216e430485d30961012e6ea80251cf2000473e80071d02002c0048df1009607ec6b781f51b29012e2478e7d09da06bc71c80e700ae39c4340846d043a21dc49d81070ba64d8c01cc4d9043500960008e7d000e3a0427680570d225bc42ea88f9126e041a003c0251baa001c6ca4025835e000473e800b1c720024348964f021633b47a781ef1d1255ac73885d31ade39e417a95512a0e27d2003c037004a37c40b181af001638e40008e7d01ce015c0818039000e02140408d6f1a9607ec7398e7104e611b491d960b09c216e40134039820600946f88037035e002c71c80011cfa039c02b86930d222194b0588730b7220440258027aad239e2012c1af000239f40058e3900121a4c348868f00b207940f381e31baa39c47448d6f016e0bd402280851cf20304ab5884101fe026c4094001801638e40048d3100023a040128df11ab601641398dd506da06bc0f281e31ce235bc17a80d9010a02ec4218885112200e4711828d0512395c0438e0a804b000474080091a620db46ca81af004a39e4025800b1c72038c0008e8102c6002402b8037042e21cc47c888d004e16e4b268e8900ee050c1b180f3005e37546d080811a9501de0b186910d1e))) (q (ReplayFast.packedGroup 6 0x49544dc865681231104042408f812a18f440684370fc649743d6938508321bec5c38aed182a31cc9f88eb2811b256c9fd408b817201ba044c42b2a79021e32a87a70f8e0e8c3ec807e810b021446b89490675021615282fa81034f54302407f866610f42d086f3017e1684bb6404589a2011203ec3a507ee11d418a4079862a423c232846d21ed01de1af82ea80cf227495b868d05460ffc8c293fb2602126c3a885172efd019634684a709f21c8c151859f0f9a137412081a912be616c3f5897e80970ff4025406398e6311cc2d8c6c80c30a7c1ec405f8b7a010a02ed191096900fe01f86991511016e7af875d1eed01660788ab480af26343af4055898625b44f340538e36020a028c7cf0fa20ba2026c2a300a5012e39384f901a101263e68412808f0fec34b401b8fa6006a022c7491ed500ee39d825280731f9c0f440378062133a01ac7d50b5500be21f81768053192412140278f960f7a012c5af09490056223843d166100463e086710f7d002e1a8961480130d9c1da40078b220142000c0071b2a0024740800b0022012c6f88e850b7a00046a5819b00923752000c0091d02365474285bd000e00440258df101f2005400580011b6e040404d804700ae1a4c348868f013a04b4425807d00fe23e46b78a41004a032a00ac1af002300046db8d9502020024740800b140621640008db71b2a21340048e81013a3a12004c009002206b2004c027002a35bc0048e790022352c00380011b6e015ca4d931f1baa07ac74282c51d11009e00380151ade002473c80111a9600046db8d950202026c02386930d221a3c29e85631d12177c26688fb1206204c4308081132637540d78140802b002473c80111a9600046db8d950202026c00380470d261a4434780d500fe2064409889511f6009c29e804d099a0054263804b024e3a2c0328df104c2059c07c8def1c45009e3488693000236dc6ca81010136011c0088d4b00fe204c42c88411022002473c800700ae009c01a89932bd22f3c2e984bf06e2066413982591c4609a498b80291c1600bc13f8e390416395a01ac007000236dc04d8d95020200446a580470d221a4c03f8815106e012c6f889c32cc9009e0008db71b2a040404d80470022352c03f80d5000e01340258036801300446a580011b6e3654080809b000e002473a80470d261a44247965f1d12009c26a85d3006a35bc03f81d3147500d601c80091cea123c0088d4b000e597c744802709aa174c0008db701de16542898035035e07242b38dd4807300446a58007001239d4247965f1d12009c06e8037a4c237c201acd95000236dc02b89930426216418c88351be25abca4d8dd4804f00046db8d950202026c00380470a7a15846b780d500fe074c02640158d221a3c27284c68023001c00495931ce9002e2e98007001239d40008db70bb2176c74484891cf1001e73e80071be203940048e75000236dc02b8691001600447448d950202582c10b85b910e623e416780268023005400881f70706002e74280150022001c6f880011b6e06ec7388b731c72002c6ca80071be2352c73e851d01ca00046db8057090a015443a8879106a213448f81d5014a046c10a82b31c160d2c3b38e8a8017004400a808f01d2539473e80071be2002473a80151b2a00046db810101ca582c2dc800b004d00566ca80011b6e04040038df11ade06e473e80e5001239d402b88652c1621cc2dc88f9004e13840224011800e069a005ce7d000e37c402b886510e623e4348868f09c200e42634007801239d40058e811cfa00046db804700ae1a4c34881670022375408480071a9600d40708081102620444258833002a35bc075805104e6209c6ca84e12d5e52247198e78802b00046db8109038a00ea003cd95001239d474280011b6e00446ea8109008e015c3498691006e00542dc811d025a212c42a807d010a25446b78049000e3a242ef864b1cf2144cbf5400781e2001c0644049800236dc02380570d26042401b8691025a02146b7811d109623e403e868f1c8258340d78e8925ae5204012c53d099a39e200ac0091cea12ec01b80091cea002c7408e850c1609cc07880111baa059c73e80011b6e011c02b868f0d1a14bc2938015004a01244ab8621040e17b43d587e5159e4db4342955d2a2a0efc7458e39060a0282024c0011b6e015c74481c90c4a264cbec88611ade238c33280398a7a52a200ac0f1004a00046db804700ae1a4c08480370d2204b40428d6f00fa5394720401180b2004474285b9000236dc6ca81011cfa015c24b80148023002c7408011004b174c4ab4011800236dc0048e751b2a39f400880270d221a3c12440119d0a00440008db71d12074c00acbc91add00460058e811cfa1a443478957033617b46a58e7901c2147427080af099235bc47c949b12325a3a005c0011b6e00540058df1013639f427680011b6e011c3498691004a00e46ea80491ade004449b881100fe0162024ce7d001637c401280391baa365402b819b2936352c29e8e8501c213b42de84c4807336542768048804b00940058df11cfa00046db80391ade07146ea8e8500ae36542de849700b3066c6a54025801637c473e80251b2900e60008db70bb200e4744403b81b6002473a80011b6e011c02b86930d22204c02688590a7a150c0958e790ba64d8a012c0091cea) (q (ReplayFast.packedGroup 6 0x31dc01380cd252a314c63986590145009e5ee841f18ee1cac63e87390f4202f460a82a31af2009c3c88c72817b199c31b8181084a1af499a4097883e024c0448097017a031406386672f7618da063c80519d503162cf88051a0a30d45fc868d0f220fec4a740bd9a3233c45ff80a918760a8c96588d7173a342a054c5b91a321ad4333816b21f225244848d0b0d4e2e7425382b6812f16e420f80cd032e06bcbfc84568127311c2dc8ca1100a329cc0e938519423e440448c95019a4a5464586d5168101e634680788113022404980430f5a025c05080a9017720145db40a980324bbc0ec85d1270a37d44028949161e15d468240a1803233fc0028d0a812f024c27a80cd01764bbc0219385012e02847038af88143025c04984f5019a02ec2e98019035e5f1c21292ef0f5a010c04480a107f65c140548b92812f024c27a80cd0176174c00c81af2f8e10943d6938516162ec467a8097014102ee00c864f0caa197c8f78cba8143174c00c809309ea03340d797c725de1eb402180890142114418940a1a70a02842e98019035e5f1c977845708320b7419080bd01762f945c9806d193d02f600c8bb128fe33d205dcd9d11a62ecc2bc8bf68147234c4a48909094e0dacc2d40938f5a024c04493850176028c0618b14814702f405180c1a0c230d2051c0890126028c05e80bb0622201420285d3003233fc61d87cb0b42106456580011a161c0c0608bff00f31e9c03c40c1a70a00648fd81c6817b022404980bb07a60f2404480930176028c9c2803f100a4e1458a80971a1502ee05187e325de49744f683f70df61c5c21287f10c9e029c05d8383309a115405e8d05016e179205ed38500321a3404b8b0115762c2c5878adb09f61cec2f140bb93da10943f183f70175029e3f18419270a30d405380b726d502ee9c2801901522be455d8b0b054a396a054c0190546025c67a8e5b193d028e5db80a3016e4bbc2f240a381462eda049c08f0c7a0254049408980d6022427a800d18ed022600c8c6d00d65fb462385a118ee0034021808918fa1e7c6fa84930ca6251c212892f23ba0d2411a408980d631dc00680432fda311c00c8c6d019a19540bf407d803e4f9a03cc7932a990026004931e80570c5403c807d08d211fc88240198056060c3f087ad0056407c05480430032022403580bb100a330a05dc06b270a02ec56682d7161102ee2168805176e345467540a9a0c2112400cc02b20c202942e48018814b418461d8c7d270a2c543d68bbd1a1620945af403986be1f02015c02b003a0292015d2ef0f5a00e40158bb7100a2ef2015c03920c24e141c1802b011202a440285f9187502a65878ca11a3230d466186630b0d00e63d68039015218f404a8bb6815300e4047409d8c7a02545bb40398072022483093850f5a00ac3f183f724ba3f0c38b809d003e1ef436280a701762be458097d127ca02a205dc2a3062202ec054838881772e6404b8cbe81531f3439d84f70dea0bfa053cb7718622b849648b30813b30d45878bb7011b025c6824039a0c24e143d6802b01122fc46ef80bd00720254197952b0c7a46646be8f231a0900e66ef83fb017900ae1c19061011a00e4015801d085610e461d408d884a27b201cc03901121a2422783b280d700745c3402b80d600aa01cd061007202342129830811b10943fa8419007101ae035808d003a2e42044c09d011202963d68b86813b5ff4044809d014720143d68bbc813b0224049c7ad176d022605280892ffa418461a801d270a00fe68c8b0f0146341201cc039007d0226bfe809d21da4e1400e8093018e2c540448d0a813b418404997fd1875024e402801c811b11145b8406b813a29ec2158b7a80cf615c2a8406586ca0d0c1a081cc80af05ac1f8401da70a2bb4052801d0fc627b463b8419001e31cc2128887182900760468057070631f4053801d00ca428463b8c4700ce31ca032d72b0e5a4644b8185032992067c326401d98fa015c1c18c7718da196c85080a718fa015c1c1801d2389015e63e80572142023419787cd270a2bb463682a32fb6407c876818309ae164c6238c6518a6603cb3c863b0e561e7c32e84f70086166c75e87952a75015e850808d014a31f4032805718ea01ac6328a3d0c2214b2035d38515da31dc2d0806b18e5015e9c28aed00ae31943cf86530151015e9c28aed014a31dc38f83ff147a024c26995f700ae314a032c04318fa428403292ef188d01969c28aed00ca31ca049c13d308d02360468c7d0c9e4e145769061182a024c632879f015302a459c40a7a70a2bb2046cc7d20c231dc1c18c150c9e029c00ec739270a025446a9255137a112c50b8aed18e6007404640a7a70a471457640a5812a18f200ec2410e4a1e4c15183ff065e235c46a92b7113a22d48c2930130f600741ae84eb0506059204ac095059a029405387ab063a023c60b40a7814a0b3404a831d2fdd02963d5808f18ee0b3404a80a7012a1eac27a82cd0b920ec405d83ff065e1f34052808f0f1233ac682879b0b424e7a05dc7ab270a023c5874095a0c2025463b9385161e0e0c61a842b2e36341205bc00f0fc5029663697f30c7901fe3e5807e812b1eac04740578e860252027c73b009e015a051c42d012d019e8e2806711ad0286aa98514813b10b421c8a728137003416f4095854613ec3e4952b0dea) (ReplayFast.packedGroup 6 0x2e1c6368c5317ba2ce463a8c650f1e168448281308047008c01580e7821230d2015c7f50cfa0e0c01597ff0ba61fcc3a6925f19f22d64029cc77018234346618a49004e0e040bc402b80465ffc3fa867d0fe61d34029800d008600ac04fcb39010b202c044402b80560e0a029c7f50cfa0e0cbff87f30e9a02140548b211732014c5d840858fea19f41c1925f0fe61d34bff808501ce027c02180230055045e0529253016d00ae220802a813f02143f9874d24be027a073c08916a61c6c0098043013f156c04f40858fea19f43e8803d8bde160a015c10900562ce4629808518d900ae40581170119008e03a87f5004617bc33e87f30e16039c3e040238fea19f43f9870b24be01d49ec802330ca1b8c97840238fe61c2c01e93d900ea004409986150fea19f43f9874d007a50b499c870b0df6008c015812f0705008e9ec80751b020b9c0114133a4be15643e0403d8fea19f43f9874d0e1600f420a832100461f02097d7ff25f203ec125412da3b64f9c29981f8825704940448429013104964058b59085230d200bc4252c66005a091c68d2602227c3ba4121889230ea08fc45919c9047662380270125046e16e910e803b009c00e809882331e9c4764033831a00ca088c3831a0a2d646618cf9022230d208bc0990176165c044411590162c3a013cd1b004e505a008c307284600443e08c0d0359009e08a8117080e10241fb87dd101633e45db8b0f16b24decb9083bb1a0a062402180270fe211c432785fa804f0e0c3a687ef004e48b46614117822a0fdc31f411590160ff461a41118e42020a086c4010f1e0cbc24140818102274a074c5a12ec9008e03a93d90972033c8d8802301cf4d24c1c934681a710bc86d407588a20cfca068321022a5024a0387f50222489c0ce8185031a593c21880750706039c1ca80fb01a603a418183d12109039e19082dd0086039cba9908681cf16e408b8c0b01f610d40734075867e1144b79810d00ea313208bd119037e3da208ac4510fea114419f940d064204440c996a3021a5024a03819d00470b74011838282231144a0387f303020634bce410f8c0202da086d37d26720fd2085c31b0c7901a612d874100d1042660a880b0131041e1c18cf90cb2330a081ccf907e633aa080c08719d503fe6828b0f187a030203bc7d3035a01dc31a81a481fb1d043d29732803b0ff400e400180020afa07dc00103a103e6000857081eb000415840f3800244fa077c00105b503ae0008e4881d3000423c40e780020efa072c0011685038e000851081c300047ae40dd80021b3206dc001172d0366000881e81af0004c0640d580024a32069c0012a2903460008c2e819b000468440cb80022f82063c00117a503160008bf48187000459e40c18002345a05ec00118f502ee0008cfc816f00045fe40a980022eea053c001190502960008d108147000468f40a180022ca204ec00117d502660008c38812f000467740958002306a049c001194902360008cc6811300045ae406b8002316a031c001197901760008422808f0004589403f80021cca019c565055a08441fa850d0a1e0d1c0194027a8ce47944e9401d80022c4c1fd8c7a803313ec9dc89b3135630dc092400585d200060028001270a2c3a002c027012a18f400e80051562010a002d2ef0b7200740028001270a006458580cd15f24a545808dc71575009e0138001270a2b32013c0052fda107c006970f0df61fc4327800100320534021401d811200049c28b08800b0294000938501862bb2000c0890002001400e804319e22ac421b401d8f5a007401380a720c20272013c027003a0224023803f00ba023c31e8095175901760068cea808f0f4c01387cf0b4a011cbf6841f09825c3c2e585090df65fac02e861300c619f4be682d52c6e33b40d3406380323b741124047803a009c044803f0c7a02545db80b7272d00fe3d68ab113da109401f83110d820e945d58c2719d100fe0468bac804f0004021401d80020224013801d008600340354027811e31da00ecc61156231a2002c0050f5a01ac0608bb70fce4e1404a803f0c7900160008043001a02ea000d2ef20c200042dc8089003231b46738c99185a33e44028cff019a4a5465d804716a5000600280271efe009c0028063067e024c044801d19e2346420c80a90c522d7c5de816b053e1cf420280010131007600e97f91721018e4e68027000a025c00c806b083248a49f186bd0472018a04bc5b9004e0014049872b0d6a13e42cf922907061af43158949100a2d6414f91770e8a0f9a013c097000a16e404484f501460284013806a8143024c00280970112028c22185b909ea4e14b828383027a028420f8328814316e427a93850142201401f8bb68147028c6324097800a024c2dc8089019a025c63297051855025e2dc84f50d6a4a54013806b2e0a3094598865925265d5ca094027a70a1f3c2a783bd083e4ba419440058b72009c04b80a10126009c04b80051a0a009c05dc80500d5001603585b9000a02ec3c8840509ba09044b3889f117254fca2e8b248147031c6784097804e01ac2dc84f50126022406682672e0a025c6158bab083203f4674409780d65c143959295012e01ac5d98c31197e101420c80010daa2d5204bc1af0b7213d41338d9d0c9e1964c118b99083203f2013c5b901261ad4044809718ca)))) (q (q (ReplayFast.packedGroup 6 0x10445db4045800a06bc00b80f5004601042288bf916b247bc0ca936f19d6330c0348d0c808330d400b80f500461f4400281af07a601042d286110b32115a020c0050182006c020810117f1010600b80f5008247bc3278005035e1f440fc8023084a006c0608b59054a015c63b8ceb004e012c02285e9231e32843ec889911aa0c8c029807105ba04541618239241a5072038c74d0fa21cc42f382a7055603b2029c01b0b421f2c0738d0d08f62eda020c005035e03d400b87d103f20f4c01184250036188c341804126de608c0738b59054a014c07780e9198501160b78044809710ac02540678f9a1572022d1a307b61bc466e401d803a03e2020c0050036195432c8cb8806b1cc49b6829d064619b41ba402986660462002c3831a0a00140148c3508a60432014c01b309a330c27d868d00ae030407a8c770046009c22a8bf90bfe2d6200dc01b0c7a09d4060401b805233e400d8005006a0d9402083e9004501061a281cc8037010400d804506e2019622b80228037048468c801b008a019467583830cc201043d0833319f20b840b5839b16b101160048043008a33e2032ccf9008200a4002866f0c2e03d41b880050cde00a4c23866f2ffe608c0f88e3e8083010467c8bf900521f4c00b866f2ffe1ac407a401798ee005c68c404199f233ac0148041008b1724002404180522fe40028c770706010461a8b110182009c2d38373008a2edc661832f090a2d643a3808a80af03043908d04808b2d6458880c1004e330c032865f0b11010619f836480530024021401b8012047a009c16f0026100419786f10dde0f7446d9740802f1ffc060400980ae006c033800906420b748984009800a005c03c82b3018216e427a80050012015c03a8c3516b2005c033878d2ff60e0c220807319d631dc013801b054a29343a380b9008a0cd41978bb7077a010401440678012006c00b8075186a2d64152800500ae2934060878d0cee19bc339838319d6330c2208747017231dc0138045066a0cbc5db83730c6a01c45878067005334140148ca080e3009c11e4067883602c40d5404581820884587881d249e243c37780670759002600d8017000a01d461a805701821e345fc80090cde04446754009986a2d645fc843b01820ccc1108b0f054a1f4402283832ffa330c05c8071270e1cc40048f9280e30a9406087c719420eb44cf936f1a19011602280c08037005c03a8c3516b20a94002805701821e340678bf9066610ec00d8383008b5f741d68c77004e493a00dcc3516b22fe421d864f054a03043e397fd1986197c67585ad2aaa32841d68071133e2edc68680450035033e03a8c35000a2d6400b864f2ff60e0c02b844100e633ac32f8079affa330a039c0c1089e01ca00bc00500ea01e432780cf3096030403a80790c9e33e461a8b59054a0e0c083801701fd033e3278b59186a2fe406791ef020d033e060984d020631dc013810480f301d461a8057018201e467580cf17f204462b78c76819f33e403a8c3516b20a9400280c1019e0e0c22080ff936a009c63b40cf8b7213d422a802280f333e400280750b7213d40608023252a330c03c8bf908aa044203cc075186a03042268c7680eb00142dc84f501821e343e3807500462fe42298c77070601e40c686411c7e2edc675832d0b3a10843468d0480f303042dc84f5004631dc013845300ae33e403c8bb708220ce407f864f019e276465040ff87062d648f78107135a330a067c0c118ee009c2388321023501e62cf80c118ee009c5ac807517f2015c3c687c7065a0e9c2198d0d26de193c07f89d908e2328202bc125084a03043228cf90c92328428185b909ea1f7400297dd2ffa50ac1c18cc319d6197c63b807900ea30d45ac8747017204ac68687491a0a033c5db832f104a01bc58784850e62015c8d340cf8fa60ef49f3837303f246745178abf10fe0c9c0678208825716742dc84f50d1e1e8c1408bb727ce373430186c50e7d01e6060864519f219246508005285633ac2ce81252fba2fe463b80c10f8e115c31f8641082a2edc58780791a0904962dc84f500460012086c02301e903b6259807b0cda46e2073c337077a17f41cf40d3882218ca01bd4a9010203b44e94033806e16dc1dd402b81da5332011c0330046034c0158ceb10163192069c0330fe61d34661880b18a500ae019802b07a6008c3f9874d0e6a1fd4327925f0f56034c5ac8d0d07aa130c07392a519f216840868473176d039e01987ab24be1fd4011802b01a631dc01383d3024a343426187f30e9a0f545ac87350c9e1f441c1812d01722edc197878f27ea01bc46b88d511b20c2424284810616244c4b797b310de075c1ad85531d422692069c7cd0c9e007c38d880b167231d415284c32a8e13ec6368677070611040348bdd02164fd446b88a712261552019c02b07a6008c3f9874d24be022404b80c1017a0234052801f12d604ac05b93e7015203bc4ca88d712de6184066402b80561fd401986770706008c3f9874d24be02240698097011a01a405240d38056026403a80b6806700ac01197c70046497c0608099017a0294044801f2f8a0c3403a8cd10642034c05b402b805600cc073402b80461fcc3a6870b0fea193c92f97c701ce06049da91830e260ab41fa832105ba09c4195802b16b234345fc80d318ed00ae3e3801f1016) (q (ReplayFast.packedGroup 6 0x526c0ce8513000600742bd875d00b63bdc0579108805700140478011000a007c2bd802b270e000c3e9805d00720baa015c0112326061c2bd9387004219dc00297fd000600743ae801f011e008c0159517140e4bec8b98fc1221a017c887402b8eba0e0c190825528ce06b2010c0212aaa0042010c0110af6532427a802b2fba4e1cb8185b32ffa000c3e9802d033600740fc8020805b105c29d402bae06067ca6387f080235ff400280f310161032000c001021e18f2003c0f500030014405800500060424003800500020e0c05b8089003612444519189252e02a4227807c800f00140008383011a02ec001809901220222000c005005a00cc0118245084a00bcbfe80030fa20e0c1d2838f05360f041c3838d072647bc2cd864f0002004402e880b007a13fc003936c8023202c04480a9013202ec39e830d065e05bc05680ef201606e40374001a3de193c2cd929505360574001874d0fa20e0c190802b0d464804000880b0076004401ec58b0112026405d8129012500ee05581a280030e0c2a582d3059613fc2858b67046e01ec00040378b22189a019d1ef0cf2007c3de402fa52a01f2016c005101602da013c5a1309a0e0c0b791ef0c9e008c212833327f222f4496940b2a662fca012c02705c500861c181ad28ce077200dc08901720232008c0b10ab6006c00882e509520a4c3e1401b8036156c3e8847101621cc407b80810356547c1f681df03c21fe200dc0b103590066c2680da802f008c04740118e6202c4292400f8e4e61b2005c047022a2bb2001c00300160214002400b9672000e07a802308a6002c1c180030fe21c2c37d936f23de1144212800518a631d45ee80b904b6580c17e830105ba105491880372152164c2068f588017000c9b780f523de008c2288453084a001418680250706023405b80a5017261ac0664009921e4e92001c01701ea008c3f7864f08a2114c21280050706000c186830f05ba02f450b8bdd2e3e1c6c5c3878f065a002471f8673079e31946298c47024e02e42d187591222245c4ad928910e231cc34f86a12816075c2518dca8013008c2288bdd2e3e2e1c1968453070631b49a08345068e14dc62380eb005a4a5462980b91b8e00ec021849d0ab61732001c0f50046114c1c1801708a21094002801b017a2f7438d800f00062e1c1dd971f0c0e1ef457686c5053e018463a8c730d1a190463680b318a619e404d4003801e03d4011845100362f7405e84530706005c3f784250faa00141a5832d00220c84576829f0816006471f867307f2051c0048c530066402c05c8c7507c63c940058003232600fa00cc0bd15da102c14f802308a22f74196878f06961f1c3278c6d003231943d385a1024631ca00cd29500322ac407d401181ea008c228801b17ba0cb41a5800f08a60e0c00b864f000a10542388c47004231b4075802d252a00442c9840d225100b605e8023084a007c63287c125ca0e9445f89468043008c2288bdd08a60e0c0028e3f0ce60fe40a38c650b2610343e08127043e404a007c43f003603d401187ef08a200141908aed001e00bc5c3400f853e00b45ee80bd00461094196840b0042003c0198c75007a1b1488b8c72807b1f1490c86be80670f6456e80fc803703d4012801b087e0c840238033004200bc06b40338046114405b841101520cb41d3820d019900964058004803703d401184530706005c3f78451084a001405b801b01520e9c01880252846366410f8201027e09b2012c023084a114401884530faa009401e81f8806302dc05483a7065a029408b86c701990096011845307061fbc22887d5001602a41c187d505d60d141f082270d7e1b1436f80cd2592011c29895df00b213ca005c7810c0e5c8c3e084b9156a13cc064800b2a89006e07a802308a202dc00b8425000a0eecb8f8607008e1ef414f86c507b2029433383bb001a034c16f401781ea001400b8025061a006c0068030803703d40118453000a00944058383061a006a018c02308a60e0c00283bb0c0e1f041e183c50f7a18d422885f50faa0e841f287ef0ad200cc2db849928420abc01880450082012c2b98113016a3de423e90868097117caef96e713ba0474887404581aa010600392ff2c761a1a012c0f5002e00141dd86070f7a1b1431a802308a21f541d0816b0c9e00942b4800d006603ec5ee8c6518da31d4c4195a2804b03d401184530706005c00283bb0c6a166c1f4816b0c9e10943ea929506ea03ec6368c53008618b44e7894909ae229c238850515d9005e07a802308a6001406f8451031a005c405830d016e02ec054801b012e01b4066401b831a02ec07a802307d205ac21287d5252a0dd40468043139e5d64079829f08e2011a00bc18d01ea008c229800501be0fa40b5864f0faa005c94a837501f631b462980430032273c23884d6803331b405e8b8718a600645764017831a03d401183e507d61fbc2288453000a007c00b80eb01f61f0425c8ab5004a06b200bc0f5004611440b5864f18ca31b45ee8b870b421f2cad187a7065a251c4248c7280132f740938c64800b0024021801701ea008c0208451008a2ac4327800517f21094060801b18ee33ac01381270096328497287612775012e00d8005018206bc00b80f5004601042288bf918ee1f445588ceb024e009c0fc84711a0a0b74190806d2016) (ReplayFast.packedGroup 5 0x2a007c0bd0042005400d800d002200ac012802f309a2e1c1c1816f0c8e1e3c230800f0c9e26ac4a1919908c61094b19402f802a006c00680bd005600940088021005e0e0c5c38c530f1e003c5e089ab18ca46643578b3925a62f72017c16f18a619642308b86805700540018c1480230044636401b802231b400d83830056010c2cf80bd0f1a0044072840d0b263adc01084f9002a000c38d87c7182a13d4629873b00531f9c011841d16720ccc62c82a50052163c632972d18e9006e0158043004202f400d986918e500ae00a9295011e1eac00a984d0706000c05e801f0212319402180870026042c000401b802a000c0088021166230446098dc7181d005606c8c7c8023036c9ad80210022038429e85930afe12ec1b79166802300447e180da8023036463e801f2a3d0026004801106e2001c05e40118012115400b40098012005404c8097016e0044c268677011a022405e896b26de0292008c099016e0ccc3e68009012e005400880210e3a0e0c21e81270056164c04684f70e76197c0178dbf0036168c7978911121e245c8f2887125120f2c80981d728160a94026402f803e4a6406e402baffa005605d8009002a025c32a86510706613404640158012025c05b809f004200541c18099309a03cc3d385a109f2034438e873d054a023c04680bd00aa0c340528749019a1a34a02804f1262178200ac4f9013210f43d3812700fe023c3b080be8013002400a86af06e2001c06140158132002494a859301e602f41b88007005e0c34214867d08aa04f488a85b53021002694a859301e6008438e893501a200ec015838308ae00e400a80991d26022439e82a50796023400480ba8057022404c8033061a00ac05b96052e5a0292019c033019500ee27b84f900c500e60628039013900ae01580bc8073031c04180a080670434c2680210e3a025403584f7308a030c15287cd084a1d24053894b0eb2019a015c3a50056001cc2680f30b2600be00380b70132022422a82d1061a10a488a828b139500ae0108371074e02a404c802b070600bc49a80ba805f0e9c054800d0086109c0b797d3129a495423b93a28057003402187cd004261340f6808901e6023406a82a50e7a15f40664021812609bc002400180022f7200ec00301b50046008942b0af60044010801d0c6a00ac0d3857b002200742d985a7000a007c27a802f01e219ea017c4b70a7500b69f384568057169c27a86350cee0e0c002801f2ffa000c3e9802b00461f040fc87ef005a017403b946705b20c92016c5030e620fc2015c1a10b4e36bc29d401d800a008433b80110af64e1c015985f2ffa464c0cd853b26c6))) (q (ReplayFast.packedGroup 3 0x3ca15801f0016547c021400b801e5f741c1942b003e042405e87c70f1a023c9ad802318ca197c212859d00222e1c005832f11ae2354bb88c750e9208a459c4011afba00b2005d7dd070603bc5c3971716710006015800118a613ec39d800b002a1f9c05e871b00220e0c639868d1672178c20e8016802302f438d80831671002e0008c5309f61cec05e87db002a0094006808f0e361f1c0218c730b3e1a3401483830106027a000c019017a000400687fd18fa13d41e9929500fa39fa000c383017a00945c3832f0026003c02180db011e014494a855b23de1b040118c6508ba009c21285cf18e600046be8037006a) (q (ReplayFast.packedGroup 2 0x1cec2cf84fb016e0c34152800f08ee581405280cd2e5a1a3438c8791012e012443e400f81120a9496988d7280a0332006c09f001e00340058001011e036c011842508aa00c2007c00f01b60034005800300121d24714816d01c5003e005800130fa2014051400d801a010a005c80b0003007406d800118da) (ReplayFast.packedGroup 1 0x2801d01b6000c000800706e20194047400381b6000c084800b00060024bee80d1309a0034000808f0046023405d84550112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40227 : (runProg 6 (evenMask 217) (s40227,get4 s40227 0) p40227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h87 h96 h100 h110 h112 h114 h120 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3269 64),Z7200,(R u1 Z4 1)⟩,⟨Z751,(R (R Z4344 u48 48) u112 112),Z751,Z751⟩,⟨Z1507,(R Z5494 u114 114),Z1507,Z1507⟩,⟨(R Z2241 u123 123),Z6338,(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R u1 Z180 1),Z3488,Z7426,(R u1 Z180 1)⟩,⟨(R u4 Z986 4),(R Z4960 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 Z1624 64),(R (R Z5642 u96 96) u114 114),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2448 u112 112),Z6549,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3649,Z7640,(R u1 Z389 1)⟩,⟨Z1182,(R (R Z5141 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u117 Z1903 117),(R Z5823 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6826,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3803,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1363,(R Z5342 u96 96),Z1363,Z1363⟩,⟨Z2034,Z6090,Z2034,Z2034⟩,⟨(R u121 Z2944 121),(R Z7005 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3337,Z7246,(R u65 Z25 65)⟩,⟨(R u78 Z785 78),(R Z4468 u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1546 78),Z5530,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6406,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩⟩,⟨⟨Z251,Z3536,Z7456,Z251⟩,⟨(R u53 Z1030 53),(R (R Z5022 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1723,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1723,Z1723⟩,⟨Z2582,Z6610,Z2582,Z2582⟩⟩,⟨⟨(R Z465 u14 14),Z3696,(R Z7663 u110 110),(R Z465 u14 14)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z5201 u48 48) u87 87) u112 112),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z1945,(R (R Z5853 u114 114) u120 120),Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z6902,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3854,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1392 u123 123),Z5371,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u57 Z2095 57),(R Z6150 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),(R Z7044 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3384,Z7290,(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,(R (R (R Z4650 u48 48) u112 112) u114 114),Z882,Z882⟩,⟨Z1567,(R Z5583 u120 120),Z1567,Z1567⟩,⟨Z2347,Z6458,Z2347,Z2347⟩⟩,⟨⟨Z306,Z3577,Z7512,Z306⟩,⟨Z1093,Z5074,Z1093,Z1093⟩,⟨Z1773,(R (R Z5733 u48 48) u112 112),Z1773,Z1773⟩,⟨(R Z2663 u123 123),Z6666,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z541,Z3732,Z7695,Z541⟩,⟨(R u121 Z1276 121),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1982,Z5974,Z1982,Z1982⟩,⟨(R u53 Z2819 53),Z6934,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z714,(R (R Z4096 u48 48) u112 112),Z714,Z714⟩,⟨Z1430,(R (R Z5404 u114 114) u120 120),Z1430,Z1430⟩,⟨Z2154,Z6210,Z2154,Z2154⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7108 u74 74),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3430,Z7365,(R u4 Z155 4)⟩,⟨Z941,Z4708,Z941,Z941⟩,⟨Z1607,(R (R Z5613 u96 96) u120 120),Z1607,Z1607⟩,⟨Z2420,Z6510,Z2420,Z2420⟩⟩,⟨⟨(R u4 Z347 4),Z3603,Z7576,(R u4 Z347 4)⟩,⟨Z1121,(R (R Z5108 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u4 Z1825 4),(R (R Z5773 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u120 120),(R Z6746 u74 74),(R (R (R Z2713 u100 100) u114 114) u120 120),(R (R (R Z2713 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3778,Z7794,(R u68 Z580 68)⟩,⟨Z1316,(R (R Z5308 u87 87) u120 120),Z1316,Z1316⟩,⟨Z2010,Z6034,Z2010,Z2010⟩,⟨(R u57 Z2914 57),Z6973,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z735,(R (R Z4232 u87 87) u114 114),Z735,Z735⟩,⟨Z1474,(R Z5441 u96 96),Z1474,Z1474⟩,⟨Z2210,(R Z6278 u110 110),Z2210,Z2210⟩,⟨(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R Z7168 u74 74) u110 110),(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3277 64),Z7227,(R u1 Z9 1)⟩,⟨Z755,(R Z4356 u120 120),Z755,Z755⟩,⟨Z1515,(R Z5505 u120 120),Z1515,Z1515⟩,⟨(R Z2264 u48 48),Z6358,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3495,Z7431,(R u65 Z206 65)⟩,⟨(R u68 Z999 68),Z4978,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1663 1),(R (R Z5649 u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u112 112),Z6557,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3675,Z7645,(R u1 Z398 1)⟩,⟨Z1187,(R (R Z5158 u48 48) u112 112),Z1187,Z1187⟩,⟨(R u117 Z1911 117),(R (R (R Z5841 u48 48) u112 112) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z6842,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3809,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1369,(R (R Z5346 u96 96) u114 114),Z1369,Z1369⟩,⟨(R Z2052 u48 48),(R Z6110 u74 74),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2950 57),(R Z7023 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,Z7259,(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z4509,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1555,(R (R Z5544 u48 48) u112 112),Z1555,Z1555⟩,⟨Z2310,Z6418,Z2310,Z2310⟩⟩,⟨⟨(R u78 Z262 78),Z3543,Z7462,(R u78 Z262 78)⟩,⟨(R u117 Z1058 117),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1734,(R Z5696 u114 114),Z1734,Z1734⟩,⟨Z2621,Z6630,Z2621,Z2621⟩⟩,⟨⟨Z514,Z3713,(R Z7674 u110 110),Z514⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5220 u87 87),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1962,(R (R Z5859 u114 114) u120 120),Z1962,Z1962⟩,⟨(R u53 Z2762 53),Z6907,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3868,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1396,Z5380,Z1396,Z1396⟩,⟨(R u121 Z2117 121),(R Z6164 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3024,(R Z7056 u74 74),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3390,Z7301,(R u4 (R u1 Z91 1) 4)⟩,⟨Z895,(R (R (R Z4657 u48 48) u112 112) u120 120),Z895,Z895⟩,⟨Z1571,(R (R Z5592 u96 96) u114 114),Z1571,Z1571⟩,⟨Z2365,Z6472,Z2365,Z2365⟩⟩,⟨⟨(R Z328 u87 87),Z3583,(R Z7527 u110 110),(R Z328 u87 87)⟩,⟨Z1103,Z5078,Z1103,Z1103⟩,⟨Z1789,(R (R Z5737 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2668,Z6682,Z2668,Z2668⟩⟩,⟨⟨Z546,Z3738,Z7706,Z546⟩,⟨Z1282,(R (R Z5262 u87 87) u114 114),Z1282,Z1282⟩,⟨Z1987,Z5986,Z1987,Z1987⟩,⟨(R u117 Z2843 117),Z6940,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z718,Z4127,Z718,Z718⟩,⟨(R Z1442 u96 96),(R Z5412 u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6226,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7114 u74 74) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3446,Z7383,(R u68 Z160 68)⟩,⟨(R Z964 u87 87),(R (R Z4914 u48 48) u112 112),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1612,(R (R Z5621 u96 96) u120 120),Z1612,Z1612⟩,⟨(R Z2425 u48 48),(R Z6518 u110 110),(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3620,Z7599,(R u68 Z361 68)⟩,⟨Z1125,(R Z5116 u96 96),Z1125,Z1125⟩,⟨(R u4 Z1833 4),(R (R (R Z5796 u48 48) u112 112) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u120 120),Z6767,(R (R (R Z2718 u100 100) u114 114) u120 120),(R (R (R Z2718 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z592 68),Z3784,Z7806,(R u68 Z592 68)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5319,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2018,Z6050,Z2018,Z2018⟩,⟨(R u57 Z2919 57),(R Z6978 u110 110),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z739,(R Z4251 u87 87),Z739,Z739⟩,⟨Z1485,(R (R Z5457 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2217,Z6298,Z2217,Z2217⟩,⟨(R u64 Z3221 64),Z7177,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,Z7231,(R u1 Z15 1)⟩,⟨Z764,(R Z4430 u96 96),Z764,Z764⟩,⟨(R u78 Z1532 78),(R Z5511 u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2271,Z6370,Z2271,Z2271⟩⟩,⟨⟨(R u65 Z213 65),Z3501,Z7438,(R u65 Z213 65)⟩,⟨(R u68 Z1008 68),(R (R Z4985 u96 96) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1692 65),(R (R Z5665 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6574,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3683,Z7649,(R u65 Z430 65)⟩,⟨Z1197,(R (R Z5175 u48 48) u112 112),Z1197,Z1197⟩,⟨Z1919,(R (R Z5845 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u117 Z2749 117),Z6872,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z639,Z3829,Z639,Z639⟩,⟨Z1375,(R Z5351 u96 96),Z1375,Z1375⟩,⟨Z2060,(R Z6124 u74 74),Z2060,Z2060⟩,⟨(R u57 Z2954 57),Z7028,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,Z7266,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4563 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1559,(R (R (R Z5566 u48 48) u112 112) u114 114),Z1559,Z1559⟩,⟨Z2320,(R Z6434 u110 110),Z2320,Z2320⟩⟩,⟨⟨(R u78 Z274 78),Z3550,Z7477,(R u78 Z274 78)⟩,⟨(R Z1070 u87 87),(R Z5042 u114 114),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1738,Z5706,Z1738,Z1738⟩,⟨Z2635,Z6646,Z2635,Z2635⟩⟩,⟨⟨Z523,Z3721,(R Z7682 u110 110),Z523⟩,⟨(R u57 Z1244 57),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z1971 u110 110),Z5914,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2789 117),(R Z6913 u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z706,Z3876,Z706,Z706⟩,⟨Z1407,(R (R Z5390 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u121 Z2125 121),Z6182,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3061,(R Z7071 u74 74),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,Z7332,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z915 u114 114),(R (R Z4666 u48 48) u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1592,(R Z5597 u96 96),Z1592,Z1592⟩,⟨Z2412,Z6482,Z2412,Z2412⟩⟩,⟨⟨(R Z333 u87 87),Z3589,Z7540,(R Z333 u87 87)⟩,⟨Z1110,Z5083,Z1110,Z1110⟩,⟨Z1805,(R Z5755 u114 114),Z1805,Z1805⟩,⟨Z2677,Z6716,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z555 4),Z3749,Z7735,(R u4 Z555 4)⟩,⟨Z1299,(R (R (R Z5270 u48 48) u87 87) u112 112),Z1299,Z1299⟩,⟨Z2001,Z5998,Z2001,Z2001⟩,⟨Z2866,Z6952,Z2866,Z2866⟩⟩,⟨⟨Z722,(R (R Z4164 u48 48) u112 112),Z722,Z722⟩,⟨(R Z1446 u96 96),(R (R Z5424 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6246,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7126 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3467,Z7399,(R u68 Z165 68)⟩,⟨(R Z969 u87 87),(R Z4936 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u64 Z1616 64),(R Z5630 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2440,Z6533,Z2440,Z2440⟩⟩,⟨⟨(R u68 Z371 68),Z3633,(R Z7619 u110 110),(R u68 Z371 68)⟩,⟨Z1134,(R Z5126 u96 96),Z1134,Z1134⟩,⟨(R u4 Z1838 4),(R (R Z5801 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6791,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z618,Z3791,Z7840,Z618⟩,⟨Z1341,(R Z5327 u96 96),Z1341,Z1341⟩,⟨Z2025,Z6062,Z2025,Z2025⟩,⟨(R u57 Z2927 57),Z6984,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z743,Z4272,Z743,Z743⟩,⟨Z1497,(R (R Z5474 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2224,Z6309,Z2224,Z2224⟩,⟨(R (R Z3258 u123 123) u128 128),Z7186,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7236,(R u65 Z21 65)⟩,⟨(R (R Z781 u14 14) u48 48),(R (R (R Z4444 u48 48) u96 96) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u78 Z1536 78),(R Z5518 u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6386 u110 110),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨Z225,Z3527,(R Z7449 u110 110),Z225⟩,⟨(R u68 Z1015 68),Z5000,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1703 65),(R (R Z5680 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6581,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z456,Z3689,(R Z7656 u110 110),Z456⟩,⟨Z1205,Z5186,Z1205,Z1205⟩,⟨Z1935,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1935,Z1935⟩,⟨(R u53 Z2754 53),(R Z6889 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z651,Z3837,Z651,Z651⟩,⟨Z1384,(R (R Z5366 u48 48) u112 112),Z1384,Z1384⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6134 u74 74),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3001 57),(R Z7037 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3376,(R Z7279 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,(R Z4626 u114 114),Z864,Z864⟩,⟨Z1563,(R (R Z5570 u48 48) u112 112),Z1563,Z1563⟩,⟨(R Z2342 u110 110),Z6453,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨Z301,Z3570,Z7502,Z301⟩,⟨Z1084,(R (R Z5060 u87 87) u96 96),Z1084,Z1084⟩,⟨(R Z1763 u114 114),(R Z5721 u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2646,(R Z6658 u110 110),Z2646,Z2646⟩⟩,⟨⟨Z531,Z3726,Z7689,Z531⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5240 u48 48) u87 87) u96 96) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1975 u110 110),(R Z5958 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2808 53),Z6921,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z710,Z3882,Z710,Z710⟩,⟨Z1420,(R (R Z5400 u48 48) u112 112),Z1420,Z1420⟩,⟨Z2136,Z6194,Z2136,Z2136⟩,⟨Z3072,(R Z7089 u74 74),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3424,Z7341,(R u4 Z149 4)⟩,⟨Z922,(R (R Z4672 u48 48) u112 112),Z922,Z922⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5604 u96 96) u120 120),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2416,Z6494,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z340 4),Z3595,Z7568,(R u4 Z340 4)⟩,⟨Z1116,Z5090,Z1116,Z1116⟩,⟨(R Z1815 u100 100),(R (R Z5769 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2690,Z6725,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z563 4),Z3756,Z7785,(R u4 Z563 4)⟩,⟨Z1310,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z1310,Z1310⟩,⟨Z2005,(R Z6014 u110 110),Z2005,Z2005⟩,⟨(R u64 Z2877 64),Z6965,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z731,(R Z4196 u87 87),Z731,Z731⟩,⟨Z1470,(R Z5434 u96 96),Z1470,Z1470⟩,⟨Z2196,Z6258,Z2196,Z2196⟩,⟨(R u64 Z3170 64),(R Z7143 u74 74),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3472,Z7421,(R u68 Z171 68)⟩,⟨(R u4 Z978 4),(R Z4946 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1620,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1620,Z1620⟩,⟨Z2444,Z6541,Z2444,Z2444⟩⟩,⟨⟨(R u68 Z378 68),Z3642,Z7634,(R u68 Z378 68)⟩,⟨Z1151,(R (R Z5131 u48 48) u112 112),Z1151,Z1151⟩,⟨(R u53 Z1879 53),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z6820,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z622 u14 14),Z3795,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1349,Z5338,Z1349,Z1349⟩,⟨Z2029,Z6077,Z2029,Z2029⟩,⟨(R u121 Z2940 121),(R Z6997 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z747,(R Z4290 u114 114),Z747,Z747⟩,⟨Z1501,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1501,Z1501⟩,⟨Z2233,Z6322,Z2233,Z2233⟩,⟨(R Z3263 u123 123),Z7194,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3271 64),Z7209,(R u1 Z5 1)⟩,⟨Z752,(R Z4346 u114 114),Z752,Z752⟩,⟨Z1509,(R Z5496 u114 114),Z1509,Z1509⟩,⟨Z2242,Z6342,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z181 1),Z3489,Z7428,(R u1 Z181 1)⟩,⟨(R u4 Z987 4),Z4965,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u64 Z1625 64),(R Z5645 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2449 u112 112),Z6550,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3651,Z7641,(R u1 Z392 1)⟩,⟨Z1184,(R Z5142 u114 114),Z1184,Z1184⟩,⟨(R u117 Z1905 117),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),Z6827,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3805,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1364,(R Z5343 u96 96),Z1364,Z1364⟩,⟨Z2036,Z6094,Z2036,Z2036⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7006,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3339,Z7251,(R u65 Z26 65)⟩,⟨(R u78 Z786 78),Z4472,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1548 u96 96),Z5531,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2295,Z6409,Z2295,Z2295⟩⟩,⟨⟨(R Z253 u14 14),Z3538,(R Z7457 u110 110),(R Z253 u14 14)⟩,⟨(R u53 Z1032 53),(R (R Z5029 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1724,(R (R Z5690 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2583,(R Z6614 u110 110),Z2583,Z2583⟩⟩,⟨⟨(R Z466 u14 14),Z3707,Z7665,(R Z466 u14 14)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5209 u87 87) u96 96),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1949,(R Z5854 u114 114),Z1949,Z1949⟩,⟨(R u53 Z2759 53),Z6904,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z3856,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R Z1393 u123 123),Z5374,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u57 Z2102 57),(R (R Z6154 u74 74) u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),(R Z7047 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z7295,Z88⟩,⟨Z885,(R (R (R Z4652 u48 48) u112 112) u114 114),Z885,Z885⟩,⟨Z1568,(R Z5588 u96 96),Z1568,Z1568⟩,⟨Z2353,Z6462,Z2353,Z2353⟩⟩,⟨⟨Z307,Z3579,Z7516,Z307⟩,⟨Z1098,(R Z5075 u96 96),Z1098,Z1098⟩,⟨Z1782,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1782,Z1782⟩,⟨(R Z2665 u123 123),Z6668,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z543,Z3733,Z7699,Z543⟩,⟨(R u121 Z1277 121),(R (R Z5254 u87 87) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1984,Z5978,Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z6935,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z715,Z4104,Z715,Z715⟩,⟨Z1435,(R Z5405 u114 114),Z1435,Z1435⟩,⟨Z2157,Z6214,Z2157,Z2157⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z7109 u74 74),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3441,Z7368,(R u4 Z156 4)⟩,⟨Z942,Z4731,Z942,Z942⟩,⟨Z1608,(R Z5615 u96 96),Z1608,Z1608⟩,⟨Z2421,Z6513,Z2421,Z2421⟩⟩,⟨⟨(R u4 Z351 4),Z3613,Z7582,(R u4 Z351 4)⟩,⟨Z1122,Z5113,Z1122,Z1122⟩,⟨(R u4 Z1827 4),(R Z5777 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u120 120),Z6752,(R (R (R Z2715 u100 100) u114 114) u120 120),(R (R (R Z2715 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3780,Z7797,(R u68 Z581 68)⟩,⟨Z1319,(R (R Z5309 u87 87) u120 120),Z1319,Z1319⟩,⟨Z2012,Z6038,Z2012,Z2012⟩,⟨(R u57 Z2916 57),Z6974,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z736,(R Z4236 u87 87),Z736,Z736⟩,⟨Z1475,(R Z5442 u96 96),Z1475,Z1475⟩,⟨Z2212,Z6282,Z2212,Z2212⟩,⟨(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z7170 u74 74),(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3279 64),Z7228,(R u1 Z12 1)⟩,⟨Z756,Z4368,Z756,Z756⟩,⟨Z1518,Z5507,Z1518,Z1518⟩,⟨Z2266,Z6361,Z2266,Z2266⟩⟩,⟨⟨(R u65 Z207 65),Z3496,Z7432,(R u65 Z207 65)⟩,⟨(R u68 Z1002 68),(R Z4979 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u1 Z1666 1),(R (R Z5656 u48 48) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6561,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z424 65),Z3677,Z7646,(R u65 Z424 65)⟩,⟨Z1190,(R (R Z5165 u48 48) u112 112),Z1190,Z1190⟩,⟨(R u117 Z1913 117),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6850,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3823,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1370,(R Z5347 u96 96),Z1370,Z1370⟩,⟨Z2053,(R Z6114 u74 74),Z2053,Z2053⟩,⟨(R u57 Z2951 57),Z7024,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z7260,(R u65 Z30 65)⟩,⟨Z833,Z4511,Z833,Z833⟩,⟨Z1556,(R (R Z5552 u48 48) u112 112),Z1556,Z1556⟩,⟨Z2316,Z6422,Z2316,Z2316⟩⟩,⟨⟨(R u78 Z263 78),Z3546,Z7468,(R u78 Z263 78)⟩,⟨(R u117 Z1059 117),(R (R Z5039 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1735,(R Z5697 u114 114),Z1735,Z1735⟩,⟨Z2622,Z6634,Z2622,Z2622⟩⟩,⟨⟨Z515,Z3716,Z7675,Z515⟩,⟨Z1235,(R Z5221 u87 87),Z1235,Z1235⟩,⟨Z1963,(R Z5860 u114 114),Z1963,Z1963⟩,⟨(R u53 Z2763 53),Z6909,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z3873,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1398,(R (R Z5383 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u121 Z2119 121),Z6170,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3052,(R Z7062 u74 74),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3412,(R Z7303 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z911,(R (R (R Z4658 u48 48) u112 112) u120 120),Z911,Z911⟩,⟨Z1572,(R Z5593 u96 96),Z1572,Z1572⟩,⟨(R (R Z2370 u14 14) u48 48),Z6474,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨Z329,Z3585,Z7533,Z329⟩,⟨Z1104,Z5080,Z1104,Z1104⟩,⟨Z1790,(R Z5741 u114 114),Z1790,Z1790⟩,⟨Z2670,(R Z6690 u110 110),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z548 4),Z3739,(R Z7719 u110 110),(R u4 Z548 4)⟩,⟨Z1288,(R Z5263 u87 87),Z1288,Z1288⟩,⟨Z1990,Z5989,Z1990,Z1990⟩,⟨(R u117 Z2844 117),(R Z6942 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z719,Z4128,Z719,Z719⟩,⟨(R Z1443 u96 96),(R Z5414 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6234,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7115 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3449,(R Z7384 u110 110),(R u68 Z161 68)⟩,⟨(R Z966 u87 87),(R Z4923 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u64 Z1613 64),(R Z5623 u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2426 u48 48),Z6522,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3621,(R Z7601 u110 110),(R u68 Z365 68)⟩,⟨Z1126,(R Z5119 u96 96),Z1126,Z1126⟩,⟨(R u4 Z1834 4),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z6773,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z599,Z3786,Z7821,Z599⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5320 u48 48) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2021,Z6054,Z2021,Z2021⟩,⟨(R u57 Z2920 57),Z6979,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z740,(R Z4252 u87 87),Z740,Z740⟩,⟨Z1487,Z5462,Z1487,Z1487⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨Z3228,Z7180,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,Z7232,(R u1 Z17 1)⟩,⟨Z766,(R (R (R Z4441 u48 48) u96 96) u112 112),Z766,Z766⟩,⟨Z1533,(R Z5513 u96 96),Z1533,Z1533⟩,⟨Z2272,Z6374,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z214 65),Z3503,Z7442,(R u65 Z214 65)⟩,⟨(R u68 Z1010 68),(R Z4986 u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1694 65),Z5671,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6577,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3684,Z7650,(R u65 Z431 65)⟩,⟨Z1198,(R (R Z5176 u48 48) u112 112),Z1198,Z1198⟩,⟨Z1924,(R (R Z5846 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R Z6884 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z641,Z3830,Z641,Z641⟩,⟨Z1378,(R (R Z5356 u48 48) u112 112),Z1378,Z1378⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6126 u74 74),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2955 57),(R Z7031 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,Z7272,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z4564 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1560,(R (R Z5567 u48 48) u112 112),Z1560,Z1560⟩,⟨Z2321,Z6438,Z2321,Z2321⟩⟩,⟨⟨Z277,Z3563,(R Z7479 u110 110),Z277⟩,⟨Z1076,(R Z5053 u120 120),Z1076,Z1076⟩,⟨Z1743,Z5707,Z1743,Z1743⟩,⟨Z2636,Z6653,Z2636,Z2636⟩⟩,⟨⟨Z525,Z3722,(R Z7683 u110 110),Z525⟩,⟨(R u57 Z1248 57),(R Z5234 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1972 u110 110),Z5923,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6915,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨Z707,Z3877,Z707,Z707⟩,⟨Z1415,(R (R (R Z5397 u48 48) u112 112) u114 114),Z1415,Z1415⟩,⟨(R u121 Z2126 121),Z6186,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3069 64),(R Z7076 u74 74),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,Z7333,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z916 u114 114),(R (R Z4668 u48 48) u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1595,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1595,Z1595⟩,⟨Z2413,Z6486,Z2413,Z2413⟩⟩,⟨⟨Z334,Z3591,(R Z7553 u110 110),Z334⟩,⟨Z1113,Z5086,Z1113,Z1113⟩,⟨Z1808,(R (R Z5761 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2678,Z6719,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z557 4),Z3750,Z7742,(R u4 Z557 4)⟩,⟨Z1300,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1300,Z1300⟩,⟨Z2002,Z6002,Z2002,Z2002⟩,⟨(R u64 Z2873 64),Z6953,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z723,(R Z4174 u120 120),Z723,Z723⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨Z2189,Z6250,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7131 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3469,Z7405,(R u68 Z166 68)⟩,⟨Z970,Z4938,Z970,Z970⟩,⟨Z1617,(R (R (R (R Z5632 u48 48) u96 96) u112 112) u114 114),Z1617,Z1617⟩,⟨Z2441,Z6534,Z2441,Z2441⟩⟩,⟨⟨(R u68 Z372 68),Z3637,Z7621,(R u68 Z372 68)⟩,⟨Z1135,Z5127,Z1135,Z1135⟩,⟨Z1839,(R Z5802 u114 114),Z1839,Z1839⟩,⟨(R u53 Z2731 53),Z6796,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z619,Z3792,Z619,Z619⟩,⟨Z1346,Z5329,Z1346,Z1346⟩,⟨Z2026,Z6066,Z2026,Z2026⟩,⟨(R u57 Z2928 57),Z6986,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z744,Z4276,Z744,Z744⟩,⟨Z1498,Z5476,Z1498,Z1498⟩,⟨Z2226,Z6310,Z2226,Z2226⟩,⟨(R (R Z3259 u123 123) u128 128),Z7190,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z7238,(R u65 Z22 65)⟩,⟨(R (R Z782 u14 14) u48 48),(R (R Z4446 u96 96) u114 114),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u78 Z1543 78),(R Z5519 u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6390,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨Z228,Z3530,Z7450,Z228⟩,⟨(R u68 Z1016 68),(R (R Z5005 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1706,Z5685,Z1706,Z1706⟩,⟨Z2573,Z6594,Z2573,Z2573⟩⟩,⟨⟨(R Z461 u14 14),Z3690,Z7657,(R Z461 u14 14)⟩,⟨Z1207,(R Z5188 u120 120),Z1207,Z1207⟩,⟨Z1937,(R (R Z5850 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R Z6892 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3839,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1389 u123 123),(R Z5367 u114 114),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2083,(R Z6138 u74 74),Z2083,Z2083⟩,⟨(R u57 Z3002 57),(R Z7038 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3378,Z7280,(R u4 (R u1 Z39 1) 4)⟩,⟨Z873,(R Z4628 u114 114),Z873,Z873⟩,⟨Z1564,(R (R Z5571 u48 48) u112 112),Z1564,Z1564⟩,⟨(R Z2344 u110 110),Z6454,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨Z302,Z3572,Z7506,Z302⟩,⟨Z1087,(R (R (R Z5066 u48 48) u87 87) u112 112),Z1087,Z1087⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5725 u48 48) u112 112),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2649,(R Z6660 u110 110),Z2649,Z2649⟩⟩,⟨⟨Z535,Z3727,Z7691,Z535⟩,⟨(R u121 Z1270 121),(R (R (R Z5241 u87 87) u96 96) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1976 u110 110),Z5962,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2809 53),Z6924,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z711,Z3884,Z711,Z711⟩,⟨Z1423,(R (R Z5401 u48 48) u112 112),Z1423,Z1423⟩,⟨Z2147,Z6202,Z2147,Z2147⟩,⟨Z3098,(R Z7093 u74 74),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3425,Z7343,(R u4 Z152 4)⟩,⟨Z935,(R Z4674 u114 114),Z935,Z935⟩,⟨(R Z1602 u96 96),(R Z5606 u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2417,Z6498,Z2417,Z2417⟩⟩,⟨⟨(R u4 Z341 4),Z3596,Z7569,(R u4 Z341 4)⟩,⟨Z1117,(R (R Z5095 u48 48) u112 112),Z1117,Z1117⟩,⟨(R Z1816 u100 100),(R (R (R Z5770 u48 48) u112 112) u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2691,(R Z6734 u74 74),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z564 4),Z3757,(R Z7787 u110 110),(R u4 Z564 4)⟩,⟨Z1311,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1311,Z1311⟩,⟨Z2007,Z6018,Z2007,Z2007⟩,⟨Z2878,(R Z6967 u110 110),Z2878,Z2878⟩⟩,⟨⟨Z732,(R (R Z4204 u87 87) u96 96),Z732,Z732⟩,⟨Z1471,(R Z5435 u96 96),Z1471,Z1471⟩,⟨Z2198,Z6262,Z2198,Z2198⟩,⟨(R u64 Z3171 64),(R Z7146 u74 74),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3475,Z7423,(R (R u68 Z174 68) u100 100)⟩,⟨(R u4 Z980 4),Z4951,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 Z1621 64),(R (R (R Z5636 u48 48) u96 96) u112 112),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2445,Z6542,Z2445,Z2445⟩⟩,⟨⟨(R u68 Z379 68),Z3644,Z7635,(R u68 Z379 68)⟩,⟨Z1153,Z5133,Z1153,Z1153⟩,⟨(R u53 Z1885 53),(R (R Z5820 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z6821,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3799,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1358,Z5339,Z1358,Z1358⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨(R u121 Z2941 121),Z6998,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z748,(R Z4292 u114 114),Z748,Z748⟩,⟨Z1502,(R (R Z5491 u48 48) u112 112),Z1502,Z1502⟩,⟨(R Z2236 u123 123),Z6326,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u64 Z3265 64),Z7196,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3273 64),Z7220,(R u1 Z7 1)⟩,⟨Z753,Z4350,Z753,Z753⟩,⟨Z1511,Z5500,Z1511,Z1511⟩,⟨Z2245,Z6350,Z2245,Z2245⟩⟩,⟨⟨(R u1 Z186 1),Z3491,Z7429,(R u1 Z186 1)⟩,⟨(R u4 Z989 4),(R Z4966 u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u64 Z1626 64),(R Z5646 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2450 u112 112),(R Z6553 u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u1 Z395 1),Z3658,Z7643,(R u1 Z395 1)⟩,⟨Z1185,Z5143,Z1185,Z1185⟩,⟨(R u117 Z1907 117),(R (R (R (R Z5839 u48 48) u112 112) u114 114) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z6833,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3806,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1367,(R Z5344 u96 96),Z1367,Z1367⟩,⟨Z2040,(R Z6102 u74 74),Z2040,Z2040⟩,⟨(R u57 Z2948 57),Z7010,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,(R Z7253 u110 110),(R u65 Z27 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4486 u48 48) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1553,(R (R Z5535 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2299,Z6410,Z2299,Z2299⟩⟩,⟨⟨(R Z254 u14 14),Z3539,Z7459,(R Z254 u14 14)⟩,⟨(R u53 Z1038 53),(R (R (R Z5036 u48 48) u112 112) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1726,(R (R Z5691 u48 48) u112 112),Z1726,Z1726⟩,⟨Z2585,Z6618,Z2585,Z2585⟩⟩,⟨⟨Z493,Z3710,Z7667,Z493⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z5215 u48 48) u87 87) u112 112),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z1954,(R Z5855 u114 114),Z1954,Z1954⟩,⟨(R u53 Z2760 53),Z6905,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z3861,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1394,(R (R Z5375 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u121 Z2112 121),(R Z6158 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3014 57),(R Z7051 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3386,Z7296,(R u4 (R u1 Z89 1) 4)⟩,⟨Z887,(R (R Z4654 u48 48) u112 112),Z887,Z887⟩,⟨Z1569,(R Z5590 u96 96),Z1569,Z1569⟩,⟨Z2354,Z6466,Z2354,Z2354⟩⟩,⟨⟨Z316,Z3581,Z7523,Z316⟩,⟨Z1100,Z5076,Z1100,Z1100⟩,⟨Z1787,(R (R Z5735 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2666,(R Z6674 u110 110),Z2666,Z2666⟩⟩,⟨⟨Z544,Z3735,(R Z7701 u110 110),Z544⟩,⟨(R u121 Z1279 121),(R Z5257 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1985,Z5981,Z1985,Z1985⟩,⟨(R u53 Z2821 53),Z6936,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z716,(R Z4124 u87 87),Z716,Z716⟩,⟨Z1436,Z5409,Z1436,Z1436⟩,⟨Z2161,(R Z6218 u110 110),Z2161,Z2161⟩,⟨(R (R Z3104 u122 122) u128 128),(R Z7111 u74 74),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3443,Z7371,(R u4 Z157 4)⟩,⟨Z943,Z4905,Z943,Z943⟩,⟨Z1609,(R (R (R Z5618 u48 48) u96 96) u112 112),Z1609,Z1609⟩,⟨(R Z2423 u48 48),Z6514,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3614,Z7586,(R u4 Z352 4)⟩,⟨Z1123,Z5114,Z1123,Z1123⟩,⟨(R u4 Z1828 4),(R Z5785 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6758,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u68 Z589 68),Z3782,Z7801,(R u68 Z589 68)⟩,⟨Z1325,(R Z5312 u87 87),Z1325,Z1325⟩,⟨Z2013,Z6042,Z2013,Z2013⟩,⟨(R u57 Z2917 57),Z6975,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z737,(R (R Z4238 u87 87) u120 120),Z737,Z737⟩,⟨Z1476,(R (R Z5447 u48 48) u112 112),Z1476,Z1476⟩,⟨Z2215,Z6286,Z2215,Z2215⟩,⟨(R (R Z3209 u110 110) u122 122),Z7173,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3282 64),Z7229,(R u1 Z13 1)⟩,⟨Z757,(R (R Z4396 u48 48) u112 112),Z757,Z757⟩,⟨(R Z1526 u14 14),(R Z5509 u96 96),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2267 u48 48),Z6362,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3498,Z7434,(R u65 Z208 65)⟩,⟨(R u68 Z1004 68),(R Z4981 u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1680,Z5661,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6562,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3680,Z7647,(R u65 Z427 65)⟩,⟨Z1191,(R (R (R Z5172 u48 48) u112 112) u114 114),Z1191,Z1191⟩,⟨(R u117 Z1914 117),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z6854,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3826,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1372,(R (R Z5348 u96 96) u120 120),Z1372,Z1372⟩,⟨(R Z2055 u48 48),(R Z6118 u74 74),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2952 57),Z7025,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,(R Z7261 u110 110),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4536,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1557,(R (R Z5559 u48 48) u112 112),Z1557,Z1557⟩,⟨Z2318,Z6426,Z2318,Z2318⟩⟩,⟨⟨(R u78 Z268 78),Z3547,(R Z7475 u110 110),(R u78 Z268 78)⟩,⟨(R u117 Z1067 117),(R (R Z5040 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1736,Z5700,Z1736,Z1736⟩,⟨Z2623,(R Z6638 u110 110),Z2623,Z2623⟩⟩,⟨⟨Z517,Z3718,Z7676,Z517⟩,⟨(R u57 Z1239 57),(R (R Z5222 u87 87) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1966,Z5866,Z1966,Z1966⟩,⟨(R u117 Z2787 117),Z6910,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z3874,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1401,(R Z5386 u120 120),Z1401,Z1401⟩,⟨(R u121 Z2121 121),Z6174,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3057 64),(R Z7066 u74 74),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3413,Z7304,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z913 u114 114),(R (R (R Z4659 u48 48) u112 112) u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1573,(R (R Z5594 u96 96) u120 120),Z1573,Z1573⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z6478 u110 110),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R Z330 u87 87),Z3586,(R Z7535 u110 110),(R Z330 u87 87)⟩,⟨Z1107,(R (R Z5081 u48 48) u112 112),Z1107,Z1107⟩,⟨Z1791,Z5745,Z1791,Z1791⟩,⟨Z2671,(R Z6694 u110 110),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z551 4),Z3741,Z7721,(R u4 Z551 4)⟩,⟨Z1291,(R (R Z5264 u87 87) u120 120),Z1291,Z1291⟩,⟨Z1995,Z5990,Z1995,Z1995⟩,⟨(R u117 Z2846 117),Z6943,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z720,(R Z4138 u96 96),Z720,Z720⟩,⟨Z1444,Z5416,Z1444,Z1444⟩,⟨(R (R Z2186 u74 74) u122 122),Z6238,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7116 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3462,Z7386,(R u68 Z162 68)⟩,⟨Z967,(R (R Z4924 u87 87) u96 96),Z967,Z967⟩,⟨Z1614,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1614,Z1614⟩,⟨Z2438,Z6526,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z366 68),Z3629,Z7602,(R u68 Z366 68)⟩,⟨Z1127,(R (R (R Z5120 u48 48) u96 96) u112 112),Z1127,Z1127⟩,⟨(R u4 Z1836 4),(R (R Z5799 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2723 53),Z6781,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z612,Z3787,(R Z7837 u110 110),Z612⟩,⟨(R (R Z1339 u74 74) u122 122),Z5324,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2023,Z6058,Z2023,Z2023⟩,⟨(R u57 Z2922 57),Z6980,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z741,Z4254,Z741,Z741⟩,⟨Z1495,Z5465,Z1495,Z1495⟩,⟨Z2220,Z6304,Z2220,Z2220⟩,⟨Z3237,Z7182,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R Z7234 u110 110),(R u1 Z18 1)⟩,⟨(R Z779 u14 14),(R (R (R Z4442 u48 48) u96 96) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u78 Z1534 78),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2278,Z6378,Z2278,Z2278⟩⟩,⟨⟨(R u65 Z218 65),Z3505,Z7444,(R u65 Z218 65)⟩,⟨(R u68 Z1012 68),(R Z4990 u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1698 65),(R (R Z5673 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6578,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z436 u74 74),Z3686,Z7654,(R Z436 u74 74)⟩,⟨Z1202,(R (R Z5177 u48 48) u112 112),Z1202,Z1202⟩,⟨Z1925,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1925,Z1925⟩,⟨(R u117 Z2752 117),(R Z6885 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z644,Z3833,Z644,Z644⟩,⟨Z1379,Z5361,Z1379,Z1379⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6129 u74 74),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2956 57),(R Z7032 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3373,Z7276,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z851 65),(R Z4568 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1561,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1561,Z1561⟩,⟨Z2334,Z6442,Z2334,Z2334⟩⟩,⟨⟨Z281,Z3566,(R Z7483 u110 110),Z281⟩,⟨Z1079,(R Z5058 u87 87),Z1079,Z1079⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5710 u48 48) u112 112),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2639,Z6654,Z2639,Z2639⟩⟩,⟨⟨Z526,Z3724,Z7685,Z526⟩,⟨(R u57 Z1253 57),(R (R Z5235 u87 87) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1973,Z5931,Z1973,Z1973⟩,⟨Z2806,Z6917,Z2806,Z2806⟩⟩,⟨⟨Z708,Z3879,Z708,Z708⟩,⟨Z1418,(R (R Z5398 u48 48) u112 112),Z1418,Z1418⟩,⟨(R u121 Z2128 121),Z6190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3070 64),(R Z7080 u74 74),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3420,Z7337,(R u4 Z144 4)⟩,⟨Z917,(R (R Z4670 u48 48) u112 112),Z917,Z917⟩,⟨Z1598,(R (R Z5602 u96 96) u114 114),Z1598,Z1598⟩,⟨Z2414,Z6488,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z335 4),Z3593,Z7555,(R u4 Z335 4)⟩,⟨Z1114,Z5087,Z1114,Z1114⟩,⟨(R Z1813 u100 100),(R Z5762 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,Z6720,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z560 4),Z3753,Z7757,(R u4 Z560 4)⟩,⟨Z1302,(R (R (R (R Z5292 u48 48) u87 87) u112 112) u114 114),Z1302,Z1302⟩,⟨Z2003,Z6006,Z2003,Z2003⟩,⟨(R u64 Z2874 64),Z6959,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z729,Z4186,Z729,Z729⟩,⟨Z1450,(R Z5431 u96 96),Z1450,Z1450⟩,⟨Z2194,Z6253,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7139 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3470,Z7411,(R u68 Z168 68)⟩,⟨(R u4 Z973 4),(R Z4939 u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1618,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1618,Z1618⟩,⟨Z2442,Z6537,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z373 68),Z3639,Z7630,(R u68 Z373 68)⟩,⟨Z1137,Z5128,Z1137,Z1137⟩,⟨Z1871,(R (R (R Z5817 u48 48) u112 112) u114 114),Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6798,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3793,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1347,Z5330,Z1347,Z1347⟩,⟨Z2027,Z6070,Z2027,Z2027⟩,⟨(R u57 Z2929 57),Z6990,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z745,(R (R Z4286 u48 48) u112 112),Z745,Z745⟩,⟨Z1499,Z5486,Z1499,Z1499⟩,⟨Z2228,Z6314,Z2228,Z2228⟩,⟨(R (R Z3260 u123 123) u128 128),Z7191,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,Z7242,(R u65 Z23 65)⟩,⟨(R Z783 u48 48),(R (R Z4456 u96 96) u120 120),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1544,(R Z5520 u96 96),Z1544,Z1544⟩,⟨(R Z2292 u100 100),Z6394,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨(R Z249 u14 14),Z3531,Z7451,(R Z249 u14 14)⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨Z1712,Z5686,Z1712,Z1712⟩,⟨Z2576,Z6602,Z2576,Z2576⟩⟩,⟨⟨(R Z462 u14 14),Z3691,Z7658,(R Z462 u14 14)⟩,⟨Z1208,(R Z5189 u120 120),Z1208,Z1208⟩,⟨Z1939,(R (R Z5851 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u53 Z2756 53),(R Z6895 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3840,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1390 u123 123),Z5368,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u57 Z2086 57),(R Z6142 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3003 57),(R Z7041 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3380,Z7281,(R u68 (R u65 Z62 65) 68)⟩,⟨Z877,Z4632,Z877,Z877⟩,⟨Z1565,(R Z5572 u114 114),Z1565,Z1565⟩,⟨(R Z2345 u110 110),Z6456,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨Z303,Z3574,(R Z7508 u110 110),Z303⟩,⟨Z1088,(R Z5071 u87 87),Z1088,Z1088⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R Z2660 u123 123),Z6661,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z538,Z3729,Z7692,Z538⟩,⟨(R u121 Z1271 121),(R (R Z5245 u87 87) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1977,Z5966,Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z6926,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z712,Z3886,Z712,Z712⟩,⟨Z1424,(R (R Z5402 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2149,Z6206,Z2149,Z2149⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7105 u74 74),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3427,Z7347,(R u4 Z153 4)⟩,⟨Z938,(R Z4676 u114 114),Z938,Z938⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5609 u96 96),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2418,Z6502,Z2418,Z2418⟩⟩,⟨⟨(R u4 Z345 4),Z3601,Z7572,(R u4 Z345 4)⟩,⟨Z1119,Z5101,Z1119,Z1119⟩,⟨Z1817,(R (R Z5771 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2692,(R Z6736 u74 74),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z566 4),Z3763,Z7788,(R u4 Z566 4)⟩,⟨Z1313,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1313,Z1313⟩,⟨Z2008,Z6022,Z2008,Z2008⟩,⟨(R u64 Z2879 64),Z6971,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z733,(R Z4224 u87 87),Z733,Z733⟩,⟨Z1472,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1472,Z1472⟩,⟨Z2206,Z6266,Z2206,Z2206⟩,⟨(R u64 Z3174 64),(R (R Z7159 u74 74) u110 110),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨Z175,Z3477,Z7424,Z175⟩,⟨(R u4 Z982 4),Z4952,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 Z1622 64),(R (R (R Z5637 u48 48) u96 96) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2446,Z6545,Z2446,Z2446⟩⟩,⟨⟨Z384,Z3645,Z7637,Z384⟩,⟨Z1154,Z5136,Z1154,Z1154⟩,⟨(R u53 Z1891 53),(R (R Z5821 u48 48) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),Z6823,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3800,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1359,(R Z5340 u96 96),Z1359,Z1359⟩,⟨Z2031,Z6082,Z2031,Z2031⟩,⟨(R u121 Z2942 121),Z7003,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z749,Z4294,Z749,Z749⟩,⟨Z1504,(R (R Z5492 u48 48) u112 112),Z1504,Z1504⟩,⟨(R Z2238 u123 123),Z6330,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u64 Z3266 64),(R Z7198 u110 110),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3275 64),Z7221,(R u1 Z8 1)⟩,⟨Z754,Z4352,Z754,Z754⟩,⟨Z1513,Z5502,Z1513,Z1513⟩,⟨Z2246,Z6354,Z2246,Z2246⟩⟩,⟨⟨(R u65 Z202 65),Z3493,(R Z7430 u110 110),(R u65 Z202 65)⟩,⟨(R u4 Z990 4),(R (R Z4972 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1627,(R (R Z5648 u96 96) u120 120),Z1627,Z1627⟩,⟨(R Z2451 u112 112),(R Z6554 u110 110),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3671,Z7644,(R u1 Z396 1)⟩,⟨Z1186,(R (R Z5150 u48 48) u112 112),Z1186,Z1186⟩,⟨(R u117 Z1909 117),(R (R (R Z5840 u48 48) u112 112) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6837,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3808,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1368,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1368,Z1368⟩,⟨Z2046,(R Z6106 u74 74),Z2046,Z2046⟩,⟨(R u57 Z2949 57),Z7022,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,Z7254,(R u65 Z28 65)⟩,⟨Z811,(R (R Z4488 u48 48) u112 112),Z811,Z811⟩,⟨Z1554,(R Z5536 u114 114),Z1554,Z1554⟩,⟨Z2304,Z6414,Z2304,Z2304⟩⟩,⟨⟨(R u78 Z256 78),Z3540,Z7461,(R u78 Z256 78)⟩,⟨(R u117 Z1056 117),(R (R Z5037 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1729,(R (R Z5692 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2613,Z6622,Z2613,Z2613⟩⟩,⟨⟨Z512,Z3712,(R Z7669 u110 110),Z512⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5217 u87 87),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z1957,(R Z5856 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z6906,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z3866,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1395,(R Z5376 u114 114),Z1395,Z1395⟩,⟨(R u121 Z2115 121),(R Z6162 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3015 57),(R Z7053 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3388,Z7299,(R u4 (R u1 Z90 1) 4)⟩,⟨Z888,(R (R Z4656 u48 48) u112 112),Z888,Z888⟩,⟨Z1570,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1570,Z1570⟩,⟨Z2356,Z6470,Z2356,Z2356⟩⟩,⟨⟨Z322,Z3582,Z7525,Z322⟩,⟨Z1101,Z5077,Z1101,Z1101⟩,⟨Z1788,(R (R Z5736 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2667,Z6678,Z2667,Z2667⟩⟩,⟨⟨Z545,Z3737,Z7703,Z545⟩,⟨(R u121 Z1280 121),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1986,Z5982,Z1986,Z1986⟩,⟨(R u53 Z2822 53),Z6938,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z717,Z4126,Z717,Z717⟩,⟨(R Z1441 u96 96),Z5411,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2164,Z6222,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7112 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3445,Z7377,(R u4 Z158 4)⟩,⟨Z958,(R Z4908 u96 96),Z958,Z958⟩,⟨Z1611,(R (R Z5619 u96 96) u114 114),Z1611,Z1611⟩,⟨(R Z2424 u48 48),Z6515,(R Z2424 u48 48),(R Z2424 u48 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3619,Z7595,(R u4 Z353 4)⟩,⟨Z1124,(R Z5115 u96 96),Z1124,Z1124⟩,⟨(R u4 Z1831 4),(R (R Z5789 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6762,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3783,(R Z7804 u110 110),(R u68 Z590 68)⟩,⟨(R Z1336 u122 122),Z5317,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2014,Z6046,Z2014,Z2014⟩,⟨(R u57 Z2918 57),Z6976,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z738,(R Z4250 u87 87),Z738,Z738⟩,⟨Z1479,Z5449,Z1479,Z1479⟩,⟨Z2216,Z6294,Z2216,Z2216⟩,⟨Z3211,Z7176,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R Z3287 u48 48) 64),Z7230,(R u1 Z14 1)⟩,⟨Z758,(R Z4422 u96 96),Z758,Z758⟩,⟨Z1531,(R Z5510 u96 96),Z1531,Z1531⟩,⟨(R Z2268 u48 48),Z6366,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3500,Z7435,(R u65 Z212 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1689 65),Z5663,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6570,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3682,(R Z7648 u110 110),(R u65 Z428 65)⟩,⟨Z1192,(R (R (R Z5174 u48 48) u112 112) u120 120),Z1192,Z1192⟩,⟨(R u117 Z1917 117),(R (R Z5844 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),(R Z6870 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z637,Z3827,Z637,Z637⟩,⟨Z1373,(R Z5350 u96 96),Z1373,Z1373⟩,⟨(R Z2056 u48 48),(R Z6122 u74 74),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2953 57),(R Z7027 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7263,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4562 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1558,Z5564,Z1558,Z1558⟩,⟨Z2319,Z6430,Z2319,Z2319⟩⟩,⟨⟨(R u78 Z269 78),Z3548,Z7476,(R u78 Z269 78)⟩,⟨(R u117 Z1069 117),(R (R Z5041 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1737,(R Z5704 u120 120),Z1737,Z1737⟩,⟨Z2634,Z6642,Z2634,Z2634⟩⟩,⟨⟨Z518,Z3719,(R Z7678 u110 110),Z518⟩,⟨(R u57 Z1242 57),(R Z5223 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1969,Z5868,Z1969,Z1969⟩,⟨(R u117 Z2788 117),Z6911,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z705,Z3875,Z705,Z705⟩,⟨Z1405,Z5387,Z1405,Z1405⟩,⟨(R u121 Z2123 121),Z6178,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3060,(R Z7070 u74 74),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3415,Z7314,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z914 u114 114),(R (R (R Z4660 u48 48) u112 112) u120 120),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1591,(R Z5596 u96 96),Z1591,Z1591⟩,⟨Z2401,(R Z6480 u110 110),Z2401,Z2401⟩⟩,⟨⟨(R Z332 u87 87),Z3587,Z7537,(R Z332 u87 87)⟩,⟨Z1108,(R Z5082 u114 114),Z1108,Z1108⟩,⟨Z1803,(R (R Z5754 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2672,Z6702,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z554 4),Z3743,(R Z7728 u110 110),(R u4 Z554 4)⟩,⟨Z1294,(R Z5267 u87 87),Z1294,Z1294⟩,⟨Z1998,Z5994,Z1998,Z1998⟩,⟨Z2865,Z6944,Z2865,Z2865⟩⟩,⟨⟨Z721,(R (R Z4162 u48 48) u112 112),Z721,Z721⟩,⟨(R Z1445 u96 96),Z5422,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6242,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7122 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3465,Z7395,(R u68 Z164 68)⟩,⟨(R Z968 u87 87),(R (R (R Z4930 u48 48) u87 87) u112 112),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u64 Z1615 64),(R (R Z5626 u96 96) u114 114),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2439,Z6528,Z2439,Z2439⟩⟩,⟨⟨(R u68 Z367 68),Z3632,Z7616,(R u68 Z367 68)⟩,⟨Z1128,(R Z5125 u96 96),Z1128,Z1128⟩,⟨(R u4 Z1837 4),(R (R Z5800 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6787,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z615,Z3789,(R Z7838 u110 110),Z615⟩,⟨(R (R Z1340 u74 74) u122 122),Z5326,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2024,Z6061,Z2024,Z2024⟩,⟨(R u57 Z2926 57),Z6982,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z742,(R Z4264 u96 96),Z742,Z742⟩,⟨Z1496,(R (R Z5466 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2222,Z6306,Z2222,Z2222⟩,⟨Z3257,(R Z7184 u110 110),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z7235,(R u65 Z20 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R (R Z4443 u48 48) u96 96) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1535,(R (R Z5517 u96 96) u120 120),Z1535,Z1535⟩,⟨Z2284,Z6382,Z2284,Z2284⟩⟩,⟨⟨(R u65 Z219 65),Z3506,Z7447,(R u65 Z219 65)⟩,⟨(R u68 Z1013 68),(R (R Z4995 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1700 65),Z5678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6579,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z450,Z3688,Z7655,Z450⟩,⟨Z1203,(R (R Z5179 u114 114) u120 120),Z1203,Z1203⟩,⟨Z1931,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1931,Z1931⟩,⟨Z2753,(R Z6886 u74 74),Z2753,Z2753⟩⟩,⟨⟨Z645,Z3835,Z645,Z645⟩,⟨Z1381,Z5362,Z1381,Z1381⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6130 u74 74),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3000 57),Z7034,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3375,Z7278,(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,(R (R Z4624 u48 48) u112 112),Z859,Z859⟩,⟨Z1562,(R (R Z5569 u48 48) u112 112),Z1562,Z1562⟩,⟨Z2336,Z6450,Z2336,Z2336⟩⟩,⟨⟨Z290,Z3568,Z7486,Z290⟩,⟨Z1082,(R Z5059 u87 87),Z1082,Z1082⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5718 u48 48) u112 112),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2645,(R Z6657 u110 110),Z2645,Z2645⟩⟩,⟨⟨Z529,Z3725,Z7688,Z529⟩,⟨(R u121 Z1265 121),(R (R Z5236 u87 87) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1974 u110 110),Z5954,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2807 53),Z6920,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z709,Z3881,Z709,Z709⟩,⟨Z1419,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1419,Z1419⟩,⟨Z2131,Z6193,Z2131,Z2131⟩,⟨(R u64 Z3071 64),(R Z7087 u74 74),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3422,(R Z7339 u110 110),(R u4 Z145 4)⟩,⟨Z919,(R (R Z4671 u48 48) u112 112),Z919,Z919⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5603 u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2415,Z6493,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z339 4),Z3594,Z7567,(R u4 Z339 4)⟩,⟨Z1115,Z5088,Z1115,Z1115⟩,⟨(R Z1814 u100 100),(R (R (R Z5768 u48 48) u112 112) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2689,Z6724,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z561 4),Z3754,(R Z7783 u110 110),(R u4 Z561 4)⟩,⟨Z1305,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1305,Z1305⟩,⟨Z2004,Z6010,Z2004,Z2004⟩,⟨(R u64 Z2876 64),Z6964,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z730,(R Z4192 u87 87),Z730,Z730⟩,⟨Z1469,(R Z5432 u96 96),Z1469,Z1469⟩,⟨Z2195,Z6254,Z2195,Z2195⟩,⟨Z3158,(R (R Z7141 u74 74) u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3471,Z7417,(R u68 Z169 68)⟩,⟨(R u4 Z976 4),(R (R Z4945 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 Z1619 64),(R (R (R (R Z5634 u48 48) u96 96) u112 112) u120 120),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2443,Z6538,Z2443,Z2443⟩⟩,⟨⟨(R u68 Z377 68),Z3641,Z7633,(R u68 Z377 68)⟩,⟨Z1146,Z5130,Z1146,Z1146⟩,⟨(R u53 Z1874 53),(R (R Z5818 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z6819,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3794,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1348,(R (R Z5333 u48 48) u112 112),Z1348,Z1348⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨(R u121 Z2939 121),Z6995,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z746,(R (R Z4288 u48 48) u112 112),Z746,Z746⟩,⟨Z1500,(R (R (R Z5488 u48 48) u112 112) u114 114),Z1500,Z1500⟩,⟨Z2230,Z6318,Z2230,Z2230⟩,⟨(R Z3261 u128 128),Z7192,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,Z7243,(R u65 Z24 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z4466 u96 96),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u78 Z1545 78),(R (R Z5525 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6402,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3534,Z7455,(R Z250 u14 14)⟩,⟨(R u53 Z1027 53),(R (R Z5014 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1720,(R (R (R Z5687 u48 48) u112 112) u114 114),Z1720,Z1720⟩,⟨Z2581,Z6606,Z2581,Z2581⟩⟩,⟨⟨Z464,Z3692,Z7661,Z464⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5195 u87 87) u96 96),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1942,(R (R Z5852 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R Z6899 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3841,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1391 u123 123),Z5370,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u57 Z2089 57),(R Z6146 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),(R Z7042 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3382,(R Z7287 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,(R Z4636 u120 120),Z879,Z879⟩,⟨Z1566,(R Z5575 u114 114),Z1566,Z1566⟩,⟨(R Z2346 u110 110),Z6457,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨Z304,Z3575,Z7510,Z304⟩,⟨Z1090,(R Z5072 u87 87),Z1090,Z1090⟩,⟨Z1770,(R (R (R Z5732 u48 48) u112 112) u114 114),Z1770,Z1770⟩,⟨(R Z2661 u123 123),Z6662,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z540,Z3730,Z7694,Z540⟩,⟨(R u121 Z1274 121),(R (R Z5246 u87 87) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1981,Z5970,Z1981,Z1981⟩,⟨(R u53 Z2818 53),(R Z6928 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z713,Z3891,Z713,Z713⟩,⟨Z1429,(R Z5403 u114 114),Z1429,Z1429⟩,⟨Z2151,Z6209,Z2151,Z2151⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z7107 u74 74),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3428,Z7351,(R u4 Z154 4)⟩,⟨Z940,Z4706,Z940,Z940⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R (R Z5610 u48 48) u96 96) u112 112),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2419,Z6506,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z346 4),Z3602,(R Z7574 u110 110),(R u4 Z346 4)⟩,⟨Z1120,(R Z5102 u96 96),Z1120,Z1120⟩,⟨(R u4 Z1822 4),(R (R Z5772 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2701,(R Z6742 u74 74),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z577 68),Z3775,(R Z7792 u110 110),(R u68 Z577 68)⟩,⟨Z1315,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1315,Z1315⟩,⟨Z2009,(R Z6030 u74 74),Z2009,Z2009⟩,⟨Z2882,Z6972,Z2882,Z2882⟩⟩,⟨⟨Z734,(R (R (R Z4228 u48 48) u87 87) u112 112),Z734,Z734⟩,⟨Z1473,(R Z5438 u96 96),Z1473,Z1473⟩,⟨Z2207,Z6270,Z2207,Z2207⟩,⟨Z3183,(R Z7161 u74 74),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3481,Z7425,(R u1 Z176 1)⟩,⟨(R u4 Z984 4),(R (R Z4959 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1623,(R (R Z5638 u96 96) u114 114),Z1623,Z1623⟩,⟨Z2447,Z6546,Z2447,Z2447⟩⟩,⟨⟨Z387,Z3647,(R Z7639 u110 110),Z387⟩,⟨Z1155,Z5137,Z1155,Z1155⟩,⟨(R u117 Z1900 117),(R (R Z5822 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),(R Z6825 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3801,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1362,(R Z5341 u96 96),Z1362,Z1362⟩,⟨Z2033,(R Z6086 u110 110),Z2033,Z2033⟩,⟨(R u121 Z2943 121),Z7004,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z750,(R Z4300 u120 120),Z750,Z750⟩,⟨Z1505,(R (R Z5493 u48 48) u112 112),Z1505,Z1505⟩,⟨(R Z2239 u123 123),(R Z6334 u110 110),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3268 64),Z7199,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40227 ok40227)
