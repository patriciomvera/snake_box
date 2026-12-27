import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 983045) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 1008893184392478750) (lf 2751782949) (lf 2751782949)) (node (lf 5167947789) (lf 1144037459110920282) (lf 5167947789) (lf 5167947789)) (node (lf 2007219) (lf 140753058873370) (lf 2007219) (lf 2007219))) (node (node (lf 11476787339) (lf 116557158760532) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 927836088755142700) (lf 26941189316623) (lf 26941189316623)) (node (lf 9002984002601856041108) (lf 855785093665898508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304358953199) (lf 101166881570864) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14161240211) (lf 126455514972206) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 954865381221548084) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 7305793436785970806798) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457327) (lf 140750105591868) (lf 3457327) (lf 3457327))) (node (node (lf 34636696870935) (lf 139651802185806) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228358177) (lf 954865383100809274) (lf 4228358177) (lf 4228358177)) (node (lf 1941731) (lf 1044923084546768918) (lf 1941731) (lf 1941731)) (lf 3359083))) (node (node (node (lf 1597579) (lf 86870479274014) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 8265069173412979130398) (lf 3959791659) (lf 3959791659)) (node (lf 100949364581849158054887438) (lf 127558583795738) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389566517) (lf 127555698163744) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891648401540) (lf 8926462052) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 963865983540690990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 6493920524759159963662) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 882802289357127728) (lf 3195139) (lf 3195139))) (node (node (lf 118208171548823) (lf 983092) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224218816401005428890) (lf 6711623732) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 1044919785877618708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 1044943978355015748) (lf 3506491) (lf 3506491))) (node (node (lf 105014032031895) (lf 138552827412566) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 9298113888429124780108) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 101165136740374) (lf 7584194637) (lf 7584194637)) (lf 3375481))) (node (node (node (lf 581639) (lf 112159112134708) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 1134993975838195742) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 118753900298320) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 972865486348484640) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842271574581174406) (lf 10604019742) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318457409704) (lf 7896134300734210031662) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709622509769) (lf 693632414249074702) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326221) (lf 103366441697340) (lf 3326221) (lf 3326221))) (node (node (lf 12416393365) (lf 112162668904506) (lf 12416393365) (lf 12416393365)) (node (lf 16912982202) (lf 102262098051126) (lf 16912982202) (lf 16912982202)) (node (lf 1859779) (lf 882806691967041556) (lf 1859779) (lf 1859779)) (node (lf 3359055) (lf 140751984640088) (lf 3359055) (lf 3359055))) (node (node (lf 123156108132496) (lf 983140) (lf 123156108132496) (lf 123156108132496)) (node (lf 127008023109831) (lf 9371954909019137376334) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735143) (lf 140747555454998) (lf 8523735143) (lf 8523735143)) (lf 3383707))) (node (node (node (lf 1253521) (lf 954865384510095418) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 8486285994806401679404) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973385299) (lf 1044917586317459468) (lf 5973385299) (lf 5973385299)) (node (lf 2072701) (lf 140749837729828) (lf 2072701) (lf 2072701))) (node (node (lf 10805715085) (lf 11543543852) (lf 10805715085) (lf 10805715085)) (node (lf 11363716799950764785684) (lf 95665028546606) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6107603021) (lf 7010555459613533536270) (lf 6107603021) (lf 6107603021)) (node (lf 3277083) (lf 972886383511928902) (lf 3277083) (lf 3277083))) (node (node (lf 86871821664394) (lf 123158993305676) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216705591) (lf 1135030259721961526) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108541313192) (lf 5903651740395191353366) (lf 128108541313192) (lf 128108541313192)) (lf 3440987)) (node (node (lf 95119098552483) (lf 783713200071098398) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 116556286525524) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 846777895350665242) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12483354682)))) (node (node (node (node (lf 286731) (lf 16912523388) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 7822257243650597011486) (lf 11879653543) (lf 11879653543)) (node (lf 129756131049668) (lf 1135033558256894042) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056371) (lf 6936768493214165762080) (lf 2056371) (lf 2056371))) (node (node (lf 7453250302387237781643) (lf 116557159006292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 963864884297777196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587159) (lf 127555697999884) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153061709118619886) (lf 140749837828144) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10182981044251920580612) (lf 139649654702126) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124557991190806554) (lf 1135009369000722484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 78071634460686) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424565) (lf 891817186132803646) (lf 3424565) (lf 3424565))) (node (node (lf 52231030431771) (lf 14227898452) (lf 52231030431771) (lf 52231030431771)) (node (lf 175926021685280) (lf 9298122885732774887482) (lf 175926021685280) (lf 175926021685280)) (node (lf 1958115) (lf 7305658333195195957270) (lf 1958115) (lf 1958115)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 954857687928700972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 9298086841542593069086) (lf 3959775243) (lf 3959775243)) (node (lf 131405532684431) (lf 124806919225392) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549845) (lf 846764697184600096) (lf 16980549845) (lf 16980549845))) (node (node (lf 81605370651179753903570950) (lf 139646903238776) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 954858784151748654) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270019068054) (lf 5682272792713718054926) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 972874282441506864) (lf 3514795) (lf 3514795))) (node (node (lf 963853893275631750) (lf 13690830902) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 123152819290164) (lf 4094124077) (lf 4094124077)) (node (lf 6510288929) (lf 1044923084412551188) (lf 6510288929) (lf 6510288929)) (node (lf 3408193) (lf 1044953873959813188) (lf 3408193) (lf 3408193))) (node (node (lf 855771900802187414) (lf 15435874394) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7822338331541218279556) (lf 1144026463994593356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389501005) (lf 140749837615126) (lf 8389501005) (lf 8389501005)) (lf 3473785))) (node (node (node (lf 1630343) (lf 8926298164) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 86868935606302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 15571116126) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 972865486751203360) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731791) (lf 138549069316126) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 927837188266770478) (lf 1466419) (lf 1466419)) (node (lf 1008925627905638600) (lf 828750301896114190) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178773) (lf 140750106329148) (lf 3178773) (lf 3178773))) (node (node (lf 14564139161) (lf 12482986042) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 113257214492726) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 127555698065428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490127)) (node (node (lf 11208532131) (lf 15436021862) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 1008922871206723668) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735087) (lf 6936696432321592819738) (lf 8523735087) (lf 8523735087)) (lf 3506559))) (node (node (node (lf 1646745) (lf 1144016568860000314) (lf 1646745) (lf 1646745)) (node (lf 130304812884133) (lf 918828887084269612) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973385285) (lf 6936696424625011425292) (lf 5973385285) (lf 5973385285)) (node (lf 141304224653501) (lf 1153018272770555942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1204243) (lf 138550008840236) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1008901981559586862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8389402709) (lf 1153018271159943182) (lf 8389402709) (lf 8389402709)) (node (lf 3277089) (lf 118759604551760) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 13691191372) (lf 1302559) (lf 1302559)) (node (lf 34638307647519) (lf 138546787516470) (lf 34638307647519) (lf 34638307647519)) (node (lf 893027) (lf 7010456384819777716246) (lf 893027) (lf 893027)) (lf 3277151)) (node (node (lf 1368103) (lf 8264925058224903012382) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 117655261102166) (lf 6107553867) (lf 6107553867)) (node (lf 958547) (lf 101165405290522) (lf 958547) (lf 958547)) (lf 14228168788)))) (node (node (node (node (lf 1138821) (lf 17046683655) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 7600977379558972555294) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 1135030259721994336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056518695862450) (lf 792721501656055840) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 117656670568534) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 94565516918828) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232641372183) (lf 1044942875085275148) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148555360443678910) (lf 846773493277622320) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 116558232961156) (lf 13825065012) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 113255738097716) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232641437727) (lf 140747018584078) (lf 52232641437727) (lf 52232641437727)) (node (lf 3408183) (lf 972881979425620030) (lf 3408183) (lf 3408183))) (node (node (lf 52231030431759) (lf 138552693194836) (lf 52231030431759) (lf 52231030431759)) (node (lf 1597507) (lf 9298167921729048674362) (lf 1597507) (lf 1597507)) (node (lf 1859787) (lf 792716003158392854) (lf 1859787) (lf 1859787)) (lf 3457393))) (node (node (node (lf 565253) (lf 94566926385196) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 9298113863140357341214) (lf 11611234443) (lf 11611234443)) (node (lf 130855776895118) (lf 104465953480766) (lf 130855776895118) (lf 130855776895118)) (node (lf 8121147495) (lf 855771896439357472) (lf 8121147495) (lf 8121147495))) (node (node (lf 113810124972175) (lf 10603642910) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688749) (lf 1144009971319881774) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348821) (lf 7010438366023221690382) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 972874282844225584) (lf 3211529) (lf 3211529))) (node (node (lf 2214797335) (lf 737334) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 139646433263668) (lf 68723570860077) (lf 68723570860077)) (node (lf 17181712600) (lf 828759098391920660) (lf 17181712600) (lf 17181712600)) (node (lf 3547567) (lf 1044953874094030918) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 17046683738) (lf 1318945) (lf 1318945)) (node (lf 954875284611965060) (lf 963883575995449422) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16980484269) (lf 1153025968278323222) (lf 16980484269) (lf 16980484269)) (lf 3219847))) (node (node (node (lf 1187975) (lf 112159112134710) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 9372080983420424912926) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586579) (lf 6493893502061884063756) (lf 6107586579) (lf 6107586579)) (node (lf 206716307144792) (lf 140753058922528) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3288473613) (lf 11543167020) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 954858786567913518) (lf 3959840803) (lf 3959840803)) (node (lf 1008925627771322520) (lf 720654012013346830) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3326229) (lf 127556101013566) (lf 3326229) (lf 3326229))) (node (node (lf 50031738707979) (lf 12483166266) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309039) (lf 116556286296118) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563297027211302) (lf 1044939577087213588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244369)) (node (node (lf 12013854883) (lf 17046683760) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1008922872280514644) (lf 5436416071) (lf 5436416071)) (node (lf 16040911023) (lf 720660609083113498) (lf 16040911023) (lf 16040911023)) (lf 11543830572))) (node (node (node (lf 1812045835) (lf 112159112331340) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 954857684640120876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530437) (lf 1044923083875680268) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153060609606910140) (lf 127555698212902) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10134659219) (lf 102266258800686) (lf 10134659219) (lf 10134659219)) (node (lf 12416516248) (lf 9298194936729743179822) (lf 12416516248) (lf 12416516248)) (node (lf 53332690034767) (lf 972878684111962126) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 118759604600920) (lf 3162407) (lf 3162407))) (node (node (lf 52229017165851) (lf 117661569302606) (lf 52229017165851) (lf 52229017165851)) (node (lf 140200551866543) (lf 8265060181606887161914) (lf 140200551866543) (lf 140200551866543)) (node (lf 909387) (lf 1153006177068728342) (lf 909387) (lf 909387)) (lf 3391845)) (node (node (lf 127005338443943) (lf 9371729702649489375262) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 1035945568885309526) (lf 13758980235) (lf 13758980235)) (node (lf 974899) (lf 1153025968546758682) (lf 974899) (lf 974899)) (lf 15033171973)))) (node (node (node (node (lf 1204359) (lf 963857190736281630) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 8486421095098641645598) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1135033558256894052) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131093) (lf 855785095008075808) (lf 8121131093) (lf 8121131093))) (node (node (lf 774698310208405636) (lf 8926462042) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 1035922479812231212) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038389123694614) (lf 140746884251660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304291885280) (lf 7969849220534656024624) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 47832447049751) (lf 15033172020) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276699) (lf 116555749425204) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 675621313334919188) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 140750239809598) (lf 3359035) (lf 3359035))) (node (node (lf 88521357582479) (lf 14362116182) (lf 88521357582479) (lf 88521357582479)) (node (lf 13624729795) (lf 7896161338824648720460) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023323630321834) (lf 846777895082229782) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391859))) (node (node (node (lf 1613957) (lf 954858787440328750) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 9298122870339612098590) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 17181376611) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800663) (lf 882793494203629600) (lf 8523800663) (lf 8523800663))) (node (node (lf 113811198828687) (lf 116558836432926) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703057) (lf 7896125293534955274286) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865689) (lf 1044917586451677198) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 140749300285488) (lf 3178765) (lf 3178765))) (node (node (lf 10805780631) (lf 917558) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 138546787582004) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589619360) (lf 1044931880505704468) (lf 140752589619360) (lf 140752589619360)) (node (lf 3211591) (lf 15570026576) (lf 3211591) (lf 3211591))) (node (node (lf 123705863954585) (lf 15033368672) (lf 123705863954585) (lf 123705863954585)) (node (lf 98530627489893313900199942) (lf 1008919572671840334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 140747555340310) (lf 7584211047) (lf 7584211047)) (lf 3441021))) (node (node (node (lf 1187973) (lf 8926396470) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 7822203208151649861676) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134467) (lf 1044916486805815308) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 846777896021753892) (lf 1007675) (lf 1007675))) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (node (lf 102266595197074) (lf 963865985285799982) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584825607806998102042) (lf 7305658328797149446158) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277079) (lf 107764488323140) (lf 3277079) (lf 3277079))) (node (node (lf 10404369013426501148682) (lf 113263388508236) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341871) (lf 117655261069366) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 140747421122580) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473751)) (node (node (lf 55528894275619) (lf 6420241643651337650206) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012103) (lf 116556286427220) (lf 15638012103) (lf 15638012103)) (node (lf 62129722499121) (lf 792718202181648410) (lf 62129722499121) (lf 62129722499121)) (lf 1105972))) (node (node (node (lf 10403029131) (lf 1144026464464650316) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 8265060173910305767468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134704738771093) (lf 792710505600253964) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544902529086) (lf 140753058971686) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 117659421818926) (lf 10403111059) (lf 10403111059)) (node (lf 12416516248) (lf 116553870131252) (lf 12416516248) (lf 12416516248)) (node (lf 69825498701911) (lf 846754801579950094) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 17181376606) (lf 3457325) (lf 3457325))) (node (node (lf 34636831121423) (lf 126457662455886) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650796044462) (lf 927843785336537146) (lf 139650796044462) (lf 139650796044462)) (node (lf 1007659) (lf 7010483406417541988374) (lf 1007659) (lf 1007659)) (lf 3408231)) (node (node (lf 1035920284480454790) (lf 837756396002263070) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 117655798153302) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 140747823775770) (lf 2023669) (lf 2023669)) (lf 1106020))))) (node (node (node (node (node (lf 90119) (lf 1089656) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 1134993975837900830) (lf 3288670247) (lf 3288670247)) (node (lf 100344827885064449117683724) (lf 7517012058) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056439) (lf 828752502127362080) (lf 2056439) (lf 2056439))) (node (node (lf 13624270987) (lf 1008922873689800788) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 8265096202707324796972) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098995421161226388) (lf 882806691430170636) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358953151) (lf 972878686393663536) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7748434236364146507923) (lf 11677859886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 102260621656116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938767) (lf 882783597659455502) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522863) (lf 140753059151932) (lf 3522863) (lf 3522863))) (node (node (lf 52228882915351) (lf 117661971955796) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228259873) (lf 954865383637680186) (lf 4228259873) (lf 4228259873)) (node (lf 2056429) (lf 1153009475603660822) (lf 2056429) (lf 2056429)) (lf 3391851))) (node (node (node (lf 1335443) (lf 783720902088310828) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 927828391368441886) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 124806919094304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564565) (lf 140749837697056) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 138547391594596) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 95664222928942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 828743704826249230) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 1044942877501194288) (lf 3260675) (lf 3260675))) (node (node (lf 118208171532435) (lf 16912449588) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227823600260169882) (lf 7516930100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 828750302298767380) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 107758448410692) (lf 3522875) (lf 3522875))) (node (node (lf 105014032031887) (lf 139652339056726) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042086981) (lf 963882478497087564) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584194605) (lf 972878684648833046) (lf 7584194605) (lf 7584194605)) (lf 3408249))) (node (node (node (lf 1171591) (lf 116557158711348) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 1144001175227154462) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 15571116112) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 87967239110688) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574514024582) (lf 126454441230366) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318457409680) (lf 927837186790375470) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709622509721) (lf 1044919785474965518) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162383) (lf 972880885953790012) (lf 3162383) (lf 3162383))) (node (node (lf 14563877013) (lf 113262180548666) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198956) (lf 1135009369000722486) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 101165002522644) (lf 1859747) (lf 1859747)) (node (lf 3408207) (lf 140753059381336) (lf 3408207) (lf 3408207))) (node (node (lf 1008894837821472912) (lf 16912449636) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7896134315035445444742) (lf 113257214672974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927759) (lf 140753058840598) (lf 7449927759) (lf 7449927759)) (lf 3408255))) (node (node (node (lf 1384593) (lf 102263507599418) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 783720900679024684) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933972369429) (lf 828747003226963980) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020088513050675347516) (lf 1044938478649311268) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 95665565417518) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389353557) (lf 792711605111881742) (lf 8389353557) (lf 8389353557)) (node (lf 3178785) (lf 108863999950918) (lf 3178785) (lf 3178785))) (node (node (lf 102265185853586) (lf 13691027532) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576082975) (lf 7517012022) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108541313192) (lf 6493947550754970746902) (lf 128108541313192) (lf 128108541313192)) (lf 3473755)) (node (node (lf 774711505958748292) (lf 7527055295275178770462) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302231115) (lf 1135023662652325972) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792527724592) (lf 855785094605422618) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 13691314252)))) (node (node (node (node (lf 548875) (lf 16912539772) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 8264979101420431556638) (lf 12416524455) (lf 12416524455)) (node (lf 112713499443340) (lf 138546787516506) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 7010555469509138186272) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 1135023663256404052) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 8265105209906579554348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775721031) (lf 140749837533196) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445881521099734106302) (lf 7010609521500759752752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10182981059645284720644) (lf 442420) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105016045559987) (lf 1008918473160097844) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909873183) (lf 127552878936078) (lf 52232909873183) (lf 52232909873183)) (node (lf 3473717) (lf 1153030369009254462) (lf 3473717) (lf 3473717))) (node (node (lf 34636696838159) (lf 126458065109076) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441185969645944864) (lf 102262098313274) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 2056431) (lf 828759098526138390) (lf 2056431) (lf 2056431)) (lf 3375473))) (node (node (node (lf 106501) (lf 94566926204972) (lf 106501) (lf 106501)) (node (lf 11745468587) (lf 9371873817837565493278) (lf 11745468587) (lf 11745468587)) (node (lf 130855776895174) (lf 101166881923120) (lf 130855776895174) (lf 130855776895174)) (node (lf 16913440980) (lf 1044938478380875808) (lf 16913440980) (lf 16913440980))) (node (node (lf 81605370723245044590043142) (lf 94568603549726) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959233624260750) (lf 95663551856686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270018969750) (lf 5903633721598635327502) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3547567) (lf 96763332132912) (lf 3547567) (lf 3547567))) (node (node (lf 963857191877664902) (lf 13825065014) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107771) (lf 1135030259721961524) (lf 8389107771) (lf 8389107771)) (node (lf 6510223393) (lf 828752501322055700) (lf 6510223393) (lf 6510223393)) (node (lf 3440961) (lf 140753059217476) (lf 3440961) (lf 3440961))) (node (node (lf 855771900802187406) (lf 917594) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 918844288368394372) (lf 9298167931624653324364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389500973) (lf 1044938477709787158) (lf 8389500973) (lf 8389500973)) (lf 3506553))) (node (node (node (lf 204817) (lf 8926396468) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 1035914783230836766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107603027) (lf 17180680286) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 1153040262600785952) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473615) (lf 139648580960286) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 927837188803641390) (lf 3691421747) (lf 3691421747)) (node (lf 1008925627905638552) (lf 7010483402019495477262) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195157) (lf 104465953325118) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 963886874261880886) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 140749837598740) (lf 1892455) (lf 1892455)) (lf 3539279)) (node (node (lf 11476967587) (lf 138553901154406) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 116555749474388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 7010483408616565243930) (lf 7449731119) (lf 7449731119)) (lf 3539327))) (node (node (node (lf 1646761) (lf 963882479369502796) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 94564040212524) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385237) (lf 7231844329804901122060) (lf 5973385237) (lf 5973385237)) (node (lf 1153060609606975724) (lf 846777896155971622) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1543675923) (lf 139649520484396) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 9298167915131978907694) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389402701) (lf 855785093800116238) (lf 8389402701) (lf 8389402701)) (node (lf 3195173) (lf 12348801104) (lf 3195173) (lf 3195173))) (node (node (lf 18144022454295) (lf 138552156323916) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216672815) (lf 138546787582006) (lf 69823216672815) (lf 69823216672815)) (node (lf 1007725) (lf 693636811356061718) (lf 1007725) (lf 1007725)) (lf 3318163)) (node (node (lf 30239724199971) (lf 783713204097630238) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214667) (lf 1135024762163773526) (lf 5302214667) (lf 5302214667)) (node (lf 958515) (lf 127555698114586) (lf 958515) (lf 958515)) (lf 14227767303)))) (node (node (node (node (lf 1204357) (lf 17046757502) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 7896125284738862252062) (lf 15637749925) (lf 15637749925)) (node (lf 129756131000460) (lf 9298194964217533874272) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007157) (lf 1044931881311010848) (lf 2007157) (lf 2007157))) (node (node (lf 9887797121270329483268) (lf 117656670634070) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 94566053789740) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511432038939215151174) (lf 1153029266142167052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304359002337) (lf 1044938479454617648) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 116558434312324) (lf 14227767348) (lf 116558434312324) (lf 116558434312324)) (node (lf 103916399648923) (lf 113257214492724) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364418591) (lf 140753058775054) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424567) (lf 1044953873557159998) (lf 3424567) (lf 3424567))) (node (node (lf 88521357615255) (lf 139652204838996) (lf 88521357615255) (lf 88521357615255)) (node (lf 4765294659) (lf 1135009369001066554) (lf 4765294659) (lf 4765294659)) (node (lf 1859755) (lf 792716004097916950) (lf 1859755) (lf 1859755)) (lf 3482023))) (node (node (node (lf 1155205) (lf 94566926450732) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 963857187716382750) (lf 11745452195) (lf 11745452195)) (node (lf 130855776862350) (lf 118759604641880) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121147479) (lf 1044939577892519968) (lf 8121147479) (lf 8121147479))) (node (node (lf 113811198713999) (lf 102265185058846) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703087) (lf 7822257252446690033710) (lf 7583703087) (lf 7583703087)) (node (lf 66526426882133) (lf 7305586271203111387150) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 1044953872617635888) (lf 3227913) (lf 3227913))) (node (node (lf 5972893719) (lf 15033172022) (lf 5972893719) (lf 5972893719)) (node (lf 4094074925) (lf 126451354222644) (lf 4094074925) (lf 4094074925)) (node (lf 15101264032) (lf 7010555462912068419604) (lf 15101264032) (lf 15101264032)) (node (lf 3195205) (lf 140750776680518) (lf 3195205) (lf 3195205))) (node (node (lf 6509830175) (lf 15033204832) (lf 6509830175) (lf 6509830175)) (node (lf 1630279) (lf 963883577471844430) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 1044943975268007958) (lf 15906480301) (lf 15906480301)) (lf 3375485))) (node (node (node (lf 1253511) (lf 116557158711350) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 783720896652492844) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 639588118269378572) (lf 14430150867) (lf 14430150867)) (node (lf 1024123) (lf 828759099465662500) (lf 1024123) (lf 1024123))) (node (node (lf 5435957261) (lf 102266124582956) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 9298113871936450363438) (lf 3959840787) (lf 3959840787)) (node (lf 6376087635) (lf 1044923084009897998) (lf 6376087635) (lf 6376087635)) (node (lf 3162391) (lf 140750240546878) (lf 3162391) (lf 3162391))) (node (node (lf 10404224882845061103626) (lf 12483231802) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228309023) (lf 1135023662652096566) (lf 4228309023) (lf 4228309023)) (node (lf 131407277777095) (lf 1044942875622146068) (lf 131407277777095) (lf 131407277777095)) (lf 3342673)) (node (node (lf 12013887651) (lf 16912449656) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 9298167936022699835476) (lf 5436416069) (lf 5436416069)) (node (lf 17114718415) (lf 1044923084815204378) (lf 17114718415) (lf 17114718415)) (lf 11678031918))) (node (node (node (lf 1812062219) (lf 112159112429644) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 94564040228908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 6936768482219049484300) (lf 119311307530389) (lf 119311307530389)) (node (lf 1139548161054703804) (lf 140749837746214) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10403094675) (lf 112161863598126) (lf 10403094675) (lf 10403094675)) (node (lf 1515688) (lf 1135002771931398190) (lf 1515688) (lf 1515688)) (node (lf 69825498701915) (lf 101164599984142) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 127557845844056) (lf 3309863) (lf 3309863))) (node (node (lf 18144022421519) (lf 13825163342) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866527) (lf 918836586081779770) (lf 140200551866527) (lf 140200551866527)) (node (lf 909355) (lf 6493974572352735019030) (lf 909355) (lf 909355)) (lf 3424613)) (node (node (lf 127005338427555) (lf 837756396002246686) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 117655261184086) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 1153029267081691162) (lf 811059) (lf 811059)) (lf 15033475168)))) (node (node (node (node (lf 1335431) (lf 86870479110174) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 918821193455861790) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784527) (lf 1135033558256975974) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121131061) (lf 101165807829024) (lf 8121131061) (lf 8121131061))) (node (node (lf 918813498284261508) (lf 123154228609120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 1135001672419770412) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441748167) (lf 140746884366348) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249059040) (lf 855780692532379696) (lf 17249059040) (lf 17249059040))) (node (node (lf 84022336846697872777953286) (lf 819252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029098) (lf 116556286296116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338137) (lf 1044917586854330388) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 140753059168318) (lf 3391803) (lf 3391803))) (node (node (lf 105014166282391) (lf 126458199326806) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161600707) (lf 954875277229064268) (lf 14161600707) (lf 14161600707)) (node (lf 1941613) (lf 855785094336987158) (lf 1941613) (lf 1941613)) (lf 3424627))) (node (node (node (lf 122887) (lf 95666438012974) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 9371909846634584522782) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434569) (lf 17181376635) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 1044942876427452448) (lf 8523800631) (lf 8523800631))) (node (node (lf 6420178585566483398790) (lf 117658348077086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526761) (lf 8265060175009817395246) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709622509781) (lf 1153003977508569102) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 140753059053616) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 983094) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021037) (lf 139646433427508) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 1153018271562596372) (lf 827491) (lf 827491)) (node (lf 3227975) (lf 17180639312) (lf 3227975) (lf 3227975))) (node (node (lf 123705863954577) (lf 138553498501216) (lf 123705863954577) (lf 123705863954577)) (node (lf 118211393151171) (lf 113257214591054) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523751535) (lf 972859989193064470) (lf 8523751535) (lf 8523751535)) (lf 3473789))) (node (node (node (lf 1253509) (lf 8926462006) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 7895990184446622285868) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 5903633720499123699724) (lf 14430134419) (lf 14430134419)) (node (lf 2072827) (lf 882806693040783396) (lf 2072827) (lf 2072827))) (node (node (lf 9731956877) (lf 117659287601196) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834773) (lf 963865985822670894) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510305365) (lf 1044926382544830478) (lf 6510305365) (lf 6510305365)) (node (lf 3162395) (lf 127556503666756) (lf 3162395) (lf 3162395))) (node (node (lf 102815008776339) (lf 116561923440716) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 1135024762163740726) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 1044953870738587668) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135)) (node (node (lf 55528894341157) (lf 7822194193255813709854) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 1135023662652227668) (lf 14564270277) (lf 14564270277)) (node (lf 1657386792662171728) (lf 792718203121172506) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1089590))) (node (node (node (lf 11476770955) (lf 113258758176846) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 918828889500385324) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109380) (lf 1044931879968833548) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544902398014) (lf 846777896827060272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013723795) (lf 11677679662) (lf 12013723795) (lf 12013723795)) (node (lf 12416516248) (lf 6040240180) (lf 12416516248) (lf 12416516248)) (node (lf 53332690001951) (lf 1044938477172916238) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359023) (lf 17181769912) (lf 3359023) (lf 3359023))) (node (node (lf 52229017165839) (lf 13825343566) (lf 52229017165839) (lf 52229017165839)) (node (lf 139650796044446) (lf 9298086856935755857978) (lf 139650796044446) (lf 139650796044446)) (node (lf 614443) (lf 7231844335302459260950) (lf 614443) (lf 614443)) (lf 3424615)) (node (node (lf 1035923583082487942) (lf 918821190502891550) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436448837) (lf 1135024762163953750) (lf 5436448837) (lf 5436448837)) (node (lf 2056437) (lf 972862188216320026) (lf 2056437) (lf 2056437)) (lf 15436144742))))) (node (node (node (node (node (lf 548871) (lf 983047) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 1144001175226859550) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 139646433263706) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 828753601639006240) (lf 2023635) (lf 2023635))) (node (node (lf 11476885643) (lf 116557158842452) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 954857686519414828) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098997070629994644) (lf 101164465651724) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141304358887615) (lf 101166881685552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1220629) (lf 11677925422) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1008908577555300404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 882783598598979598) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 882809985938522174) (lf 3375413) (lf 3375413))) (node (node (lf 34636696870927) (lf 14227816532) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094042145) (lf 9298113878533520130106) (lf 4094042145) (lf 4094042145)) (node (lf 1941707) (lf 828752501456273430) (lf 1941707) (lf 1941707)) (lf 3457387))) (node (node (node (lf 1597587) (lf 94566925893676) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 8486430102297896402974) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644899552838074382) (lf 972865487086747680) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852564533) (lf 7305757417884556427296) (lf 7852564533) (lf 7852564533))) (node (node (lf 43433863667727) (lf 138547391594608) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 1035923578652360750) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108004270019068102) (lf 666610815545278478) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293443) (lf 891809488611885104) (lf 3293443) (lf 3293443))) (node (node (lf 711652314142883974) (lf 17046683700) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548349) (lf 138546787336244) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 720657309608706068) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 127556502814788) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 15033172058) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926090784102505085681668) (lf 1008918473160212556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389501029) (lf 101165136855062) (lf 8389501029) (lf 8389501029)) (lf 3424633))) (node (node (node (lf 1237127) (lf 117656670355508) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 1008893184661258270) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901283135817486237712) (lf 118753900347480) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114783959) (lf 127554086895648) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187857) (lf 10604118046) (lf 1187857) (lf 1187857)) (node (lf 97318457376912) (lf 8265069182209072152622) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709622493385) (lf 1153006176531857422) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211535) (lf 103366441812028) (lf 3211535) (lf 3211535))) (node (node (lf 12416458905) (lf 116560715481146) (lf 12416458905) (lf 12416458905)) (node (lf 16912982188) (lf 954876376337989686) (lf 16912982188) (lf 16912982188)) (node (lf 13134604257418382426180) (lf 972878684514615316) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440975) (lf 17181769822) (lf 3440975) (lf 3440975))) (node (node (lf 123156108083344) (lf 17046683748) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486430125394151096454) (lf 1135020364117442638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 6493974574551758274586) (lf 7449927727) (lf 7449927727)) (lf 3441023))) (node (node (node (lf 1646737) (lf 102263507779642) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 783720901215895596) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933397) (lf 6493974566855176880140) (lf 5704933397) (lf 5704933397)) (node (lf 141304224719085) (lf 6936768496512700645414) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11879587985) (lf 11543642156) (lf 11879587985) (lf 11879587985)) (node (lf 34638307680279) (lf 1135002771931217966) (lf 34638307680279) (lf 34638307680279)) (node (lf 8389353549) (lf 792711606051405838) (lf 8389353549) (lf 8389353549)) (node (lf 3211553) (lf 127556637884486) (lf 3211553) (lf 3211553))) (node (node (lf 102265185853578) (lf 126457528238156) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705583) (lf 138546787418166) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638003880) (lf 828747003898052630) (lf 15638003880) (lf 15638003880)) (lf 3490139)) (node (node (lf 92370051022980) (lf 7600842271570151194654) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107537483) (lf 1135023662652391508) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 882806692369694746) (lf 974965) (lf 974965)) (lf 13825531982)))) (node (node (node (node (lf 548883) (lf 17046683653) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 837756398820868126) (lf 15637749927) (lf 15637749927)) (node (lf 1062962225558880396) (lf 139646433362010) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 792721500716531744) (lf 1859763) (lf 1859763))) (node (node (lf 9887652990688889487364) (lf 1144030862511161428) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 963864885774172204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232775720983) (lf 1153025967607234572) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118619838) (lf 7305757426680649449520) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 83572884127876) (lf 12482723892) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 112157702848564) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451359) (lf 140747018469390) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 972881979022901310) (lf 3522869) (lf 3522869))) (node (node (lf 52228882882575) (lf 14227996756) (lf 52228882882575) (lf 52228882882575)) (node (lf 175926021586976) (lf 1135009369000984634) (lf 175926021586976) (lf 175926021586976)) (node (lf 1958091) (lf 6936768487716607623190) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 172037) (lf 94566926286892) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 954849989938020382) (lf 11611234467) (lf 11611234467)) (node (lf 113813011087502) (lf 103366441852988) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023543) (lf 855771895499833376) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387275) (lf 95668115193886) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 95665028251694) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 6493929531958414721038) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 127555160637488) (lf 3383707) (lf 3383707))) (node (node (lf 963857191810515078) (lf 14227767350) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064504365) (lf 7517012020) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 7231862348601457147924) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473729) (lf 127556637032518) (lf 3473729) (lf 3473729))) (node (node (lf 855771900802154638) (lf 983130) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 954873085387358340) (lf 1135019264605716556) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315497005) (lf 855766398881218582) (lf 7315497005) (lf 7315497005)) (lf 3539321))) (node (node (node (lf 598041) (lf 8926462004) (lf 598041) (lf 598041)) (node (lf 90673421238059478307602444) (lf 1134993975838375966) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 17181769955) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583256) (lf 127554087010336) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957263) (lf 95669054717996) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 9298086850338686091310) (lf 3959857203) (lf 3959857203)) (node (lf 977398781112287384) (lf 7231844330904412749838) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277077) (lf 972881985465417790) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 12483067962) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1035944469373550646) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219142) (lf 1044938477575569428) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178833)) (node (node (lf 12013838499) (lf 983152) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1135023662652145748) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 7231844337501482516506) (lf 17114718439) (lf 17114718439)) (lf 10604290078))) (node (node (node (lf 7379454317793767374980) (lf 112159112249420) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 94565516607532) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972254741) (lf 720652911562194956) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445872513900345131196) (lf 855785095410728998) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1812111379) (lf 11677368366) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 1135002771931299886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389304397) (lf 891813890819145742) (lf 8389304397) (lf 8389304397)) (node (lf 3260709) (lf 15570763856) (lf 3260709) (lf 3260709))) (node (node (lf 18144022454287) (lf 139651667968076) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216672799) (lf 1144052852273938486) (lf 69823216672799) (lf 69823216672799)) (node (lf 892971) (lf 693636812295585814) (lf 892971) (lf 892971)) (lf 3514795)) (node (node (lf 56628540203047) (lf 783713204634501150) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 1144031961552732246) (lf 13893214411) (lf 13893214411)) (node (lf 974947) (lf 140749837647898) (lf 974947) (lf 974947)) (lf 14228185172)))) (node (node (node (node (lf 1335429) (lf 927828393717252126) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 8265060166213724373022) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 1135030259722092640) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 1153018272367902752) (lf 8389599349) (lf 8389599349))) (node (node (lf 112711552835723) (lf 8926298202) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 1144008871808548908) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151126) (lf 76972122832908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249059068) (lf 1153024870511509552) (lf 17249059068) (lf 17249059068))) (node (node (lf 1237015) (lf 14362001460) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 1008922871206674484) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364353055) (lf 5903633724897170210836) (lf 69825364353055) (lf 69825364353055)) (node (lf 3473719) (lf 1153040264614051902) (lf 3473719) (lf 3473719))) (node (node (lf 88521357615247) (lf 14362034262) (lf 88521357615247) (lf 88521357615247)) (node (lf 13356277955) (lf 1135009369001164858) (lf 13356277955) (lf 13356277955)) (node (lf 2056395) (lf 1044931880639922198) (lf 2056395) (lf 2056395)) (lf 3539313))) (node (node (node (lf 1220741) (lf 1135001673023848492) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 8265105202209998159902) (lf 12550791339) (lf 12550791339)) (node (lf 1071970524325265550) (lf 12348842078) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147447) (lf 1153025968949411872) (lf 8121147447) (lf 8121147447))) (node (node (lf 113810124955787) (lf 112160789856286) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703085) (lf 837765195719196718) (lf 7583703085) (lf 7583703085)) (node (lf 66526963769431) (lf 675618014800035854) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 1153040263674527792) (lf 3260681) (lf 3260681))) (node (node (lf 2214797333) (lf 819254) (lf 2214797333) (lf 2214797333)) (node (lf 8389107765) (lf 1135033558256894004) (lf 8389107765) (lf 8389107765)) (node (lf 140752589619360) (lf 792714903646765076) (lf 140752589619360) (lf 140752589619360)) (node (lf 3227973) (lf 140753059233862) (lf 3227973) (lf 3227973))) (node (node (lf 6509830161) (lf 126458870415456) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990211) (lf 9298122896727891165262) (lf 47834057990211) (lf 47834057990211)) (node (lf 138554371571884) (lf 82469680971798) (lf 138554371571884) (lf 138554371571884)) (lf 3391869))) (node (node (node (lf 1384583) (lf 117656670355510) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 6862972516317008347180) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 6051198665889813790732) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 6936768495413189017636) (lf 1040507) (lf 1040507))) (node (node (lf 3288604689) (lf 112161729380396) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 963865983809404974) (lf 12550824099) (lf 12550824099)) (node (lf 6376087579) (lf 1153009475066789902) (lf 6376087579) (lf 6376087579)) (node (lf 3211543) (lf 107764488208452) (lf 3211543) (lf 3211543))) (node (node (lf 10404368998033136959498) (lf 138550948364346) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523341879) (lf 1008923970718318646) (lf 8523341879) (lf 8523341879)) (node (lf 131407143297191) (lf 1044943975133790228) (lf 131407143297191) (lf 131407143297191)) (lf 3359063)) (node (node (lf 8338730055520019054755) (lf 17046683768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 1035944469373681748) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 1153009475872096282) (lf 17114718383) (lf 17114718383)) (lf 11678048302))) (node (node (node (lf 2885902347) (lf 112159112495180) (lf 2885902347) (lf 2885902347)) (node (lf 8707709976289488486540) (lf 94565516623916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134704738771141) (lf 7010555458514021908492) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089087) (lf 1153025969352065062) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 113261375242286) (lf 12013707411) (lf 12013707411)) (node (lf 1515672) (lf 1135002771931463726) (lf 1515672) (lf 1515672)) (node (lf 53332690034719) (lf 127555698016270) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391789) (lf 140751985377368) (lf 3391789) (lf 3391789))) (node (node (lf 34636831121431) (lf 123159127523406) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200551768223) (lf 7822347331036307374138) (lf 140200551768223) (lf 140200551768223)) (node (lf 811083) (lf 828750302432985110) (lf 811083) (lf 811083)) (lf 3457381)) (node (node (lf 783718705347707014) (lf 927828389891833886) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 1035945569556414550) (lf 13893197963) (lf 13893197963)) (node (lf 679987) (lf 84668704227354) (lf 679987) (lf 679987)) (lf 15033491552)))) (node (node (node (node (lf 1204363) (lf 1035914784774340638) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7896134291938117009438) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 127558583681036) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566565) (lf 972878685319921696) (lf 8389566565) (lf 8389566565))) (node (node (lf 7527046280383705464964) (lf 123154228772960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 95661135921198) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441748119) (lf 140753058758668) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249042656) (lf 1044939578966261808) (lf 17249042656) (lf 17249042656))) (node (node (lf 84023517438318590189256710) (lf 15435874356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150620029082) (lf 1144030862041055284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338129) (lf 6493947549655459119124) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 891820483728162884) (lf 3440955) (lf 3440955))) (node (node (lf 105014166282383) (lf 14362214486) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 7584194661) (lf 882806692101259286) (lf 7584194661) (lf 7584194661)) (lf 3539315))) (node (node (node (lf 188423) (lf 8925921332) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 1008893184392773662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 17181925560) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 891800692518862880) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600770206283894702214) (lf 10603937822) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526737) (lf 918829989012013102) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441764553) (lf 5903651735997144842254) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244301) (lf 855787295641944124) (lf 3244301) (lf 3244301))) (node (node (lf 14563877015) (lf 16912449590) (lf 14563877015) (lf 14563877015)) (node (lf 12685099180) (lf 1144052852273938484) (lf 12685099180) (lf 12685099180)) (node (lf 843875) (lf 846777894948012052) (lf 843875) (lf 843875)) (node (lf 3260743) (lf 17181769808) (lf 3260743) (lf 3260743))) (node (node (lf 88521290481808) (lf 139653010145376) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486173379) (lf 1135020364117262414) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211023) (lf 1044953870872805398) (lf 7584211023) (lf 7584211023)) (lf 3539325))) (node (node (node (lf 1384581) (lf 138547391594550) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 783720899202629676) (lf 97318390243469) (lf 97318390243469)) (node (lf 963886882651390098) (lf 6124994649384040972300) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2089211) (lf 101166076264484) (lf 2089211) (lf 2089211))) (node (node (lf 10805715087) (lf 11543461932) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 9298122879135705120814) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510305357) (lf 1153012773601722382) (lf 6510305357) (lf 6510305357)) (node (lf 3195163) (lf 140750643200068) (lf 3195163) (lf 3195163))) (node (node (lf 102815008776331) (lf 117661435084876) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576148527) (lf 7516930102) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638249672) (lf 127553281703956) (lf 15638249672) (lf 15638249672)) (lf 3359067)) (node (node (lf 88253503491431971867082756) (lf 8264916051025648255006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 1035944470044786772) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171696) (lf 1044931880908357658) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1105974))) (node (node (node (lf 13624254603) (lf 113258624122958) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 9298077842039919706156) (lf 26941189349415) (lf 26941189349415)) (node (lf 972894631594852500) (lf 1153018271025725452) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544365527102) (lf 855785096081817648) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161207443) (lf 123156980039726) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 7516635188) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 855762000834707470) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408175) (lf 140750105477180) (lf 3408175) (lf 3408175))) (node (node (lf 52231030448159) (lf 13825409102) (lf 52231030448159) (lf 52231030448159)) (node (lf 139650795946142) (lf 7896161328929044070458) (lf 139650795946142) (lf 139650795946142)) (node (lf 109412288176133264657432618) (lf 720658409120333846) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457383)) (node (node (lf 1035923583015338118) (lf 954849988058726430) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1144031961552912470) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 127553684357146) (lf 2007267) (lf 2007267)) (lf 1089648))))) (node (node (node (node (node (lf 155659) (lf 1106040) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 7527109338470707314718) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 126451354222682) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 828759099197227040) (lf 2023603) (lf 2023603))) (node (node (lf 13624369291) (lf 116557158940756) (lf 13624369291) (lf 13624369291)) (node (lf 91276186993368266130636814) (lf 954857687056285740) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 101164465766412) (lf 1761367) (lf 1761367)) (node (lf 140204310388927) (lf 127555698294832) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10182836929063844724740) (lf 138550143057966) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 102261292744756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938719) (lf 1153030365788028942) (lf 52232909938719) (lf 52232909938719)) (node (lf 3391797) (lf 891817185193279550) (lf 3391797) (lf 3391797))) (node (node (lf 52228882915343) (lf 123159530176596) (lf 52228882915343) (lf 52228882915343)) (node (lf 175926021685296) (lf 963872582355566650) (lf 175926021685296) (lf 175926021685296)) (node (lf 1941675) (lf 7231871356900223533078) (lf 1941675) (lf 1941675)) (lf 3506539))) (node (node (node (lf 1597603) (lf 94566925910060) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 927828392710619166) (lf 3959775267) (lf 3959775267)) (node (lf 113813078204559) (lf 127558583844896) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852433461) (lf 846764696245076000) (lf 7852433461) (lf 7852433461))) (node (node (lf 81604190059559036492267526) (lf 138547391594616) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 95665028235310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 972895731106496662) (lf 1044916486940033038) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3416479) (lf 1153030368069730352) (lf 3416479) (lf 3416479))) (node (node (lf 7895918115861830975622) (lf 12482723894) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124085) (lf 139646433181748) (lf 4094124085) (lf 4094124085)) (node (lf 6510288977) (lf 720657310548230164) (lf 6510288977) (lf 6510288977)) (node (lf 3375425) (lf 140750642348100) (lf 3375425) (lf 3375425))) (node (node (lf 720663361889681550) (lf 819290) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 117111747289283) (lf 1135019264605634636) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315693613) (lf 127555698081814) (lf 7315693613) (lf 7315693613)) (lf 3449251))) (node (node (node (lf 1368199) (lf 8926216244) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 9371954882630858309662) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 140751984681048) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 140748226428960) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 10604183582) (lf 1140973581) (lf 1140973581)) (node (lf 97318323159184) (lf 8486430111093989425198) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709622493337) (lf 6493974567954688507918) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260687) (lf 127555966795836) (lf 3260687) (lf 3260687))) (node (node (lf 14563942553) (lf 117660227125306) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 963883575726948406) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 101165002637332) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457359)) (node (node (lf 2617548835) (lf 15435956326) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 963886876006727764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735119) (lf 828750302701420570) (lf 8523735119) (lf 8523735119)) (lf 3473791))) (node (node (node (lf 1384601) (lf 102263507845178) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 9297942734051098345516) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 828750301761896460) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719037) (lf 792724800190939174) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 792721505079378060) (lf 11543707692) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 34638307581975) (lf 1144009971320176686) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510256205) (lf 1044931880103051278) (lf 6510256205) (lf 6510256205)) (node (lf 3244321) (lf 140750777417798) (lf 3244321) (lf 3244321))) (node (node (lf 102264984453258) (lf 13691125836) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705567) (lf 1135033558256894006) (lf 69823216705567) (lf 69823216705567)) (node (lf 909421) (lf 6936669408524805292054) (lf 909421) (lf 909421)) (lf 3539291)) (node (node (lf 94569074278532) (lf 7822203200455068467230) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214723) (lf 1144030862041350228) (lf 5302214723) (lf 5302214723)) (node (lf 958563) (lf 972878684917268506) (lf 958563) (lf 958563)) (lf 14227767301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046741118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 9297996769550045495326) (lf 11879653541) (lf 11879653541)) (node (lf 129756131049612) (lf 1144052852273938522) (lf 129756131049612) (lf 129756131049612)) (node (lf 1728691) (lf 7969786161343779700768) (lf 1728691) (lf 1728691))) (node (node (lf 9887797105876965343236) (lf 117656670470230) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 1008900880974168108) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 882782499087351820) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118554302) (lf 7969840213335401267248) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 954846693886673028) (lf 13690830900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559963) (lf 963883575726948404) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418639) (lf 127552879050766) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359031) (lf 104459913527358) (lf 3359031) (lf 3359031))) (node (node (lf 52231030431767) (lf 14228062292) (lf 52231030431767) (lf 52231030431767)) (node (lf 175925887369248) (lf 1008908578629353530) (lf 175925887369248) (lf 175925887369248)) (node (lf 1958059) (lf 7010555464011580047382) (lf 1958059) (lf 1958059)) (lf 3441009))) (node (node (node (lf 303109) (lf 94565516541957) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 954849990474891294) (lf 12550774955) (lf 12550774955)) (node (lf 1071970524325265550) (lf 124807187726396) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523817079) (lf 7969849211738563002400) (lf 8523817079) (lf 8523817079))) (node (node (lf 96217938927759) (lf 10603626526) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719405) (lf 1135002771930923054) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 828744804337893390) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 140749300170800) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 14362001462) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860085) (lf 8053882932) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345441441) (lf 1044925283435839508) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522881) (lf 140750776565830) (lf 3522881) (lf 3522881))) (node (node (lf 855771350710796430) (lf 16912449626) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 954875284410613892) (lf 954876378217087054) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16980484301) (lf 1044939577221431318) (lf 16980484301) (lf 16980484301)) (lf 3187075))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594548) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 1144001175227334686) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 5903597691702104670220) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161176) (lf 140748226543648) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731789) (lf 11543150636) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 954858786031042606) (lf 3959873587) (lf 3959873587)) (node (lf 1008925627905540248) (lf 720654011073822734) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293461) (lf 104465953439806) (lf 3293461) (lf 3293461))) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 116555749425206) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012121219110) (lf 855765298430066708) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211601)) (node (node (lf 11476983971) (lf 16912449648) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 1008922871475208276) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 720660608143589402) (lf 16040911055) (lf 16040911055)) (lf 10604306462))) (node (node (node (lf 1006739467) (lf 1008918475643289676) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 837764092583657516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704818709) (lf 720652912501719052) (lf 5704818709) (lf 5704818709)) (node (lf 1153060609606975676) (lf 101166210482214) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1812127763) (lf 11677384750) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 1035923579860729902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690034775) (lf 101164599869454) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 17181376592) (lf 3309861) (lf 3309861))) (node (node (lf 34636831121435) (lf 116562057658446) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911243935) (lf 7600977394952135344186) (lf 105015911243935) (lf 105015911243935)) (node (lf 909411) (lf 1044919786011836438) (lf 909411) (lf 909411)) (lf 3375461)) (node (node (lf 88859811084653856798556166) (lf 9297942726354516951070) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 1008923971792142422) (lf 13758980291) (lf 13758980291)) (node (lf 974931) (lf 855768597904474138) (lf 974931) (lf 974931)) (lf 1106010)))) (node (node (node (node (lf 1138823) (lf 954849991347306526) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 918821192113684510) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 126451354222692) (lf 52232238784583) (lf 52232238784583)) (node (lf 8121131109) (lf 846777895753318432) (lf 8121131109) (lf 8121131109))) (node (node (lf 112711552868493) (lf 8926396506) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155279) (lf 1008900882047959084) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215052822) (lf 127552744718348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304291885280) (lf 855780691592855600) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 30238650327059) (lf 737332) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015911276715) (lf 116554944118836) (lf 105015911276715) (lf 105015911276715)) (node (lf 105785658228184424664121374) (lf 828744804740546580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522871) (lf 127556100276286) (lf 3522871) (lf 3522871))) (node (node (lf 105014166282395) (lf 123159664394326) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624713411) (lf 1135009369001230394) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 1153018271696814102) (lf 1663147) (lf 1663147)) (lf 3359091))) (node (node (node (lf 1351813) (lf 95666437521454) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 963857189192777758) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 15571116216) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800679) (lf 882793493264105504) (lf 8523800679) (lf 8523800679))) (node (node (lf 113811198697611) (lf 113260301500446) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703081) (lf 7600977388355065577518) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769429) (lf 675618015739559950) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 127555160752176) (lf 3326217) (lf 3326217))) (node (node (lf 10268893333) (lf 15435874358) (lf 10268893333) (lf 10268893333)) (node (lf 8389107757) (lf 138546787516468) (lf 8389107757) (lf 8389107757)) (node (lf 17181712544) (lf 792714904586289172) (lf 17181712544) (lf 17181712544)) (node (lf 3342661) (lf 118753564754000) (lf 3342661) (lf 3342661))) (node (node (lf 10625756950164884619280) (lf 15033303136) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56630687948871) (lf 9371909873022863589454) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 127553415806998) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 1646727) (lf 8926216246) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 7527055302971760164908) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 1044931881579446308) (lf 1007707) (lf 1007707))) (node (node (lf 5436088337) (lf 113261241024556) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 8265105211006091182126) (lf 12550824083) (lf 12550824083)) (node (lf 6107586587) (lf 1044925283033186318) (lf 6107586587) (lf 6107586587)) (node (lf 3227927) (lf 972885284000301124) (lf 3227927) (lf 3227927))) (node (node (lf 10404369013426501148690) (lf 139650460008506) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228243487) (lf 1035945568885194806) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394310) (lf 127553281589268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424599)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 116555749556308) (lf 14564270279) (lf 14564270279)) (node (lf 16040714415) (lf 828759098794573850) (lf 16040714415) (lf 16040714415)) (lf 1089588))) (node (node (node (lf 9597722763) (lf 1135019265209892940) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 837764096207568940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307415701) (lf 7231916387398939181068) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529118) (lf 1044943976341749798) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 116559910174766) (lf 14161191059) (lf 14161191059)) (node (lf 12416516248) (lf 9372080992216517935150) (lf 12416516248) (lf 12416516248)) (node (lf 53332690001999) (lf 140749837549582) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440941) (lf 15570763870) (lf 3440941) (lf 3440941))) (node (node (lf 52229017165847) (lf 13825245262) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015844126878) (lf 8265069188806141919290) (lf 105015844126878) (lf 105015844126878)) (node (lf 811051) (lf 6936696430122569564182) (lf 811051) (lf 811051)) (lf 3359079)) (node (node (lf 8486285992611741450374) (lf 86868935213086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 927853687049044106) (lf 9298194958719975735382) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 111830139851395718072385586) (lf 127553684242458) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1089636)))) (node (node (node (node (lf 1335435) (lf 86870345056286) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 927828390697353246) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 127558583697422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566549) (lf 101165807943712) (lf 8389566549) (lf 8389566549))) (node (node (lf 918828891447050372) (lf 8926396516) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105872015) (lf 927837185984856110) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415303) (lf 5903624714399380570126) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 1153025970023153712) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879251) (lf 917556) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150619963546) (lf 117655261069364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338081) (lf 828747003763834900) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 891820484667686980) (lf 3473723) (lf 3473723))) (node (node (lf 87421577519247) (lf 14362280022) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 954875279242330188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389533805) (lf 891813891356016662) (lf 8389533805) (lf 8389533805)) (lf 3252619))) (node (node (node (lf 319495) (lf 102263507337268) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 86868935524382) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 127558584074300) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 1044943975939096608) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842263877932630150) (lf 123155906297886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 918829989548884014) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441764505) (lf 7010456380421731205134) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260685) (lf 882808893406216252) (lf 3260685) (lf 3260685))) (node (node (lf 10805780629) (lf 17046683702) (lf 10805780629) (lf 10805780629)) (node (lf 138551150198956) (lf 954865381221548086) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 855785094202769428) (lf 1892579) (lf 1892579)) (node (lf 3375437) (lf 127557845106776) (lf 3375437) (lf 3375437))) (node (node (lf 123156108132504) (lf 917604) (lf 123156108132504) (lf 123156108132504)) (node (lf 127008023044291) (lf 1144027563506221134) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584210991) (lf 127553415921686) (lf 7584210991) (lf 7584210991)) (lf 3359103))) (node (node (node (lf 1646725) (lf 139646903238710) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 8264925065921484406828) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 828744804203675660) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 127555698196516) (lf 2056379) (lf 2056379))) (node (node (lf 11879456911) (lf 123156845821996) (lf 11879456911) (lf 11879456911)) (node (lf 11363716799950764785700) (lf 1035923578652672046) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8389402715) (lf 828759097989267470) (lf 8389402715) (lf 8389402715)) (node (lf 3244315) (lf 108863999836230) (lf 3244315) (lf 3244315))) (node (node (lf 837756402512576650) (lf 13690945612) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148511) (lf 138546787336246) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638249640) (lf 140753058824212) (lf 15638249640) (lf 15638249640)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 774706004842872862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 9298194957620464107604) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 1153018271965249562) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 12483338298))) (node (node (node (lf 10403045515) (lf 963886877416013908) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 7822347323339725979692) (lf 34637904994343) (lf 34637904994343)) (node (lf 1098997070630109332) (lf 846777894411141132) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 115457101795695841518534718) (lf 882806693846089776) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013756563) (lf 11677761582) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487963) (lf 918836583665713204) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332689936415) (lf 1153025967741452302) (lf 53332689936415) (lf 53332689936415)) (node (lf 3440943) (lf 972880879913992252) (lf 3440943) (lf 3440943))) (node (node (lf 17044242358287) (lf 138552290541646) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228358193) (lf 954865382295502906) (lf 4228358193) (lf 4228358193)) (node (lf 1958125) (lf 720658410059857942) (lf 1958125) (lf 1958125)) (lf 3506535)) (node (node (lf 1384489) (lf 86867458834462) (lf 1384489) (lf 1384489)) (node (lf 5436448781) (lf 1135030259721961562) (lf 5436448781) (lf 5436448781)) (node (lf 2007251) (lf 140747823890458) (lf 2007251) (lf 2007251)) (lf 1106032))))))
set_option maxRecDepth 524288 in
private def p30492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeae01c83aa875300e41d443af80720eba1d6c03907590ec601c83b08637197c18d431d8cbe0c7218fc65f063d0c8632f83208673194c19c46718cb619c2336c65b0cd919ae32d866aa0e3194c838401b806e006a34fc69f001d41ee05d80811537020c2cc4a6795360acc15a8a6695372bcc1578a9aa0f3116422d8028a0ef164c2c880891f9541d6012801d07ed41ce04180bca0e3195c32c8b8c8493169c0ed8248983314ec29e8c18a0df33fc1408e74a0db051c0e25063a0c625aa835c14905e141a61f684308037015400d81e4a0cf33f478784191e11419600b801902c1418e4c884e1135d418629e85c50c7e07b42a7505f8c3a1694331c6530cc5417638586f98f261be2413c355104d3d2e7a58388a0b71b6c0a9505983da39b282bc22320293d761118f5ca0ab09442cc47478f261d1a829c5050ced41463de872f070d413e24d8610a08f076c82346f783b61bda826c2cd05bd412e16c8610a093407c82150478b4e14ec31283330596151c3bac2df0eea1e4c385504584420ca480a46f78c4a14ec2d382af043e0ccc2a382490ee61e9c37b504385960ba2820c7010e3d3dae7b585f68df71f0437d503f9eca1c9a3bdc77b0f4e1d1281bc7930ee940c62e0854c8d671e7c359804e97ff1dcc3d387b897a712840d646d38f5e1b4a5e4c14520611e663db87990bed2eae0db90370dad1b2e3d886ca973b137c5ce4ba5979213b45d24b9d89ca138c5ce4ba781d604725d0cba717422eac2708bd29743136c26e8ba0974f2ffc5d384e71799290626a8a408d7704f4092415982b21aea81ec2eb0f8a1c4e3d38712a07718943cdc7a70f3617da383c7b70e0d40e637186c38f5e1b0a81bc79f0dcd40d63a790338f621aea818c0e500d940be02182aaa05b3d2c1c34165829201b20b1c165003a058a815c22106620c1a242c3070e46136223ec47d0bfe1212814c39b072a11ea813c2d705aa3f5a3b2c65d0baa1d92391c7230e621d9a812c65d0c86173434550238cb20d847f250078c82401a7d4c65b1f513fee07281c29f833fec34547578f4e1d5a3c0c57d0bb63f043c047498eda1d22810c7310e45407e38a877d8f261df27d6c65906c23eb280ec2af0515406e7b287b2a03307a42ee9017855a0a8a80ac65906923eb2809c06b058d40461a68f4ea01f197c3368601063540362d18fb88e831f043a04fb18a7a3ec2805c6370b8219da804c0df0179401e08c82eea00b0edc2a65003842a0bea800c3ed08111b6e3d786da8d6b1ad40274fff889a12527f7c4bb1fdd3ff632f83710d1d3fee303831a9ff316ec33b47858f0a15f23dac6450d111a9e35387b49fef10e42ef4ff5846a16627f9c65f046a0dc42ea86910c0e0c8a7f8c0b908613fbe22984a89fdb1804307847e9fd7197c11a83710baa0c6c30386908ebb1f043ae467d8caa19f27f4c5c70cf919ce32f86729fcf1ed43db87289fcb18ec33d4fe381f205827f0c0f90259132e314847e8993132403484ca8957115422b80288587197c1b9869085830b0c03182c0894f12ac30284a68cf3172432a863b06d619e27efc3f507e600a27eec6550c6e170433c45518a7a15427edc53f0b9e0f04323855a8f070fb47df476586e21a2a356c6ad0f0215f237ec57d05121e0c3db86fc8d531aa43b24fd98f6e1d7a7ebc3f107de00a27b1cf630ebd3f560128160873b1844043839d020200a27e9c33b0b6209c27e8c2b50bb93f3e31484bb08fd3f367da87c49f9715042a180289f9318e428786769f8f16bc3384fc58f6a1edc3c64fc39e921e2a7d9c5a31f66177437d8fc18f821e2a7dfc5b31f153ef62dd8fbb8caa19e27dcc2b50bbd3ede0e881fc9f4f02e411a836f054d1efe11a82a68e073e9c3df46ab8d561c0a37fc6ff1f6b1e9c3bd4fb3843e0ac414442f585ea15f27d8c3b70aa13ebe07182c49f5b0b3c1814fab84460b3c18446778caa19da7d4c6290cd53e9e3e087b28e031e4c3804fa583ea17440fc4fa3808e07d42e88f729f4300cc07b810c8d6b1e2435a4f9f872a0f127cec037040e07240f24f9b81ca07127ccc04704120a4c0fa40998066098404c4f978d9605663d886e482af0564003815681ef03dc07a86108aab14fc2aa85989f2b084c2b04f9380920e641f683c29f23082410382709f1f38ec1e98e449f1b0f542044f8b8cbe08bc2cc4f898b9e3e1e1f685989eff08ac7bf40018016000423783a480130024000824103b93e161bb85d506f53e0e079814102193e060a281bc9eff17441524f7d80920f640364f7b8a7e197432186109ef303cc0864f779eea026c2d982709eeb00cc04c46eb8f621baa7b8c0471ee13dce1038047039207e27b8c1f9002a01b27b7c047041207ea38cc7b30d5a1c643cb83030aee17da7b6c5690ada17dc1818f6b8f361e9c38e4f6981e204427b3c5d708693d963e087189ec71a9c3e14673863a0c7c30085870ce51cbe355872e9ec3053418443398c4216ac19c86629eb30c142f58f589ebf1f0c38dc7b70e353d7616683029eb7196c3394f59860e15b43314f578d861ebc3a642f58f6e1e0a179c2f500ce0bca7aac6150b52198a7a9c4b50c663d4630d864c9e9f195c0a683069e9b0abc2e48359070e19e47a5c7271e931f043df41c18c5219ca0dfc1bf00c207027a3c3990795157e0308067058d15762ae806b0abd) (ReplayFast.packedGroup 6 0x2c7630c861b1639458e83c84a8a2c3181c30784a8a2bf018417c515d84460a2a5e4c3d51791456e31b8fdd211e45663a987c483bb071c0ee5157864e0ccc469515580423dd28a9c4490f314536117914d0cd945460a18112a29f08bc18f514d8c020c828a5c0e10141452609c812aa28f037406051458d961b528a1c5cf0b31450603c8160a27f01fc0b0467f8b9219fa89ec17f19952fe61a98bf8a2770dc411a87650c0e0c8a89cc6bf0d9944de1668327060944d603082c4a26708d419151318c5e19ea5fcc1190c8244aa5f0cbe1178e12dc5fc4be1896a12c45f0466d8b620cec336512fa06a0242896c0f9024d44ae16582eaa253163c19147a786561e9a893c5b10cd944960eb8546a247173c32383c10aad44861ef8564a23f076c3128546a23b0db43b8511b85961e6a3cec57b06111a2e345879d0cd944661b182230f2d445e11582a6a22b08ac2cc511383b60b7a881c5a9220544462ea83710d21443e19a8388a21b0c4c308510b8e2e17da875c68d0d1e181c875510987da43162e790c4a20f191c2ad5105826e0492881c5ab14f53f367e69060a20318fc0f69061203f407c17450ff8a7a18fc3cd50fd84760c7a87dc7530c9943e62cb8274a1ef04643208ffea1eb0fa405285cb084543ce1678304a1e304f409550ef8e1a17da876c20b03f51e762bf85870f391a2e2fc86010d1643ae2c7831a873b1a14341839d1f1543a60a384d121cf01940e150e5875611f2871c57b09b14386229847ea1bf051417c50dd874e11ea86dc30f02c5436609c8124a1af018426850d58652088418350d38bae1662868c7530e39433e117831aa19b020406150cb8472432611d84aaa18f01ec7ba50bf8c5e42fa862c3c10855430e32185cd0d1143062d583370cc542fe1ad867aa17b0b247bd50bb895e192285cc7030cc542de2e88556a16b16d42cc50b383d20ecc2ad50b1872a0f0a857c16b092942b6331901b060942ae2e6864307ae0f7c2ab50a98b9a190c2ad8557214f08342b250a588a611ea056c237015a0a9a851c125003a030a178c20d03e905060a082f0a1430e94392804ea13f185c2a2509d8f3e192484dc7550f41426611a82aaa12f01fc05d50958d4e1e8a849c13b024942460a484d0a11f185c325508d845e0c82845c2190ac51dfe3a987608e930fa422687790efe3f643a4875b09b210940bf8498a113175415182a9046e02f2119c2a7055208cc0fc508782820432842c2350635420e03f80c2a10303dc086507b80fe4022818c07f017940ae1f6842aa00b08341514fe58baa1ed27e0c5d50d1d3ece2e987b49f5716bc3354fa18b5e103a7bbccd502ea32ea7b6c0f90249116e25384a508b604925aec4e316b93d8610b85629ebb174c3444f598e8a1d5c2494f4d81be0302216c58d08592f261ca83c6974f12cc32444858cb212123e0c04320f51ede1588fb28f6304fc7d047af80663dda2b5c56b1ed91e9e3298f588f4b19547a6479f8c7a40123cec65d1f811e5e32c8f608f2719647ae4791807a2e9a3c4c53d20611e1e10a8bc88f0b1964815477786ba3eaa3b8c6551fc900261028008860f196418345458a761512083c02d020d153629e854c83bf00bc0ef41dd805e07721d2c031074902460158090811b00ac046408f8056023a049c02b0125047601e811c823700f408d40a78076029a054c03b015102ae01d80aa83df00fc0f7410b805a042a084c02d02110ee602083b88cf7195433d46f58f6e1bd23b6c7b70ee11ac63e086b08eab1f043bb473d8f821d52387c7c10e1d003e3c4800e8ddb1e2437646bf8f121afa363c7890d8d1cee3c4873c8e6b1e7c39a46d78f3e1b5a398c79f0e751c5e39887168e1b1cc4386475b8eda1d6a3b9c7930f091dae3c987908ea71e9c3d247098f4e1c2239bc7a70ee51c9639287368e671c943a946f38ed61bca377c76b0ddd1a863d886a08de31ec439946dd8f621b7234fc7af0d3d1ade3d786f08bef1e742fb46b18f2e17da2bec7870af9013e35b804e8d5f1ac402746a38d5e013a007c6a3001d1a96352800e8d431a84007507f8b72153e29e854ea0fb14341b3814d060a17d432a83070af617c42b9867f0ebf1f0c3db875f09b13fa632a8fe88607196418143098cb20c22182c65906093d563298f548cff195433f44d98cae13622a3c53b0a8d152629d8548a0e7010c83946bb808a1aea804c04320113ff62ea8ffc8f6b19743da4fb7808e3eda7d1c2071f453e960238fa48133038c04c41c18cb607027cfc0491f3d3f4e1178fd29f4f175c7d34fe1808a3f827e3c65b1f8d3f262e38fc89f0700d47c14f79806a3de20fac04703e907de02381f683f3011c0fc41fd808e07f21e3c049078d0f2e02483ca878b01241e243c380920f0a1e4c04907913d1e0248f468d1b1974346468b8cba1a2a347c65d0d1d1a2632e86888d23197434841fb808e07ea191c65f064519be32d866e813f00cc04f409b8066026a0eac54303a90e7e2a0839e822300d4088410d806a043205fc043017d030e02180c28ab714fc2ad4f69806a3da2093c045024d04a60228128825b0114096412b808a04aa060c043018102ee02180ba817b010c05e409d80660272050c0330141043e01a810e824b01140924113806a044a2acc53f0ab1155e29f855683c700dc0f141e5806e07920f3c03703cd)) (q (ReplayFast.packedGroup 6 0x473e29688fd05be241c2cf85bb23ee474c33b87c30d4e473c331520da3ee192c48251e785be241c27188faa39f0cd4476452da3a614b4482424d864a0cec46688ed056a168c2ef843d088223d447985af07da4834126808b081d14b62dd91e70cee473c48387cb0e5e1f143a987c70ed647dc91083250676233415a85a3071e177c296864ca44316ec7e892210b622332910c62f05be23f48fb8649096e070447b4f898a7e3e2290fc14d1ae1487681087cb1f75486e8eb8546a4330d547dd520589c6136c9025209a3ee1932902c8fd23f30b7c4834e95a3ae1922385c64921361532233c2df11fa47dc0e088f711fe12dc2ce86510f521e8c81b876b0e0e15142a383a10746075c4798467055a17742de900111e9119e0e088f711da47dc7e988f1059a0c9c23782e085bf47dc904862911fe23dc48282df08ce1a4c3328909120618bc2dd859d0c961ea481b876b0a8a151c2ee8fd107420e8c0eb82ad119a23cc8d0840888cf0b7c23386710b62240c46682c1056a3a52233c2df11da19c42d8833311990b7e90489050cce481419288ff11da18a447b846711e20cec47f88cd03b6169c8fb91f905be1c2c38690370f5a152490bc4690c99119e90291f708ce240a90acfbb0ae60c0a233c2cd0cb214ec2ce864b0f521e8c81b87070f32151423382e088c71c243a9879b05c2118c32652138c9648463a9878ea4134824349890923d648244819211119a0ad448286931212484c2dd862f1f761f2c3978f5b064a0e1a908d20912061a4c484921111e2484c19d8f5a9fa3168c7e852138b7647dc2cd85b1119a23fc15a85dd0f1e1cdc2a381db11d9484690486931212241431789030b760d3c7dd87c50ea647dc325520f859a23b2180c57706021e62906c1db11fd48269048902a4171e2448052098cd616c4901d2031199481631889010c5e4812903d1591f7548168618908a40708fc900c2c1056a47fe1798e88a3fb0b343cc87a30c9543be8bc82cb21dd47ee16586b0a3f30b2c4774f09876e3c228fbc8ff0c2e24128fac091120547ce1a4904523e340fc1c351ef856a0e1a8f6c221060547ae1aa88eea3d31a4c7d451e789e623ea8f2c63511dd478e2dd862f239a3eea17fc7c31fb21f1432983250fa61f54223845311f223ec31c850f07d213640a590c911e20bfc3cd853b11fd43263078f4321920c8219cc325065e0ce4478908d119947868ea87c68edb1db43c651dfa2ea1f128eec54723b7475c32551d988a6133a8ebc76d0f45449681b9124a3ab1dac2ee51d38c7623ba8e8cf490ced473e26f88faa39b3f0c2ed51cb82fe460a08fc023003a047c8b15143878e0f0c7c99142a39304a48ddc0fd01f618428d6c07701b63dd404d917d017644d61f685d7235510362bf858d0819104e209858508153d0e16a823906411b461e7839302121b441d24ab98d5e1b2c08444338b0e165c207442d885a10ca290c5cd0d210246048806b00d2148417c8ef881232ae42908e4f0122430c28c8f3b0a5a3d045608f44958714a47a04725874a1c943604ac19586158a290cab90122147c28c8e470a422b047254eb580d62b0e03384ce95832b0426781491c452b061ef8e50957f019c89a4145828a071255ccabf1572430c560806500c62b0a560cabf1572430c28c8ac1038a019c561c5631e852b0628c8ac2957f024428c91be9573024428c8ab915aa0f7c7a24ab9958202448dd8f3b1e82110428c91ad1d6a0acc55f84b5157146ee28c91b9037d2b060488519158209ec15991bf1d6a14648d64ac1812214640df91bb2372430c56091c78aba3d128ddc5d307da46ea8e2c19d0861470e2e99068a38317e4302847ea37f051c56a91bd80ca07128ddc431033a1a3a8dcc5d506ea1a3a7a1cf3d0a423d0a8dbc57f0b1a103a75aceb91d6a148475751ab8b6644528bfc4d522fd1b4639286d095ab051c2674ac380d20712560cac109de13dc5614ac195aa13c4560409181220acc7f28fb323563cec47a84f111f546ae04882b31fca3ecc8d551b58e4e0e22292cf450a4a3cf28d9c3df0ac546ae21e88f481233f948d580910a3246b4727851d1c8d46c61078276a35f03e435d51ad81ca0b1403381c4a3573ae428e8eaea35303848364091812206d675c85251d5d02460da81b3058208fc04882c5042a326e28f8ef88123038c06f851f1e76326c688843d088201bc04880a8a34f01ac16251a5a21e3f9c8d1c59f0c420cd4331472d8ed61cb28d0c5850b2e09c28cfc2192241467623884750c21466e07f807923330c4c0b3519781fe18428cac0eb0211464e08491450f2146460e681e4a31f081c0fa518d88ee043a8c5c4a1025146260318560a30f03cc087518581da0422048d18101211da636387688ddf01e404d46cf8dde1b3a8c1c06f0152023c8c0d0330d891b7e03084ce8daf03bc0aa811d0dae1b7a8bfc071011a055436d86b8a2fb01dc06d80bc8bdb17b42f9917b9f763d7c181517985960b7a8bbc4e512c145d63a9864a8f571d6c3d5445d88ba18428b9c6230c4a185c58d4bcd889a11245e651718ace3eea5adc6350c662d6a8b7c6b10f412ffe5ff8544a2db032c0648e0ca2d701cc054516981ae03346634d2d805a00c40178d2ca2cf0a5c1be516588d604228afc06900d60be25f3c06322bd2cee09d82f8963b2c7459d862717cd) (ReplayFast.packedGroup 6 0x4ac61eb83c2a55f03ac93652ad81f204a2955c07701b6026a954d17d06de495a953c2131ef94a960788128a54713540c388bca543174c34751938922464a94fc00b011d1ebe03c87aea53b004c00c806c85b3073416c529b8022005c036529987a2105c221400d801a001c2008725011d4a5e200808ea52b0e5c1d55293800e023a1c9c04107264282948c17724854a3e2e78558a30b04d48c2407d8202059a03dc07b00fa1662946c41b02f602a2914c20724512ae60168ab8865f253448d832f13854a2e0d19096a513098c160518d81e64632943c6290cdd44b609e912ca50b036c7ba512f88a612b239cc03301c201b2222c3d3019a0ff4037912f08891bc61e7839307720e943788738a507174c3485263885a0fb421591b70bae498a940c32706961e4a5d2c37503e92e8630a8662973b18ec1aa902d1f752e6e5ce8ba1174a13a42758b9a973b2e745d05063a0c64a0494184ed12bd4a0e4c2928189c613944ad527f884e10a42cc429b85220a6c2cc527d81da11bc368527b891e04721eec3dd0ac949e60328063075a49de01381e4a1cf051c8738ad4a4eb007c05d5193825e03ac0c19192a4e74514084527180c20194266526f81020a4405f526d836e3e5c08441f7852a07dc00f80be990301cc0534c7f98fe0e04640526b84e209dc071809aa4d3033c04952679e9219ea08dc0eb0235077616e81dca4cb036c931c0770175498601b803304ed150e2c9854303ca09c292fc0cf185f01c40464c29985e0e1461451bd80d246f292ed1591fb9496e06f82970589496600b80510135495e03b80bea4ab48442ee52538db204728f1c59d23c5494609c924f833606f2926c13f022548ce0798110a09304dc9194159819e01c40b5808d02b206da613d049184d492e2d8866aa49341241798c36a48f3d9438252458812007404d524382620472920c0b10861412629f855c8faf18fc1a8906103da41223eac7d70fb201b23e9c7d30faa01b291fc1f9054548f610881e4a477018c0e252398692411481f838aa46f16ec3178fbaa46b074416c518b827a462a919c0f1021948c622b8128a45f0e541d6522d87ae1332915c0f1026e04a2914c1c903c5489e3148faaa44b038c7ba522383ca3e741098558a4430b5411c831a85e3156c1788556956f110421e8ab6a41b16cc13b520b82863de2904c0dd212d48160228043035d480e072906ca3cb113426c50fb86aa1dc487d87c4a3a318ec7dd51cfa3a21e82126c24d1205431685c8676a17b076c877479f8a7a1e7a126c8fb23ee09343dc875311de2414466c6350c95093612682df120e468c476424d849a241217fc5d30585093647e824d05fe242485e8907218a23e431984b5239e233447a860b0fa61f5432f84db09ba23dc47990cb0b5e3e1a466d1f70b7a136c26e88f711e616bc0e0864906761ea446691d38ed63f428e7c63323ee174c2e688f50a5a2402862c24d08a6473a233c69d1f6509361268907120a119c47c8633218945d68608fc51fa142f626f88fc849b093447d82df11fa42f426e8fc711e542f6126833b2405093617f890911f6119c47c82df11fa113432b91f7120a18cc25a91750cce19343d487a30df21dac126856f0b721e6485e8900a2eb0b7c47e88fb09b623dc26e86291eb616bc47948ad89b623da233c905115a24042dc82ff121219148f288fb23ee45d4348868d0afe192c3d4877d0ed615347e883b3119a12948e9833b08cd474e483869d09c612ec47b517591de241445689010b720bfc484864523ca47dc1a3864b0f521e843be870f0a9a0ecc256811505d60b2c47648ad85fe2424322890523ca173416188ad05be45d448251cfa40a23da8bac907218b47dc47691a3213b45d43dc48ad915a23ec47e81bf09ea06cc829c2f31c3d3f2608c8d7e8a5b16f429e909c8277370477c813b0255102e030812485ff23ec17f852d11fa0b7c483859f23ee482c33184e511e60fb420589010a7e173c7df83371199102e2dd852d11fa0b7c48391cf05fe47dc2cf920b1f9223e419c87c50ea61f1c81b87c3089a18e427288f307da138c47b8663064a19543e987d50a7a48243cc82c923a611ec800840b2196115c864857f00f20c6c0b081a308613f2616f890709ca23cc1f68fc9218a1dbc4808f4920a5482e2dd852d11fa1ecc7a4833911f2473c3dd90371f9142ee1e086470949414e8f58fdc9f930b7c483859f23ee138c47b8453097611ec1d090ba867318e482942ff8a5a23f416f89070b3e47dc47a833911f6481447b845311f23f243e182ff23cf1a9c33142ffa3ee138c17f88f6867314b447e82df120e167c8e788f524460ce4480863720161f1c3e290370ea6488447b920908f6474e1d091f72177151447f43398a5a23f416f89070b3e473c47a92230caa47dc8e988f90c723f243e287c30ea61a9c331922111ee479c30388ef120a42ec23f88ed05960ce47c18f790c9a30d409b879b0912369285dd1f70f8a1d4c85d51e78a5a23f447a91cf23a623e47e4922111ee1f143a986390a7e197c30882d723ce482625792091209479e23f810d027e14ca8e9c53f0cbe191c30882d723ce23dc25d84a908fe04dc08651cfa3a6473c2ff85f90a5a23f491088f7241a488c47a88fb0a0a23e425d84a507660f0490552238a1223ea906c77d0f524832910d20511f5))) (q (q (ReplayFast.packedGroup 6 0xb5c4f88af714a216c41798b6902c217440438f8a95ef0d1c117831f063605745b689d693e30d1c117831f063627c40ae8af716db18042d892fd24d64644031820f013609d257bcaf706a22db25b4c45f0aba4dc429793151de611ac6a443bf80920efc0144b6586663952592c06b09992abe9bc937f068a08bc1a3852105c61754888862d139e274c60c86191386167432587a90f461df43b58aaf0b72406483f4af383d2405a557cb6718122cd41658b6a85c70d1c2908c1926da2da457986310b72186432587a90f461df43b5854f164a2dac1718b65155e16745db536b841e4daa9bfd3790d291d563aa878aa6fb04f4093537781ca06f2770d37713a9368e7788da309223b829bcc69326f227529bdc08700f2103a9bcc33b26ef23ac9bac92526e7271498f893ea6e33b1c1c08e209563011402181ac940b0b54990832293e327c41ab8353156127c64f8835114094dbe31885b90a9e426c32553478b46092a7e8d3471fa12c965928ae50fae2d7a5b5c65708961e625b4caf506a22daa579caf306a22da29b6caf106a22d9a9b5c0df058d14b630c852c8eb71d6c24c53698efa1542528ca5106a62db27f8c5d71fe14d9e1aa91d0a6cb08d41b78322a6c70d6c286867aa6c30d6c286867ca6bf01e404f535d8c2e4d6e46690d121e54d662ce90370df21dac98b824b07fa178a892c6170b3a478491b82ad0f8e4494138535784460b3c0f6935585d20a249a9c7010e29090681b876b0a8e09042ee5351856647829a7c0b108594d3684180c301020c82078c0f1024d4d2e30e9349a5964d1e90888cca68b0b3c0a6844d1ed643ca9a1c63b1e923d947dd857320294d06317863b16a14cfe3e5872f0f8a1c4c1c4813105d545c631786150e521c9c3538f4922e2198a965c5bf25954cf62d98410a67700a4024928ca673167481b876b262e0fec2ed53378c5e4cc299ac22f04e14cce9908f42a663477c91b532fa2be08642b251e18b7616748f09236a65b16ec19982b51739092619982af043e0922995c3491d794ca6195822320be406c80a50b98656198c3d98f65069e18ec80a857321714c9e286814d0cfa19ec2b985710bde1212992c3d907851c0e331870322394c8e31288cca643007c0118160a427484c2ee531f8b4e189446691d7223d403e2d8822f201d4c3e8ac9236a17342e47dd4a2d945a14345e551ed859a0cb48f652af82624aba398c0d30e610e4e1e783928a8716042a150fb8c5e43ea936c13524d91d262858748a43b18ec90e5309864e4c22974c0c725d14b7e06792dea597167c5db411d81de047228bc0730a2d49ce31792ca8d4703bc35151cb8a3e49ca882c0c72395047e02d811e8af303c488243018af20c028d9c21923652b061ef8ac08bdb15bc2f647b78b7e1eda946c5cd261d47462dd91d0a4f703349464201826649ea0eec20103b90566098815883ef037c0fb531d826a04228c1c0c7230545de26f9176a11f18c4847530181c64c02954c0db255146360a1918ca637084c1ee53198c8a444298bc59d213d1e7e2e1879ea29b0cec8a6516d819a45b28b4c0d922d1440e2cf91028f2304bc3c847898c6e1e223bbc6590eed23c612688f0a5f7036c97d528580ee4a1298ac13f230d49be06f926ea45f0f54917525781b6495a290c6430a414c4e2d781c0a1630f548584fa383923e8a7cfc3d51f3d4c462eb80b9055548761b0921d1f594c3e32182f0a61b0c9c15993088e2f1c5c39782eb071a4c2e0b9817719e5414619a82b320a2468a826c61b20994c261a591f1250143d628590f4a60f08ac15153058ace15b48bd530387be13420b2c21502c902761d5802101394c06107825d058d4bfe3cc871105d14bf62d78f5aa48f0c9c92352fb80ee45f42eb80baa5f3067c81852f7804604a297ac06b00ca0b1a979c5850861001601887350d6600141d252f181c64b32977c0df212d4bb62c7859708694bae0338564a5d310048c152e7a152157214ec29d0b3132060b68c8083a7074c11e44e9a53226944c284e9135d4b9604380850b314b8e1ca83aaa5c3021c1fb52df883605ec8c152dd842e159296dc6e5036d463e0e4918ea48f0b34940924705c147ce19a905f212a423a5f6c32923e52efe7e285de976f0acc2ee4a3b976e28ec515850314852ede5df8bb70a162fb25dfc5110a0e2efa36fc13f03790aa603286de85430aa42c782a0851716fc14552d98b0e3d6a96bc7c30e3643ca964d2c908114b562a083aca5a716742a252d181ba40c2967c0e1259b01e47ba5299a532136c26f89908a5b18f4259852ca597185486252c98b663dd42094e5583b6395208dc0eb02354a664dd84e3130d465609791948e634a6420b8730a32f0f0c94783c6820304048cb52c787fe4b1603792c4a477019c91d52c5818e023a961c06700c606f2960c03107a61ad2357c3d700d91a8e038802b01ae04c40b5803d0d461ad435786db0dd240cc0aa81b709ba023a8b2c6d50d96459295fc6b504f31ba40db426f84de161c13c52bd828e1ce295dc2f31cf54ae60ca91aca56f05241ef84cc9ccb038404d476983fa399228bc0cd0836147426a80a90ed2145a95ac0d307fa023a94fc071011d49ce09a8177255d2eae32292828e631d443a7873120664a7c1e883b8823b04c40b58bab0239046e097927302354ace03780c70151) (ReplayFast.packedGroup 6 0x198430f869496bb138c4d8461f84e23e5c7f3861f06922d7230fc9cd09c624e425cc32b0c3e4ec425c856d17414ec6195861f0c6a0b3c80a84b90e3a2e843a9856b08c219329d3c5cb0ee53f9e13893a71fcd4ebe2ea8690a74f09c47cb85190c3e0cac2cf86630f721c4c3a987b31eca1ef439793a709c624c29d6c0470092156a9d5c59704e50c1e15985bf060e45740b6838aa75316e42ee53a78c6a0b3c1a4939d13e20e241c382eb0572047225cc7bd0e5e1ecc7b287b90ea61c4c31a82cf273a40544f883890c9a0bac11484b902d61b5a4efc9df055e27aa9d1ca91055e2b827cbcf9704e24d2627189aa9f2f09c47cb8fe6a06b40d42214fe789c626b22bec3530af9153e2dc86310a9d3e5e7cb827112924d24498457da1823f9c2be53498c3e4d249d193a58ece1ee29d1c59f17420c949d0cfeb049947be054904ba07206da7cbc4e304e11d6e7cb81b68de718c4325457d866e47ba2a4c63d0a7a0fa428183b70eb615f2138c54904e22752352c6f30d491be601280272095151632c82cf208a19047b542718a9209c44e843078696088c183424b8b4e40dc37c854504960e8404584128a8b169c2a24d159a2a41129cec34921e527c630c89f0a72f18649cb51f18b7a349a2f8c5f105c1413664283fb19051dd608081668a8f168c0ed8b1d0a8e17c43ba4fd58b3a176a693c4390bb52cc62de859d074610e43b6d3170eda176a138c54904e224fa180c32923e247b2138c2710a924e749c588ea8533157c80142718a9224fc2a4939d04e20c94492935b0e3a4054180844b136109c69ce82f30a921a5414c93a1045616c430c8b3103ae09c41568349124a0c9c7ea4b318c6a196430c8b1d16620c9c8268d270e1a11843d6864ca7430d2417983791d7a4e7e1938924a73b0a642a48956a6570c9c9954fd18b723f4237fc2890dfe153a9cdc71d0602405292ac59d24aa4c8a9ccc223056647c418153978a7a18c45b553958b9a190c2ac535b8c321d9a180d35b0c6a186418093938f4623329adc3270c320d249ad4d158e3a1d9e3a988cc8ec319643b087670f3640842bb830888c7186423143a987b60ea23a4c3b70e921e7a526ca4d1a294e468f89014a71f3934669818d1b014e362c2859704ed48e615a92388a931a4c4e9829926161a4c4d786190d26112c49e854913854e2e15a8beca7130ad41c55387806e00cc13753838c320e8c46691d7262d4dfe290855c8a9314ec32c82cf0a914dde0a689aea6171a4c4aa511b88620f843b95093865223a2670c17b19c12eb62d0859d17593b5e1f6840e9cdb1e3c3a986509ae730c497f4d478c6a446a6a2c17b1c3135065f38f809a4f30b4877437d814a142c67942e39c2237140c18d7285330b8c14c869306fa349c1b88d40999b33340c68d7a872f0e5c1fb4a4d88d611bc76b49ef949a0acc4f74d41939e0acc483437d86fa0dc4693c2f30a4215747684cf982ee05cc67c4cad993e32b268acd4108d23512656ce1f1aea06346644c9fa61636940bd8cae98b7371c70f81831ae928e668a8d27031a327a38bcc6f189e063462d437d9cda28e41b9869306fa4bbc17989d31246232449e863505961c5c3d6932313850df622f92330d260bcc1be82f3119232b407c9384947339b41b986830d26117c1798a39157e044c9bb937f1a46347c8498d46a6ff273c4e98923127a4dfc30c86350e560e1c16e8b1d138528e6349845f05e6375c7429387249a044c08891511ed24e0c029811f1d0628e46c55387a1260df6703852f06f9424e0b888c89cdb1a4c84982f30a423dbc7368907127a07b44e5509385e639f2656ccad21260494742806102f6425c66f4cada70a32b45f3928a9fef16f47fb4cada70e05dc0bd8caca6df07b49b75383a706381a9c3ce8519ca424c0b98d92a70b3a140bb8d8aa707375c0b88e84a6ff1d4c9bf53818c0e1a4251cc48d1471101e20284070b314dfe4e9893d226718644664ee186e244ca14ccee105321a529bcc53d0c7e07b497f51dd876e36ca7e9cabf26ed0a6614c89d0963b16748ee437d9d0611ac698429986fa49e422f923306760bcc58e92490b6208bc7ad89c50c02167418d836f13aa3f4c15682bb05323e2c043936d24d60fb44c085bd0bba4dc63c78753119a24fa9b6d33303c93f4e19d822f0b623d6c300831b06de492432f8fd304ea075c7ce91ad1efe15742a38d49206e11ac3d48650a4f30cec11785b1064218047ad4b6d9d7a39f41c28e188a9318d48b788cc86fb152419d822f0b623d6c300831b16da0df27c8d26b00f209da5b6c33b157e400c22f822f0b623d6c3008321246627140ad8b6d13aa3e441079301058a49e42094f91855a08bc19d85b124c2492413b80e3058a01547c8821703aa3f5c7df85b718564c562378d489857167498b876d0bb9152617e8549056623c22a4c33b045e16c47ad8601064227142ce8fd303ae4aec29d845f24662c741798c2b1a6211bc232892513aa24fc2a482db0c6a1ac43b752d987da3fc283fc0e3014140662bf858d0811405e1ed83ac9fab23341c3872f0f593bce1d093169d430ffc7504e55a5b20c825d3c5bf0bb92db64b68b6989c226c257bc0211fa92abe1cb83a8809f013c399844294a3019403481bc93e318cc5d342e3955e27c43498feb05c527c655783471dc208bc18d831f0c1a)) (q (ReplayFast.packedGroup 6 0x8065c885c10f1250bc81183610c6a3eec2db836b246e080416781c10b0e16c45d785050a1a2f0ca128ad9151a28dc8228bed01721c74156941505492f0ea1790230f1208041b092371fba07042d88baf0c6a0b3c54c8c170652185ca1b4baf86c250bc91b8c031522185c68a4b9186c250bc811923717222f2c2798bd0972308043c48675163117061b0942f246e18d47dd85c7175e1e2410083610c6a50bc7dd85c7246e07045e185b10c2e34542e04b198c522e423c4c789163218641b08635285e3eec2e385b70ade3f748119237178a0d8416786591816306c225850525fe441c5fd4b198f1250bc1b09237182a2f8c58c8c0aa8731c4c5dc4c158f1250bc1b09023246e302c2798c14a86f134c2fb542f8f861c6c822942f0ece185c470542fa85e08042d887670c263d6a3b3c7670f8950d61938912a86716c40e05431864e245aa17d42f0f130cac3c4542f8f8a1d4c4e1942d8c2e2332a15c32712451e7638d8fd90f3950a630c84b72775509e21e85de94fb168453e42ef807e00f4177541b88fe120c26283aa8f3b1e7426c4b1986c218d48118fdd1632506aa11c61b1199508630b8648a67f1d4c5dc4c018cb63002120c61704814c9e1ed8482a20f07a488350bb897614c283ec8e5065a247a810c7f317a13eb62eb94269653175c88b4b1fa0fa3d7c9934b198a0a2fec22984bb2176306a589c57109b12a0625486471f3d003e00791948f1318d430a90b88d6f137446e42018cea080428c869b064a0d8417993430e4e326c1c445c1a46e3eec2e38a808403508430d832506c20b3c31a8bb90ea63ed4389917b28461adc9a182eb05d21c9c1c38389026203542e08573044e3eec3e1871b040243ca2e0cfad243a40842dd85c10f962c6481146b7a842186c1928361059e18d45dc87531f6a1c4c8bd8b130f861f2c38d872f21e63eb4113933f070e0e2417582e901aa08060b580ef036e080c37186d30d6e07bc3c482010c9d2c6658c8b3316522c8c2828b1f284b114ca12542781720a92a12c4bb2175508e30c9421864a0d849a187a11199507e25b87f2a83b0f04256541ba46e3eec2e38bc4962748dc7dd85c71625441e1e09106a1730b3c1b090b8a83308ac152424f849e097c2cc541583d25052a0bc0a519e530062eb9114978318645e047978a0e1e5a1dfc3bf0ab50dae1b58c00a72f4e5c3d186f2a82b1c4c1745369a6d21d62356c2230d59504e7b982a2a823112c5b5879b0f861c74811830989aa0c2274ace95262d503e19286709ed708340fd479786be0b3c32c844b029a503c26c857b0aea3dac3cb540f86be0b3c0a687609ff318bc7fc4f639ec60ce2a06c5bb0671502e9728166a797186422493ca989b14fc2ae8c4c9ccb01e473250af8a2642ba8bdc3650b92088c8bd54098c5e18648ef54078172175c7f88597054d1dbe7b2876e8d5b172c1f186aca74f0fa49d35405817206b2a01c58f04e948567a48f65242915462e08550a8031a7481241f7841207da9ffd30d11f94ff63228610a7f718bc3d253f9807200d452653f78e3617cc17a53f58d3a1a329f9c23d0b3104de2df8c2a81e304dc07853ed86aa24ca178c3c10c8e173c17853d986b230023f9d3d90fe54fae9c083228dfb14f42e281ed0df92e4634d866e8fe71fcc4b04b05a61a2aea54bca5f152e0abc5744a47948e2c1419a8b908fe71fcc30c89bd12660d5499b89b6a60b4fb44dd45f78caa17da85cd30521714d6e224935aa4cf499c3d0535ba6b6485e32c871b27d530062e48fba9783485c98b47a586661e922f6c34f0c5e195416683270bda118c5dcc71d177117de2f685f70f3640845dcc7c5242917b62bb85ec8e471c8c26c4a3d947a2f0428a850d17712f06600850b178149ce2dd9272965706b40d4807f017d291e1958327165528f65238a3d0a12288222cc4a9094e11641e253f1a4ae069a15fc209057d4fbe32e85d51fe94d6e3d189f0a34f01948d3529988da3b723f9d35b136e269494c86190fe54d6e9ad89a4a533117c94c53ed866a24629d9d3b306454fae2f98798a7d3191416153e7867a3b0a9dcc52b1d51421632e85d5222a0cec842535b88964d6a52fc2b50566297a3f9c94b123224cc3f988df0a8e26ca3f9c7f50fe6197419d93b911fa17548429114a7734ee44d95085a04e42129f2c34927761eb43978388a7af0dd4941539da7ae4e729f1c6830d0a1dd69728774a7c32f9c0a253dd84e24f7426d84e712bd4f7e836814700ca13429adc93326b624629eed3d912c14f6e19d90cea7b313844d253d7a1a24eea53cc4e114f14c261579308a7a74f4c9dd4a6b865229aa9ead30307be4baa9e9d1fb0f4142161b89084a3f718d48fd53d18cb20b3c31a916f27754f3e21e8e96a79b17342ab53cb8c6645bc4f851158b62492488a4ba785662e9a9e4c3db07614f1e32293bca7370acc9e3535b864e4d6c9cd53c78b7e177a9e2c1b306a60e322a3c3330a8d4f0e32284a4a78306cc1a98388a77f03743e053bd8baa0dd434853bb8c6a1932848d15f21214ee615985bf24a9003e00786cca76f0ab413a4719866a24922b5c32b0ca60d2416786410ad61c6433153b59eca17ca9d9c22f068917ce2bb85f306051a7e34f86b8a76305344d84fe7a2f20e1c0eb82ad04e50c7e1a2831e9f2f175c218461f846a0dbc18f427184e2) (ReplayFast.packedGroup 6 0x173c1b586110ab646ec91a53b587ea02d421a53518cb2198c3dd87b3276a4d42a2ac53f0ac147461b091d0a8a7167c33150578ab615641cc932485130d7482b81ed20820a2216ac2d504720c8aa28c07b0131513e10f82af0df9513634d922696273d243ae844d0a0a2c4c19c544b876e3b8a7d8c5c31f6141661b49058a89316c4a23c69b0ce151161a89050a88706a403f81aca88348a4a1fc55b07b215624ecc2b513b11cb6396838aa037406c25c543d8d3a430aa1dc59d207d50de1148938999b333471c4c1586563052a17c34d0c6a0b3ca1754318d3a0242a17c2eb285305ac1c44785889a053426c433186621e1480d905ea38f430c8e342bf8a760afc3c591f0a07f0acc2df92128e170ca4822903f27811ab631983b70b861c2a15fc6590d590a5606f8295057d4b460ca92d0a83b09c434454158b9e0f041b5819f086950461d1862f23b64c5a987c62f261e508292ec35524ba23329f2c62f0b76427482f846906fe4cda84ec62f21394f4679d852f1c854f363b3913097832f047fc53cb86b60d5445853c5877610aa9cfcff90b76474c3e3539d8c5e3fe48ac9420a72f0d543b85393931e136c4d6536982c61bbc1178274a6b70ab4153535184464e9a3cbc6410f2d4c8e2ff85f909593fa62848fe889334da424c52ffa16612623a4c63d0e914b2e3b58ba6a47b18ec85c521984e21a721ecc3d9042615928efc58f0d21416e82d86c8a2e345c41c44551876607a42a851d786aa3b4a899c5c70a1219da88fc3730d192f063e387c5206e1d4c5e044698b3a11a288ac62f23be3fe2234c5dd18561e3c23487532841441e3dd90d78ed64b2a869c67504e12f063178bc0a127174c215508f8856408e1eb83c6a01f0acc5344f4b86b63d2c89840e581ca0b1a7fbd13923293f5668881731b813df630d864a9a2b0ad45344c4b8c5e19da623c2cb0c4e1e62622c14700da0f5c2164c3b8c764862607c6931f5510963a3842496d30d6c4ab40a780de029a5aec26125e12cf619d9432902304fc7bc471985ae0c8a386c3831da5118623089248b8309c43f944618b821c64192861905e6003c4ab833b08c245e447581db1389118616586190c6a1c1438687ad277650a43f98271187630e423086b08b8317045ae8c0e8e3320445b482f31d921c6419a89d68e33204438c8b3c96d309c434b481196d231143f9881112d9311626d89b0902309c47e3480d846a434a007c201001e186c492400f84024e7c49289d113620804408880d138a0d241678635119a4d743d1814f242e113c0074c1b8c2a2c749c94c1788fa11541d54b1f81d62ae258ec32b163d07661f2877280eb11342b5400fa6461e8438787a30e0e1c6c31a8617163a0764167822906920c9c9ae830305c20bac03a800e982b18549dd87a3163f1c6c35390150ada198a1b3c367163d281611c8a04980b0cac849463786b24d4228bc1870a2d047e029811e8aa318dc2a84beb8c8a1a325eec65b22292eb62cf8bac979b169c88f4bcb8676403a5e2c52f240507360e6923c97873df4036804308590e7632f839c977b018c2b24baf8b4e447c8eb908e97532cac06f81ac9723190c9e64b27988a1e62590c6891f0a1a320e7c1cf03f92c4603290d695cf02e47b34ae5a8424844535c5bd087a176a3c4c5b90bb515de09e856fa3760492184c53b22de5082114c56f06121fcc26d8229065626ba25cc22306050c2653587890692080413885770ade0c2425c8ae5181529ae195820104e215dc2b78309059e29ac5728ae72186272a572cbbd0c32430c604936f0a5a2b947f28bea95cf18649cb4a6b865615bc4e74a698b423fda2bbc56f040229a42bb8c0e94d315bc10085c189c6275a2b7c56f0b821fcc11494290f521dac184832716222c8c5908a2d8b7a10f47ea45c1859e18d41a4856f040209c4516943114d218644ca8fe50b821c6c181822305bd28b610089b10adf080426d87f304e21e24192856e8f13080426d87f304e2112c1a486190c6a0b3c3c443098c32117c31a82cf0cb228b418487f30d3a12dca1484db04521e8c1958a6b1f661324623879908922faa535c3090fe608a451682010656275a184c309145a0d2425c820104e2186422f8c0f1f66430c5f58c09179a12cc29e93d08aef0d2425c4309840209c41a486190c6a0b3c89987a30e362dac2bb8309189528b61008a2d0fe612dc26d8229064e29ac22f8b271f6613241798ef494d728b4167863504020d243f994290f461ea438d904509b61e8438782eb022a1eb439787010cb64f7446e89ab249244d447d85bf0eee0acc8ae814b278a0e3405188bd0362069a114c4db059e18d41a494290f421c3c17587ad0e5e1e8c38d84b70c3229a49e093e5273a0c0c09882290dad29a630c935a945b28b410082710692186431a82cf0cb229a41928a6b27164e645738fb326b62652573c65b152a30145739249226a4e0c5d44a6b981a300c7d9853b27962fa2534c6710b620bcc764832714d528b6225820104e20d2430c8635059e15bc1928789a42e170639487a307124eec0d884af0a6915be7e386710b620bcc76484e1064e0ca45344201840218641b08635285e3eec2b78573059e1964a088361285e48dc4d5436b8c8e5072100c3610c6a50bc1b58fdd204648dc2e0820117962f745168acf0a0a02e45e383c10859)))) (q (q (q (ReplayFast.packedGroup 6 0x18a424184471f9e200c42287f6908f00d401c886f08fa12bc3148483088e3f3c0088803108e211444f888f273d21160088617108a224428290fb10b1211630b853b002218bc32a939d284214143d0884523f62152423c84711290b96019803905ca104c43a42e585ca224c43842e590de00cc01c84130c2e14ec008862f113a12bc25d82e50f425082172c86b002219547a4873d10da526c2268fff0cf61ac4172885090df226445388930022226c30b886f222a21ca453c0110cea017402f85650d36215e0198039193a3cac1fe8f3c908f215c98f8846913b00d401c847c9133224c4dc8875113213ac453489b9136224c43884eb11462266314881e90f30d541c3401389fa312a008c0110026222c4498878903f016c01a803900be207a449c0330072104a445c05d00be159402d80330072017417b8edb0802322240fc47d23b2120a3e6c53b2075004e00987cd103e4ef2441c453090522060c3817f1afd21f666881831955219e0d98e2290bf380c16e8e168027175402d80350072017c23e881f0d12217c02e805b05f205a40098125103e17543488689006a00e423e88670d2614bc43e82970fbe0d049c38c051c2e3b140bb8d9890fb00e401a847d0baa207c344852f10f921fe307848290fb017402d82f902d2004c0928cac90d30caca154867903e444242fc4cf08a6120c419c6290d39207e01a8039102f17e430284828fb70d4c8d247979b9644f46bc45c189f63f222a2c3292471004642f801110d111b66a5846f1db9070e05c92ed2621004642f81c3002600440b341c390be070c236886110a6016c0098fe5237204a443f88170232487c440446d88da219c42d8fe52372224c40f88a11132188c3cb446d8fbe08a43ed41c390be220c2e0886710b609c444e846d113a175402d805900ba017c34e85650a8a224c9e381c3103e22640d984f51c99151645086230a761124273854510ea20cc1f68bdc88db21f402d805f0a3213444e6843d0a32016c02c834908da0dd40e1881f036613fc721446d806a00e47828f0d08da353a2e0c85f1106170402e805f0aca217c441805b00be146426884b7006a00e46ad846f1e51220e430888900b6004c02e88a9068e0dd442982f9024a205c16788830d26222c443832b0c2a2c742cf87110e5250bc8564883902e016c02c8883038606cc62d48a990c2214c02d805d06920be402e805f0aca3b4242fc7e910be17541b8823500b6016402e805f1f823fac2908f710546486402c805d06760b1a446c33b25c5217e446885f08c222a2434c85f111a22a41148868814f01bc0639181014d223e44785051129526e435850510d9425684a865090df21bc279886ca5c708ac2d89260a58b011c02185970b1a0aaa81ad2c5083240d21eac3d525c552660ad82d726c93f1606692c09e3f196c32f83409cdb11cc23c8610988f1fcc4c34a6b94d625122fdc5fb12a129ae26d89488bf7254c53589431cda25144a68c47283e24344a586130bfa17ec2ce854709ce194446989410f5244d43b58ba711e139b64868c470c520d044aa869d066a525a535cc471296243473689450c5225344aa859d23463f145354e6d988e252c309941f129a16747368a6a988f254c78f8c4729322552623c9531e3e18bc48686130c5225144a6864b0a7618bc4a487a30caa112c6238926a93319841a0890d066a19d434a949785e63b2278fc94d12a224342ce9497128a18a44aa833517421ee43a98f1ea92f255c22f82710c56184c2fc90c30d12253c2ea863128760b7a78fd423124d3c7678e8f2308323c7a78ec41d08363c728c2c5910b021042003d0330d96001c0475139819e461489c929ea92b03b40b6926c8d6b0f4435a528b81be4a2aa49c0ed1571412e4c1898b076e25ba640c16d20963202a48c92f0402251a3b6c59d0ed9523e3f0880704021f72a46c41509fa28f2a45c5890b2210c258fc12f163d1b5e26a84910dad522627289728dbf038436f548781c2051c0de5181a3020232a42c52b12c145de8bb89bb09ba25aaa41c9af09d6257aa40c51f026206daa3fc7a30c9151f6139833ca5170a5c945547b87fe024aa3cc355155951de13082c0a8eb17747e29452a3db0d2449f502fa3da011c2c4859306de40bc8f6c60d23d951ce06e86dea7630c3c1a05357a762232a1aec63f0b8a0d749ab5471927e003c4ab51eda6ca2f360ad815d1f951dbe5e6876f23d947ce31891f2827304e40de546fa09212a28c4c06523114b562dc917498530f6c96a4c239852308aa36c0dd037915262268548a8d70384297906c800f001c98e4fcf88a63f3a3f9c7f3137116ae2d58ba0a7674ecc18e52f38afe4bca41dc2af056a20eaa34d41f0c99519e686841d1e5d519679d8f3308323442625c5c718954eb62e686432759518e1eb842aa13b18542cf85bb0c5e4274a31837f2425518e30a9336a13b167c30a909d17411cb6159872d27354a9e01b92a6a8c30f5c8c584a1004a0f0a80ec21f2039517e31d83552085517602280490959516e2bc84a8a00316cc80051ef8916123c6e0501f80de47ba357c0490d5d3ec616783490c8207b480f8fb0a6a716c47ad428f89ee10dc79b428da00e4d4c1474287851a15cc14342898b8a0a22a2cc2f31da533f60b68cfc9f2f0fb47cb54578d0604027d8c63d1f6148d629f86470782) (ReplayFast.packedGroup 6 0x41423f48a9883602aa453c37321d519fe1b2867e8f9313cc3e48771226224ea182c5f50609229634991e9114715fc34446ed86961bb2450c32b0b7e0acc2cf91d50e3e1eec25c85eb28a51bb6195935083b3195c0ec41dd86964e6201bc1dd05ba1bb43668036883f18f41db85c30a060fa42268f59083d0046008902e913f00445e646af80221aba44ec0111889226e0088bc2877f00441df48998022421244bc011267505960088164912b0044865489380224322448c01122c50e76008839c911f004483b478780221e1a446c011204d222e0088fde911300447eb44ab802212aa443c0111f9500a6008802880db004403648858cbe058a43bc87708023a8243bcc7907f631da43ac8f1055e2352439c8d711c623743a488aa90e3508c420c8410f4121be32e93fc90db3ddc0c581791b05169e20d851d031a110c7ab92b28483169c120486b8cea4f722a4c5c30a911ad602086b4800f033c0034865819e5202431c3ff290921862ce91f08d5b185c356485d8cea5072175c63505d5211e2ce8846901b197c406485b80763f1242cc6752919215e2c6905690ab0fb492047498b861d22429c50721ed214630b9336806f04bc01b40b787ea02da2d5c3370b5501661eb805886c70654904430786c60c1a427c6592689213630d93d290970d249ae48498c7242ba423c5b9176d211630b8e949087195c9d345478c36151a420c61b23f51af630d8d4687270d549a1410780620e4a01bc0eb020d00161fe80050d7a023c001800b006d1ad606b86b48773063409780eb09220ee4929483f907e38d4727819119a920fe41f8f1902f2344241fc17d02f633fa41ec5271c8520ee815842d25f646da205c0f90816425a41cc415291a28f42788a42906f13541ff895e906b124408e46a59cda45420f7c03f0d4a07ba418c0c9292920b60648c809053274c4b484e513591cee19a8337119d0ee6363873b0152002c1dc482782f606da412c6330b7a0edc3bdc54d0ef6107a2ebc0b90bae0dbc84c41f38022175c32383c10ab62b9c9da81f31fbe41e4411c1230959207e287851514652026067929e8fef0f4c79047d38b3a18cc25a8ae48e1b16f43b58d268def1d4ca11456188ae05822a9c0110c12409c7fa42fb8596189213bc021004a059a123c70d1c4502de11b80b701110176220843916ed016e1e19197078e154c21840598942462c01283c6806f00c41fe83d3214100ce2bf858f04ed00561a893ce8023222c01b8825002a21cc00888310dee227a00ac825111600dc00a805b10ee004441a86f711450046008805900ba0b1400a88090065017e78d82851cf1016e88391a2806f0054008884f106e212c41e884d26962122019c341270d005600a801100b60164019803700ba017c2b282c505f609bc123882310620acc7434247802a017402f856500220164162883b006600dc72b8c7b048e3a4a15fc66b0b620cf201cc59d057d00d61e190a8802b1fdc008801500ba017c0fa803900690a261118288806b00d402e805b05f6017c02e8560806b004402e803500b60bec3e9805f0cce207c268882727f220e4421930d110d00d602e805b05f61f4c02f833b1052199c40f84d1006920a602e805b05f6017c41485618ac23bea414c05d002200540fa87f700be00e62e686430aca156201ac035007211f400893f91072221442186f7105118963129112901f3b1c16e8d488fef1fdc40747fd9e3a340c68284171a011f4e008805b00b2017402f87d30022016402e82c5105a0acc3fe482d905a017402f85651d7520b63fb8693101d1fde3fe8825105a18dc3fb482d904a20b433c885a905b273441288a10b3a4b2c3e3482b859a45ea413c05d00b60bec01a8039149a2182412c01100b6016402e805f0fa520260088059006600dc02e85b3045e0b14139480385961f323f4c355056a40b49b347df8c760cac85c467da05a19f2311c5bb0bb913b698a8eda85cb00f458f401185ca200c276861521821ee43a98011119a2162008c05d00b60be400882e509da08fc330867500b20ad434a82c71d1113b617288030c2a004441584ed0c464f944164623906213b6415801105ca198433a805b0072017434a84ed0c4616cc439889f07460be476e462389da0044172822b006600dc1399261055a0c9444f905f0f7a1cbc43c885889db08ac00882e51006185401980370b76167c276827324c20ab4192947489db20ac00882e5100618542d993e510560b94276887085cb200c31187e910122094172888d0fbe1fa441847df8c360044317882726610b9617288090c461fa441287df002208042f68852904b0044019803710922094420822b0b6609cc446884b055a20fc1a791e0901300443f48835006608ac31188770b6600dc13988a50b760ab49068325173a21723f4c7f700ba016c40482fb03b60b9401a80370072396c695846f0fd1202642680110c2e18bc41e83552662212a311c8090fee200c41583a300ba016c17c801100b2188c422823f058e00cc01b80391cb6320c1218e7e8c47188ca088858908b08a49c18865111a20c2415c2e500224d04444888510a6185c1aa9331110d0a9e1538fa505410b9641582e5002219d402e805f0d2a159442b482b908e00d401c847d095e200c0088845112a225c4158b3d261e0d3c4314845806a00e4437847d095e)) (q (ReplayFast.packedGroup 6 0x2054356881aa597035406b8eac9a6703546994cab8b3e2ffa119c5210baa08ca3cbc797195632f40c58d60a1a30364868513da142364e89e8d32946b26e451a8633137221145224d639ac605c46c952c782d605d40bb8deea58b36940b88d648da705ac0bb8de88d93465407586c924da1b4c06b87911d4a12447554f9f9b160e0c5b64d3f870634fa085cd85021532865d586450a42328268bc1351a2d32867cf84ac95c734746508ae3232703b49364d7d9afa34949e88e3d2326373a95ad24904da096494a8598a5671974341830b0c2142868508e44a27b036489e5297842e44e2930c20524c2397a949c2b50566029a751cea31d594a460688c6c9b67010401e8db2a14342841e88e3ea48349046a452619f3a080a751c3d31d45494e50b84411489490606b8d8b23963bda418cd1d106148e65c8921f87320f0a904c2bb06ea4b1403651fb87aa0e548a14d89808200fc6c44f8f9f1e42828ecc047041201b26c2cd8505ba36628e8cd81232a1b3435f8cd3258e31c28c5c23506e20aaa436c86d19fe38d40b98db0818f034c0638d0ca30308dc05e50d181ae384a7b3c135025e35d2105c14904160be272bcd2518da334c8688d7c9bb3010c72b4cb1818a313c021806c8daf32ac658817902ea32a2025c0d31bb201c402580d31b223a9436b8eaa853b3e1414e83769e6b3cf41e88f348daf060c36b4c6598ca033c06b8c7898cb31940698e0c98a7222c7b34aef95de331c0638c64989f314c62791809423110421e8a10989f034c0668c4ea30331b40638cce98a7033c06b80c918a545ee34a8683035145b6255848302063dda7fbcdd519aa05fc6c14e719afa06347214ddd87fe4b7a6c7cd0d02e636e2684d0cb197205dc6874cb5996a472c6844d178262345a69bc37503593476295851f1d551bc624886f09943347469a8ca10a2e34da699d16d22d2338a673c86f1ce131d629493b898a3069c88381aa95df033c0648c5095c7371468e8dd91ac645a495748319c2634e467388311bb92b6e69d8d9718fa3fdc0378ce8909f190442745e387be133a2f0c5e30ace1782565cc751d3634cc7058d8f1d2e034c8e5474995962b6c57189ed0e922bba8b9c59f0c2a51d2753cea71a76377c6cb91931d71458e15a82b314b9455e2c18595081d2ffe82f861d17fd34661598a64994b349468c8173194902ce05980e6990b350c6428cef21a236828a2cd4b1b52322c8688cf695772aec7644ac59b5237b40bf8cf695770e147114237846e2a6c1524ab7956e2b1455d513d8196333a89cc563275a01b2889c01d0251441e32e81290d0646ea630d47b18c136de6ab8f39239636da87ec0d501b23912659c03b196543de06580d1189d1d6e09a875b021535560ea84aa873742c41e1839b0905346e9de80be906b35746908d1b106a3552875c2b511c109166c08e2b19a631c40658244a1c7370c0b98d12848b0914868c06f1fed432e0bd81731b7d43266af90951b850dfe1bf8e16a17304f409450af83423f82077c0ef030645fa850cd2905ca360284cc4f909de26c284ac4cf09a2121c22f90858f2245148ca507987ae128409e84cea0ef1974738c65b0d2d080e74382031ce1415e87e802897a31fcc5e8503b8a7a21c2817c615066a42545d04cb7a2ae243419488ce996335a46e58173197d32ae658818502de06046554cb18f2e05b40b58cb0910321f4440816b02e232da1dcc41d0771409e45f8091118921f6813888110f9409e65e8d61031a3742803c19d228d3fde7fb808c9feb11bc200895a8e9f10743a74c939fea0ffc1fd8c929feb3c9c2008c989a0f519420d84171a0d3f7e1e980049faf174c9e24fcd840227427e5c22912dd3f26007893e9f8b13cc4ca4fb989ca25227bbc3a700513dc604b806c851b07b428883b705193d664a9934b12993d5e26f89309e9f0d2449d4f2986920d2c4774f21887a107a479c8fb11fa1374479475d829a1d747b290e31e9d296615a8a58802300444064f1d91123efa786c33b1f8d154e30685529e0b17445ee45cb9f9a19e2212c0f322810a3605285cb200e0a3438a857b08491d3e06383b880030fec1e980d308861d443a787352066000494b4ea18c02183c23d4e9584a2098c93f4e93875a0eac22f83f92271219606b817707fe219437186e50da640cc9499290910305b4440487390e6236a73fc641127d39e60e881f88487386c6778c851cba05cc12180a69cdb16043354e5b932e14144d24e5781be01b2701c8bf1ab7252c0a689a49a9f48140d781a901ba01b26a3c047041a01b242cc51910b12b1e2df85bd0b722b1a695c31b05ae0582574c5050a1225c2562cae908722b1221bc441086e25ea693c9b712c210e44ba4b6f8c0e0c6a02ec05d16e210f45b742e98c760ba242cc85909e6140450f4d05a5364a740b34d039ada05cc6604d019fc236c2640c1e926a931ee06180c1003e018c0fa4c7785663aea3cec79d0e21312e166832706051cb62d084410e5931167cf93c297b31a4c9134bcda5ae47425e1c3530596195c22681190f321c448954bb79ea2434489b415b85ae056c18e4b778c3251a23c4c5a108821e22597c5ad1f712c7e993847e95cf0d3c7dd8f5f226d189e8b98b2f0c4e2f62572c215042209ba55ec0c7185d1c9699c87c687fb4ad41fe872494870ad41578abc9467) (ReplayFast.packedGroup 6 0x4a41b9837118f61d245148d8913c63bb23a4c52f1c4109a62d386850e92095432e924904d2166426283c90a5e1cc46328683010a131c22f84af06820dcc1b8830b02563dcc8ce8203082631b46ce8a290106030a3a4c7311b4e14bc63285a70d0a021492484c708be0d041b983711f163efc095859b0a5e12bc40c8d6f095e1d241714819903636743a48e0c8e63169c3429249098a197413182510b3248e426285a70d060214924852f098e117c32e84af06820dcc18586a30256467462784130e6228a46ce45a7898a14841e492e7010a206412d84c50a420f2429784c70a320d049d982d70b4d20660428819068208bc9f5857f04e520662908251010a14bc26284c708be12bc1a093b305ae4fac09491b703521a8c3988c4f0f2e36722d3c1291aa1021629784c5098e021413193b10a3214842ae83c9255a3542042c52f098a131c9d885210b4e315c04245a78b4e205c29784c5098e146422f84af0a421a442ea8819199e44b43518c4f08262adc1fe8d9d903636da667caa11751206622f92ad1a4a20640b49083195920666328d9d1c41169e26290b125ce169a042c52123123d84139808504560c5405f8163255a06b22d3c47508e2492432e85a70d0a1a0c95987748b4f42c45c892490a5e1314263851908be19741a0822f0626467434092e50b324ab46e2929507f23734351816101d2313c2d383fd24da35222d3c5a701de27a22d3cc4f1032333c21d8c711b0239342d38cd29b9b06b45d480df2411371685885191aa136761c18d9c9b7f16746df42378a7e018c10680bd0182174411b4dbf8c2e486ca104d9d9b164abc69f4397a5c20e5c6ce4d19856a3462152c5d5054936d600f8081247d294e15a82b314a536be6cc8ebd05ce39aa6d3c5852755367622a84829b2b0d4473e4cdf88e21be41d54aa39d0a375c28b8cde953f20c43a4c2b30e922a8c8178a9e873f00a4255839e9a4704d46a44aed9d960e047604adda5ee0792566c67522d22a949368d211aba145c6534aa58cea39346e9851719a52a8e57a8acd15da2b743568af090bf217c6914aa1827a4ab254fc74915462a7c55286ad154120c67568831143534fe69f8d30999f390c667841d1c79203e4078e5e9b0f203c7314a7d8b3e168c53e4d7b8b32101c1fb4cd9826a524a509c62128a5107e4a78b8916f6107c5c649ff9cba350c16e8ec08077010401f803b19b127ee632820308261a4c22f81a91c42343c5098cb913fe280c27289fa9a1f35ec21f4cb39b0201361ff804c98af0f7c7ca47318d2612bc3984031805a00c40158c568d9334e43648d9498cb31946df47f78fee0f3e79683cf1e4932460208cb299073d9c6914a1594222852631c3831da1317e2af8db487fb432c1fe8d0e98bb36fc7c7443f9db63f7c64443fd82fa05dc6d743d3a4924a5485a409383fe07ec101400381ae15740db86e50dce40cc00183d3087e024c64840038d6600fc01e800318ba0ff46c347319b8a386a351c0df1bb20aec05d80c10042020c14ac3c7212509e614a900903aa222c21540efa3a234a2026c4910e6100166328005009a04c462f8da51aca4b146e786a2800b319400283d31bca367476c80ef1905001663286a3000a318c6438c5f02e209e2351cde51b3a1a8c6414d7b8262369a633c3d3000a319a635cdcd18d638e40778d7a9beb327c0db4dcf801a45fa6e2c1a7143221f440d4c6581aa31926dfcc6501b24a42630cdb71a2e06dc37290330d9631848ca8d4898ab34a48e88e4494ab0e0c52a402f805a00bc0158c5494cb371406a8a6502fa05d46df4dc59d6e36540c78e9c98db384c85080d121a231b26dac2a92026133a68ec52b0a3e3ce2642c4130aba21dc68e8d6f14292dc615a8c8496170c643084b05882621dc68e8b0b160a2dc26b7cd6f02d605c46df4d6f9ade05dc6fe4d89a4823ab26b5c42d07ae286202ec05d1c892db603f843086ff0cfc5b68d6b07060dfa6b5c33f1c0e0e0473d4b6d867e2db26a8c45f1a4a354415c8d6a9aa3117c6928e131aa205d46c54d6b856e0e0c8504d5188be384c69c86c91b1534965658cfb9c660354532cf171aa2472c6d74a6194be295e8b182b3056a137452b4a55856a0acc5298a6114ca29543188bb699b7334c6c0818b1c651fde1e887f6995332a43724cd79a4a38dc6e78e3d1ece49f2661c44d207532e67658da105ce39ba65ac2e71c091e5e36b879690ff180443f4ca5994a27a46998cb502e605ec6da49e99ce2333a01cca15141627a4510803914892ade2ae8e2080bb017455b8a1124a6285401c8a2099531b2c08548878206221a37cc5410df128a644090cb1985289e75f827981ae00f409892c104f1277615a89dc81b7036c03b8d1b22f9284e509816b02e236d24f7c0db00ee45f405f8375260d27b6445859893cb036c03b917d017e45ec9de485b90b6329a085d1950215278e15989e50872278a410cb91104127864f789e1205e27b2512c17b1951288e76083851d01276615989d89037206421c881a9437371466385171c2128662e98a17886210b41f983c6806f432c66d8ca71972335c01b8cfa8d6b035c0db86e70dd21acc35a87f6942737d40bb8d6a93eb00f46c448219032206c21c8eeb19de207620e8ede9037286c50c8a170d5a284a40cca29144a289c4fa91f31445205640e88191042))) (q (q (ReplayFast.packedGroup 6 0x16c956803500f2131428c924908be091404b86e32342101440b80db190601540ff8211040e078444480e910ae1ba64f782a50aba1fdc01d913d1a6637d46db8ab90dd2216c6a946e38a5e19747df91ab2592058c0b3847528ae2caa122c039098e14bc019805b006a131437792ab1842018c2b281e5048a148485493950f320f0a122cbe7098a018c2b280c5098e4ab4297851908be00264f78ab71bea36dc37186e50d861b2c375810b1a9a35746978ca71a72203c004927a80b701e42c786810d0a036c95681ad1a56058a01ac03300f214bc26284c70a32492422f865d01c64c04129826523b24a5c377855507f20a9401a92ad0b32101c4fa887f102e1fdc0ea80db1906400c02a81ff13de2224074805b1a5238fc3688e3a80b7016c083c0d70192342a02dcd2d0d6636dc3a884430ffa041c772403581c61bbc03c852f098e19742c686810baa1a149648475020205840948b2a8067131401c803304de10fc12286430a4200d418c8feb06e6463c8548af7269a016a122c0390066131c956852f04de315c152843f0bca091221fc58521f1091660f826f098a131c28c8c21048a10fc13b8af7045e0dcc5b782c2887f0eac40b869103ca068c0319030848b117c6328aa51b6e09bc073824500424a6c1d5843e954b39346388e45196638fa122cc1f18ca09bc22f80e7048a36dc66783ab15ee06b41b992951549333e22f8817190610fe0ff821113de10fa641c06d253a41941618166848b34a41228e129843009c00f802326420eac0b388170585307e2bf9402806713140198ba58a424b7485493950786082454dc0270f332e9457b40ef81de395a12fc61b0f3251fa019c4c7249200cc12f8413255a083c29784c5098e19748c8801b03ca467403693210d060af45d4425f898a131c019820f1bb2097c924865d1536093c94a88170cba4b9483a940b0586058254dc52f098e1a1495681ad26420792019c4c51ec214bc2638519007208fc019938d0bca4ab454d91d9183e0eac5528af71fd60dcc5d44c1f88be205c348900325163154627803718c12a6e29784c51ec2131c9568519047e2a6a5b8c37303592a6e06f80c508be400c62a8c9f18c128d6855855493df345c64146d7991237ac7498d48886f349c21b843d12b10a961eb83c8806b09dc01a4085a33a104a01cc65d010a18a49248693055241b401c8261054a050c0869049099e3de401180f700d642ac340868303f206a44f78a34854b00e412c8261010a1a4c154906d0b62492459e86290cba0a94342868300f6166406d809b080a120c36b89e304aa28d48558268946b1a4c154906d0cea2b0402ec07d145201724f1c13d220d0a9634982a920da117c33a8521183e308456081a922fa20c467d838300fb374c7228cd30a2e393201cc085249218a432e80390d0601f4121c143210101f601c868500fa021434982a920da16c492486290486362412a89e304562f7413990731f3a0a924f1c085249216c434982a920da01f401c86291b12095459e83769037278c5b842558d0a19740d38375017e08c454d424380721a0c342807d010a1a4c154906d0b62492432e8251199e35f42cc837505260a5c42b8ac1103635bc02ecd1d117d00e603e80850d260aa48369249167a18a432e85211582090c23b8143021a412407b8413003a06a43409075017a2f743cb80391a3a0172121c0850d261484560807d055241b459e862908be19d451a8d890352349412182551892030441883831035090e0d485b10d2619d46d382730bca08ac866879705e6090c02e4d89827a133c9188b1e946b02143498521158201f4154906d095e333c0d48d7d0baa2f743489073102e1e5c1d0881b1a3a28d26becabf234e133a667c13d099e0f6c8d3812b18f7205c9de407d810a318c905807c98c716c49248b3d0c5219749f1407d810a1a4c55082a920da12bc2908ac100f9312629085d5282501f659e862902c6510c595807d277a120c31683a1189234744dc8845136531261798e20810b021434e4c21855204f426783db102e036c34881ab0b1a49140934c1f8cba01e4377816302ce03cc07c9249165617549de8407102d2a962f2881584ee0eaa042c81501092a7e11590cc9037334c72692a31ba520562398479098e19d40868f790682007407a8ee127663dec1b992b30186157460f8c491842145c621408585e602123a4c3fb1c7e49f46e946d780f201f2042c6d7010a09641369249098a19742ae86430b9a166485388568daf1314042826d04b215541338261249214bc263845f0cba12bc1a0874908e211d495988190d0217548ce80db06263edc16b81ab043604a455b86d71a6620547b88d9c9033096420392b48aab19749ca8b91243e15523a4c085102e036c1a0911110fe098429784c5098e117c33a84af07921d249d98373025620646998a2915c636dc2ec8a9e90332a946be47498a5e4ec4398ce210ca3318c743464f87063b2a042c2f3010917962d9840e8b4f193c2f2865084d30e6c8544085810a169c34182690e62492426284c708be19741a0837306e20c2c095919d08261d241098bbd22711d2629786750aca018c0608749195a090e6328ae313c60acc1218da08e9314bc70d887d13c6286a398c4c525b909a62d380850a5e1314263845f0e6209a49ca8b9121620f0c20980250682) (ReplayFast.packedGroup 6 0x35bc37540ef8cba00342e982a901de4924371423190d222ca103ce2114521baa077c207001a174c0778143099e518c2c8859708ee1b242f192a508f2177432e83251ef2090c34181a927d607dc6b78d1d118e29145058e0310962802077c00d0bba174c32e924901de0fb42d99463082216642678475074e08c4116806700a605242b28029040e094425586830e6112ae32e81010dae3882077c00d01de17e43028643102e2c7c149cbc9252a424a077c0ef07be4bac2f141d792324ffc4a540ef801a4a0c34e862918c616c42ee80ef1afa0a4c14b928f1ad503be25780ef1b4e09cc8498231045a12aa077c1d71f3a4a3c0fb8d1d137203bc4d947fd9216246c476890d2652248a3ccd093085a4e341078dd88dd7232482888ae8dc71a7431485b11eb601ec12c8f8701351b460a4915f099d1b2e45a88bd09ba22fa255c04907aa12ac24146c987da4cf2356c8b5088222fa2eec52f237d155629781be883f21a420f83351219101621b83f79446386a1e1caed1c350e6e04a8097259109ae32e837319bd0996632841307ee10dc0418ca510363a8c7558d3519c631e4752874f1b2108567bc8214848b46448ce4215a7660d02108c101061e502a103d4330d39042e0869049003a02fc0d340ef9b7e18cc318899a8073246c1978d86805f4e541e1802703e9003601c800d08f24d4c34e800d08f2050c32e802f0a7e190c84040339d8e0e14743402f8a5e00cc01c800d08f24d4c0a192a508ee19742ae802f1ef2279413780ef04861a0c8bd8f73153e31240608be713f503be2c0859304e900be2ae852f005d033e03c80f302cd00ce01c800d08f24d4c34e800d08e611e426292dd006614847bd939503a23e62019c4c5001a050c01980df1bb20aec05f805d803a0432019c4c525ba2f14017c00d02864a9433a84af2416069c00dc07d1ade0782006c01b055200e4067800d215642a426790b10786019c01080270732079401b826e801b033c00d82a90072117c560800d0292051c09e8033021610fc63285e5005e2ada019c45f006603bc02dc67500b500ce21f8c650bca3884017c4371b6d0036152801b1582033c01c845f099e0f341ed8817005e042c60f8691001a0674873400d8826319421b8e45192e355c7968f25026a003420086d0805f006c26783db054a2b0406782a9007200bc83682a901de2b0492486750066016e0d3805c80670aa402d826b006503be10386ee805f41b401740cf8036033c85590a910660e6a067c211178a006c01c845f15820a9410a84cf027a03bc08580cf040f4c4c34e40cf886e07dc64b80cf1b6d03be156845f047e081c01783a101dd085600d8ac104222f1422f83db102e085406d8413086e07dc79c8c971aae37dc68e8171019e464a10ac03900360f6c1528ac1178a081c0174211842242ac5d24211978a006c154803915820a94108847526a61a72077cc4f01de34744dc89b3136a16e46154211902e081c017807f1a3641ea103c2650067070434e402f989e104c21b8f391c8a325c6ab8f2d1a16347409a817b083a407a00dc0330d2614bc26284c70036042c01790a921620f0c0108025073204a40d38037012e2f9c65688bd1192139445a4037a592026a017c01b021600dc01986930a5e131c28c80390cea12bc152855d00fa00bc6b781a703c1042e924865d2556036c92b8681102e10148d5402f8aba492422f8675106201f487e802f00c607fc02d8207007604a40748107021635740b88d20820f19d441890fd00fa2b349368d5680b719748d0812900b6007407d868301364674964402f8aba117c33a883121fa01f4924812900b64bdc07d89e3167607e401d8203005e42342fd4037803600cc349852f098a131c01c823f0cea12bc071930104a6099496e91d90aaa041c4f281a700fa00dc0f0c8c3118222ec45b86ad118d041e00d8253098a4b741328555054a131c07191d900661a4c2979249007219d4022806d03fe0aec92b803b00fa04a402d80fb13c60c842fd8107005f00bc085c135042100be4348d4c803714bc26284c70a3200e422f801b0c86173485483c3004a009c911812904de4b74801939513de08246ec8cb118aa37d437286cb0216078200dc52f007200cc26284c70a32117c152855d005e09bc21f85e5003600d456e80630252009400e83ab017e31ec05e41f79ba6393463888371c8900d66328aa51ade20d4364926d070a03ac6d5401b807200bc21f85e50a5e3194137855d054a00cc34984c5098e492433a84af01ce01f40f08135003601b40ff8ae5040e00ec122402f8a5e00e42ae82a5098a131c28c845f047e00d402186a301be07dc6ec926f02d205940ff82bb041e483405f802f004200741d58129154a27bc4fa8c610d6a033c64b40358a5e00e42ae82a500661a4c26392490cea12bc627807d006a07fc10a8209041e00ec9c685e503c204d4122c211034e35bc41042118aba117c02d89e3025211d407487f71571078662c8d5d194e37746ab40358cea14bc019855d00fa313c1528693098e1464924845f006a104c23a8c5121e235bc41a88c11192231c46191f30eb500d633a852f0066157403e8c4f0d26117c2578035034e35bc6ce40358d262eb415684c5098e011403682bd158e17743c787530069016e0d5812a806b12bc2d388288067131c01c852f0066)) (q (ReplayFast.packedGroup 6 0x18ac818823303f61b8e101865118d918ae7f982d5086e03043cb862a872f0aa4836800318be1a743348629067a1b4492483730a422b04371815d072e4fbc7108d1d14be3a1a371c3731fe606ac0d480bf027a444a275c8c9117e13ac45a462b83ea32e445845438b021644204445d910233e46b3445795422dc21cfc85f14a638221cdc73b11d20ccc4914255856a22aa10ac8891eee0e7a042d2490109056e0ad812883f348840ad905680830c3c1a1403fa2ee520c4d24039a2c621dc4af40038006454400184570072174c815922f200100e60018253224200fc371800308ae094c264804100721a1410a86830d2618ac0fc42159f5e3fac1ba816283f316cc32e854308ba468410a4039800613243718253007e12ac3498675095e07e49808faf1fd600e20fcc52f0e61010600184ab0006132422b852f04a61b8c04b85b30cea01041ef881b28aa13343218521027a036c12a809584e2025445c40418006132437187490d06036c349852f08ae025c2d984af0c5607e41cd8c29245e278c5c8804083f3000c26484570b661b8c2cb859103f11d2600184c90a5e1b8c01f84af229e1a4c33a8731260200e601c82710b3a26443cc874890671834305888688bb07948c8802700461172410cd811c9a060c6e94799a05e2be460a8b008e932e0c58d932b16a1101e01d820307ee45a44f7913d080e00b4103471787b21322373ce7b05ba394a1c2ca11142a10e4510403fa492000c1c28693007e4ec4290881b000612ac1c2852f0dc6098439846d78286461a1f7c3ef07591ace1388c6c80031c5c51c89e9000233322ecc271145e28c44fe8c15141100f601e8c90880f32b495f425787b62aba129c06b0f31026e02b8053099900fe001838524e21a4c297865d095e1b8c130825904da00fc1ef92b71036133432185cd0a42050c09e859901360fe47c48341080e3e4c06d82551fe6095c6568d330cea094a12bc67519ae21f450d85d90dad026e01f800310361b8c32e826d0b9a01ec938809a807f000c8a8803e83f31a4c001862b24e214bc32e84af03f21a144f184072002036c51a804184aa01020fcc52f000612bc94186910a42036c2c681ab07360f6c0f084cd027a0a5201fc3850d261b8c22b826d04b2099c1308341007e181c34193b2807f14bc32e84af007e04f40fc868506e61e0c8d68a35008107e694185210352036c020c29503c100fe00184ab0d2618ac2978519099a0f6c8558257007e278c373403f9a5a1334916806b079a1acc878812902d2008c0fc8e21259600fc95f81351a7d00fe020803f1ced1ace69686b28dcf34b42978519099a48b41e6915f04ae1ace4f787491ade4b2c0db86e71b661aca3a4c9ef1a5239143a48e3a90370f7c2b1879980ce1332371c00308ae179420983ef202d094e138825313cd1b2613888b889570524592906a88af000c1c283d98d26418a1c8d1a7157e13321c2c003099100be855802f17210a56514887c8527358c0bb816b1bb5096e131905484af4984743425385662b8a10acf8b0ee903be43e82311c2d025664f887c801b0cd44aa40038cba003407784c5000611e423b821520024aac04a8a18842b000c23c865d012a000c00680ef098a131c10a8a190526424c1e380250219085607784c7000611e40068693098a19740e4822d0486181c3418214845b15042c882948393197404ac53f0c86090a001c00d01de1a4c28c85dd0ba6117c32e92490006072404a91c307da16cc81580970f0644d49648043235a16641ca816904b2095c129822d005203a417987fd13fe217c06b8251a4da081e69883851a790726001800d01de13142e992ab143210b4218864307ea026c071820723420f6494781c92445081e001800d01de174c955843107ea026c03184c50bba15942628a190a42190c34983410d920d1c34993b106822f9c0d39111040e0932001c00d0006093e2d98ed6800703bc34984c5098e00342ee84ab04a20a4c84980030c8608265e488168007131c26282932126082428c928304b6000a104c20907b209ba104c2171bb1000e924845f0526424c1ea80310ba608fc32e8457049e37649458297200607fc10489ef272a465c351839103ee05a417f800313fe1ff222bc26f1f3a465c01381e503fe2b940198c5c8527109c3cc843e84a312ac07784c7001a0944094802508ae0a4c2fc941a85274a0c12dc1a521e1094600680ef098a09443218293102d0946255924901de1a4c262800d0bba1974128855d04b6424c74a834118ca19749249283068e131422f823f05fe4444187830b233e46742b281ff049a1bac37186d30566362a371c9ef1c36319c63546d78566278212dc42721510946077800d250612ac34985dd04b64a3c14f834125060d1c34982ff061e0bcc71082510499096e077800d0956492434984c50bba117c32e825b21263a545e483c718ca009c1a082f3222207f41018e211a1e3bb212dc4ab01de1a4c26284c7001a1774213825b1b4e1a8c17f834084b7131494a825b18ca117c7ce82f3040631b46878db68957003407784c5098e174c50c842d0862190c9d684ab087e4e3410783d900da4a3c15e918e895703bc262800d1432190c34985dd09560d04364c2ff21e112ae2e98431085a12ac1ec92dd1b4d12ae3218521068e117c9d88341034e44441268c5504a3) (ReplayFast.packedGroup 6 0x50c004825524e21a4c2979187021e3da48bd801d01e9001e0018007012a4a140174007a1e2001a04ac00904aa49c42978003005e4b347ba801d073d00be12a800904a6026c9388007027a01b41ed841307b1001e04a8003001209549388253058e1a4c29785190cea4b34119802f00fe40c405f81a309560d147f58cb704e2001a119c00904a64482017c095005e2bdc9588b91005e0254001800904aa49c49668253013614bc119841307b601b40a48cad0a5908ce01780950006002412a927104a60b1c29784ab0cea14b4349830d008208ca017c00904a64484017423384e20fdc4b7843912b500be04a800300120954938852f0d2606b402084ab1a6e094c16385190cea00bc15281fb04e20fdc4b7843b080d0256001800904aa49c412982c70a5e101404a86810c861a0c11987970a5902562028003001209549388253058e1a4c2978675095e02544f280c1017a3fcc2ea80210956176434892b1053e156c40d8d6f04061aca04ac00904aa115c95b84050a5e19d404a4457880a000c004825524e214bc14a84570a923dd401092b1172214b22a4d1b7082642c42ab852d918622ec45c88b70a5a231a22bc00907b20952202c00904aa49c4349852f22f6069c07a89e507b2104c1ed808887a710dc02d425580121322083cc290a8503d668d81a68113104c01083ac80b7386c3278e8080370fc40444009800603d4942800902864a9400d92cf00f203cc0b08b7102cd006e0048479039200240a192a5000603d4942946b034e19d4257855d0035002607a800300b6131408392cd00c60024290912121524e5454d92b08013041c02d84c701ea0f4c29792ad00064b34062806325e21464942845f0aba09549908be703c6002212ac55d020e016c26380f50a5e4ab400192cd00c64bc403c92490a324a1422f865d08ae06b469b81670d062f9c0fd80e901fe080c8ce86e8820f016c26280f50006101408391212152018c8aa92b0820f101402d81070a5e000c07a928508be19d45c892b1004200947ba922526fa031414a807d04aa2b8a202c10700b614bc00180f5250a19d4257855d080a489400e937d0035101622f8873056a20c2083c05b0a5e146400180f5250a117c0b4839f03560094011801d01d20dd49588f75244a4a348c4810687a7016c34980030689016e07a800305523dd400e92cd250a41b41cf82a920da3ad489090f100b50e7e85c81a686ff16e42de8978863b35bc0fb42f7873e389a0adcb91272a07c414f80e70d5d042e7f982d503f903d6001865d02b6050c7bc810d004a03d495882f7098a1a4c1a2831d0d4a1a0c179810a863b164c9738321196e30fa085c15b08e611e40a1810d01ea3dec2ae82f700061a4c1a2815b0286043407a8f79063a11dc209810b0aaa412465b83c307a635bc1cf42f782b6050c75a82f702b6412423c8143021a178c23b84130216007415480bd0aaa3de432e837f0d0630dc121437f8f2e0e14776410b82b611e40a190491ef2000c32e810b0a5e1a4c0d4834522f60dd412182c104cb0bcc611410b82b641240a18f79055246fc0d48375021508ce0608db50179056e0ad845f0006177420282650c521a4c98985af05523ad462f86d124920cf420990f108e20f6c858840f25664b9c8549073140a08cc0fe820306fe44f2202c5dd02b6000c13286932626317c368833d08260dcc1ed90b1099e4b9c09e8e2106ff34746a842658bba056c00183450d3a131420990b125ce0bcc13282c11fd632dc763426585e600ce0198e2082b70bcc0ad82650a5e000c3498345095e0dfc16082971fd60dd48788cad0737232446388b1182a22ca1bfc37f21e2099429780030d260d140ad834706fe0e6c65b8a7d095e0fdc1e98405056a239c467902f11d10e6e1a28feb049a43c437582b3073610167488e0902ee36321fec04d1d2231cc7468d8d092221921bfc15b0d061a14132852f00061a4c26284c70a32117c32e816906e60dd4202837f034204a40d280e925ce041a1bfc34507ee32dc63283fd06fd101692492b10042009c1cc85b527e50ff64f7855b009a48a40db8ca9040d0dfe1a28cb718ca12bc15283f707fa013462b803282b70bcc13286930a5e000c1a28521054a131428c83c302b60b047b08feb196e0dfc878804d07a635bc83d8c9e87a722dc21c88b4809b38a46348e25009a35da1bfc2c10baa1a4440b84c5098e146422f865d02d20dfc09492ad01d20e7c06b926d1a790e7e6e48e29106e31a21bfc1ad24de0f4a0adc2650a5e000c3498345098a131c28c845f02b643c46328521095e0dfc65b800718ae46246a3908907fa0e7c0608c9e800f38ac532800686ff3fac12682b315960d5c1a888b082b709942978c65095e1a4c00183450a4229f426284c70a32117c0b4837f022a056c65b800718ae46246a383fd0baa0a8c10e92bb056a41c446e88d711b6152447143fd873e081c9368e7b01da2952003cc65078638ac1038c7f1a460ffc00392da86ff099429780030d260d141bf85211fd62cac8c4873084cb1b448df82650006317c20242b18562233a1cbc2b111a10c361fe8cda84cb4924154906d1d6a117c001865d0d3a317c368833d0c5219a41cb90f10c561a14341830d06164acc1b88599233a1154958912104c918ae878800318be0aa48368eb508be148456082a50a42))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd466281731ae101062ea8bdc806b05b40b58cba806736e46ac8f3505c9001e1598ada80070c7c1a14001800645440004003800e000423984790cba482c01984c500061a0c07780058c1a090a001c5210aba001c000920b006611dc00180bd08261a4c002855501e212bc01a831d073500d60038001241600cc2628521045a000c23b80bd000a15540788ff302160b0410589fa806700040a185e308ee00140788007000602f462f84cf215600cc6b78c851a3a2772019c0010286001475a81410bc615547104001806a00140b18003000249c4002803501fa00cc84b83451fd500ce003800101fa470c8314001800a00d400380030aaa01343498163000202dc02083712516425c1798063224200ca05bc035000e0014026800100fe15842e98af70a421a4481185f92056506a000c0070ba600d40028003009a058c832932124921a4c28c80bd0aaa44b420a865d086235ac44585210c8603fc1a38371233a0bcc12686eb193e0002026c69d055218a405b8683009903be32e86111ef608b205bc5d30cba4924080932120ca05844458b6c806b000c01a80070ba602dc01a8716816f02f401740b3862208ec11c916c806b00d43498eb5000a43c489080ef016e0d1c00180350d263ad4002855520d6074c05940ef8006001c05e8035012a00d492486931d6a001c8358ff3000602f462f80050aaa3194154845f0cea03bc9ca81f5003e02ec14a8a6115c6381a077c5d30cba08ca05bc007006a1a4c00282a9009b174c34886050a4218a440b8b1f179210ac9319294806b00140038003006a157c160812b1fe60d0c2aa84af017a02dc0268297200603bc65b845d073501362af82c10256174c29086911ad617e4303860500864dac148810309062f2413c4035800a43c400180070d3a02f426380050aaa174c2578209006a40ac2098bc90a420d1c0ad919f01660d0c65b804d18b502ce05988b282b72f240ad8376816722ac457876f118100d60018209000e1a7405e84c7098a00142aa84af047a00d41a183770166226c10c8cb705ee01361cd86d31b3100d600285550006001c34e80bd04120d0c26285190ba61484348908b102e00d41e18bc9196e01349638f9e847b0bcc25780050aaa08240e9839a821f35bc08742098006001c05e9249000a15542e98ff3041240ac76b841308662f242cd83a108ea11c49f5864328824acc1a382f3049a1bac11e829314ce43ac39d8bfe847b0b8c42f82b084133fcc003869d2492131400285550006082411e82510bfe180408183450aba4b9c7a18321077a08ec44b42518d06174c05e865d04a2010c1a292491e86224c30885b5062e0b5c4f64251a492131c26285d30cba039c21684311a8e4a9c02485850b2e0fcc1fa91fb283621fc6aa423d9fe6174c32e852127d635ac8c485870f8108267f98007000a4924104820b8ba619745f3820b272a08ce6b587c101761614010908e84133fcc00180070d3a02f40028555049a1464104834703a61baa104c5d30a421a4440b8bc91aa1081e1a2832083a735bc710410f9b0238cc0c08dd2806b22ac4648337056a39ea002c003000e02f400280fd0ba600d2002c0052416043a0e5c5d303460dcc21883f502cd043e0028007021e0fb40e5410f800e174c00285dd1542197492481cb0b0a0fcc08781c10c52074c2139023035a190c10841d3800e00140e5810f0d263ad4835800318be177405e845f154210b40d180b90a4207ec56086e28397174c2158431034614841048690821f001c00292490d3a000c53e85d30bba2a840a5865d095e16141f9810f084e408c0d68b711a6e190c1a387750c2617ec65b87fd10520b348568b5b176d043e1f985d3085a068c34885f90c0a506a002c005000e000c05ed2850ba610c48e183f5013d001600280bd01fb1a4c26440bd800e174c0028035a0c600be20983ed07b60eb41ca842a800b177400380030cba00bc2638693000a11e495281a7035245ec05c837305820d0c1328242800b00bc26380070ba6001409480fd01f600d4209902b08ea3dec02c40358bba000c003802f0d26131c0028129068a03a428c845f02d2174c01a85f925064ef416182f3196e069416082f7189e094201ac02f098e0014094802501fa506a002c02f0d2617740038003095e069c0d480b906e60b041a1800507da103c2cd82f3196e1ff405e8e7a800b1774001802f0d26001c0d483730686069c02184c7098a02c403681ff01720b0405a92490a32117c0b4865d000a11d41798cb70ffa16d401a82f707ee49fc103823d0396289c6c24005800600bc34985b5000600bc34985dd000e06a41b98343034e010c26384c5016201b40ff80b9058245ec28c845f0ba6197408782f3196e0bdc1fb8e7b056a001201ad2e70069043e53e8343034e02e41608c6508be05a4257847100120bcc65b842705ee0fdc10383fd0eb602f668c902f14cd00be2ee80070ba6197434e8629005e050c95284cf0352518c3418591048500be34e8629000e3624017809587da3e82017ceb52242001c2ee81a906e6069c05c869d0c52000c62f85d3005e3d6c2c28cb70856298471583d5160900be2ee81a906e6000c19e4009834e010c05a88330c22074c2cc400780120954297809b04a649c4003814300da42ac1ef802f230e03c4087801d017a0a54296402f800e) (ReplayFast.packedGroup 6 0x1c0708147005a06f2019cd0728ce5192016c001237200b402f8033015714dc6be405f8292000401682f90a6e3ad2019c001005a040c0038033000200b402590c30aba46e41a09227099231dc16f404ba3720dcc0258b70805b000400382c7028e00cc8618675005a206c26683db20321a3c0cb809a809f107c77e403d92de25fc2718972805b000400382c701c2051c01983f902d2430c05b81970d1a4a842fc86050aba0a9458f8ad50a3200b48ec8f3d1a263cd468380cd08861d34361805f015500b600080b7032e1a342fc8605163e2b5428c8033102e0e8486192a1054a15743168007058e0fe46af802d007a3cd406580d903fe013c0978dc281b341ac12940cb9e6a34347978db91e763abc06583b8809f341c02780cd01b233a2129c4af257a3bbc4038d07108a21ea05bc001000e0b1c86186750aba026e7008d131e7a145c7a24033800e4aac04d8033000e0c5c0d3409b800e000416380e1028e00cc861809b04a6206c266922d113a0f6c6af8f2b016e11bc8258f2c8067001c9558001000e00cc1fe86ef034d00ce003800100660b1e8dc819d00974a8492b40338002430c2ae80012372430c6b582a5000e03840a3804b098a4964377914b0e720fbc0ff805901c2452c377925908be00cc026825d0f0e115a019c0331d4d01662d891e880670ae415980331a0e23d2025d1a9000f012c878804b027a001c163804b0002001c1b485370002001c02583692186157422f91b9027a04a401181fd00b22a8475a84cf079a0f6c206868f167606946be8c4f1c4600ec6af820319b238021b4c19b236e1a3a0f0c25503c1012e00083690a6e0da40258001218615748138e511b8605dc8e34369800e0004861855d028e012c20991b7179240ac2578275a18606f40f080dd1a26370c0c691c6809709d402580010a6d09d600090c30aba3ad48358efa83773aec68992931939012e00091b92186001c2ae83f9236e104c21986890d1e0f6c5e485f906e606740cb8ad50a32303c0dd804b058a0b0410783412419012e64e804b1c024a7c3608f35079e1ccc1b442559a124e3a063cd831c9e063466a4007800e43c400090c3000e09d406392a11ad60a5c16091a7157e1a8a063c0c7000214dc13a80c7000e00046be8c5f1ffa3f0414b8b2104aa17e492542e59ade208213ac00721e2000406390c30a6e2b04264845f1d6a0aa41728007070a40c484b8f5d25420a7c40b906b04062f2413a43858a6e03fc36542e58002430c6b582a5018e001c29b8ac121e214dc1468385079d034693881bc809703440254275993a357c79a827501a2034c757427585ca36a20dbc3d90d19031e0a380070002430c0de80dd2312327400090c31ad60a94003802b21e20f3a015cd0707fe2562003c02b000246e40038253072241ac06381028057000486191b9000e094c0fd881b072241ac10180c7099214649388c9d1abe3194728802b026a06dc55082752542068c6b5427582d20a9459589f506e6094413b83a8836f14640b48135036e1b9481983ef1c02497c11f833c818f001c00090c3103649c4129809b028e01b464e8d5f07b63fd47954007800e0004861827508ba031c1ef8f612366040a063c001018e068c550845f000246e404880010a6e35f418e40c7a3721a3495085f9018d11760008275000e229c0cb868d0bf2181440b8b1f102909d60008007218609d41ef8f6118ae46cc1378001114e32dc7644275800e000445391b9218609d4950842f012214dc0eb4457901e1ff213ac00700024a1c1cf80012372430c152867504ea401c0cd8e011a263d1428b83ce84eb051c0038001114e46e4346868f240a17e4302857f0b1e2c7c56a81bb00da09d48d882c084eb163c2bf8275196e3c0a003c001000e174c8618f5d102e2f2430285f9163e4a54215442f833a35aa063c0c715421012063c1a90a6e3622003c001000e031a203c66b073d0afe15f862906810e7e29b803e800f000423a80070cd615fc3478373057d001e0038001073e2a848dc93b1080b0ff4595439f87b6001c00091b907560084012839f017e0ff629b82a887ef00941d540078002001c40b868d033646e480390c3054a0a5464983cf1a0e2562063c8170d1a1a241b9857f1f520d02003c45f074211d40a3800121860a948dc82bf06e60fbc34792ad0afe19ac9688295068a08fc15f8ac7000e0ab41e78d07105230ac4bb4007993a09340638006857f0afc1a043ef86e6447c1ecc68f0c0e44a21e7cf351b7232646ac8f2f1e761d3c68643bd8b3e2efca2943ad8346420a06ac0d515dd0e6e09a8d4a86d3341c221431f9ae205dc6ff42e3a0824572149c29305c50b1e16384cc863b05cc7288d5f051a4abc6e14317a4e21bba186c3db05ef0f5494a842e858f0f6c20942b19b2e05d474f429587be4b9a146d0e31ca109e62c7857f05b209ca132c3690519095627584371b1e391a128c6b5079e4afa11ec8c7117222c411488b28477104c2d783ef081d08ce60288d3066e2552116cc9d1ca2357c7498e00843316cc12c8598841704bc6d442098dce34c206ac0d521ed074e2d9827482e734cc6c9416180aa08520adc0e1236d05061738ed282170a5c7a6410395763a2207fce511c0205ac6e140fd88f2090a077c4371e7902f60b68cfe816f11bc1fd895a809b098483f40359fee)) (q (ReplayFast.packedGroup 6 0x6b4187816707ea00fc23c918d010e103424f8434862f06d408083d7097a12fc2298169062e064c1b5855d21910c5e0da810107ae0c5c0d08272862f105422f816913de0c5c1c243d7836a12f408083d70c8a2fac861830f034244bc13b83c4874b011425183a5010e00fa1ebc10106d30e4477c41b5820206d45f587b5061e16341b4807904ee405c588803686d304040da87b517d606840cb86d7236e2e6c11d93d507ad06d636b8101162206d4274836927aa0094091906d202e0f5e6af831d08de3caa1cbc4a1085906d61cb810109d205a420a823b192606d21cbc10109d24f5436b823b082607541c884371e4509e621b8eae84e7091c74441018202068c0cf807f04f212f434d864525064ef4290869101b644bc05f857f0b1e46dc1e28063004e07ec0f28273086e32e4740839711dd09e6080807f03461a6c3229283277a2c4405f41018202051c7bc810107b2065c0c9827908a6120c650869a84f34f7c08041cb885a522c8274101a41649241dc8bd3085a0f640e5924907720fec22984830202466c673919c8203072c229924907720fec1d490770d36040430893bd0d2246dc13c843714c23a020e5c1cb079f191434d41cb879e0f6483b83d7291604040e5869a87af0f3c83b81a1061e1a6c34e86850cd209dc108853f0c1612b41eb83c4879f2f4c1fd842d079d0fee25181ac879f0f3c1ecc6670d390f3e0d68045024203e424e83a509a2059c1ed807908260f4a1e6cbab0d350ee634d869d0cba191434286670cd208421d4c65f22190e9632f8313113e184213ac27507230e441d2898109e625ca1d2c4f109fa26c21c8c9bd12ea14244d2431f85660c7a18ece510a4a0c72017d1b7005d0e1606a8c7d19d23ae470a851f203d06d667b91831915035e7578ddf1c2a34ec0da80ed01ae49b21c1c3ed203210aa1b4c079259a0cec0b3431f91fa22b447d431781aa0ad48a242f99ca238040b98d5f1dde33dc2959494858f08647ba40058c12001211dc3db04764f220eacd5f1fea32720b0cd47224207540b0402d885a00b20adc15b10a9021e0798477230a059c12180870b06104215dd48f10250a8e4a0930d121d09d67428ecf0706387a12ac25515d225cc287899484ab268c4d88503130107de20981f684a73ef47e1862284074aac800928483c341341ff84011da906ee0dd8c8f07f632520ddc3ff08023c8a09ac57f0b0e0a8a097c905261e2422094c5b3082610cc98d827281df0acc15a8a5a81c7390c1ff8c6e81b30af415d806c81a301140d387ce819f22bc98688b28197032c4de90991345032e72d90991f8902ae4988201129102a646488cb118e167c939404f8a86090c2c185950811012e64b8d0b25d23c9201cd24916ba04049bd9199010900ae02381d10429002e2ce85a311c1001e0038dd51b06060c7274007863e05ac0b88dc0800300ac005800700023d742fc85d3028614dc26794630b0a0fb4203402b8016001c00092a10286430c217946d1ad5002e000800b099214dc0058001005600e4003814301a100e68dc83908017001c0718001245600ac00580392186032c8be80d88073012c06780aa8017038c00386df0002001c23b80e323521464015845f2186032c15284af02d246e416382c104c20164453803907f2406434781970fee00cc689804f019a110c3a8874d0e6a1b0c054916b00160e946f940398072038e01580012186032c003800108ee050c7bc84131c0232747a288371e7902ae8dc93f08057001c0159150813719bc33885f9114500ae01580070002430c2ae80ab013645f407880d9895e0782055c02b01361b7c003409b8056001c00091b924ae48ac04d81a716e2033a04dc001218615740158007000248ac8dc925708ee117c86182a50cea00e41fc90190d1e065c700803301363cbc6dc8f3b0de23c9a04dcf450a2e344a01cc0e1000246e492b90c3054a12bc377914b23520fbc02c8829006624ac4a18c1512fd00b6649803312b100ae0038477082600ac00090c30aba14dc077402b8002001c0a1802b095e06f4861918901e209d2015c001005a15fc3478169218600ac0d1855d037500ae000802d0afe1a3c1b990c3005615742d785b3068608cc781402b800e00b400091b908ee00ac29b803f218616c42ae80391c0100ae00091b9005a15fc3479007000e48ac23b90c3054a157464e8e010056324c0198db9220a3432016c007000202ac04d8373032e00b47c181028137001c000922b237210140558007013611dc2068001218615740b482a5032a32740158d0d192600cc8c140ab8136162400384790cba02ac34382428157001c04d8477081a0004861855d237206dc0168e01183e00e601c84d5238d026e17980010d1e001c23b841306e600b400091b902060004861855d054a401c64e802b1e7900b6003800108f219ac1a04007800200b400391b921e1001e06c80010156036401680070002026c071813d249d036600090c30aba00b46af80d921e20004861813d0252009481180e9004646e40cd81a503fa14dc72881730076132475a84cf026a117c17c83cd04062ae206cc0010137430c2ae802d000e19d47e092a11542495c04d40cb87be3d8205bc17b02ee32ea02fc55d04a900b6000800700be02dc01690c30cba14dc5609249235a0a3205bc05f005a000429b902680bf) (ReplayFast.packedGroup 6 0x72c25f84bd00f600140df802f025239446af8dc3212a08440ba8163061e3c6a094d12103921572017c1cb097e12f422f807b000a06fc1fc802f110a058c18781292242467c9bf806320623be441f81f6825306fc7288d5f1b86465484a86cd051a05d415882b50d7e46b49348c8c805f01ec00281bf005e08448cf8345025245f401a8eef117e14ac711421181fe43220e5c07b000a06fc274802fa44e4f54848802e839308347ed41499ca238040b88f4480f7492403d40978c8a19742bb407b8d36025c9bf80970d361974322807b097e114c25e81c9000a06fc1dc83d90d3a4acc2b78669225e05241b5908b195a109c14e4149821e15740a4887d033e340a0a4c2372241043e11689750a16269204bc69b000a06fc0e4807b029212fc22986450cba0f6404b856f021d052625f86450cba0ee41ec81ca80f71a6c03d83df2606019c2b185210d3601ec1ef930300ce158c2e6813d02922c44322865d039200140df83d90d3a19a41088293195a0c7c14f8fdb230101ee6238b110d36072400281bf00f62eac10d822d89ea13fc4b9407b8d3a19a4623865d0d0a086c27a84ff12e6261443583ed00f63b5a10dc1b31c99086610a89bd0a1a269210ac4f50a0226c20e5c56f05c9072600281cb039107de41c8a3d10b228aa0e5c453095e1a6c1ec865d0c8a21bc121887f0742231c46088450c6a22c20e4c005010d06d6064882681a70f44069419f829622020b9c5a517fd058606688a882b7142440f41558c8a2172097c3f31fad04860cf840a820f16fc8ea40f586320e72073c6170611036e2e1877a81a7034c81a40d786a2513a062c647077d027645e88cb09e622fa04bc3a902c5023e0478e9a80f701ec1634093869a2da2047cce11c15021e45c8009917a136c45f400585e6002400286470aba3bea002c08f000a11e423b8009009e00fc038c65b00e2090a015c4a3034d001600291a9010e002404784bd097e117c0b4802b01ae05a41238d4b034a42546d4402b810e002404784bd095e024c0b4845f01ae0be42ae8565287a08341a28f7f0055024e04784bd08a6117c0048005010e489c314866b090609b404e806322420be2047cb1120da00249ea802f9ca2326c62340098d3a0014043865b0cce002434d8645005e00ee9248242805f1a6c32284bd08a6199c334865b0906492401780db250a174c40c402fa4921a6c3228453090646a40d580310d0a0dcc03d833d04b21be46bd4009a2a2199c334865b000a46a4043869b0c8a4ef401792ab01b6041c1f6909305fe174c10c84a109360022017c69b0c8a4ef433a8087000a46a40b481a70242128498184d1172201ac1ed809303f600ec03e802f1a3a1fc2017c173012e01f200dc51f1dd50016017803f010e006c01780c5000a11e432d866b00e215fc2c287b50486191c24f855d0856023a002c69d08f212f4229865b01ce41b434d805101ba19140e480050486072c2a0888f078a208a073c65b08f20f3c121853f184e15746218863183903168a8801a80e317f4736402f8036050c20983db08ee134200dc0e7003600bc03884bf038a018c06e803f08a618a43358483224215fc18687b5011f10dc1c88f3880e3039c00d808707f241b40b48063018a44847008c9d1abe01c404780ed0d721b6c0aa84d51ded039e043801b005e12f422980e7007e18a4335857f0f6a03d4091c6290cd6120c94a857f07aa10aa07ac01b06d1039e2099227074e08b409483448057091c1598347025e23fa00dc325003600ac0d8906d0d36056c3229283277a0bfc1a388f303ae1cb4151402b8036021c017803108a60f6434d869d090619a476b83d501e9006e00d802b20da1a6c0738521231210dc77640e7805e00ac34d864508a60f64241801b0336039a015c01b086e016c017845307b21a6c32284830056006c0d280e787aa44ba015c01b010e00bc25e845303560f6434d84830c8a09aa00dc02f2492104c21991b722ae006c836869b0d3a018c32293e90cd20914a3e401b805e021c209847508a610cc924801b236e1a6c34e8645277a1a441b9886f0cd2103c1f880bf00c60cf48c88da6803712f425f84530356006c073869b0c8a069c1b9886f28ba1284091802b05b201b4973821a81eb191494181a5225d00be274802f0476104c9ea81d51e5500c61cb81a6805f4f7c043802f0352128c1e683d304ea46dc348402f8d3a00c4043866901ea02e434d86450d0a0b0c9ea802f2792388418f8b0481eb196c0d2869b0c8a1a1458880f50102040604180d5a4921662018c08702d203541ec869d0cb6069c0688121094612742508123111e184434d93bd09a24c0c03583db215639e401881f7012600ec04bcd231a3a0942043c087032a04040d18272810f06d40808087012e18a4913866b04da4d7a04bc1b5097e3de404391a9012e04041cf8101036a114c22f83ed282a157421684a10639025e043803f235206d425e808700f2466c25f810104ee01140d080f90946128410a868d02ce08e41a28267012e05841c88f4484ef4ec40d64087836a0404043865b0c52489c335857f0b02161413c843504ed09e6229849f07aa090c2414277836a12fc7bc81b5097a040404392270c52114c24183ab0cd616c42bf827904ee0c3c3df8a60810f06d41eb8317010e00fc0ad906c810f11e422983a501e6))) (q (q (ReplayFast.packedGroup 6 0xd2c450429b8c363f4214bd1010bd64dba14acf7324d50a4e30d91fc85231e3c5d3428d889a0fa4391877685070b3c0ee427f86e6500213cc44714660b82042c919137a265c31c8655010a24cc16580cb134a19ec22687c50f9a26ca13bc45521b900461f6801084eb0ceca24426d8b421c32135c2cf28720ba2133c3a102e5096e46f8257923209462a389b2849f0dbc47e424785960d449bc400586ca00143c9424586764d4a11bc60f046d090e1c991b484770a0c1428e66815b3e9405641f78b2e4faa0cfc19f03ee38c211cc1831b96063c6b04237912a0c8a116cc170995086e10a8b99096e2e8a10cce4902de3c420cfc1f7033d085e10b816f19f9085e6f78179198107de0fb92c71ada05f46b44183830606246bc4215896a12c45cf42119baa33540c28e3483ef05bc0b58dac83af2c4c3d041d5a07245aa035c3b1075e01ac93b41cb8962267a0e4c98f096a260a0d2c8e7096a236a0cfcdd1030235fa06fc60508f502d606f80b4831741f44a8416da922267a094cc75025238320b2c6390c7624ba097c59f0b4623a2094c5271c1d01960328bbc81bf146c28f8e2e818f18bc8e7864a8133026406380df288e16bca24812913721fcc5e88b150a8e2f3a094ca8f14f22a0a091c5bb1ec61362085c91309b6245a07fd32d116103f61668327242d037e58c8098818f1a6c04340b59c6214a478840ab8702499c32640a9815602a441e8e488157146c28f851d1c8102a6294852b1e6d026604c869901963c0204cd3050d2e021e0438ac31c9d025e35484d8810f146c28f8e4a80fb01f44e64085a7da26f203ec9511f9a24e2038c969009f13744d6404b815626b201cc9330402252a019c62f069e0b3499f8f50803714ac00d403186e62faa016d285035a0c3c0d3402b869612e2002cf5f0cfd000e9248003005a00ac018802d000a000c015862908a612f432d86690d36191409785d310de090ca28887f1dae0eaa018d2270c52114c25e866b024615fc2c28071093e10aa015c02d082a000c32d8005006219147d985d317560f643348bc502ca04a4a28825b06e20a5c01993c704ae1dd401580970d5a012a018c02d0006196c00292030d3605940948261226a00c2019c3ed05363e5a016c039005a000c32d8033009e191407e862908a621bc43f84bd0676337a01cc04f0c8a001416093af005a00140018033009e480c31482c1278e0724365402d8006196c019804f0c8a18a4229886f28ba19d40029203097e12f42d7819f00721a4496e830b005a0cf406c807d1a3a075a027c00300661a6c913843707223cea019c003000a480c0b2812904c200cc3228fe50baa1a449e383d90392021a01ac4db117100ce34d8035006308ec07f402b800a0f7c96e4003800a13a425f84bd0066010c0158003010a4bba001c003000a13a425f84bd0066037c021804f0d3a00ac04c8427085200c414881ca8133498c01f404f80061a747d980050056459c019c0030d3a3ecc002802b03160c9421684a1004e00cc054403181be010c8d382c1018e096a015c003000a480c015804f017202d41608099049e00fa015c0052406000c0b4802b006202e40d2925b157e469c944821702161a7486484771dae03fe07f8c9312c1042e0028031000602e40944031800a480c00193b1006100ae130947706de0d0a001c4e9097e12f400280030056010c085926f20f60752015c003000a480c34e8325005605b41878f850f6a0dea0b6cbeb107e07dc054402b807e000c00292030d3a00ac1308344805746dc3da80ff147a22fc7278d1102da37fa001c005240613a425f84bd0056010c06f800325164be45d4808581b20d12001c00509d212fc25e802b007e49bc06f8043005a000c13085e501b20fc405f402d81be0a5c1609477042202fa015c005240613a434e802b16ba021478f834127620c4c5e983fb233a00b2042cb5d24060212108c3f10bc9021678f834127620c4c1fd80848057001490181a7005606ac022803f09d21a7425f84bd000a084432f830b06de51dc04242118686098406c91b70f6a0de20eacf4d0397036400141c98216436c04b419f8baa51dc8db418b828e3fea04bc09700f505962af8b1120261342094cabf234e134207fc0ff1c8e147c79d40ff8a3a14ac72740c782ca30f2062c187199502de837827f0506337204ec09d016e06040c28cba816f33140c58d70813b33fc6d8817f1be101ee0cf887d1a0605dc512404f97a610b2002c00500f63132013c027018d00ce10c809c804f02dc7ea4005804e00cc09e804f000a00fc09e84a30cb618a42b74033804e04f4027807b000a0314a4380ff025245f483c8033233e25d445b8295042a3be207fc07b000a3d14728851f01fe052607c914081ff052445f40c5827a128c209915708ea15ba027c07b000a43a49818e511e8a147c6234035a44e00be11d8412804f00bc01f8027000a06fc03d865b22a218a407e866b0c8a127c323857f0b0a10ac2ae8f451ca2370c0bb81f6805f009c00281bf00f600bc23b84790826013c301849f235a00cc1c18425006a22da017c4e9244e4542013c02f007e00bc00281bf00f6001407f84bd08a618a433584830afe16c41d58021004a009c04f80c51ca232744318f3c818b44842ae820d018903fe58893c927aa3cac6af81d508de1bbc07f88b8805f) (ReplayFast.packedGroup 6 0x16a198325095e12ec262852f0bc600b459e816502d216d40688661098e16ec2c4892103f220044cf8953000a19dc226834f029e05448fc87c50f861c4c3ab871b1ffe124c6258115044e069c05c80af127625f40369043076e0ed40ff81ee8b132cf425d81650d2612bc2c489150066251a2c4d40d0f8a1d4c7a885891219178e34985dd93aa4dd44758b3d28e1170ea1093590f5110261f083e512da27142d78409074221122dac4af09761a4c0a585b50a5e00b44ea89251f921a4c4ea8957167a4dcc475402d82ca170c49089cd03f2267c2dd867702462b9c3e283e507d2254c3ab896912fa2cf47ff9313012a045401645c38b86247c4ce81d783ae3d422e1c5c3261e48dc3e285d98ea63d4448d45c386aa11ce2398ff90f8a1d4c7a8890a8b6b26ac4d889ad0b76245c30d82e706aa24c22c5c65b0976025425583ed107610c49798f8d0b16163c28090188267132c91740eb826603ac8b28790891f123c2468ee28a2b060c85180c48a274d5c4ab446f8a2a001a0cfc19f08dd120e0cf8a370a26141451f419f8a1a144c5f44185a3da255a0c1c19f030a060a0adca3b090628ec0ad85050a1a28722d4c635225516668b193a28b2f195c4e689691276272415983e50b421bf22cac95112a6249c2c9c297129d16464c6898f125a0a5c4c5458d92421626007890a8b0727342c0c8e712764cb449045778b4216b4472456f856629622b5d0bf11cd158646a890f265a24a22abc8dd122e4cb44984555856a19f2214c993085227522a6c33b266616c4117914d1f22083e0f28063041e4da22a4c9c91276254c4be8fb1133d150e7d8893880eb241c47c88f123ee23bc03a88fa8a83272c49e8297139d14fe4958fcb128514b647b88f1045223ba294c29712f114964cf892f130608a44a3451788a64f0a28ad097004d120e0ad84828a1f49249df4383a4920e0a16cd24905b1140692491fa89ff49248e444fda4921dd2275d2491e3913a692492b889a3492440644bfa49221ba25ed2490f0512e692493ee896f492489a44b1a49246ea255d2492359128e924914281eb492407a40f7a49203da250d2490f610806100898e893f0bac49c449d86b247aa24dc59f0b52259a24cc355127911c6317863b1275049e2388127119512262e9852127d62f242cb909288f3492432e8683161511be606850717f9102e2fa840a803b4d7c00e41f988f226b2093c46f1176141445e40a1a44207e200ed2ab013e028403d801d00c2049a241cbb10a26287a240cfe110d911e6282899e85db18cc08c92ff05d911d61a982ea85d30ba4318845688e724c4282892e88e311bc4d18507136111be2868513132911863b2824c840324b4100894488bb48645f144578b72153212dc53d04b511561388990888709c44c7442f932610a6230893e803f028483f8063003d109e1a78926847322bc19a88c8842f23344964183833e060c11c92c71ad102b690c8be4803f4aac04f80a10542007c056418582fa08e2062c0c5030a06240be81911979061606282171ba2061466840c5884e10a40628dca885305c40bd8cbe884f085c7184093812610961a788b2883f3eec7ee863b126d104e28a851312e110462dd85c712f5103ea1a8944862b09c44c9416f868e05ba091c5050245060e0b8818280670c9c01940b3862a02ca206c6411785102e31e8498880f0d7c42740d18086034201cc039137110164b483a313810ff6869869487f70d5449643f18a523ba2142c9d913bd08461428da882df08440bc816f19890f660f2826e87af0f5c0c081751b8d0f5e6ba816f1ac9050673a81411b610f4e4e68be12041000e001800083f307e40ae802885cf18bc903864c850b0b9c73940b7816e3a7c734828519d10f4620e916a879f149c2958e1c879b10cc207888d06450f2e253804911210efe2099019040641a21dcc5f90bfe12a2066c0cd083645aa1d8cadf0566301a1d4d1171f460a821d3c1fd03f6007c03180be82233fbc08843a5a31e3e8c3df439f86aa18ec81e8c3a872f49241cb411fa0d2418a089cab5159e08a45564111822604448a8811e873b311423e4397845e16c460f843f0b310e162fc911e870704fc840431786760c5a1c0c5af00210dee15f928686f30dcc17f860727b50dae30d93ba82471134091436995463a021b2c35928f10d0e5218a7a863f0abc546431d833210c218bcc012442222a14bc351052d0c4e1a88386861b0a9481483ca8617140c4124309a2b23d4217cc2210446298a174d09b0de50b968db8413179240aa16cd22b2392181424042b18b42094a12fc34904bd0a4e30a8648838716e42a7854d03d20ecc0e1425f8c2a097a13fc71f0055097e167827f1829096e166825e810b02144cb825b12660a4c4a583730a4226944da89b90cae113429e887112310a4e4998641134a11344dc8659056226d429e829312310ac64db864327ae0b1a13fc56b163a122438882ea84b7265c04282b1136e09fc4dc8c47167a096a13fc9b712ea26ec13f89b513721e7c30a87790d4e4c14a2942b192ea265c15889b50c7a26e43cf877d0f523df448c42b1936e252c04282b106ea0b1a158c0850c8626dc4a58659132e269422682b1137218cc16c8933059e4e2c1a488df1e0a215c48c82f303d2186c6b942d9936e0b1e47e930d12310ac6a008084853b)) (q (ReplayFast.packedGroup 6 0x4f1c4a5857f281e089a01cc0f50fe6261c31489bd007219b446f89b912660d5401c891905e64fec1278ed2814302e41b79499244202841dd8c5281eb1a6c07b80f5188e4c4c4db8085278e048c128894b06e6077c49982f31a4e0d447654251810a4f1c16340f781ea021407b833b126609444de93c706e6048c1608a9704af0bcc6ca425181ee2464499833b11be4cb44db40f7929603d40428919136e1a6c9e3930d024503d645f89a5188e18a434d89b70832000c07a84170a0e1a0c4cb845328b6438207ac9b90d3622fc62389b70832246430d8003064a06fc31480f5134a196c12882c90c0e3fb4082857901ee0b8484387050e120f5c0fc872b12960e1c19d82b511bd09464dc869b117e26dc20c891901ea269412b8e030676094212bcc470492265c4db89b904ae0cec77082c114be376a12bc44d0c66246430d894b067a0d34166930d0ec223f48f285d507c22f7207ac163117e311c314869b04ae03d2128c25111bd095e4d284170a0e11e4229899681eb22fc623869b136e18a44dc932102c61fd412b88df0b6203d4179893306a63b3a20cc9b9188e50cc4d989b711be151c48c4417934a043c2838bab132d104e86c91490c8a12c2204c62f00650ed680d86628733021445f40df8bf2037a1c9c4dd1309075606481d503690db607c819321b100de0108399006d03ce0798195227d03ae24680ea86cf3bbc6458edd088a33da184c30919e63bac20c8ee286130c24676841719dd0c2620d881c860f123c6d140d39dd6321c67980d31dc50c1600286930a610b8e248848b1b790a262e281ed0dfd09fe19594530f761ecc3de87011eca1cbc18342799e1a153212dc4b1025909262298629097d089e07189b7136a0acc1448932840b0d2c171802a83ff0ccc124905d0c4907e67b2814d069a0c143ae41ef8656088c37685e70bd6210c13f41df8ba64fa404241d78b7245ca0e3c693237106ee1b88d012275067e0a6879d08e906061668327069e16ec1c98bcd073e1c9ca144033806612bc166832717721c2430d82790bed045e1b6863b0ca6188416583350302067c860905f0cc6159c2b48fbb073e1f143e581170e121c4c3cd872f22f20b84a2f910f040a071c0ef84650d9e4c720cfc36d0c761ee43d987bd0e263d24397912b223a05dc8874181866a18845ce83870ace479c394415186520542080c32b0446405438e87530c2a2332061d0cd0202030a0a8c1b32711053e318825a824f14ec3c04123920a038c478800f11dd038e48288ef01c623e432088f1059e02ac47e865923ee12d49dd89030f46000447d844d09de2c9a071c0e3015647d447e40e3920a240c055852d0d3a23cc068c4530c8a02be989800328de132a055c8fb23f223c4481859f1e5223c490791f711e247e419586630f720b7c055848700e902ae38988f123f247dc47c80af11ee112c06880ab12110346478865923ee05542e6890121fe23ba057c0af121223bc3228fef022a0bac48240af91e247e48fb80ab8fbe23ba016c483033e293a002c629000a19ac2d8866f097600b400089ab133a273447289bf0c66185c049c53b089a195c192891f217a24e2016c4af000a489c314866f064a19ac2d884bb03de024c2c180ab135600b44ce40ab8b7602bc05583390a0a1f149ce85d88157236c48a80ab133102be46e8917134e02ae0ed8dbe812727544e888eb12da271400ec2b52842170c3d4857323a5001625d84af0a5e1a4c00281ef01260c949899433024e02ac4ea89d1119625b44e2801d108a0e840dd40ab864a50cc98984af015627344d6899f118e25a4226940d003a0f943e280e302461d5c42440ab864a50cc98984af029e1f143a98f51015e23144b389bf003a185c05580e2815f12bc9ce891a812712ec349800501a2049c0f784af01262cf405789a313aa27444d888cb11d6249415a8f510f421eb439e872f1ffe06041c340af815e05444d581d7117905462c1814f0f8a1f2c3ab87530e5e3d4448f8915115e0ad4226835b10920e2a0a7cff9217e2312057c8ab11ce233c184856a812707bc25780af02a2144c0498fbd0f8a1d4c0a789531ea224320a7c14d118e3d4445740d1800a1a4c25d812701a2058c0a7415193a223141b38950815f26ac4d889ad015e25220a7cde9233e37f2068c4af09761a4c0028b3d01a2162c0a789d1118a273448f841106b6186c173414f824e07bc0a781511361053e2dd814f0cee1f143a981ff1ea226b40fc899e83ff245c48a81f987d2048a068cb3d024e03444d588bd136223740ebc35b0b761552068c1ef01a227444ce89cd03ae247a0f7c1651cfe268a068c1510b7619dc3e2875301a20f94091899f1ea224520a8c9a313aa249422684091ea21dfc26c414f882225ec45b88d708260d6c2aa40d1921e3d444b440058d2612bc00289ab136226b40578949167a155a057c34f261e269a002c4bb095e178c002899d139a00b6282891f0c3643ec49c4005800a12ec2f181650b6a14bc33084af0b7600b40fc899f0cee1f1c3e287c30e021d5c38d8fff022a06a40d38347014640748fc836f12a6411449d402d800a08fc25d85e302ca16d4257802d064a32dc199861f05be18dc48d402d8fd211ca002c4bb0bc60594257800511ca239c46d940d0f8a1d4c7a888ce800b178c2578b3d000a247c4e6803312a1) (ReplayFast.packedGroup 6 0x298c53b835d15310be6080802b0162086c16082ff0452273417c89030da2365217cc99d120600e425a83511d31086e17f93d70c86086a06bc0b105f2035c290837312a1035e05881011356035c4b342f982020d2411480b105f24e4217fc229016204045d593c7068e0c7417c82ff27210c760158fb3016221ac5d583470ba64fa49e382290202197455a8b8b14ee2dcc5c0821f0cae0f942d6862908a61bf491a894e85ff2fb41938a6c845302c40808229218646e41a1859901af0f9432b80d6845300ac15680b10d260c4c17f4113939a044c1578a7704522a12189c375280d0bfe1a18a9709ba1662148c2af11c9074618f8ad881af271c09188e50aee035a058c02b01623ecc9e38bab068e174c9f4828b0202048c14882f11fb607a40e887b7049221ac46c42e38566048a148c31302450a0e3498038842b236c9c58946816300ac058852106ea430c34980010516085404241cf839e3aaa10ac2c114ae0854293851b1d5502c6058821b81720dd4a0392f5143108561798e82839f146c75440b180020a2c015810105061a4c04280b107e602a48de923b078e28640fd856321be4d3c0cc819d19720714220813f12ba439410a82e2816300ac14582830d26021400081010ba6197414883ff2506037c0e785870cd20bfc21880a90162066491d814503f632dc6d741cf810a0b0406a81cf082e48ec18e855d21be32e4220821b14c23aca20bc085016a0d4409143ff82460dcc1a3810107fe0a244e44283800200ac33081010ba61a24347809b0bf20dcc192866b0b0a105c04291f90506165220bd1c5010d0c4e2ca83ff06250bfe17f837316dd0ffe2ca938b052e238a189c2230b2e26b2171c2c11e7e3cc475982e301dd0a465e4842a851700ac2e988550b5e19741f6828b01a9040608089390056071c9e38290820324e401583130d26174c08093e905210c4e2e9868f06e60402148c00105e60214498892f127613bc25a8ef08517431c04a4205800224e2080c123124e4c3448540f3969e2b3c9948bd680eb2f1c12f8b4e805700ac04f8075278e273449c89cf12a2097c4ce40758056273c04f802b12a200ac03a8939012304044e64075920600ae01580910b3e01d432c83750172470c0798c1b105100ae2e980750122038c159802a83bf0fb418940f3a50618b429085d3127603cc49b402b8656167c32c85bf04460d2c0ef86630bce17ac102802b0146446c38f41df844616fc32c87bb0f661c047b2828b0be6028c88d41558a82274a048c15503be024486191b913a6105c1ff829083bf274c34e815507fe01d432c85d316b6077c14883750a4203cc60c8bf716ce3024466844d059e45ba1ffc59d13850a460ef8b5b207e02aa0efc6171385055603a85d30cea1ed49e38bab08ce05540ef829108e62eb4166832708ca0ffc22981dd27862bd41d9861b05d111ce33a85d30f6a4f1c233815503be2eac1488bad08ca509422993c307660f5423d861316720ba459a4465815a2f6c5a98ad30c6a185c81f41df8986130425d81df015a2d4c222cad3052e2f7a20bcb6115d6304c0e18c1087ff0ffc1418af1284a2b4a1ffcb67284a2d4a189c5b301a90a462e99069033a14ca03ac0750a3250c2144c63f056641841448fb50ada0a420e1d0610eaa211a03ac09f0386167c32985d300ea253c189837527ae18b4079895286270c4c34e8fb301090c4e04f80750b2a02aa03ac09f038619d432190c3277a1a7490c8313284a01d47ac892686272acc59f8b8326962dfa0e1c09f12a905768d186f70f7103de2778b8a81e7070c7da878f017203cc9d4821d26b503ce29e85b903861de417a83e11fe1027e1b982ff0c0a181c2fc85d30a424fa4222809f097a433c831849b10520c9430a8ba10f761ee43be875302ba4eec25780f7238203cc03a90492809057649884e51251027e1b9844505fe181c9d9815d0ba60bf439d83451fd60c6c12682c10b0e119404f8313082e31cc74583ff06a224a2232c855259a3b5a222c3730ba614849f489af0cae248c4d7893d1342272c66189d28397507c0e5441b84e21642079c47b08fe12245e480f30859106627289668627048c8818829082e2e843dd87bd0ed61cbc9cd83131271105e43a84e50b310f5e8e09062877729441e343b98b423df490891f086b716f41f1843908450d5e2cf81ee812f0fa4195814d03f20d343d987a728a61c842f48096858f129c1dc845315024292128ce231bda05c477c424f8c8a2292113c58313a9033e06788c4817b38d405e8df083bf3f6c89180651a8d06ee26e8966827722343fc88070fa21f642a387fe81ef4184a11891c807300e41cc8997010a03dc4a5834d123224cc5fc87110e36380c89b40f581ee03d415f8c4681ef03dc4de8039010a265c1cc80f512660d4c08c81bb027600e404280f50a9a237c07b89bd01c60abc0b5c2c123fd04ee07a813a81ef03d407b89610277489c62340f7934a03d401c8085037e0f944dc89970732141c04290bf1c9e1f0c7ec91e502d604ea01cc0f5188e18a401c88bf01ee26f41ad866b0b6226cc4db88df056a47844dc40f7988e03d47d9922704920b243148645007226944ba88bf01ea26dc69385bd01ee11840b18e031bf103de07a8357014a43d43a1874b0e361aac88c901d129619b446f403981ea00e401890c30f6a)))) (q (q (q (ReplayFast.packedGroup 6 0xf541ee90b686870d0c26e89488687252c00e8fb926150bb61a9811908ea17d4176401d803a0c7a18ec487096a06cc72590f11b0500764a9831d06f618cc4a285fb129a12cc335866f0b620c944a8801d11a50c7e7dc8954863b3f944a3431781e243c4096812b08fa009403483aa85ff4f1c22984bb0c8a0be6a2d811285d32e5c5a18b89141e2c24179861b186a103216fc92115ce254a12cc2590865072e00291508223412408841c9988e072c0e442c5800a132a02ac0551e1d097e12f82ab12b505ae2b7816a8557263c4c989130c360aac4c38693181e3f1c4c285f9064a262429d854711b20cec4a2930d01c64ef47f280331306101c49642ab9226263c15580e30b7e0acc16242ab931e244c32d85d50556057c25b8bdd081e25bc4c283e10b7a13c416282ad125a10f42de85d50dee1cac3a293c1084600240518375222d0b16496925513110aae4c7891311b2151c4c4425f92b60804155898f04be244a15dc8511311097e30d862f0b76097c00592128557263c15a88d904bf16bc117833b13120fec892423d92424cb45a842398c5e0d3c19382cd242a1e847be4151869a054207fc615076e0ba2067c4bb019e264c4c784af01fe251411c8fe5125a1a4c60a899084732634055930d1225053e2dc832b22e503fe25d80cf132612bc98c80ab131a263c2c880f70b4e264486b87a8819f12ec1fd898f095e263498789888143231401988c901421ecc7a48009019e232a019c8c50012232c457803301fe22aa019c8af0012232c2d888c5118e00cca198f5b11721804a0485ed246e22cc073c34727b500ce00488cb0c5e22bc19d88b3084a17b401988b8819f4d9c45840a18cc2230411c905e8013028400482388143231c00488c9115e188405080091192514c46240a1915e002446486210f721d4c46688b0806b471c05088bb1f6622dc01a88bf09e222f201acfb30c8a00d422990c31fde12ec2bc839c8143231486188c30012232445e8503116e174c46388b10c2a3f4412f84e511560aec459403591720284004c8c50012039c2d888ab118200d432188c71162230c30b8fd0806b002415588a51171002600488b9117e231c06784b51176092432284af006a12a42bc8fec819f053c32180cf1185053e06788c30a420d1c46388af0b4e1ea43d1876b0e36053c35688b50bc2168415985db024615cc8888c4b1165053e45f800911720bcc06888bb000222f42778ef0819f002445c88bf118e033c2d387a90ed61e2445a80d111762cf445e844d116622bc32b814e81cf47a415588b8819f22ac45788c70a8e230201ac0e7117a00d446388bd02460acc22988bb000212d42778eb105822cf406740e7917a195c4638605088e4444458823d116618d41678453117612d407388c0857712f445a42ab8556028605088c8855719d4138845f118e22c407b88c3052e08f47fe82de8143138c45e4017802e028214ac017079908de00b83168453005c11b40d9802e0362059c0170165086e00b84ea83e7005c2a941c5802e07ca0b3c0172579057e00b889880f7005c44a4029802e00a2036c01700d9015e6ba8cb51c3101562958e3080a73d5c49e405184564c4425b83f50529011625a8eb080873d048f78f32806718a401940198656185415983bc802f014c028815f1016010c0de81c5002e0064022869305750116021805100a607140af880b008a01260028530808b1fb40298051008607140af880b0fde012402280570a6213843f18fab008f4c8c2664017802e010c0288053037a011c1ba836f0575011e0298051008607140af880b0246011c34988070ffe204c31b87f8808f057c40592871f8e011c3f740438fba005c1a387ff100e015409182970ff64eb40214055900e1ffc00b834700f6010e40988510ff1006600b815f1016014c028805500ae0dcc1b7833b1026048c3e887d527f6201a00bc04300a6014400c801705f206f40b39204808f1f8c27087ec8087086c3e782f900a601440e282ff1026011c3f780430bae1f9428482290ffd010e10d87cf0fde0be40298051038a0bfc409812306b2012402180550ffe0b141598e9b0a120aaa17fc15f10164eb40e387fb100e048c3ee82970ffd0be610d8ab10f9d08a640385bb00a2015c02980550faa186c063421b808601140b4822904361e5a155c42d0fc9057e3ee815f10261ffc9b387c30d4e468c3ec422980a601440de421b82d241920afc7ff100e4eb43fd815f02460a5c3ee415f900e18549d687fb25aa1f442dc804700861754115941905560ab41b8917306561f8203dc047008617548c58019002e010c022821b02be01ec3e7421b80a60144021804500aa015c68281a6831716f4a134113a38211f41ea84a481ef1a4c86140d798b61b4c96240b1a2463f6c1069120813712d4277844d06d630d4420401181ae0cf404d802b0b5e02c40808011123e240c47282cb03fe26fa06bc09b00564c4c2e980b10202035c9e393e902260c7c47240d78056026c98980d7099202c41e989cd204203dc77f92d905823a3c2cc84ef03a103de04d802b0ba616bc0588f5b0bf20b0c0c540d78d263f1a04dc02b0436035c19280f70d26026a07bc0b10436035c16082ff04520be4290837320fa27345c38b8f096a03dc74286d11d610be608080b1043608a417c8373063a0c7e5f68950863b) (ReplayFast.packedGroup 6 0x24ac113891105e608a41b8812327361bdc3c74229867619d45e593db02da181c76583c306a206fc9de80e2844f07cc11488d7165e1e3c3a9892b285a25da02cd48912fe089c4a1892b0a7e4e2c02c88d6845352244bf85bb13020dfc32185bf045211840b68226845324aca44897f0b7626044a1853f2716235c02c822792ea13744b9422589de25ca10fcf4902c907ce0f984392911079e0f391a283e710e44be843912fe24440f982158c5e05943e287531ef907ce21c83f9086e05b44c0821500b207cc29f42159222235c2a3897683cf1ecc3538f49043d059610f871b26ce079c493816502464a0448541658b764d9c0f38927069e3eec0b2841f044a24ac0e28214844b4d9c0f38927069e08920f3c1c126ce234410f86a71fb2079c495893122660fa4284890b0bde13648d1814b24f224f20f3c22902464d9c0e088d1043e1a9c2dd81e7083e0d1c9e59499121608dc8d1849883cf08a4091936703ce16ec0e28226845311c49ec422781424d8449842259fd224c210fc21f26ce109c91b893a843f087c2dd821581424d8410a421fa6ce16ec10a8339125e4d9c10a877908e24f6489981231256071405c85d7126e15442164215a6ce24c2107c3551275079e497940d126107062d182b50c461e2c7a49367038224ea0e3c039137507062d182b50c5e094c1aa85a3056a18bc311878f0ea63df4485416d8d26177418a416b8b72484a055c99d0013071c004899d02da268c497852500b20852004c16d134626744cb892f042a079c0b58997133a05b44d18947125e0d242928971087a00240e092270d060bcc7654009932e26744b8843d02da268c4a3892f042a079c29283490baa16c4314865d09fa0bcc055800906ea3b2a0b5c65d096e05aa0ffc61b069e4cda0ecc1d9133907ce336838504f107ae2e984bc83cf048c0ecc99f122a0acc2df892f24aa26620e3c1bb133d07060b58996835f07044d081af11b6267c3498371204a24544cd829b125d07060d788db056a168c4cf85ab0c2a1eec3b593a9133607044d18643277a02842be892e83830cdc3f4892e835f267c0d781bb934224548d187b90dee24ba0d7c99f067650cc4978983035e268c13883710d1506be1aa8851133105ae4ae815b89ba26520a8c615066a417c0b987b907421c243a9847d1efa04142f8413b88a60b1c8248112826b1ac43d08b7681a71c9c0a840bf86923f9a059c5070f0902ae0b481bf05e6035c049c09304b50256002845f002a18a432d8d41017e294409a93130b5e09dc60783252292025405980ab094620ec01980bf02b645240d880051b4a3d2c18389a2812b117c00a8d41017e04d431485af181e0fe452880050a32196c1c1813f0dbe037c0de809508660374280815b01a504d622f801514a218a4002865b026a0e0c09f810d07ee037a09ac45f002a03d60028a51045902fe31480051f9e429482486df058e129c04a83d481572cf41828226812743c42bc91c080b706bc0d480dd017d005600f80a3002a187c02d83732866274412682b3058223ac49283332575016e3398015802a26ac4e88373045224e419d88e5123e273430d863500b615fc9f489bf0126267202dc9cd123e18a419d88e50cb647a401c805b138e2ebc4df405b8b9a3dec18880d5027606ea00ac33b002a0dcc1b7892511d624fc12682cb03fe271200ac0ab002a03d49b28607293208a419d86290cb600442ea81c722760bcc001866908fe07cc0868383086e157c02d40f586764dd41134015849a0cec17182c1002a004407a4015845218a48ff813500720054001847f025241248de923b027e353a00ac93f002a260209ac69301eb0bcc6ca893e81570cec47588d10156093416082e304ad02ae19d801111ae071c9e382f301ea000c0d2843d1dd1028e00f80ab064a0cec0b581d906de079c46e88cf11a207041aa863b26ce0ab43e387c51f4e1d1c38988d7208614240f481350542028c942835b052a15820f3c16b03b252641b7822906760ad40f3922723fe15842af810d20060b1401c84411ddd079e0b581d906de08a419d83250cea1a6c15a85bb0cea18a4002847b044e0e8461587e9126907660b5833b049a0c9417181c103b21fa448541d98cea4fec11341c18b762e74468416b93560cec472891f0caa24e41aa816b12060dbc1798c311bc6135c26a87710f8a1af44e640ab82d2187c0558365003e240c7a193130c520704a198e550b360b040f382c903b22bf453a8b63055e2d920ecc5c90caa18ec33c87c70f8a1f2c389872f05de07645488a6d105e29ec470904322560f9429d880303d61dcc227844d08a209f4112838d0d421b5492141d98cf21f1c2e4821f02d62c8c5968b0d0a7607620b5c63b0f4902ae30f812306b2187c00f931328660b8c2b084710561007e4c6801f01560cec33a85b126a649e430093db06e60aac10740ab9312007c11e816b0b620cec9a992790c024f6c107836f0156264c31b898e841f08bc7c89333041d08f613a801f803e26220b5c3f904bd007e11e89930726261c349816b23720dc43b2913b204a17e4179855d181e007c57b8c8912b60ebc2008eda82d71a4c0b543938726097a1cec3ed09a108f62dd859d130a08f43178617242608f430b82ad0ade0ad488a850d0a12276c7d38a7e847b08f4543436b8c32186c30b8b1686bb)) (q (ReplayFast.packedGroup 6 0x173429093bd05860d1c09188a11219042e0588001122a12d4085819f85e63bc2085c0b1122a13bc48b40d19216248448b80d10142042c486835f059e02c448a8119089a141c0cf410b923e19d40e340d1923e46e4861890b0246247414b89208163247c06890c3123a1ed42db857f1fca048c15980b112463ea44898921123618c423440b1923e03447f281230162245c48886750b3e07bc0e3890c81a3191433a80d100720a0c08882711246247c48980cf08fa246c1d08223046e05ca068c5190d3a247c058801d121e245c28c84db01a2244a058c10b122e02c448784e51245042e058890f122e3ecc26e828281633ecc058891f0d260a0c068810a8163245c5d58347124600ac05080b1121a053409c88cf0662246a058cbab07da00ac058891d124607ac98c873b068a0744160812312164ccc0f68768846f21a4486422d89be00e2113c92309be245a0e3c925038e430c48e41c7924a242c0e38ffd0245088e11189210246089c3c7875304a5089e2ce8ba684471674492892106e208d42ea890b285a1ea43be876b044624742a78af32751088e49283710a4104de1598136843f25ac00e89ce842f156c992855884234a1c04a82be81eb03d40df41f3858247fc0e8c12305c60a420e7cc0b2692261204bc50b012d03be07781d0838f0d441444171822a0c1a0adc63b02b5036e0b880da8377197420941af8cbe0e5a04fc379013d06661b586268163448c7ed820d078202c42e78435053e07d4323845b00c249d20adc36104d505061088140827316cc32e91c31dae00ac2554037872a00da044c0dd033204e203bc0770111049e0d980388227268426f899481cb19147f740e388a6044a06dc0c907a102ce1798c2c81173b3c0c68cea807301644a5808b0246246416681c70c4200e452389b70b3e0d2c1da408b80b200e45238919129626dc0e3808b0166284c3d98f65069a356c89b408b838e246431080590072291c4a5808b137902ce45f93c70731022e91e893280b324cc4db8039038e26e430a869d123251148d181e702461ee44de875306e21bcc81289b4807f16f430a859f0bb61e3c3c687530d4e23348d1890a803b016400e8019011600fc272909d1359022e4eb89af13a618bc89987c70ed621844e1403f8032275430a80590b424dc48f8401987f2006400e803e8077099408c8511076e102a00cc03b08be007402c81f30032022c4e9863101660ecc1db89a1019e145a045c08b02d207cc02c801d0076006422f83f901c6036c4cf8645019e114c17c40db87c6144431e83b701b5038e2d08631016647c41d983b70f1e1d4c14984af0a2e06ea045c0a103e6016400e803b0032152c045812302aa1684807878d0d4e0acc2de91a3124218c430a9212811707cc02c801d007600641f183f9277a4f1c316808b01560edc059c5a108ae1d548f8408ba78e06bc04589d3061626ba045c0ff1051006600c808b139613944d4408b8c861734290911105860d1c09180a1014a0f8c2de82b3201e1e2c37d8741050e42cc210401987c60fe418f801901c617540458643277a0bfc05080ab0a2209b438a87590ec61eec059812706560392093c9d305da24f2072cf551359022e4e489cb183624da00cc5bd0116272400c89ca811714841a382b3044619641f185bd0b4229a4083878d0e3e0bd429d832f0be5013e33a8442807700741fc9062803b01640f98661003a022c02780e5038e049c30b84e7145a1e3c3a9803b042d04ee9e380e2807718a4027805903e6007404581270b7a1db41d0865b02761914852803b110504ee00e808b03e6013c330805901ca071c09387d302b5049e07289a70cc213740e340e58d264a1c0e78b310d264a1c00f8945024e089c893404f811600740278693135a4a1c270898e8117007402c81f301ca2754045898f28661602045c9c10a76275432a83e30b7a16841d1813b0806022c0e0816511ce1f1c2d8876b0ee6177c10e93b68277087c39f40e5803a01640f9822d027616f4072862902ca1f1c99c81ce81cb08dc072935303820d3c8f188e081cb18a4072413b82da4a1c09d422d80b2007433081c71632139c2de899313121c94009401d803a18a4116898f09c226b2116c01d0c5201640e782278c522184598878f0ea650b449641cf931213844d341278cb20f8c2de85a11662049c11088d882772714598899281cb0d3c8f189890bda246a00ec66100b216f40f9801d038e08b4113800301ca073c12284e709ba04ec05584b5051d04ee1fc813b1309073e33086b7038d03962de8227000619840e3823f056a02a491d80e5039d089e11e869b0cd616c44e288eb0eda0ad41d08226847b19d40e081650d361f1c99c823c845b0074027c661009e071a00ec05903e60074116816d0cd616c44e088e71242411c49d422d8b7a1684126401d80b216f40f985a1003a08b4126d1cd02c908f633585b111c108b61f185bd0b4205b433585b1047a19649c582210459007602c823702da19ac2d8824d12ae234c00e9200849b05b433585b1049a3454900878f0ea6095c7fe89c484af151c129d42d1215093633585b1047b233c4688635077108de0e081650f8e1dac430894d048a2382116c127126908a60a58014844f0fe4649907f1d5d085646e81c1136101664be8059130208544884059a91225fc0f985a100b2) (ReplayFast.packedGroup 6 0x27340bc8939023e2fd45fd91f317e5047e08f89c682f32cdc30a864d0f461a9c82f8b2c823f14f408f8657089a213208fcc0b23e6300a088c1111ec240142b1411187be14ca047c08f022206440be8cc6822333940bc8e1081c707844b34099897646dc831408385820da42cc828501de141c6f48cf302fe369203cc6170c6a50ea030c371068e1a4c33a812300c21154138898d00cb4144085406186e6018422f80650a6501de2bc80e280cb028434984af019e00044ce89cd1272273c4d5861527761eac429406186e60dc434283470d2619d496190df00c2401c7e9806506d20284091810b03a2073403b837d135624c40ae89ac80ef41444bd406586e20dcc7e992c321be0c3c40880792642078c08581d1041100f6091803d06fa0acc0e7406186e61a14349806500c206f406e811e80c301943428693023e0dc4030806506e6294434980bb00ee418a032c37106e60194528852f0d0a1a4c7f6847d03a6018408892650176425c041909301320f52088c11108f9074e1b8837300ca14bc23e8a510d0a06f406e8111a0d20bda032d2c314a21a0c3428111027e04340de802301ba01940fa9395142d038e0718316839b048c0b4865d043e25fc2d980c3135e0bcc1be41cb839614c2001c00311b1012e279804a838713dc11241af8d263eca0d5c2bb13190616193810a82e70d5449c416f830a0d542134151824612741a8893e828b0a8409bc0b7024502f60b780bc8207476c84f40c58af2438204ac095037d026621985e5040d01e611780290642181c02f80e1037a051c961865f0c0212847a192791fda079499a85b320c500de184803c8053017c0708029032e08bc04c87ae8053017c070822f0cbe453c27487af07520e9409180b7219e183c300805f229e2044014946b08fd00a602f914f0cbe13a4070822f0f5e0ea403c8e65219e0b5c09192210052086c1d2860106da00dc2e680c525fa0ff42c840c5a476464201bc6070c02038401b91a9028a0f2c0658ecf047633ca01bc0e1062a14bc97e83cb006e10b401e825506b2419a04cd2c326d9017e137822f026e181c190831b00be06bc34a80c5042615742b291210c8e02640cb8a50818b017c0d780c5020504de1378c1f018a3e74a1f855d00be06bc081c6951df5026629a8098818b2b9486f805f15ca06bc34a906b0a6a021c02c405f845e074c60f823f018a0dcc02f85f90c0e181432286830c860c84081813715ca437a09bcfeb06c606fc2988a51037e051c0008d6b099a0f2457b941b08ee0c241b34103845e017c60f80c50c0e0c8432290af0d060dcc7f5810315ca2f9c8358535010e11bc45f405f983e0314117826f026e0c841b9805f1eda019c99983d880bf307c34481af018a08bc34e837304de10fc0e9813706422bdc7f5918f00be14bc1b18a51258610c42b29395078a11640508123044e00744b189290386259202fcc1f018a08bc137813706420dcc7f580a1266607949118063212e017a09bc37306320b5c8c881cd00ce049496180d7014103169c090ce80ab015428e851f1c59022e02b852b197101ee03d8bbb09de2eca03dc4f709e22fa201fc08b1b35002e06281ab0141000e472800b007201ec46b85bd087a238400183a10eda239a001c8d70072000c474803f11cd000e01c823d11d618a4989800311ce42943e988da80f7002c11188e100f608b4474407b847a23ac00880a10ba60fb400580390482197411186290b5e4c4c0df80d50006239c0d9807b11a6058c097c14d1ba101ee03d84d108f6048c1d08136801708f44758bd911d204bc00588d7077e239c1d088e1262e05cc39b83250f1e08cc5d393a08017093446d823d11d610541208223001621cc3218150849f1d940f94151847a23ac126800102a1002e00588e111ce185c8e3869311d203fc47186430b9a14849de82c3068e048c469823326a1093611e88eb08be19140678151914a238447488e702a2042a120c23d11d6088c126803904822382126c4f509e2028414588d6848308f447582230482235c28585030142236c9e3824f024623a4468934b11cd090611e88eb0446117c00891c30142141c46d80e5019e0224299423d844608f428685090a0a028446b88db25b2442409188d10b96238a11ec8e1047a185c473423d91ca44544734237838226fa113c93912f6267485492e7023247744e3422391ba26ac4d6810b0a8e269a0f5c5571355071e00880a0807f235c21e803e82172484068c9170162249431780d1122244cc3e28753121650b448d40e789ba00e2068c0b1124a247c068890d0216248c0e088cf0b6208bc19d82451236248430080e72249042e48f80b1124a16ec48b859f038e1394487891b0216245431c8505281a43143e381eb074240044678241124107ae0588925123e245c0858915281a1f1c81b81c725a6246a085c10b0072245c27189130cc202c434a90ba838f1854490410b81a2243428c8227123e02c449281c104ea233a068c58d0163248448f80b1122a071c05080d10a0e245a068c0d102160a0c49181eb122e13944878139077e246c39d826683d7007448780d102160a0c4918615122216f48ba88cf0b6602c448a80ff123a173432181c7014200e4000865d122e025c486853322220bcc28794170245071e068810b0506248c05889150056244407f891d0c86))) (q (q (ReplayFast.packedGroup 6 0x704016807527f6048a03ac62f15fa2a9c3b393d8805b070403a82f300d208fc317865b046a174449c802d0bf21804314866528820c6c19080d506de052c1f0801f00ee27dc59193630a1a112c3af40778c5e195419982cb1cb2118c0ed87c51492300c286939680eb14ec0598333165900b60e0806925fa00b400f896709c226aa016c1c100d224e497e800b000a3d6c2c3857f0caa01d403b8ea108f6429418d844706de00b489887c50d7a247a03bc3d506ba07c42ad40758c0e191c18d836f005a4f32034c1c1001601f2033c1270141018e4d68327069a00e40d983890e561bdc4984061a05a19ea02ec405131d009634a800b0d39008e095812d00ce009401181f5042d016e6cd8e1902ee3b3a027c35505cd00f61b691af0a6900de07791fe80171a4c027800b139e273460d89388017013c01e805d18361a4c005803700b60bcc43483411d8a058c6f0937714810176349800b006e013c01e805b0216018c193861b059a01842cf8ba10f7601743dc4061859a186c193806314060d345af814d226e1c7c38e805da06e1c24170810500b9016e02d8931183626ba02dc02b00b624f4495859f03de048c1ba93c70a4202ac07f893680b70d2460d805b024601e44e1405b805625fc1ba93c7277a148405585f9061a01844e5403d806e013c005869313a6016c015897d12760d244d6803d02460dd49e393bd0a4202ac2fc830d139201862818f0880b71a4c02789d30656016c30994530f663d944d6832b12760d24879814d0141016e0058037009e018c32e8069012626b449d899f0142053403b404f80161a4c027808100c2254c4aa823311a60ad40eb894f0c864ef402d812280c3002c4a980370d26002c027808100ea018c30a806101ca15e423e8cb701060e8465540618c2a0bcc65b833f28a61eec3dc87bd206e1d4c3978061285a020a030c9f914de018415a8d99071e05d41c34083941a24d42be88e0810327345ca8b4114ee18549d285aa809f00dc0058693009e2544493806312a618d44aa86150b3e25349a5810302460e8406f93bc809f002c027895280ef0464040404f8016249c005804f12a101d6005930a809f002c349804f0c2a186c584404f806e018c0058693009e01d403b80e50106057458184e515fd020e5c682e90a0e2e2203aca0f13e6281ca2283430245013e01b800b0d2604e40278a0f0462514c3dc8753285a2832027c0630c6a013c5c68b7b0a160ba40728579172611f42ce83a10205013e02787a30d4e468c058404fa85a057458340378cea09c40058945009e00dc33a82710d26197403a893913fa2d4c2cf86150656198c13f87b315523d942ea898506560d3404b814d20222d1486a84e5043a29c40ef895a80eb013c33a86931836115201bc04f01061a4c015867504e2002c01b93c700ea2e145c08b75129e03fc5be4075806e4f1c0418693005619d4138807508aa306c5a28b4d01fe2d2a03ac07508b900de041867504e2002c349808f006e03cc22e4037815a2d345a98037155102b660d8444811f2e0459f85930245020e33a8693001609c42908375011e11540418944811f27345c180ad053a2b42041cc1b169e0a7455440818a0e058c6b64069818a0392031c4bb0001018600080f100bb11f4779893480b7167c15985ab020e1eea02bc5a5137d00f64e6835712f900de159814e801700f40058061006e43648a4836d01f619148ef8322806f002c179803d00c2148429786930cba015c02d805d00c6163c34083230c02183c2548a5107060f2423f803680c73fcc33a869127d61914117808280bb174c0fb843080b73fcc06e80c10176174c04093ea80af148432e881100ae4b442748bab25060b941eb40578a4206c457b8a5100ae0f14253817106122ed45a38a1d161e1f6c5d940578a422eac50c403d80c2002c290852f0d2600ac02b805b03260654179806302464c647f5805d007a3d1c1a282630971018e29782f300c61a4c01580e508fa42c401e405d8baa1efa02dc00b1fe6015c03085210a5e1a4c9d981231fda018a02bc00b03721a4c015806100ae3fcc824805d00b5015e408800a807b05c418489708017002c030805705e61a4c0888169195a047c090816915ee32b407c8521024a3f8435d8069157e0f1404785170079048698c8fe0823f2eac7f0411180160184290805705e61a4c08f827b046a17543df8feb02222d741a2823f1912029c67a411f80c2015c1798693014206b40858115024614840aa81230a42047c4e694451275047e19a811f127224dc15981d6823f1884329863505960d44a228ecf186216a44d584d32215018e33a841a8017015c030800a80af047c030867500ae018c2998121098612ec5d585150d91048629090f10002060c4e6893913d628fc52589f7146e186c32b844d048d018e03080570a42047c349865d0cea06a4031922b2766048c30086070c1e13fc09e847f0835018e299867500c5015e33a80570a66018e13880ce80af0bcc349811f02420184290806300562cac5d483a7231214cc00089390ca2015a031c12100fe148405d92ef00c614cc0fd80011272015c0bc80a102324e140de8da50a0e0ec20dec11920b236942838ae082f32b645fa9059146d047e08f853282e305c46d18da50916367a08fcfeb064a444431680610a424c6434984af0002) (ReplayFast.packedGroup 6 0x18c4a880330026186c9e38123056616fc007894302021654165863506a2484c7ed856d1901003e9e38123082a003c00c8a6a802f005c110801300c64c24024804b278e14841a38c4b06021c7415a86f71559012e17e8033009612d4055404b85e6012c31480630026005c11f80490022001402682a91d6a42ac036814304d1013617e8017047e0cb49f3404b80c6004c17e8017047e4c241968005067a048c9e384c905e6072476140498096005c019801300c608fc008861b009a0ad42d1938b00922d5c7a987a90ed6062c4bc404d80960134318863317e90136025803305fa01347a980aa809b013422f804b002e00cc0098063047e004419682cd02d2186c3d187a10e361c1c39e904505c2046c03d8b59096a3ffc24b8c07076e2eea026c04b0066005c196823f059a196417e861b009a02ac19e86331ea602cc3d191531319013600b80330c360ad42d18547009200bc26d8bd48097005c98480630276004a00bc005002e00e200cc4530c8a00140574017802e50dc0318013000a507c166865905fa186c9868123278e00040558633089204d461993e1184a14ac6204017864e0b3400980630c36001400c85b1002e013431984b51ea61e8c3d087ad0e361c1c387872f2502048c1ba822b05e624e41a4804b208602fc766811503d246a4045404d859a0bf4009806302d2186c05593c702460d2c9239281210a1c74389849e802f16c419382fd0026018c30d865b261a048c9e38375008208ac0558f530f461eb4383872f002e0404189852107da014402680be802f0c9c30d82cd00c60bf4009930d02464f1c0558f530f461c1c17087a10e7a12d431981690386005c226802e8033004400188d500322392025c34905d5005e07e84950692046a009c063000a00e4035862f0c363df43d08f4927b2048c02580130722032c279801724ba24c2009c00500c601ac01c862f1efa1e847a4804b05fa4f6409180130c36031c805939700ea005c495404b82de012c8984017838a005c7d3893713520c94156835509e6018203ac005007201ac30d80cb00ea02ac49384b521f501d6002806300d6172409185c705e600e403a8931125613741c0892880eb1724091836f000a1a6c8eb406b8bba10ba031c005007202840d9806280d307447084063814200140df905309ea00ba02ec3cf07e2386a024c63102d5011e00280668067001401c402f805e25240348005007200cc00289b1008e019c0df9052806700cc4d8804786e6148449889a7135a26a45d787d711ba048c19d8fea8067028400284fb00660cec49889b1132a043c999835305963fac1788123220226a2019c033152a2a244708a9314e64c64548807914b900ce4d389ad0a8e26aa017c9a7135a00bc0028063069600cc1a48005014200e408089ab024625cc9e387d3132900be0178033847226c2017c00500c6028401c89ab261a048c9e383750002265425a8ecd265e3c4a016cef508d6352a007c01d05450016016800f000a3eac2fc9227006601240a3802f0d121a34070901924a248bc1ed8046800b00cc01680f7000a4f2402e81af1ad60bcc00092ab01c501760198049005a03dc2ae800527924934035805c805b003c29840058092003c019800506f600b404091c1223d01ae17984ec80bb263400e895a8093003c29b40338092023c085805d0066273202ec075011e017404b810b001e3f1c7d585af0bda17ec19d81f3073a01f202ec0970126020c024808f00ea003c17994970216066405882dd1cc201ac76e805d0c5e02b2058c2f31a9502b661c82db05ba2dac73087a300d64a6432640978092023c00f8200812701240478093040201d42708093011e042c4a0823912d1024e19280490332023c03a86570676007c2258093021623544b1896903b614ec31790ef1251024e03a804909c2007a047c4290093003c024407d80fa023c46b854712f5023e317844b0cae14248998bc10f8a200c49c4083801e072a040c00f1022084203ec23711c100b60079287057e00b404a407783d626c203ac9b100d3269c4d5893100ee26b2027c56112d900b640880f4801f05b400789cd0b02003c49089cd005a50cc019c6551276059423889ad1382263c16587c508961f32016c00f124227342dd800b0a320c9419d893b02ca2004402847102de0b7c4a989ad05962e743e3815b0302090c415921d073e0ab415c82b70e8e07a40508131024620b410e857b023a3eb495f850512fa10ec211400f805a00cc0349433001e19544df898d135624e429d844b10e100ce007891e805b003c01688e4801f00b4027800f069e00ca007c04f0016003c03485b1069e24d431b912503fe08ac54e404f80d201d49a985fb05e64d4c30986010bfe17e4a1985b10b7649e411793db24660d1c8929237126a1f140278753095e06ac4f88a4d133204cc252407786aa214203ac02d00e901a6333800b00d2003c1a7810b0bda102449640698cce00b40348951048a2392034c667005a01a4122807591a20d540194069924e0d54428894c80672144470402d838201a4016832500ea24e431780d1006626fc17d87051e924d8c4d54075821624e49fd812300ea1c2417d89be80eb0d54317872b0f8a21e47dd82ad1f4e1042016c1c105e605cc03a802d0aba01dc1998ec680ef2cb48ad8b3280eb185c30d8b2c805b)) (q (ReplayFast.packedGroup 6 0x19c2e0405b804a137c4d640258022190c322801d008a009400084b5006e00bc0208f21003d00de32285f9014213ec08c8f411b761a0c0dd8fe1043237ea008c01100d6191401b8a8b010a22fc1178b550c0e01b41a9868306460bcc0df8fe100b501b6008806b137219145aa8643117e0d4ca2c837115ae01b45f7406b80163ff4035406d852e01e45f8406b80d6002c321864505e639cc497812303da266a035c00b0c8643b47b58efa80d3002c950405380a6420c1914037847e191401b837100263f02008c645002100de0098036807707b42e2803a80c7004c29a4061802636a202ec3350215014e11a90cc8057061419a802a806707040194005800a014a02ac0052761014600293f4809b001434e404b800a1a62024c00516bd011600289d2808300144d74033800a23a2015c00512a9009600289ca803f00144bf401d800a273a00dc00513ad00660028340801b00340058530801b001400587b5001a521c04c400d80160dcc0064015a28e14e2009c005004900460028112801f0014015400d800a042c1a0949710d20032002c00500720104007803309b61374001400f80660074007801f128a01144c98985002a260c0028039131a1fac3f3801b014200449e3896f0026048a007c04b0092042c0078015139a00644cf404b8216003c4ea80458216003c0e089cc803b001400e804080270d2c0094041808226b201bc2c1006d006e19484f503f2034a00bc0ed20b6042200ac0150082012c00b4015809a01040228017000a00e401989cd135a239c22685a3056a0144008897d03160fa43c68fd909b613640a580150035014600281bf00ce3842026c0050072121c01980cb038613ec0e3404b841e2752022c00500660a64243855f008a133c7cd805d0071011e0b989d0808b00cc97a401b9e9e254a00bc017003600cc03b401b802e00cc46e801b000a00e424389ab00020ad44d684b5008a3a6200bc01b000a00e42438017237e015200bc005002e121c00d804b008e273401c84ef096a3c42023c005007200cc0008047034a0ad402685271d2d013601980050abe3e6c05a4047800a00e401980451d320ad40234045800a00e4019855f1f3602a200bc0170089012e00280e6808b006c002803909de3c6200dc0050072011426e80330036011e26d800280370114002803909b6001400d86750072011426e81c112ce16bca2383250c7213e433d80470f861c6c026804b061e028a025c57b0382012c4a8404d803619d40028039008a1f2435484dd0382259c2d79447064a011c31c84f90cf61f0c38d91e5029600544a882210097405449c400380062352023c01b0cea001401c84f900ce06fc00b8e4e808b006c01981ea8037006c4d8803311ba001401c804502460abc02383730095011e0028039037e028403384fb008d01161b88044809725245f68930808b0dd44a489310e16028200dc01b008a01044ea4045800a00e427784870cb6012c0268683008a0dd40df80a100ce05342fd892704b61702022c0050072121c01982c103a2011403080011d6201440d284b50362151449d406191ca2fb449c4051800a04a401c4045890e25440228952809b012c0028039006607cc1ba81bf014205344938119063a254a025c005007213bc028404780660132022c0010089006e0238005007213bc030804b06ea001401c84ef00c2121c019812306ee004403184b50582074475886d1237e006c70f40639276254c146897c80c30014028c03306e60dc40df8067009b0b040344047800a00e426d84dd09de25b44c99313009a255c1878015012a011a026c005007213744b684db13264c4c192803311d6113427790d504421c7c7b284850ed61c9c2b889d1271214ac806404b800a06fc0b1804780ce3742019c005007200cc0234049800a00e4023c10b001e01c2019c0330083003c0854033800a00e49c98629048a254c7a780490c52011c4ea8033139a00044cf897d048a254c02581230082001401c843d015206fc8de83751f263c1c85483b71391012e986810a8093011c4ea865b0ba6077c0248259262501260028048808f001401c8675008d00ce085800f000a00e4038810b0066003c0028039008f26b426d944d131d00ce023804b0216003c01982c9278e048c0858953139a0c9c0ee40478096058c002810b001e028401c8047037e26b44a984f5025d012e0198601048900ce002810b001e00cc1248049a72600e2019c0050216003c4d680390066136c4c74033800a00e4085800f135a1a6c26e922712d1007626d8038802f001434d401384420ca432c85bd087a0ad480685a30f1a1e5438d86f527ee1cbc86a8303268e0f8c1f383eb07160b4c168869f1011003e0318013001e00bc1b980050072005c4b9897b006625c40e1801c80674f1c290892b0a52048a017c09f00210076002803909b6004c002806300723d4c3d18fd9089a12d432b8017001e005400f814b23ca15d459e884d002224aa00bc013000a018c01c800f06e60bcc019801d1ea613dc3d18fd9002e00ba019c00500724f1c2908123006613c44d489ab052e24c2019c1231d9e0d4449c843d1dd5007620a8013000a00e4007899d132a076400e84db024625740af80030a8e266200bc3e909b608a48f2400f8066003c05584b5002e25440098001033e13bc4a4400f802e) (ReplayFast.packedGroup 6 0xf001200640008007042a1394027800311d600144e240038382138c0014007800e0062004c0190002006c0198007800e008400482f3003e002c00a8007004200240b482f30cbe08fc13d9499002633dc0538c8b001a005c0088390802f2ca425b82bd0ddd004613d816904aa121c00881b9021a352c1b68da90f221b6436381611ddd0036004800b00260bcc003816904f608fc67b80a7191608bc8a782d504c20a9c150820d1df5002e00a800700420024179800b011200340a880b9002d002e003802100120bcc005801d003f05440098ed2803b0054003802100120bcca0280178722095400980118a6a130426180d904e5002e00a800700420024179822f0cbe065419186010c0e183c1c1800d02a202e41c8825522c23fbc256852f019e48bc236400780120054005800705e602840c78060801708bc00a82f30012002c0508089001a06240be80431b8d0036004800680170284005800d002235146754011832205f4664400d86da1c6486c400b807e06440c78cae80130bcc0059049001a028400894730012035a008c00d0142002c82482f3195a20440098ac4801b002c179801505fa05a40068011032e04fc08680e9002637b467b8073004d004600680150042002c82482f3034e00949058062801b0054010800b05e608fc0d1819d004a004c28c90491bda36a4711853502b2454423b8c8b04064aa2005c34705e60054085802300420dbc0918011033a003c009800b0b7e388c006861b05ce12bc02d40118046005400f82f305fa08fc00b801d034e00a400880131bd9004628c801505e6004c29a8e2300ce0e6c008402985e6004c67b401d82d2066c014801d194633dc657852f01d633c2014cd651a3e37b429780eb1bcd0076014852f0056007436286dd09aa055a015cee91a8603ac6d0402980e6352c076802782a61b84363801d1ddd005e010816905fa00e40258ded1a9633dc076807302a61b8436386bf157a322c013819b237a48ec0b3820b005a005a013ccf71bda069c711852301b63bd483c8ee68047028400f810b068e0bcc00a80010046004c00d800f04a206c48d240238a1a010408b8930803f007c0d18008803f01541798015003e00840cb81a113de008c012c0390096147c711402386de048c00a810b05e608fc28c80131c46352c67b949705ba03240da8e610dca463c8198e73050247fc12e80591915007e0118013003d008e050805505e606fc656814900be013402b401f81420bcc00a8009007a33dc0c68da8802b004c1798ef8801b079c022400ba0a2006a004c30f0cbe12ac029400780265162002c2b500ba417c3dd861d049615cc8ba400180263ff40918013004200240028007001e00040df8086801300e4002c00d000a002c0078007000209ec036801505e6002467b80a5003d0026004834700ca003a006c06d0141001e13d8fb30062008c004800d0142009400383ad004d009601e82f304a1008e01c8031014206fc1798866804300bc028401d830e0332005c00b1eb900460bd81d4801f006401589d113560074116800f02d224e402480050cbe00dc012800b002200a44ce824f12f6008409185b30232173401180a5006900ae00789ab0a1a007449c89bf0056187402e8702801f24e400789d1007625ec050804725b200a2023c01d00ba18ec091804727b1003e050803b00d60074005800f237201b45a48ac901222de201dc0a1002601ac01d806d00310126034898c807701a44c684151356007401d89d10822267419c805d008f1f0c353905f137d00ee00e8049036227344e88047007501b6002911e80d726ac116801c80d34d2400e4067882a1074a308ee680b714d4291803880af388c77c825102f6015a02ccc2f011a37b40378057a51633da029d28b00bd00de005803680a300141b98050801b00340044049897614d2021c07f1fc50046004800b0976004201dc05d22e100de0028f5c806b030c65d402b8b3e015a00cc10b002600640159496805f0dcc004402586e200260058fc100162fac346802f204a01a400480ab12f625440918543138d0086050897b138e267401d81228013002c5f58001204a01a432e80210d1a14d42fc802f0372048c00485950a923ca478c8f15091612342598f0b1b62164485882d8804300840058beb000201a40b48015204a01640128a051fa607f40a2402580162fac000806902d200540b18024805326ac20c801c8023003429a4005800a002c29b802f06e200441878373000a002c7e991ff00520742008c011005e0dcc0028021801600d2008c02f06e619148a48371068e001400580110c86014c0008037023201242838dff008605fc68880dd017600841dd404980922aac8288afa80a724e408c80379ae237040c38cbb01ba3e046d4402f800a002c7fe82f30c8600dc7b78005005e002c3228053036e00f429a81410409016624080bc80a700dc0178fd2806f00bc002800b0c0e01a40298643026e28140fe402f85e60014005802f07de190c1398195024602dc7b5800500163bea017c0050016190c8d38abf1ec2400c77d4025817a452404e400580b2001401286530022190c322805b096a00dc01781c305e6042c04d8ef1135225cc152944a806f004402d84b50c8a06fc050803721e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30492 : (runProg 6 (evenMask 217) (s30492,get4 s30492 0) p30492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h52 h64 h78 h90 h91 h96 h104 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R Z4959 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u46 Z1942 46),(R Z5822 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2934 121),(R (R Z7397 u52 52) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4558 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R Z5144 u120 120),Z1135,Z1135⟩,⟨Z2186,(R Z6830 u28 28),Z2186,Z2186⟩,⟨Z3242,(R (R Z7637 u28 28) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4779 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5330 u90 90),Z1464,Z1464⟩,⟨Z2411,Z7009,Z2411,Z2411⟩,⟨Z3540,(R (R Z7767 u64 64) u111 111),Z3540,Z3540⟩⟩,⟨⟨Z717,(R (R Z4858 u14 14) u78 78),Z717,Z717⟩,⟨(R u32 Z1609 32),(R Z5547 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2738 117),(R Z7200 u52 52),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4112 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z5005,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2000,(R Z6286 u52 52),Z2000,Z2000⟩,⟨(R u57 Z2953 57),(R (R Z7442 u28 28) u52 52),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4682 u114 114) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1176,(R Z5199 u90 90),Z1176,Z1176⟩,⟨Z2224,Z6889,Z2224,Z2224⟩,⟨Z3319,(R Z7661 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z526,(R (R (R (R Z4796 u14 14) u78 78) u90 90) u124 124),Z526,Z526⟩,⟨Z1498,(R (R (R Z5391 u90 90) u109 109) u114 114),Z1498,Z1498⟩,⟨Z2459,(R Z7066 u52 52),Z2459,Z2459⟩,⟨Z3595,(R Z7801 u52 52),Z3595,Z3595⟩⟩,⟨⟨Z743,(R (R Z4874 u14 14) u78 78),Z743,Z743⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨(R u53 Z2756 53),(R (R Z7242 u28 28) u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4266 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R Z5034 u109 109),Z1087,Z1087⟩,⟨Z2044,(R Z6653 u104 104),Z2044,Z2044⟩,⟨(R u57 Z3015 57),(R Z7474 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z332,(R (R (R Z4745 u14 14) u78 78) u114 114),Z332,Z332⟩,⟨(R (R Z1230 u96 96) u120 120),Z5259,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2273,(R Z6929 u111 111),Z2273,Z2273⟩,⟨Z3380,(R (R Z7691 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4814 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5427 u91 91) u120 120),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7120 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3680,(R (R Z7847 u64 64) u111 111),Z3680,Z3680⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1808,Z5737,Z1808,Z1808⟩,⟨(R u53 Z2817 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4382,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z5068,Z1116,Z1116⟩,⟨(R u46 Z2137 46),(R Z6762 u52 52),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3158,(R (R Z7521 u28 28) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1311 u28 28),(R (R Z5288 u109 109) u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u46 Z2353 46),Z6973,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3446,(R Z7713 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4842 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1566,(R Z5492 u91 91),Z1566,Z1566⟩,⟨(R (R Z2716 u114 114) u124 124),Z7173,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3737⟩,⟨⟨Z891,(R Z4921 u90 90),Z891,Z891⟩,⟨Z1871,(R (R Z5783 u120 120) u124 124),Z1871,Z1871⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7343 u28 28),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩,(R (R Z3996 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4042 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z4969,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5830 u109 109),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2941 121),Z7424,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z225,(R Z4578 u124 124),Z225,Z225⟩,⟨Z1151,(R Z5157 u109 109),Z1151,Z1151⟩,⟨Z2193,(R (R Z6837 u28 28) u52 52),Z2193,Z2193⟩,⟨(R Z3258 u111 111),(R (R Z7642 u28 28) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4783 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1473,(R Z5338 u90 90),Z1473,Z1473⟩,⟨Z2415,(R (R Z7024 u104 104) u111 111),Z2415,Z2415⟩,⟨Z3566,(R Z7779 u111 111),Z3566,Z3566⟩⟩,⟨⟨Z721,(R (R (R Z4862 u14 14) u78 78) u114 114),Z721,Z721⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5557,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u117 Z2742 117),Z7220,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4150,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z5010,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2022,(R Z6450 u28 28),Z2022,Z2022⟩,⟨(R u121 Z2978 121),(R Z7450 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z303,(R Z4726 u124 124),Z303,Z303⟩,⟨Z1180,(R Z5212 u91 91),Z1180,Z1180⟩,⟨(R Z2238 u111 111),Z6901,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3337,(R Z7673 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4801 u14 14) u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1502 32),(R (R Z5399 u90 90) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2467 46),(R Z7080 u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3615,(R Z7810 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4878 u14 14) u78 78) u109 109),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1760,(R Z5686 u109 109),Z1760,Z1760⟩,⟨(R u53 Z2761 53),(R (R Z7247 u28 28) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4290 u90 90) u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R (R Z5043 u114 114) u120 120),Z1098,Z1098⟩,⟨(R u57 Z2086 57),(R (R Z6702 u52 52) u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7480 u111 111),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4749 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R Z5264 u120 120),Z1235,Z1235⟩,⟨(R Z2289 u124 124),(R Z6935 u28 28),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3412,(R (R Z7696 u28 28) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1554 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2585,(R (R Z7126 u28 28) u52 52),Z2585,Z2585⟩,Z3686⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,(R Z5761 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2821 53),Z7297,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4418,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1120,(R Z5076 u90 90),Z1120,Z1120⟩,⟨(R u46 Z2147 46),Z6783,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3199,(R Z7577 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z387,(R (R Z4766 u14 14) u78 78),Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z5294 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2360 46),(R Z6981 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3472,(R (R Z7718 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z705,(R (R (R Z4846 u14 14) u78 78) u124 124),Z705,Z705⟩,⟨Z1570,(R (R Z5504 u91 91) u120 120),Z1570,Z1570⟩,⟨(R u53 Z2722 53),Z7179,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3754⟩,⟨⟨Z917,Z4930,Z917,Z917⟩,⟨(R u53 Z1885 53),(R (R Z5792 u109 109) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2917 57),(R (R Z7350 u28 28) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4010 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4047 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4991,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),(R Z5841 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2945 121),(R Z7431 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z251,(R Z4606 u120 120),Z251,Z251⟩,⟨Z1158,(R (R Z5168 u109 109) u120 120),Z1158,Z1158⟩,⟨Z2207,(R Z6861 u52 52),Z2207,Z2207⟩,⟨(R Z3263 u111 111),(R Z7649 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4788 u14 14) u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1478,(R (R Z5365 u90 90) u109 109),Z1478,Z1478⟩,⟨Z2419,(R (R Z7035 u64 64) u111 111),Z2419,Z2419⟩,⟨Z3574,(R Z7788 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z725,(R (R Z4866 u14 14) u78 78),Z725,Z725⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R u117 Z2747 117),(R Z7232 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4174 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z5019,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6497 u28 28),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z3001 57),(R Z7458 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z316,(R (R (R Z4736 u14 14) u78 78) u91 91),Z316,Z316⟩,⟨Z1186,(R Z5221 u91 91),Z1186,Z1186⟩,⟨Z2243,Z6908,Z2243,Z2243⟩,⟨Z3352,(R Z7679 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,(R (R Z5407 u90 90) u114 114),Z1509,Z1509⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),(R Z7107 u28 28),(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨Z3620,(R Z7825 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z758,(R (R (R Z4882 u14 14) u78 78) u109 109),Z758,Z758⟩,⟨(R Z1764 u114 114),(R Z5717 u109 109),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2788 117),(R Z7264 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4322 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,Z5056,Z1104,Z1104⟩,⟨(R u57 Z2102 57),Z6719,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R Z7488 u52 52) u64 64),(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R (R Z3078 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R Z5274 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2294 u124 124),(R Z6943 u111 111),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3420,(R (R Z7703 u28 28) u52 52),Z3420,Z3420⟩⟩,⟨⟨Z619,(R (R (R Z4822 u14 14) u78 78) u120 120),Z619,Z619⟩,⟨(R u32 Z1558 32),(R (R Z5470 u91 91) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2639,(R Z7143 u52 52),Z2639,Z2639⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),(R Z5770 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2845 117),(R Z7304 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4490 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1124,(R Z5092 u91 91),Z1124,Z1124⟩,⟨Z2164,(R Z6791 u52 52),Z2164,Z2164⟩,⟨(R Z3208 u110 110),(R (R Z7586 u28 28) u52 52),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4770 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z5305,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2403,(R Z6987 u28 28),Z2403,Z2403⟩,⟨Z3498,(R (R Z7724 u28 28) u111 111),Z3498,Z3498⟩⟩,⟨⟨Z709,(R (R Z4850 u14 14) u78 78),Z709,Z709⟩,⟨Z1594,Z5525,Z1594,Z1594⟩,⟨(R u53 Z2728 53),(R Z7187 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩,⟨⟨Z950,Z4936,Z950,Z950⟩,⟨(R u117 Z1907 117),(R Z5802 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2922 57),(R Z7369 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4021 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z4997,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z5855 u114 114),Z1984,Z1984⟩,⟨(R u57 Z2949 57),(R Z7435 u28 28),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4638 u109 109) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1164,(R Z5183 u120 120),Z1164,Z1164⟩,⟨Z2215,(R (R Z6873 u64 64) u104 104),Z2215,Z2215⟩,⟨(R (R Z3314 u96 96) u120 120),Z7655,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z512,(R (R (R Z4792 u14 14) u78 78) u90 90),Z512,Z512⟩,⟨Z1485,(R (R Z5378 u90 90) u120 120),Z1485,Z1485⟩,⟨Z2454,(R Z7047 u104 104),Z2454,Z2454⟩,⟨Z3589,(R (R Z7795 u64 64) u111 111),Z3589,Z3589⟩⟩,⟨⟨Z736,(R (R (R Z4870 u14 14) u78 78) u114 114),Z736,Z736⟩,⟨(R u65 Z1698 65),Z5663,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2752 117),(R Z7238 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4214,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z5027,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,(R (R Z6529 u28 28) u64 64),Z2033,Z2033⟩,⟨(R u57 Z3011 57),(R Z7465 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z327,(R (R Z4741 u14 14) u78 78),Z327,Z327⟩,⟨(R u32 Z1202 32),Z5249,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2258,(R Z6915 u52 52),Z2258,Z2258⟩,⟨Z3372,(R (R Z7686 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,(R (R Z5415 u90 90) u124 124),Z1518,Z1518⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z7116 u52 52),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3644,(R (R (R Z7840 u52 52) u104 104) u111 111),Z3644,Z3644⟩⟩,⟨⟨Z791,(R (R (R Z4886 u14 14) u78 78) u124 124),Z791,Z791⟩,⟨Z1787,(R Z5725 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2807 53),(R (R Z7282 u64 64) u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4354 u91 91) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,Z5063,Z1110,Z1110⟩,⟨(R u121 Z2123 121),(R Z6746 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7512 u28 28),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4758 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5281 u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2321,Z6964,Z2321,Z2321⟩,⟨Z3427,(R (R Z7709 u28 28) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4838 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 Z1562 32),(R (R Z5477 u91 91) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2661,(R (R Z7162 u64 64) u104 104),Z2661,Z2661⟩,Z3721⟩,⟨⟨Z873,Z4904,Z873,Z873⟩,⟨(R u68 Z1854 68),(R (R Z5776 u114 114) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2875,(R Z7337 u104 104),Z2875,Z2875⟩,(R (R (R Z3988 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4510,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,Z5131,Z1128,Z1128⟩,⟨Z2178,(R Z6823 u104 104),Z2178,Z2178⟩,⟨(R Z3233 u64 64),(R (R Z7632 u52 52) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4775 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5317 u90 90) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2407,(R Z6998 u111 111),Z2407,Z2407⟩,⟨Z3531,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3531,Z3531⟩⟩,⟨⟨Z713,(R (R Z4854 u14 14) u78 78),Z713,Z713⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5538 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2734 53),Z7193,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3786⟩,⟨⟨(R Z967 u91 91),(R Z4952 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1924,(R (R Z5811 u120 120) u124 124),Z1924,Z1924⟩,⟨(R u121 Z2930 121),(R (R Z7387 u64 64) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4028 u14 14) u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z4964 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1947,(R (R (R Z5824 u109 109) u114 114) u120 120),Z1947,Z1947⟩,⟨(R u121 Z2935 121),(R Z7400 u28 28),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4562,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,Z5150,Z1137,Z1137⟩,⟨(R Z2187 u110 110),(R Z6831 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3244,(R Z7638 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z436,(R (R (R Z4780 u14 14) u78 78) u120 120),Z436,Z436⟩,⟨Z1469,(R (R Z5332 u90 90) u109 109),Z1469,Z1469⟩,⟨Z2412,(R Z7010 u104 104),Z2412,Z2412⟩,⟨Z3543,(R (R Z7768 u52 52) u64 64),Z3543,Z3543⟩⟩,⟨⟨Z718,(R (R Z4859 u14 14) u78 78),Z718,Z718⟩,⟨(R u32 Z1614 32),(R Z5548 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2739 117),(R Z7201 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z5006 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,(R Z6306 u28 28),Z2001,Z2001⟩,⟨(R u57 Z2954 57),(R (R Z7443 u28 28) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z281,(R Z4686 u114 114),Z281,Z281⟩,⟨Z1177,(R (R Z5202 u90 90) u114 114),Z1177,Z1177⟩,⟨Z2225,(R Z6890 u28 28),Z2225,Z2225⟩,⟨Z3323,(R Z7665 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z532,(R (R (R Z4797 u14 14) u78 78) u90 90),Z532,Z532⟩,⟨Z1499,(R (R (R Z5393 u90 90) u109 109) u120 120),Z1499,Z1499⟩,⟨Z2461,(R Z7071 u28 28),Z2461,Z2461⟩,⟨Z3596,(R (R Z7805 u104 104) u111 111),Z3596,Z3596⟩⟩,⟨⟨Z745,(R (R Z4875 u14 14) u78 78),Z745,Z745⟩,⟨Z1729,(R Z5677 u124 124),Z1729,Z1729⟩,⟨(R u53 Z2757 53),(R Z7243 u28 28),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4274 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z5035 u109 109),Z1088,Z1088⟩,⟨Z2052,(R (R Z6666 u52 52) u104 104),Z2052,Z2052⟩,⟨(R u121 Z3036 121),(R (R Z7476 u104 104) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z333,(R (R Z4746 u14 14) u78 78),Z333,Z333⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5260 u109 109),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2275,(R Z6930 u52 52),Z2275,Z2275⟩,⟨Z3382,(R Z7692 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4815 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5429 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7122 u28 28) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3682,(R (R Z7848 u52 52) u64 64),Z3682,Z3682⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4892 u14 14) u78 78) u114 114),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1813,(R (R Z5739 u114 114) u120 120),Z1813,Z1813⟩,⟨(R u53 Z2818 53),(R (R Z7292 u52 52) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4390 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R Z5069 u120 120),Z1117,Z1117⟩,⟨Z2140,(R Z6768 u28 28),Z2140,Z2140⟩,⟨(R Z3180 u64 64),(R Z7529 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4763 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1352,(R (R Z5289 u109 109) u124 124),Z1352,Z1352⟩,⟨(R u46 Z2354 46),(R Z6976 u104 104),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3469,(R (R Z7715 u28 28) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4843 u14 14) u78 78) u114 114),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1567,(R (R (R Z5495 u91 91) u114 114) u120 120),Z1567,Z1567⟩,⟨(R (R Z2717 u120 120) u124 124),Z7176,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3738⟩,⟨⟨(R Z911 u90 90),Z4925,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u53 Z1874 53),(R Z5784 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7344 u28 28),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩,(R (R Z4004 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4044 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z4972,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5833 u109 109) u120 120),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2942 121),Z7425,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z228,Z4582,Z228,Z228⟩,⟨Z1153,Z5158,Z1153,Z1153⟩,⟨Z2194,(R (R Z6838 u28 28) u64 64),Z2194,Z2194⟩,⟨Z3259,Z7643,Z3259,Z3259⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R (R Z4784 u14 14) u78 78) u90 90) u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1474,(R Z5356 u90 90),Z1474,Z1474⟩,⟨Z2416,(R (R Z7025 u52 52) u104 104),Z2416,Z2416⟩,⟨Z3568,(R Z7781 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z722,(R (R Z4863 u14 14) u78 78),Z722,Z722⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5562 u109 109) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2743 117),(R Z7227 u28 28),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4158 u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),Z5011,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6451 u28 28),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R (R Z2998 u90 90) u114 114) u124 124),(R Z7451 u52 52),(R (R (R Z2998 u90 90) u114 114) u124 124),(R (R (R Z2998 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z306,(R (R Z4733 u14 14) u78 78),Z306,Z306⟩,⟨Z1181,(R (R Z5214 u91 91) u109 109),Z1181,Z1181⟩,⟨(R Z2240 u111 111),Z6902,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3339,(R (R Z7675 u104 104) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4802 u14 14) u78 78) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1504 32),(R Z5401 u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2469 46),(R Z7084 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3616,(R (R Z7817 u52 52) u64 64),Z3616,Z3616⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1761 u114 114),Z5691,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2762 53),(R Z7255 u52 52),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4298 u90 90) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,(R Z5047 u120 120),Z1100,Z1100⟩,⟨(R u57 Z2089 57),(R (R Z6705 u64 64) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3074 u28 28) u52 52) u64 64),(R Z7482 u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4750 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R Z5265 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2291 u124 124),Z6937,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3413,(R (R Z7699 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R Z4819 u14 14) u78 78),Z599,Z599⟩,⟨(R u32 Z1555 32),(R Z5464 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2613,(R (R Z7127 u28 28) u64 64),Z2613,Z2613⟩,Z3688⟩,⟨⟨(R u65 Z843 65),(R (R Z4896 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,(R (R Z5764 u109 109) u120 120),Z1817,Z1817⟩,⟨(R u53 Z2822 53),Z7298,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4478,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,(R (R Z5080 u90 90) u109 109),Z1121,Z1121⟩,⟨(R u46 Z2149 46),Z6785,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3205 u110 110),(R Z7578 u28 28),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4767 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),Z5296,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2362 46),(R Z6983 u28 28),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3489,(R (R (R Z7720 u28 28) u104 104) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z706,(R (R Z4847 u14 14) u78 78),Z706,Z706⟩,⟨Z1571,(R (R Z5506 u91 91) u124 124),Z1571,Z1571⟩,⟨(R u53 Z2723 53),(R Z7182 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3756⟩,⟨⟨Z928,(R Z4933 u120 120),Z928,Z928⟩,⟨(R u53 Z1887 53),(R Z5794 u109 109),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2918 57),(R (R Z7351 u28 28) u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4011 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4048 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4993,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5845,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2946,(R Z7432 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R Z254 u14 14),(R Z4610 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1160,(R (R Z5169 u109 109) u124 124),Z1160,Z1160⟩,⟨Z2210,(R Z6862 u64 64),Z2210,Z2210⟩,⟨Z3293,(R Z7650 u52 52),Z3293,Z3293⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4789 u14 14) u78 78) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1479,(R (R Z5369 u90 90) u120 120),Z1479,Z1479⟩,⟨Z2420,(R (R Z7036 u52 52) u64 64),Z2420,Z2420⟩,⟨Z3575,(R Z7789 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z732,(R (R Z4867 u14 14) u78 78),Z732,Z732⟩,⟨(R u1 Z1663 1),(R Z5575 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),(R Z7235 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4178 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5021 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6513 u28 28),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z3002 57),(R Z7459 u52 52),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z317,(R (R Z4737 u14 14) u78 78),Z317,Z317⟩,⟨(R u32 Z1191 32),Z5225,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2245,Z6910,Z2245,Z2245⟩,⟨Z3353,(R Z7680 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1511 32),(R (R Z5408 u90 90) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),Z7109,(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,⟨Z3633,(R (R Z7831 u64 64) u111 111),Z3633,Z3633⟩⟩,⟨⟨(R u32 Z768 32),(R (R (R Z4883 u14 14) u78 78) u114 114),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1765,(R Z5721 u120 120),Z1765,Z1765⟩,⟨(R u117 Z2789 117),(R Z7276 u52 52),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4330 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R Z5057 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R Z6725 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7501 u28 28),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4754 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),Z5275,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2296 46),(R Z6944 u52 52),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3422,(R (R Z7704 u28 28) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4823 u14 14) u78 78) u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1559 32),(R Z5471 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2645,(R Z7150 u52 52),Z2645,Z2645⟩,Z3696⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),Z5772,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2846 117),(R Z7305 u52 52),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z3982 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4498 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R (R Z5094 u91 91) u109 109),Z1125,Z1125⟩,⟨Z2166,Z6819,Z2166,Z2166⟩,⟨(R Z3209 u110 110),(R (R Z7587 u28 28) u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4772 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R Z5308 u120 120),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2404,(R (R Z6989 u28 28) u111 111),Z2404,Z2404⟩,⟨Z3505,(R (R Z7725 u28 28) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z710,(R (R (R Z4851 u14 14) u78 78) u109 109),Z710,Z710⟩,⟨Z1595,(R Z5528 u120 120),Z1595,Z1595⟩,⟨(R u53 Z2729 53),Z7190,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩,⟨⟨Z956,(R Z4938 u90 90),Z956,Z956⟩,⟨(R u117 Z1909 117),(R (R Z5803 u114 114) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2927 57),(R Z7376 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4022 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4100 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R Z4999 u124 124),Z1018,Z1018⟩,⟨Z1986,(R Z5864 u120 120),Z1986,Z1986⟩,⟨(R u57 Z2950 57),(R (R Z7438 u28 28) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4650 u114 114),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,(R Z5188 u120 120),Z1165,Z1165⟩,⟨Z2217,(R (R Z6882 u64 64) u111 111),Z2217,Z2217⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7657 u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z514,(R (R (R (R Z4793 u14 14) u78 78) u90 90) u114 114),Z514,Z514⟩,⟨Z1495,(R (R Z5379 u90 90) u124 124),Z1495,Z1495⟩,⟨(R u46 Z2455 46),(R Z7051 u52 52),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3591,(R (R Z7796 u52 52) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z737,(R (R Z4871 u14 14) u78 78),Z737,Z737⟩,⟨(R u65 Z1700 65),(R Z5664 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2753,(R Z7239 u28 28),Z2753,Z2753⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4238 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z5028,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2036,(R (R Z6531 u28 28) u64 64),Z2036,Z2036⟩,⟨(R u57 Z3012 57),(R Z7466 u52 52),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z328,(R (R Z4742 u14 14) u78 78),Z328,Z328⟩,⟨Z1209,Z5251,Z1209,Z1209⟩,⟨Z2269,(R Z6916 u64 64),Z2269,Z2269⟩,⟨Z3373,(R (R Z7687 u52 52) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1535,(R (R Z5416 u90 90) u124 124),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3645,(R (R (R Z7841 u64 64) u104 104) u111 111),Z3645,Z3645⟩⟩,⟨⟨Z793,(R (R Z4887 u14 14) u78 78),Z793,Z793⟩,⟨Z1802,(R (R Z5728 u109 109) u120 120),Z1802,Z1802⟩,⟨(R u53 Z2808 53),(R Z7284 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4358 u91 91) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,Z5064,Z1113,Z1113⟩,⟨(R u121 Z2125 121),Z6749,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7514 u28 28),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4759 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1294,(R Z5282 u124 124),Z1294,Z1294⟩,⟨(R u46 Z2349 46),(R Z6969 u52 52),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3441,(R (R Z7710 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z637,(R (R Z4839 u14 14) u78 78),Z637,Z637⟩,⟨(R u32 Z1563 32),(R Z5479 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2665,(R Z7165 u52 52),Z2665,Z2665⟩,Z3722⟩,⟨⟨Z882,Z4911,Z882,Z882⟩,⟨(R u68 Z1859 68),(R Z5777 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7340 u111 111),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,(R (R (R Z3990 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4532 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R Z5134 u120 120),Z1129,Z1129⟩,⟨(R Z2183 u110 110),(R Z6827 u52 52),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3234 u64 64),(R Z7633 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z5319 u90 90) u91 91) u109 109),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2408,(R Z6999 u52 52),Z2408,Z2408⟩,⟨Z3536,(R (R (R Z7732 u28 28) u52 52) u64 64),Z3536,Z3536⟩⟩,⟨⟨Z714,(R (R (R Z4855 u14 14) u78 78) u120 120),Z714,Z714⟩,⟨(R (R Z1602 u91 91) u96 96),Z5540,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2735 53),Z7194,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3787⟩,⟨⟨(R Z968 u91 91),(R Z4954 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u46 Z1935 46),(R Z5812 u120 120),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2931 121),(R Z7389 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4032 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z4965 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1957,(R (R Z5827 u109 109) u114 114),Z1957,Z1957⟩,⟨(R u121 Z2937 121),(R Z7412 u28 28),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4566 u114 114),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R Z5153 u120 120),Z1146,Z1146⟩,⟨(R Z2188 u110 110),(R (R Z6833 u28 28) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3246,(R (R Z7640 u28 28) u111 111),Z3246,Z3246⟩⟩,⟨⟨Z440,(R (R (R Z4781 u14 14) u78 78) u124 124),Z440,Z440⟩,⟨Z1470,(R Z5333 u90 90),Z1470,Z1470⟩,⟨Z2413,(R Z7013 u111 111),Z2413,Z2413⟩,⟨Z3563,(R Z7770 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z719,(R (R (R Z4860 u14 14) u78 78) u109 109),Z719,Z719⟩,⟨(R u32 Z1620 32),Z5549,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2740 117),(R Z7204 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4126 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1039 53),Z5007,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2003,Z6329,Z2003,Z2003⟩,⟨(R u57 Z2955 57),Z7446,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z301,(R Z4714 u120 120),Z301,Z301⟩,⟨Z1178,(R Z5203 u90 90),Z1178,Z1178⟩,⟨(R Z2236 u111 111),(R Z6895 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3325,(R Z7667 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4798 u14 14) u78 78) u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1500,(R (R Z5395 u90 90) u109 109),Z1500,Z1500⟩,⟨Z2463,(R Z7076 u104 104),Z2463,Z2463⟩,⟨Z3613,(R (R Z7806 u52 52) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z748,(R (R (R Z4876 u14 14) u78 78) u109 109),Z748,Z748⟩,⟨Z1734,(R Z5680 u109 109),Z1734,Z1734⟩,⟨(R u53 Z2758 53),(R (R Z7245 u28 28) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4278 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R Z5036 u114 114),Z1090,Z1090⟩,⟨Z2053,(R Z6677 u111 111),Z2053,Z2053⟩,⟨(R u121 Z3037 121),(R (R Z7477 u52 52) u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z334,(R (R (R Z4747 u14 14) u78 78) u120 120),Z334,Z334⟩,⟨(R (R Z1233 u96 96) u120 120),Z5261,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2279,(R Z6931 u64 64),Z2279,Z2279⟩,⟨Z3384,(R (R Z7694 u28 28) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4816 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5454 u91 91),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R Z2581 u52 52),(R Z7123 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3683,(R (R (R Z7852 u52 52) u64 64) u111 111),Z3683,Z3683⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4893 u14 14) u78 78) u114 114),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1814,(R Z5748 u120 120),Z1814,Z1814⟩,⟨(R u53 Z2819 53),Z7295,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4406 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R Z5070 u124 124),Z1118,Z1118⟩,⟨(R u46 Z2143 46),Z6781,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3195,Z7568,Z3195,Z3195⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1353,(R Z5290 u109 109),Z1353,Z1353⟩,⟨(R u46 Z2356 46),(R Z6979 u111 111),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3470,(R (R Z7716 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4844 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1568,(R (R Z5497 u91 91) u114 114),Z1568,Z1568⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7177 u28 28),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3739⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4926,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u53 Z1879 53),(R Z5786 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),(R Z7345 u28 28),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4008 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4045 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z4973 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1973 u104 104),(R (R Z5834 u109 109) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2943 121),(R Z7428 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4586,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1154,(R Z5161 u120 120),Z1154,Z1154⟩,⟨Z2196,(R Z6855 u64 64),Z2196,Z2196⟩,⟨(R Z3260 u111 111),Z7645,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4785 u14 14) u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1475,(R (R Z5359 u90 90) u120 120),Z1475,Z1475⟩,⟨Z2417,(R (R Z7026 u64 64) u104 104),Z2417,Z2417⟩,⟨Z3570,(R Z7782 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z723,(R (R (R Z4864 u14 14) u78 78) u120 120),Z723,Z723⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5564 u109 109),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u117 Z2744 117),Z7228,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4166 u114 114),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5017 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6493 u28 28),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2999,(R Z7455 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z310,(R (R Z4734 u14 14) u78 78),Z310,Z310⟩,⟨Z1182,(R (R Z5218 u91 91) u120 120),Z1182,Z1182⟩,⟨(R Z2241 u111 111),Z6905,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3341,(R (R Z7676 u52 52) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4803 u14 14) u78 78) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1505,(R (R (R Z5404 u90 90) u114 114) u120 120),Z1505,Z1505⟩,⟨Z2472,Z7087,Z2472,Z2472⟩,⟨Z3617,(R (R Z7821 u52 52) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1762 u114 114),(R Z5696 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2763 53),(R Z7262 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4302 u90 90) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1102,(R Z5052 u120 120),Z1102,Z1102⟩,⟨(R u57 Z2095 57),(R (R Z6710 u52 52) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7486 u52 52) u111 111),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4751 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2292 u124 124),Z6938,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3417,(R Z7700 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z615,(R (R (R Z4820 u14 14) u78 78) u114 114),Z615,Z615⟩,⟨(R u32 Z1556 32),(R Z5468 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2634 u52 52),(R Z7135 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5766 u109 109),Z1818,Z1818⟩,⟨(R u117 Z2843 117),Z7299,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4482 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1122,(R (R Z5084 u90 90) u120 120),Z1122,Z1122⟩,⟨Z2151,(R Z6787 u104 104),Z2151,Z2151⟩,⟨Z3206,(R Z7579 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4768 u14 14) u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1366 u28 28),(R Z5301 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2365 46),(R Z6985 u28 28),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3493,(R (R (R Z7721 u28 28) u52 52) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z707,(R (R Z4848 u14 14) u78 78),Z707,Z707⟩,⟨Z1572,(R Z5508 u91 91),Z1572,Z1572⟩,⟨(R u53 Z2725 53),(R Z7185 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩,⟨⟨Z935,(R Z4934 u124 124),Z935,Z935⟩,⟨(R u117 Z1900 117),(R Z5795 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2920 57),(R (R Z7352 u28 28) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4012 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4995,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,(R Z5848 u120 120),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7433 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z264,(R (R Z4626 u109 109) u114 114),Z264,Z264⟩,⟨Z1161,(R Z5171 u109 109),Z1161,Z1161⟩,⟨Z2212,(R (R Z6871 u104 104) u111 111),Z2212,Z2212⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7651 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z493,(R (R (R Z4790 u14 14) u78 78) u90 90),Z493,Z493⟩,⟨Z1481,(R Z5375 u90 90),Z1481,Z1481⟩,⟨Z2421,Z7038,Z2421,Z2421⟩,⟨Z3577,(R Z7790 u64 64),Z3577,Z3577⟩⟩,⟨⟨Z733,(R (R (R Z4868 u14 14) u78 78) u109 109),Z733,Z733⟩,⟨(R u65 Z1689 65),(R Z5582 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2749 117),(R Z7236 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4182,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z5022,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2029 u111 111),(R (R Z6521 u28 28) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z3003 57),(R Z7460 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z322,(R (R Z4739 u14 14) u78 78),Z322,Z322⟩,⟨(R u32 Z1197 32),(R Z5231 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2248,(R Z6911 u104 104),Z2248,Z2248⟩,⟨Z3355,(R Z7681 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1513 32),(R Z5410 u90 90),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7112 u104 104),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3635,(R (R Z7832 u52 52) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4884 u14 14) u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1776,Z5723,Z1776,Z1776⟩,⟨(R (R Z2805 u114 114) u120 120),(R (R Z7280 u104 104) u111 111),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4334 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,Z5059,Z1107,Z1107⟩,⟨(R u121 Z2117 121),Z6734,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7502,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4756 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R Z5277 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2299 46),(R Z6945 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3424,(R (R Z7706 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4824 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1560 32),(R Z5474 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2658,(R Z7156 u52 52),Z2658,Z2658⟩,Z3716⟩,⟨⟨Z859,(R (R (R Z4902 u14 14) u78 78) u124 124),Z859,Z859⟩,⟨(R u68 Z1848 68),(R Z5774 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2847 117),(R Z7306 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z3984 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4502 u124 124),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1126,(R (R Z5098 u91 91) u120 120),Z1126,Z1126⟩,⟨Z2176,Z6820,Z2176,Z2176⟩,⟨Z3211,(R Z7604 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4773 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R Z5310 u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2405,(R (R Z6990 u28 28) u52 52),Z2405,Z2405⟩,⟨Z3528,(R (R Z7726 u28 28) u64 64),Z3528,Z3528⟩⟩,⟨⟨Z711,(R (R Z4852 u14 14) u78 78),Z711,Z711⟩,⟨Z1599,Z5532,Z1599,Z1599⟩,⟨(R u53 Z2731 53),(R Z7191 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3780⟩,⟨⟨(R Z964 u91 91),(R Z4941 u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),(R Z5807 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2928 57),(R (R Z7385 u104 104) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4024 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5003,Z1023,Z1023⟩,⟨Z1995,(R Z6022 u52 52),Z1995,Z1995⟩,⟨(R u57 Z2951 57),(R Z7439 u28 28),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z277,(R Z4662 u124 124),Z277,Z277⟩,⟨Z1169,(R (R Z5193 u90 90) u91 91),Z1169,Z1169⟩,⟨Z2219,(R (R Z6883 u52 52) u64 64),Z2219,Z2219⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7658 u52 52),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z515,(R (R (R Z4794 u14 14) u78 78) u90 90),Z515,Z515⟩,⟨Z1496,(R Z5381 u90 90),Z1496,Z1496⟩,⟨(R u46 Z2456 46),Z7056,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3593,(R Z7797 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z739,(R (R (R Z4872 u14 14) u78 78) u120 120),Z739,Z739⟩,⟨(R u65 Z1703 65),Z5665,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2754 53),(R Z7240 u28 28),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4254 u90 90) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R Z5029 u109 109),Z1070,Z1070⟩,⟨Z2038,(R (R Z6532 u28 28) u64 64),Z2038,Z2038⟩,⟨(R u57 Z3013 57),(R Z7468 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z329,(R (R (R Z4743 u14 14) u78 78) u109 109),Z329,Z329⟩,⟨Z1211,(R Z5254 u120 120),Z1211,Z1211⟩,⟨Z2270,Z6917,Z2270,Z2270⟩,⟨Z3375,(R Z7688 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5417 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7118 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3647,(R (R (R Z7842 u52 52) u64 64) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4888 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1803,(R Z5730 u109 109),Z1803,Z1803⟩,⟨(R u53 Z2809 53),(R Z7285 u52 52),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4362 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z5065 u109 109),Z1114,Z1114⟩,⟨(R Z2131 u109 109),Z6751,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7516 u28 28) u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,Z5283,Z1305,Z1305⟩,⟨(R u46 Z2350 46),(R Z6970 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3443,(R (R Z7711 u28 28) u64 64),Z3443,Z3443⟩⟩,⟨⟨Z639,(R (R Z4840 u14 14) u78 78),Z639,Z639⟩,⟨Z1564,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1564,Z1564⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z7170 u52 52) u111 111),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3733⟩,⟨⟨Z885,Z4914,Z885,Z885⟩,⟨(R u68 Z1860 68),(R Z5779 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7341 u52 52),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,(R (R (R Z3992 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4542 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1130,Z5136,Z1130,Z1130⟩,⟨(R Z2184 u110 110),(R Z6828 u64 64),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7634 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4777 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1447,Z1447⟩,⟨Z2409,(R Z7006 u111 111),Z2409,Z2409⟩,⟨Z3538,(R (R Z7758 u64 64) u104 104),Z3538,Z3538⟩⟩,⟨⟨Z715,(R (R (R Z4856 u14 14) u78 78) u124 124),Z715,Z715⟩,⟨(R (R Z1604 u91 91) u96 96),Z5542,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2736 53),(R Z7196 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3789⟩,⟨⟨(R Z969 u91 91),(R Z4956 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R Z5813 u120 120),Z1937,Z1937⟩,⟨(R u121 Z2932 121),(R (R Z7395 u52 52) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4034 u14 14) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z4967,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,(R (R Z5828 u109 109) u120 120),Z1969,Z1969⟩,⟨(R u121 Z2938 121),(R Z7423 u28 28),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4574 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1150,(R Z5154 u124 124),Z1150,Z1150⟩,⟨Z2189,(R (R Z6836 u28 28) u111 111),Z2189,Z2189⟩,⟨Z3255,(R (R Z7641 u28 28) u52 52),Z3255,Z3255⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4782 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1471,(R (R Z5334 u90 90) u114 114),Z1471,Z1471⟩,⟨Z2414,(R Z7021 u64 64),Z2414,Z2414⟩,⟨Z3564,(R Z7776 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z720,(R (R Z4861 u14 14) u78 78),Z720,Z720⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5555 u120 120),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u117 Z2741 117),Z7219,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R Z5009 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2016,(R Z6342 u52 52),Z2016,Z2016⟩,⟨(R u57 Z2956 57),(R Z7447 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z302,(R Z4722 u124 124),Z302,Z302⟩,⟨Z1179,(R (R Z5204 u90 90) u120 120),Z1179,Z1179⟩,⟨(R Z2237 u111 111),(R Z6899 u52 52),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3331,(R Z7672 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z541,(R (R (R Z4799 u14 14) u78 78) u91 91),Z541,Z541⟩,⟨(R u32 Z1501 32),(R (R Z5396 u90 90) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2465 46),(R Z7079 u111 111),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3614,(R (R Z7807 u64 64) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1743,(R Z5685 u109 109),Z1743,Z1743⟩,⟨(R u53 Z2760 53),(R (R Z7246 u28 28) u52 52),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4282 u90 90) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,Z5041,Z1093,Z1093⟩,⟨Z2083,(R Z6685 u64 64),Z2083,Z2083⟩,⟨(R u121 Z3039 121),(R (R Z7478 u64 64) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5263,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2281,Z6934,Z2281,Z2281⟩,⟨Z3386,(R (R Z7695 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4817 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z5455 u91 91),Z1553,Z1553⟩,⟨(R Z2582 u52 52),(R (R Z7125 u28 28) u111 111),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3684⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,(R Z5757 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2820 53),(R Z7296 u28 28),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4410 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,Z5071,Z1119,Z1119⟩,⟨Z2145,(R Z6782 u28 28),Z2145,Z2145⟩,⟨Z3197,(R Z7575 u111 111),Z3197,Z3197⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4765 u14 14) u78 78) u124 124),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1358,(R Z5291 u109 109),Z1358,Z1358⟩,⟨(R u46 Z2359 46),(R Z6980 u52 52),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3471,(R (R Z7717 u28 28) u64 64),Z3471,Z3471⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4845 u14 14) u78 78) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1569,(R Z5501 u91 91),Z1569,Z1569⟩,⟨(R u53 Z2721 53),Z7178,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3741⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4927,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u53 Z1883 53),(R Z5787 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2916 57),(R Z7348 u28 28),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4009 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4046 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4977,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5837 u109 109),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2944 121),Z7429,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4598 u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1155,(R Z5165 u109 109),Z1155,Z1155⟩,⟨Z2198,(R Z6860 u111 111),Z2198,Z2198⟩,⟨(R Z3261 u111 111),Z7647,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4787 u14 14) u78 78) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1476,(R Z5364 u90 90),Z1476,Z1476⟩,⟨Z2418,(R (R Z7034 u52 52) u111 111),Z2418,Z2418⟩,⟨Z3572,(R (R Z7784 u104 104) u111 111),Z3572,Z3572⟩⟩,⟨⟨Z724,(R (R (R Z4865 u14 14) u78 78) u124 124),Z724,Z724⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5568 u120 120),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u117 Z2745 117),Z7229,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4173 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5018 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2026 u104 104),(R Z6494 u28 28),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3000 57),Z7456,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z315,(R (R (R Z4735 u14 14) u78 78) u90 90),Z315,Z315⟩,⟨(R u32 Z1184 32),(R Z5220 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2242,(R Z6906 u28 28),Z2242,Z2242⟩,⟨Z3351,(R (R Z7677 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1507,(R (R (R Z5405 u90 90) u114 114) u124 124),Z1507,Z1507⟩,⟨Z2499,(R Z7093 u52 52),Z2499,Z2499⟩,⟨Z3619,(R (R Z7822 u64 64) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4881 u14 14) u78 78) u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1763 u114 114),(R Z5713 u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2787 117),(R Z7263 u52 52),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4306 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,(R Z5053 u120 120),Z1103,Z1103⟩,⟨(R u57 Z2100 57),Z6716,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R Z7487 u64 64) u111 111),(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4752 u14 14) u78 78) u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R Z5273 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2293 u124 124),(R Z6940 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3418,(R (R Z7702 u28 28) u111 111),Z3418,Z3418⟩⟩,⟨⟨Z618,(R (R Z4821 u14 14) u78 78),Z618,Z618⟩,⟨(R u32 Z1557 32),(R (R Z5469 u91 91) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2635 u52 52),(R Z7139 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3690⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),(R Z5768 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2844 117),(R Z7301 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4486,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1123,(R Z5088 u91 91),Z1123,Z1123⟩,⟨(R u46 Z2154 46),(R Z6790 u111 111),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3207 u110 110),(R (R Z7582 u28 28) u104 104),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,(R Z5304 u124 124),Z1367,Z1367⟩,⟨Z2402,(R (R Z6986 u28 28) u104 104),Z2402,Z2402⟩,⟨Z3495,(R (R (R Z7722 u28 28) u64 64) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z708,(R (R Z4849 u14 14) u78 78),Z708,Z708⟩,⟨Z1593,Z5521,Z1593,Z1593⟩,⟨(R u53 Z2726 53),(R Z7186 u52 52),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3775⟩,⟨⟨Z940,Z4935,Z940,Z940⟩,⟨(R u117 Z1903 117),(R Z5798 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2921 57),(R Z7367 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R (R Z4020 u14 14) u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4082,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z4996 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,(R (R Z5853 u114 114) u120 120),Z1982,Z1982⟩,⟨(R u57 Z2948 57),(R Z7434 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z270,(R (R Z4634 u109 109) u120 120),Z270,Z270⟩,⟨Z1163,(R Z5174 u120 120),Z1163,Z1163⟩,⟨Z2214,(R (R Z6872 u52 52) u104 104),Z2214,Z2214⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7654 u104 104),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z505,(R (R (R (R Z4791 u14 14) u78 78) u90 90) u109 109),Z505,Z505⟩,⟨Z1484,(R (R Z5376 u90 90) u114 114),Z1484,Z1484⟩,⟨Z2425,(R Z7042 u28 28),Z2425,Z2425⟩,⟨Z3579,(R (R Z7794 u52 52) u111 111),Z3579,Z3579⟩⟩,⟨⟨Z734,(R (R Z4869 u14 14) u78 78),Z734,Z734⟩,⟨(R u65 Z1692 65),(R Z5584 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),(R Z7237 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4190 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5025 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2032,(R (R Z6526 u28 28) u52 52),Z2032,Z2032⟩,⟨(R u57 Z3010 57),(R Z7462 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z323,(R (R Z4740 u14 14) u78 78),Z323,Z323⟩,⟨(R u32 Z1200 32),Z5247,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2254,(R Z6914 u111 111),Z2254,Z2254⟩,⟨Z3359,(R (R Z7685 u52 52) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1515 32),(R (R Z5413 u90 90) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),(R Z7115 u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,⟨Z3641,(R (R Z7834 u104 104) u111 111),Z3641,Z3641⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4885 u14 14) u78 78) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1782,Z5724,Z1782,Z1782⟩,⟨Z2806,(R (R Z7281 u52 52) u104 104),Z2806,Z2806⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4338 u91 91) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,Z5061,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6740,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7510 u52 52),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4757 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z5278,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2302 46),(R Z6957 u52 52),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3425,(R Z7707 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4825 u14 14) u78 78),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 Z1561 32),(R Z5476 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2660,(R (R Z7161 u52 52) u104 104),Z2660,Z2660⟩,Z3719⟩,⟨⟨Z864,(R (R Z4903 u14 14) u78 78),Z864,Z864⟩,⟨(R u68 Z1853 68),(R (R Z5775 u114 114) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2848 117),(R Z7332 u28 28),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R (R Z3986 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4506,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R Z5111 u120 120),Z1127,Z1127⟩,⟨Z2177,Z6821,Z2177,Z2177⟩,⟨(R Z3232 u64 64),(R Z7616 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4774 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z5312,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨Z2406,(R (R Z6991 u28 28) u64 64),Z2406,Z2406⟩,⟨Z3530,(R (R (R Z7730 u28 28) u52 52) u111 111),Z3530,Z3530⟩⟩,⟨⟨Z712,(R (R (R Z4853 u14 14) u78 78) u114 114),Z712,Z712⟩,⟨(R (R Z1600 u91 91) u96 96),Z5535,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),Z7192,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3784⟩,⟨⟨Z966,(R (R Z4948 u90 90) u120 120),Z966,Z966⟩,⟨(R Z1919 u109 109),Z5809,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2929 57),(R (R Z7386 u52 52) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4026 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4110 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z5004 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1998,(R Z6094 u52 52),Z1998,Z1998⟩,⟨(R u57 Z2952 57),(R (R Z7441 u28 28) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4678 u114 114) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1172,(R Z5197 u90 90),Z1172,Z1172⟩,⟨Z2223,Z6886,Z2223,Z2223⟩,⟨Z3317,(R Z7659 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z523,(R (R (R (R Z4795 u14 14) u78 78) u90 90) u120 120),Z523,Z523⟩,⟨Z1497,(R (R Z5386 u90 90) u120 120),Z1497,Z1497⟩,⟨(R u46 Z2458 46),(R Z7057 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3594,(R Z7800 u111 111),Z3594,Z3594⟩⟩,⟨⟨Z742,(R (R (R Z4873 u14 14) u78 78) u124 124),Z742,Z742⟩,⟨Z1706,(R Z5669 u124 124),Z1706,Z1706⟩,⟨(R u53 Z2755 53),(R Z7241 u28 28),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4258 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z5032 u109 109) u120 120),Z1076,Z1076⟩,⟨Z2042,(R Z6562 u52 52),Z2042,Z2042⟩,⟨(R u57 Z3014 57),(R Z7472 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z330,(R (R Z4744 u14 14) u78 78),Z330,Z330⟩,⟨(R Z1229 u96 96),(R Z5255 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2272,Z6923,Z2272,Z2272⟩,⟨Z3376,(R Z7689 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5421 u91 91),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7119 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3671,(R (R Z7846 u52 52) u111 111),Z3671,Z3671⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1805,(R Z5731 u109 109),Z1805,Z1805⟩,⟨(R u53 Z2810 53),(R (R Z7290 u52 52) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4366 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,Z5066,Z1115,Z1115⟩,⟨Z2136,(R Z6753 u28 28),Z2136,Z2136⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7520 u28 28) u52 52),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4761 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u28 28),(R Z5287 u109 109),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u46 Z2351 46),(R Z6971 u28 28),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3445,(R (R Z7712 u28 28) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4841 u14 14) u78 78) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1565,(R (R Z5486 u91 91) u109 109),Z1565,Z1565⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z7172 u52 52) u64 64),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3735⟩,⟨⟨Z887,(R Z4917 u120 120),Z887,Z887⟩,⟨(R u68 Z1864 68),Z5781,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R Z7342 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z3994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4554,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,Z5138,Z1134,Z1134⟩,⟨(R Z2185 u110 110),(R Z6829 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3237,(R Z7635 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1453,(R Z5328 u90 90),Z1453,Z1453⟩,⟨Z2410,(R Z7008 u64 64),Z2410,Z2410⟩,⟨Z3539,(R Z7760 u111 111),Z3539,Z3539⟩⟩,⟨⟨Z716,(R (R Z4857 u14 14) u78 78),Z716,Z716⟩,⟨(R u32 Z1608 32),(R Z5545 u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2737 117),(R Z7199 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3791⟩,⟨⟨Z970,(R (R Z4958 u91 91) u109 109),Z970,Z970⟩,⟨(R u46 Z1939 46),(R Z5821 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2933 121),(R (R Z7396 u64 64) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4036 u14 14) u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30492 ok30492)
