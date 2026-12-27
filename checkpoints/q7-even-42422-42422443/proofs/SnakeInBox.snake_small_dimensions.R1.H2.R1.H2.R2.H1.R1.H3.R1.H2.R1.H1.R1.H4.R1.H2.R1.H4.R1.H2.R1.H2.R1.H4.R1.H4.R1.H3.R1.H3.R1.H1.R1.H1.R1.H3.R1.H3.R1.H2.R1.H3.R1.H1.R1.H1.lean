import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s38666 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 990899680227917846) (lf 90117)) (node (lf 30239724199971) (lf 126452897726554) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670170696942895236) (lf 1144009971320176686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315497005) (lf 1022425978070679588) (lf 7315497005) (lf 7315497005))) (node (node (lf 1384601) (lf 3383707) (lf 1153030367398641702) (lf 1384601)) (node (lf 103915460059277) (lf 963865983540641820) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1144052852273938486) (lf 121509793800333) (lf 121509793800333)) (node (lf 2072821) (lf 127555966140515) (lf 2072821) (lf 2072821))) (node (node (lf 1543675923) (lf 86870479028254) (lf 990900782826569796) (lf 1543675923)) (node (lf 12148170915) (lf 1035945568885194780) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 9371981933915436531796) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 990874390789013516) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 9060433974) (lf 2080595991) (lf 2080595991)) (node (lf 103916332548268) (lf 810742497369554988) (lf 103916332548268) (lf 103916332548268)) (node (lf 64328208785445) (lf 124809334865934) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326241) (lf 999903580410855438) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597573) (lf 3359067) (lf 936852086921494554) (lf 1597573)) (node (lf 3825541159) (lf 1035953267681312868) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575395639430) (lf 1035926877187457076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927409) (lf 124809335062566) (lf 16040927409) (lf 16040927409))) (node (node (lf 11476885643) (lf 95666437472284) (lf 990906279042613296) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 1035926877187244060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 102261024571450) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 124809335308356) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 94566926254124) (lf 140752388292696) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1144040757645852700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1144040757645852762) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 120958896668684) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606218043535) (lf 1026922978548154426) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 918828888426643500) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 124809065988116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 122056125661204) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3359079) (lf 7010510435711887654948) (lf 565253)) (node (lf 15637815465) (lf 86865042718748) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 102261024309302) (lf 14027399365) (lf 14027399365)) (node (lf 958515) (lf 140752723509296) (lf 958515) (lf 958515))) (node (node (lf 1171471) (lf 117656670355484) (lf 1153030368606601272) (lf 1171471)) (node (lf 131403384938639) (lf 954865381221548060) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1144026463994593356) (lf 14430134419) (lf 14430134419)) (node (lf 16443580601) (lf 124809469624400) (lf 16443580601) (lf 16443580601))) (node (node (lf 5972893719) (lf 95666572050478) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 9371783745845017919518) (lf 1515577) (lf 1515577)) (node (lf 1558312547386998810) (lf 1022401787203895308) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3227913) (lf 120955808677902) (lf 3227913) (lf 3227913))) (node (node (lf 794641) (lf 8926265422) (lf 794641) (lf 794641)) (node (lf 139650796044462) (lf 1144008871808548908) (lf 139650796044462) (lf 139650796044462)) (node (lf 15638257833) (lf 1022425977131155478) (lf 15638257833) (lf 15638257833)) (node (lf 3359035) (lf 104466221613076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598033) (lf 3391859) (lf 6789194543922755797030) (lf 598033)) (node (lf 12550791339) (lf 918828887084204060) (lf 12550791339) (lf 12550791339)) (node (lf 112163810721930) (lf 1135023662652096566) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023635) (lf 104466221916222) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 138547391594524) (lf 122060287737944) (lf 3288473615)) (node (lf 11879702697) (lf 6040436764) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854716114) (lf 126450683084878) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1007675) (lf 17181925596) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707979) (lf 98965106982964) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559979) (lf 9371900839435329765406) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943757470) (lf 1044959917515800588) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277077) (lf 1153006176531857422) (lf 3277077) (lf 3277077))) (node (node (lf 99517145063587) (lf 1144030862511161428) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 7822257252446690033710) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 1022431474957811738) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293509) (lf 127558113624084) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3375445) (lf 999917874599100438) (lf 155655)) (node (lf 88859811120685952419553286) (lf 139647037456474) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834058006599) (lf 1144009971320225838) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927727) (lf 140752723410980) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 3506559) (lf 8560118009296671146032) (lf 1138699)) (node (lf 103915460010125) (lf 1035923578652311580) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 9298077849736501100602) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980549861) (lf 17181409403) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403111059) (lf 1035914784640122910) (lf 140752388128836) (lf 10403111059)) (node (lf 837768498751226002) (lf 125351037190172) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976631447) (lf 1135024762163822678) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884832075838) (lf 999883789067042828) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228112407) (lf 126452897726518) (lf 4228112407) (lf 4228112407)) (node (lf 1135011022429913260) (lf 954857684640120876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705812644005) (lf 140754333843470) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 990910674807488526) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3490139) (lf 990896381961420826) (lf 1597575)) (node (lf 7046766629) (lf 1144039658738401380) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 963869282746941492) (lf 5973286983) (lf 5973286983)) (node (lf 17248886993) (lf 140754334040102) (lf 17248886993) (lf 17248886993))) (node (node (lf 42334217805837) (lf 98959536390151) (lf 122060556075056) (lf 42334217805837)) (node (lf 105015240155307) (lf 112155286749212) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 1035930175722487866) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 140752723673156) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 1144008872278605868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098981675520925860) (lf 783713203023888414) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103971162662587912732344344) (lf 1135033558256894048) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2105597) (lf 999903580276637708) (lf 2105597) (lf 2105597))) (node (node (lf 999886538786652302) (lf 1144016568860000314) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576082975) (lf 7896161321232462676012) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 16846143508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391797) (lf 882795691481792532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3506535) (lf 8560081973902582349860) (lf 1105927)) (node (lf 3020251171) (lf 954849988058529820) (lf 3020251171) (lf 3020251171)) (node (lf 15638077641) (lf 112156226453558) (lf 15638077641) (lf 15638077641)) (node (lf 974899) (lf 124807187726392) (lf 974899) (lf 974899))) (node (node (lf 81605370651179753903570950) (lf 9060433948) (lf 140752253812792) (lf 81605370651179753903570950)) (node (lf 8781442908838841073806) (lf 1026922976333217820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 9371972922318135263308) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248755897) (lf 140754334384208) (lf 17248755897) (lf 17248755897))) (node (node (lf 466969) (lf 1035923580733145134) (lf 466969) (lf 466969)) (node (lf 3825639465) (lf 918821191845249054) (lf 3825639465) (lf 3825639465)) (node (lf 138553297895628) (lf 1022418279878557708) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178765) (lf 6789077437138304417806) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 138547525812302) (lf 11476967587) (lf 11476967587)) (node (lf 4228325425) (lf 1144008871808598060) (lf 4228325425) (lf 4228325425)) (node (lf 1908905) (lf 124809469149206) (lf 1908905) (lf 1908905)) (node (lf 3506491) (lf 14899707924) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1106053) (lf 3252619) (lf 1153018272770555942) (lf 1106053)) (node (lf 6862972516324592599178) (lf 94564040146972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386436) (lf 6443188278) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056371) (lf 124807724630084) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 139646903238684) (lf 17181671612) (lf 5435957261)) (node (lf 797232803100295312) (lf 138546787237916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 1144040757645852750) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 17181925598) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 1035926879268028468) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399583387) (lf 1144001175227154462) (lf 103916399583387) (lf 103916399583387)) (node (lf 827491) (lf 1022399588314824718) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 990883187016384526) (lf 3211543) (lf 3211543))) (node (node (lf 99517413531813) (lf 1026938371710943318) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 918829987938271278) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958059) (lf 124809469181978) (lf 1958059) (lf 1958059)) (node (lf 3227975) (lf 7010456384819777716246) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 140752253534230) (lf 548875)) (node (lf 783718705347707014) (lf 126452897726560) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 1035926877187260468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 103365233893414) (lf 1958119) (lf 1958119))) (node (node (lf 2885902347) (lf 8925921287) (lf 140750106263600) (lf 2885902347)) (node (lf 846771849111306380) (lf 837768490630152220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322785372643846045710) (lf 1135009369000886330) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16443547829) (lf 124809335259198) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 810742499852582956) (lf 8560262142076933308496) (lf 14161240211)) (node (lf 11363716797751741530132) (lf 125351037239324) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653068439) (lf 125351037239386) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304358887615) (lf 6494001588452941152268) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636696870927) (lf 139647037456438) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 1035922479140749356) (lf 4228341807) (lf 4228341807)) (node (lf 1099004218327990436) (lf 124806918242324) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260711) (lf 140752253468686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1153035864151556122) (lf 1335443)) (node (lf 11342766245) (lf 1144040758250029158) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 1035926877187604532) (lf 7047028805) (lf 7047028805)) (node (lf 140753462165712) (lf 1022421580829409328) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 81000834017453136398098436) (lf 102263507337244) (lf 120958897029176) (lf 81000834017453136398098436)) (node (lf 105015240155279) (lf 6040240156) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 9298194943326812946490) (lf 6107603027) (lf 6107603027)) (node (lf 17249001689) (lf 124809335324742) (lf 17249001689) (lf 17249001689))) (node (node (lf 7895918115861830975622) (lf 837765197128482862) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930775) (lf 837756396002263070) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384981) (lf 9372081021903331885156) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 1153030365653811212) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140077751713934) (lf 1026932871938015239) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672815) (lf 9371900847131911159852) (lf 69823216672815) (lf 69823216672815)) (node (lf 1621353597059530792) (lf 1022401787874983958) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3522869) (lf 828753594659684372) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3309929) (lf 990893084097576996) (lf 581639)) (node (lf 3959808043) (lf 1026907583170199580) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 116553870327862) (lf 5167996995) (lf 5167996995)) (node (lf 111830139851395718072385586) (lf 1022431476971077688) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6420178585566483398790) (lf 9060483100) (lf 120959433932868) (lf 6420178585566483398790)) (node (lf 1450033) (lf 963882476215304220) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 1035944469373550670) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153056760913395896) (lf 1044959922616074328) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14564139161) (lf 1144009971924451374) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 86867861684254) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297895628) (lf 1022421578413490188) (lf 138553297895628) (lf 138553297895628)) (node (lf 3162383) (lf 990874390923231246) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 116557158760532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926021652528) (lf 810743596881182766) (lf 175926021652528) (lf 175926021652528)) (node (lf 892971) (lf 1022407285701640218) (lf 892971) (lf 892971)) (node (lf 3408193) (lf 140750239547412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646727) (lf 3375485) (lf 1153022670817132582) (lf 1646727)) (node (lf 11068532859376786292772) (lf 1135001672419213340) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301387) (lf 125351037239350) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224480056518695862450) (lf 124808529936464) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731956877) (lf 774706006386376734) (lf 999907981678657598) (lf 9731956877)) (node (lf 3557187619) (lf 116554675683356) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419557713788950) (lf 1135023662652145748) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208915598884972) (lf 990869992742436876) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 102265185853578) (lf 102263507337270) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227824150620029082) (lf 1144001175227203614) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876195) (lf 1022413881966198798) (lf 1876195) (lf 1876195)) (node (lf 3162395) (lf 990888684574605326) (lf 3162395) (lf 3162395))) (node (node (lf 8412490009117514285188) (lf 1144031962022789206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 954858784554647598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056363) (lf 140754333941786) (lf 2056363) (lf 2056363)) (node (lf 3440973) (lf 1153006177068728342) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 990888685379911706) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 139646903238752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 9371783757939645825076) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911023) (lf 1022424878693253158) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 86870478536732) (lf 990899681972748336) (lf 13624254603)) (node (lf 26941189316623) (lf 963869282075574300) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 8412670162993851039802) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523800663) (lf 140754334236734) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980732527781374738436) (lf 94566926106668) (lf 140752388227152) (lf 83418980732527781374738436)) (node (lf 103915996995749) (lf 1035953265466703900) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571222) (lf 1035953265466703962) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 990888684440387596) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014032031887) (lf 954865384510095418) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 7896044227642150830124) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563847118798886) (lf 124807320944660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 120956345565204) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3375461) (lf 1044956070164627482) (lf 1089541)) (node (lf 11879653541) (lf 1144052852877934716) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 9298194940028278063156) (lf 13490512069) (lf 13490512069)) (node (lf 140753059315888) (lf 1022435874480783408) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 918813498284261508) (lf 9060335644) (lf 999903583229427768) (lf 918813498284261508)) (node (lf 96218744414351) (lf 138546787041308) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 9371900864724097204300) (lf 14430150867) (lf 14430150867)) (node (lf 16577667257) (lf 140752723689542) (lf 16577667257) (lf 16577667257))) (node (node (lf 1253401) (lf 954858787574546478) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 7527109338470707314718) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 1022395190134030348) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 122060555780108) (lf 3547567) (lf 3547567))) (node (node (lf 237593) (lf 116557158711374) (lf 237593) (lf 237593)) (node (lf 140200551866543) (lf 9371909854331165917228) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908967) (lf 103364160151574) (lf 1908967) (lf 1908967)) (node (lf 3473719) (lf 140749299908628) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1630343) (lf 3539307) (lf 1153025969217847332) (lf 1630343)) (node (lf 11611234467) (lf 783720896249823260) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 138546787237942) (lf 6107521091) (lf 6107521091)) (node (lf 2007251) (lf 138003608961080) (lf 2007251) (lf 2007251))) (node (node (lf 783713206178758790) (lf 125353386082332) (lf 140750777450566) (lf 783713206178758790)) (node (lf 11215841098488869093392) (lf 1035940071326973980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 6443188302) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056315) (lf 15235530972) (lf 2056315) (lf 2056315))) (node (node (lf 50029859676187) (lf 918833288956182580) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751532957843482) (lf 7896161313535881281566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967029918) (lf 1022435872064864268) (lf 14967029918) (lf 14967029918)) (node (lf 3326223) (lf 7010456380421731205134) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 1026937269984591879) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 95663551856686) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 103364428587034) (lf 909355) (lf 909355)) (node (lf 3178821) (lf 140751447654420) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646725) (lf 3473789) (lf 990896382766727206) (lf 1646725)) (node (lf 103915728511147) (lf 837765192095219740) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 1135032458745249846) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566517) (lf 15235514556) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940557) (lf 86870344515614) (lf 1153040264614051902) (lf 14026940557)) (node (lf 3691405331) (lf 1144030862041055260) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 1135023662652194900) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975708) (lf 855760899175251980) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378253) (lf 9060335670) (lf 1946378253) (lf 1946378253)) (node (lf 103916399665325) (lf 9371981904228622581790) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 1130507969604599822) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 120958896685070) (lf 3178785) (lf 3178785))) (node (node (lf 1368103) (lf 125353251864666) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 963865984212058158) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693645) (lf 124807187562532) (lf 7315693645) (lf 7315693645)) (node (lf 3408207) (lf 1153018271696814102) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 999907978994302998) (lf 155653)) (node (lf 56628540203047) (lf 138547391594586) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 1026916379263762478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 1022435873675477028) (lf 1957999) (lf 1957999))) (node (node (lf 1646745) (lf 3408255) (lf 140752387883046) (lf 1646745)) (node (lf 103915728511141) (lf 95663551791132) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989769924) (lf 918836584605384762) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007269) (lf 127558584074344) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 86870344859678) (lf 7969930296323065118788) (lf 1812111379)) (node (lf 12148170899) (lf 1135024762163740700) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 9372081013107238862932) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884832141422) (lf 846761401736445964) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2080595983) (lf 9060483126) (lf 2080595983) (lf 2080595983)) (node (lf 1135011022429913260) (lf 9371756731943835041836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 124809469083662) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 1153029266276384782) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138823) (lf 3391835) (lf 972880883940524058) (lf 1138823)) (node (lf 7046766631) (lf 1135032459349426276) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1144013269854961716) (lf 1646665) (lf 1646665)) (node (lf 17248936145) (lf 124809469280294) (lf 17248936145) (lf 17248936145))) (node (node (lf 13624369291) (lf 95666571690012) (lf 1153035865627951152) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 1135006070465789980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632502259728) (lf 1026922976333479994) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089207) (lf 124809469526084) (lf 2089207) (lf 2089207))) (node (node (lf 47832447049751) (lf 1026915281966759980) (lf 17181688028) (lf 47832447049751)) (node (lf 1098981675520925874) (lf 1144052852273938460) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332287348821) (lf 1144052852273938522) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067261) (lf 122058408296460) (lf 17249067261) (lf 17249067261))) (node (node (lf 122608365592727) (lf 1035930177802911802) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638576148527) (lf 94564040425516) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 15235514388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522863) (lf 140747823333396) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1155205) (lf 3408231) (lf 8560036937906308562980) (lf 1155205)) (node (lf 15637881001) (lf 837756396002066460) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 1135009369000722486) (lf 14564270277) (lf 14564270277)) (node (lf 1007735) (lf 140749300523056) (lf 1007735) (lf 1007735))) (node (node (lf 25840603766799) (lf 117653515763719) (lf 990910677626060856) (lf 25840603766799)) (node (lf 131404458745999) (lf 963872580610506780) (lf 131404458745999) (lf 131404458745999)) (node (lf 963886882651390098) (lf 1135019264605683788) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16443449529) (lf 138003609157712) (lf 16443449529) (lf 16443449529))) (node (node (lf 204821) (lf 95666437881902) (lf 204821) (lf 204821)) (node (lf 3825655861) (lf 918821190637289502) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388194831515674) (lf 1022407284762116108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 140747017977870) (lf 3260681) (lf 3260681))) (node (node (lf 10625756948515482959888) (lf 9060483150) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 139650796044446) (lf 1026915279752134700) (lf 139650796044446) (lf 139650796044446)) (node (lf 1908965) (lf 1022431474689376278) (lf 1908965) (lf 1908965)) (node (lf 3391803) (lf 114361826410516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598041) (lf 3424627) (lf 990888686185218086) (lf 598041)) (node (lf 11745452171) (lf 94563234840604) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1144030862041055286) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 124807321976894) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 138546786828295) (lf 140751985410136) (lf 5435957263)) (node (lf 11879702673) (lf 6443089948) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070630109380) (lf 138546787385422) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2072827) (lf 127558584352872) (lf 2072827) (lf 2072827))) (node (node (lf 85231410240267290920763402) (lf 1026919680013271092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 963857188119035934) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288977) (lf 140752723214348) (lf 6510288977) (lf 6510288977)) (node (lf 3293461) (lf 1153011674090078222) (lf 3293461) (lf 3293461))) (node (node (lf 99517413499043) (lf 1144030862645379156) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 837765194645454894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 1022435873004388378) (lf 1958115) (lf 1958115)) (node (lf 3342661) (lf 17181671444) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 1153040261929697302) (lf 548871)) (node (lf 96218610196643) (lf 125353251864672) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 9371972905825460846638) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735119) (lf 140754334023716) (lf 8523735119) (lf 8523735119))) (node (node (lf 1006739467) (lf 3539327) (lf 1153022671488221232) (lf 1006739467)) (node (lf 846773498580123812) (lf 1135002771930857500) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989720716) (lf 954865381221711930) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980549845) (lf 17181925564) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013723795) (lf 1134993976576671774) (lf 122060556255302) (lf 12013723795)) (node (lf 1482805) (lf 126450683035676) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1144031961552781398) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529086) (lf 1153006176397639692) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112399) (lf 138547391594550) (lf 4228112399) (lf 4228112399)) (node (lf 138551150149804) (lf 963864884029079596) (lf 138551150149804) (lf 138551150149804)) (node (lf 128108474179749) (lf 124804904730644) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 999917874062229518) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3539291) (lf 999903581216161818) (lf 1204363)) (node (lf 3825606697) (lf 1135033558861054054) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 9298122882434240004148) (lf 7047028807) (lf 7047028807)) (node (lf 17248886961) (lf 1022418282294476848) (lf 17248886961) (lf 17248886961))) (node (node (lf 80999653353768227677749252) (lf 98965106622492) (lf 140752253747248) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 5234933788) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912656949392) (lf 1135009369001033786) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783959) (lf 140754334285892) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171548823) (lf 1144008872412823596) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 9371729702649489375262) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691760790363645214744) (lf 1144040757645852768) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 1153025967607234572) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459926) (lf 963882479369502796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705583) (lf 954857685043019820) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 127558583386132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 120957285203988) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3539303) (lf 1153018272636338212) (lf 122887)) (node (lf 3959791659) (lf 963857187447488540) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 112156629106742) (lf 15638143177) (lf 15638143177)) (node (lf 811091) (lf 1022421581366280248) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590043142) (lf 6442680325) (lf 140752388030520) (lf 81605370723245044590043142)) (node (lf 8781505959783715651726) (lf 1035930175722176540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135043605) (lf 9372081008709192351820) (lf 64327135043605) (lf 64327135043605)) (node (lf 15638143161) (lf 124809335472216) (lf 15638143161) (lf 15638143161))) (node (node (lf 729113) (lf 1135002772535476270) (lf 729113) (lf 729113)) (node (lf 11511025036863824265240) (lf 8412634118803669221406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832795852) (lf 103363489062924) (lf 14832795852) (lf 14832795852)) (node (lf 3195149) (lf 7010438366023221690382) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 139646903238734) (lf 12013838499) (lf 12013838499)) (node (lf 516153) (lf 9298194935630231552044) (lf 516153) (lf 516153)) (node (lf 909421) (lf 138003608682518) (lf 909421) (lf 909421)) (node (lf 3522875) (lf 17181409300) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3449251) (lf 7010591501604692099110) (lf 1187975)) (node (lf 1417261) (lf 94564442800156) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 126450683035702) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859795) (lf 108864268427334) (lf 1859795) (lf 1859795))) (node (node (lf 401425) (lf 139646432673799) (lf 17181687996) (lf 401425)) (node (lf 1466419) (lf 139646433083420) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1144052852273938510) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 140753059471464) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 1135006071070359604) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 1026907583170740254) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 1022401787338113038) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 999890386271125518) (lf 3227927) (lf 3227927))) (node (node (lf 125906229469349) (lf 1035945570965700694) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 9371864819434403758126) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859787) (lf 138003608715290) (lf 1859787) (lf 1859787)) (node (lf 3260743) (lf 7231817313704694988822) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 140752387751958) (lf 286739)) (node (lf 8486285992611741450374) (lf 138547391594592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 1144013269854765108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2089199) (lf 124807187578918) (lf 2089199) (lf 2089199))) (node (node (lf 9597722763) (lf 8926117895) (lf 990896383437815856) (lf 9597722763)) (node (lf 846773498580074636) (lf 918833285130780700) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364581849158054887438) (lf 1144016568389845050) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16443416757) (lf 138003474792510) (lf 16443416757) (lf 16443416757))) (node (node (lf 945853788618670227) (lf 94566925910060) (lf 122060556337232) (lf 945853788618670227)) (node (lf 11363716796102272647188) (lf 126450683084828) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804116066455) (lf 126450683084890) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358756543) (lf 6789149493632830849036) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 87421577519247) (lf 918836587491065914) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 1144008871808253996) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 12617277460) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 140752387686414) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3473761) (lf 990910675612794906) (lf 1597587)) (node (lf 11879653543) (lf 1144052852273938437) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1135006070466150452) (lf 5973352521) (lf 5973352521)) (node (lf 140753462165680) (lf 1130507971886301232) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 112711552835723) (lf 102263641554972) (lf 122058408656952) (lf 112711552835723)) (node (lf 131404458762415) (lf 6442893340) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 9372080998813587701818) (lf 6107619411) (lf 6107619411)) (node (lf 17249001657) (lf 124809469542470) (lf 17249001657) (lf 17249001657))) (node (node (lf 963853893275631750) (lf 918829990421299246) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 963857187447685150) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 9372081023002843512934) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 990906276626694156) (lf 3416479) (lf 3416479))) (node (node (lf 253981) (lf 1035940073407561804) (lf 253981) (lf 253981)) (node (lf 69823216672799) (lf 963864884297777196) (lf 69823216672799) (lf 69823216672799)) (node (lf 1621353596925313064) (lf 1022407285433204758) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3359031) (lf 120957419438100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1171591) (lf 3359083) (lf 8560118002699601379364) (lf 1171591)) (node (lf 3959775267) (lf 1035914782559158300) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 6040436790) (lf 6107537483) (lf 6107537483)) (node (lf 2023669) (lf 1022435875017654328) (lf 2023669) (lf 2023669))) (node (node (lf 711647915559436422) (lf 125351036682245) (lf 122058945560644) (lf 711647915559436422)) (node (lf 3288719405) (lf 112156226453532) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237843) (lf 1135023662652096590) (lf 121510599237843) (lf 121510599237843)) (node (lf 1108019664322756792) (lf 140751984681048) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 118759605084310) (lf 98964972421172) (lf 118759605084310) (lf 118759605084310)) (node (lf 1531963) (lf 1026907583170592798) (lf 1531963) (lf 1531963)) (node (lf 138553297895628) (lf 1022424876948422668) (lf 138553297895628) (lf 138553297895628)) (node (lf 3211535) (lf 999881590177972238) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 116557292978260) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 9371756733043346669614) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 1022408385213284378) (lf 909411) (lf 909411)) (node (lf 3473729) (lf 120959567183892) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187973) (lf 3391869) (lf 120958896881702) (lf 1187973)) (node (lf 11068532859376786292748) (lf 1144008871808172060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 126450683084854) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 118759873077336) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 783713205506916382) (lf 999913479236878398) (lf 11879456911)) (node (lf 3557187603) (lf 1026937269984591900) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 1144030862041104468) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436586065756268) (lf 1152999579327774732) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102264984453258) (lf 112159112134710) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150619963546) (lf 8486529181489698734110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892579) (lf 1022418280012775438) (lf 1892579) (lf 1892579)) (node (lf 3195163) (lf 999895883829346318) (lf 3195163) (lf 3195163))) (node (node (lf 8412526037914533249156) (lf 1144031962157006934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 954858784957300782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1663147) (lf 1022408385884373028) (lf 1663147) (lf 1663147)) (node (lf 3457357) (lf 990882088041611286) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1153018271965249562) (lf 1138821)) (node (lf 1384489) (lf 139646433230855) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 918833286473154612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718383) (lf 1022425978204897318) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403045515) (lf 94566925828124) (lf 1153029268558086192) (lf 10403045515)) (node (lf 34637904994319) (lf 98962086723612) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 9298113878533520130106) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 1022425980218163268) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980840614172431630340) (lf 954857687928700972) (lf 122060556402776) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 1135032458745249820) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1135032458745249882) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 1153018271025725452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218076303) (lf 102263507599418) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341879) (lf 837764094731173932) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563297027211302) (lf 124807723646996) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 103364427989012) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3424613) (lf 140752253567002) (lf 106501)) (node (lf 12416524453) (lf 774706000279355420) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 9371981916323250487348) (lf 14027399367) (lf 14027399367)) (node (lf 974965) (lf 124809335144496) (lf 974965) (lf 974965))) (node (node (lf 7527046280383705464964) (lf 116553869918215) (lf 1153025970560024632) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 139646432886812) (lf 105015105904783) (lf 105015105904783)) (node (lf 14295916739) (lf 963882476886474828) (lf 14295916739) (lf 14295916739)) (node (lf 17248985305) (lf 140754334302278) (lf 17248985305) (lf 17248985305))) (node (node (lf 1677910037) (lf 963865986695086126) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 837756398149779486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 977398781112287384) (lf 124803965157388) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3383707) (lf 1044956069225103372) (lf 3383707) (lf 3383707))) (node (node (lf 237585) (lf 116557292929102) (lf 237585) (lf 237585)) (node (lf 140200551866527) (lf 94564443177004) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257865) (lf 124807187447830) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 972878680487821332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 139271) (lf 3285391) (lf 990899681167441956) (lf 139271)) (node (lf 12550774955) (lf 810742494416699420) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 139646433083446) (lf 6107521035) (lf 6107521035)) (node (lf 2007219) (lf 140749837197368) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 126452763508764) (lf 122059750867024) (lf 1187857)) (node (lf 97318524526761) (lf 1144026463994478620) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007239381) (lf 138546787336270) (lf 134705007239381) (lf 134705007239381)) (node (lf 1024123) (lf 16846143708) (lf 1024123) (lf 1024123))) (node (node (lf 50031738724379) (lf 98964972617780) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 954849988461625374) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139652943757470) (lf 124809334849548) (lf 139652943757470) (lf 139652943757470)) (node (lf 3178773) (lf 7231817309306648477710) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414891845003001860) (lf 1035944471454072916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 95663954509870) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 124807187480602) (lf 811083) (lf 811083)) (node (lf 3195205) (lf 120960775290900) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 3506557) (lf 999903582021468198) (lf 1253521)) (node (lf 97318390292621) (lf 918829986595848220) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1144039658134208566) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564565) (lf 16846127292) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027202705) (lf 837756401035460638) (lf 140752253861950) (lf 14027202705)) (node (lf 3959840803) (lf 117653784674332) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 1144030862041153620) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153060609606975676) (lf 120955674460172) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15944730714125) (lf 116557158711350) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021045) (lf 9372080983420424912926) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328477483077) (lf 1022424877082640398) (lf 64328477483077) (lf 64328477483077)) (node (lf 3211553) (lf 140750105985038) (lf 3211553) (lf 3211553))) (node (node (lf 30239724216359) (lf 125351037190151) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 9371909855430677545006) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693613) (lf 138001327095844) (lf 7315693613) (lf 7315693613)) (node (lf 3440975) (lf 140750106050582) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 999913476552523798) (lf 548869)) (node (lf 88858040197222780681601030) (lf 138547525812314) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167501956) (lf 1035923578652721198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8523735143) (lf 124809335046180) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646761) (lf 3441023) (lf 990893084902883376) (lf 1646761)) (node (lf 97318390243469) (lf 95663954444316) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 918836585008037946) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007253) (lf 17181409379) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 86870479077406) (lf 8560226106682844512324) (lf 1812127763)) (node (lf 12550824099) (lf 1144031961552699420) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 117654187360342) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902529086) (lf 7010456379322219577356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112411) (lf 125353251864630) (lf 4228112411) (lf 4228112411)) (node (lf 138551150198964) (lf 837764092583657516) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 1044959917650018318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 990900779202691086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3440987) (lf 120958896783386) (lf 1204359)) (node (lf 3288670245) (lf 1144039658604183652) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 954862083492184116) (lf 4899528773) (lf 4899528773)) (node (lf 17248936113) (lf 1044959919260631078) (lf 17248936113) (lf 17248936113))) (node (node (lf 7453250302387237781643) (lf 98959536390149) (lf 990910677089189936) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 1144013269854748700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396644407632368042000) (lf 1135009369000984634) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023655) (lf 138003609059396) (lf 2023655) (lf 2023655))) (node (node (lf 84022336846697872777953286) (lf 1035922481221517356) (lf 140753059430504) (lf 84022336846697872777953286)) (node (lf 1098979476296319140) (lf 774706003769131038) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348809) (lf 1035953265466703968) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067261) (lf 140750105968652) (lf 17249067261) (lf 17249067261))) (node (node (lf 122608365592719) (lf 1035930177937129530) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638576148511) (lf 94564443078700) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805189808295) (lf 16846127124) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 828752495148040212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3424615) (lf 1153012775078117412) (lf 1351813)) (node (lf 1400875) (lf 918821190502694940) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1144016568389681206) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 140754334122032) (lf 974947) (lf 974947))) (node (node (lf 43433863667727) (lf 117656804573212) (lf 122060556140600) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 102260621656092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 1144026463994642508) (lf 1744981) (lf 1744981)) (node (lf 17248887001) (lf 1044959922079203408) (lf 17248887001) (lf 17248887001))) (node (node (lf 3825410069) (lf 95666572099630) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 7822338308443889827870) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388194831515674) (lf 1022408384273760268) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 5682272792713718054926) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 125353251864654) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 1035922479141093420) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638241481) (lf 1022435872735952918) (lf 15638241481) (lf 15638241481)) (node (lf 3440955) (lf 118759872987156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598057) (lf 3506547) (lf 999895885439959078) (lf 598057)) (node (lf 12550758563) (lf 954857684640038940) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 117654187327542) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 138001461510206) (lf 2056419) (lf 2056419))) (node (node (lf 139277) (lf 138547525812252) (lf 14899970236) (lf 139277)) (node (lf 11879686313) (lf 125351037091868) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364932) (lf 139646433230926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089211) (lf 138004280361064) (lf 2089211) (lf 2089211))) (node (node (lf 85232590831888008332066826) (lf 1026919677798285319) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399648939) (lf 86867861782558) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556769360) (lf 140754333827084) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326229) (lf 6789149494732342476814) (lf 3326229) (lf 3326229))) (node (node (lf 125905692565667) (lf 117656670437462) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 9297996778346138517550) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 124809334964250) (lf 2056431) (lf 2056431)) (node (lf 3162439) (lf 17181687828) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 122060555862038) (lf 155659)) (node (lf 127005338443943) (lf 125351037239303) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 9372080992216517935150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735087) (lf 1022413883576811558) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812045835) (lf 95666437472263) (lf 120958896963632) (lf 1812045835)) (node (lf 792728653582860428) (lf 1144009971319816220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523106831) (lf 102260621819962) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549813) (lf 1022424880303865918) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 1144001175697211422) (lf 140752253927494) (lf 14161207443)) (node (lf 31339638464533) (lf 138546787336220) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 9298185951520720978006) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358953183) (lf 846766899294666764) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 17044242358287) (lf 138547525812278) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 94564040228908) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004484) (lf 124805575901204) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3211559) (lf 1153040261392826382) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3318163) (lf 990900780007997466) (lf 1335435)) (node (lf 7046832169) (lf 1135033558995271782) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 98962489688116) (lf 5436416069) (lf 5436416069)) (node (lf 15638077617) (lf 103365904982064) (lf 15638077617) (lf 15638077617))) (node (node (lf 81000833945388945089052676) (lf 8925921308) (lf 140752387964976) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 116553870131228) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1144016568389992506) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1022431477910601798) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 810743599364210734) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796951) (lf 810734800788160542) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691792317210438467608) (lf 1144052852273938528) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195139) (lf 990900779068473356) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459918) (lf 112159112298572) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705567) (lf 954857685445673004) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 17181728788) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 140748494503956) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3178857) (lf 7231952429390097743908) (lf 188423)) (node (lf 3020251147) (lf 86867458637852) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 1135019264605519926) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1130507972423172152) (lf 811059) (lf 811059))) (node (node (lf 96217938927759) (lf 8926265372) (lf 120959031279678) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 1135009369000722460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486623812) (lf 116554273030222) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153056760913527000) (lf 124809469689944) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12416393367) (lf 1135002772669693998) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 9298077834343338311710) (lf 12416622761) (lf 12416622761)) (node (lf 16913244372) (lf 124807187365900) (lf 16913244372) (lf 16913244372)) (node (lf 3244301) (lf 7231799294908138962958) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 139646433083399) (lf 11476983971) (lf 11476983971)) (node (lf 516145) (lf 9371981911925203976236) (lf 516145) (lf 516145)) (node (lf 893027) (lf 1044959918186889238) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 120959030247444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3187075) (lf 7231952430489609371686) (lf 1253511)) (node (lf 26941055082509) (lf 1026915279751708700) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 138546787336246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859763) (lf 124807858847814) (lf 1859763) (lf 1859763))) (node (node (lf 663569) (lf 139647037456412) (lf 140753059151976) (lf 663569)) (node (lf 3691421747) (lf 963886874261880860) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 963886874932985940) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436586065756268) (lf 140754334580840) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 86871821664394) (lf 1144013270325116980) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015911211163) (lf 1035914782559698974) (lf 105015911211163) (lf 105015911211163)) (node (lf 811075) (lf 1022407284896333838) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 1153012773601722382) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 1135024762768031830) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 95663954706478) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859755) (lf 1044959918455324698) (lf 1859755) (lf 1859755)) (node (lf 3342663) (lf 990876590483390486) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 6789149501329412243482) (lf 548883)) (node (lf 1035920284480454790) (lf 138547525812320) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 7896044232040197341236) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958063) (lf 1022421580158320678) (lf 1958063) (lf 1958063))) (node (node (lf 10403029131) (lf 139646903238663) (lf 999903582692556848) (lf 10403029131)) (node (lf 1433647) (lf 98961281417244) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 954865381624414266) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023543) (lf 138003609010238) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 837764097616855084) (lf 1044956073788506192) (lf 46732801187861)) (node (lf 103916265447603) (lf 138546787385372) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 138546787385434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310257855) (lf 990883186882166796) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 105014032031895) (lf 102263507501114) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341883) (lf 837764093925867564) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 15235252244) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 1153049057485979662) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1153040262198132762) (lf 1597603)) (node (lf 12416524455) (lf 1144052852743716988) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 1144013269855109172) (lf 7047094345) (lf 7047094345)) (node (lf 130857454665904) (lf 1022424879364341808) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 112711552868493) (lf 112159112134684) (lf 140750106329144) (lf 112711552868493)) (node (lf 131403519221903) (lf 125351036895260) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 112156629123148) (lf 6107586627) (lf 6107586627)) (node (lf 16577798361) (lf 138003609075782) (lf 16577798361) (lf 16577798361))) (node (node (lf 963857191877664902) (lf 95666437734446) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638307581975) (lf 86867861487646) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 16845865059) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 1153035863212032012) (lf 3449251) (lf 3449251))) (node (node (lf 6509813789) (lf 1135019265209892940) (lf 6509813789) (lf 6509813789)) (node (lf 69823216607263) (lf 963864884700430380) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257893) (lf 1022408384944848918) (lf 15638257893) (lf 15638257893)) (node (lf 3408183) (lf 140748628738068) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3391851) (lf 120958896865316) (lf 1237127)) (node (lf 3959775243) (lf 1134993975837704220) (lf 3959775243) (lf 3959775243)) (node (lf 5167996939) (lf 6443089974) (lf 5167996939) (lf 5167996939)) (node (lf 2056437) (lf 124809335210040) (lf 2056437) (lf 2056437))) (node (node (lf 783705509597364358) (lf 125353251864604) (lf 140750643232836) (lf 783705509597364358)) (node (lf 3288703017) (lf 112156629106716) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530437) (lf 1144030862041055310) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153056760108089528) (lf 140752723837016) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1269787) (lf 98965106638900) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 1035914782559551518) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699579551) (lf 1022425976460066828) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244303) (lf 1153003977508569102) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 116557293027412) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 837765192095285294) (lf 4765294659) (lf 4765294659)) (node (lf 1007727) (lf 1022413882771505178) (lf 1007727) (lf 1007727)) (node (lf 3522881) (lf 140750776483860) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253509) (lf 3416479) (lf 140750106181670) (lf 1253509)) (node (lf 11068532857727317475340) (lf 810743593928343580) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849541) (lf 138546787385398) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389566565) (lf 124809066807384) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 810734803271188510) (lf 1153035866567475262) (lf 14026940559)) (node (lf 3959873587) (lf 1035944469373550620) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1026937269984690260) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304224522429) (lf 738667307118788620) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 837756402512576650) (lf 8926117942) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224218816401005428890) (lf 9298185920734395400222) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859779) (lf 103363623280654) (lf 1859779) (lf 1859779)) (node (lf 3244315) (lf 1153018271159943182) (lf 3244315) (lf 3244315))) (node (node (lf 8412526040113556504708) (lf 8926265434) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 9298113871936450363438) (lf 117111747289283) (lf 117111747289283)) (node (lf 1126030763894587562) (lf 1022418281489170468) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 3490125) (lf 990883187553255446) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 990893083426488346) (lf 1204357)) (node (lf 2751782949) (lf 139647037456480) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 98962086936628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248936169) (lf 1022431475763118118) (lf 17248936169) (lf 17248936169))) (node (node (lf 11476787339) (lf 94560953008135) (lf 999907980739133488) (lf 11476787339)) (node (lf 34637770711055) (lf 98962489376796) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 9371900854828492554298) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 1022431477776384068) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840616371454885892) (lf 963864887183458348) (lf 1044956074325377112) (lf 83418980840616371454885892)) (node (lf 134702591025317) (lf 1144039658134208540) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1144039658134208602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 1153022669072302092) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365592731) (lf 102263507648570) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 837764095133827116) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 124807857881108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359023) (lf 855768595756695572) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3457381) (lf 140752387784730) (lf 172037)) (node (lf 15637749925) (lf 783713199668314140) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 958563) (lf 1044959919931719728) (lf 958563) (lf 958563))) (node (node (lf 918828891447050372) (lf 116557292929052) (lf 990899682509619256) (lf 918828891447050372)) (node (lf 105015105872015) (lf 918836583665713180) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916691) (lf 112156629221452) (lf 14295916691) (lf 14295916691)) (node (lf 17248985273) (lf 1022435876628267088) (lf 17248985273) (lf 17248985273))) (node (node (lf 204823) (lf 963865986829303854) (lf 204823) (lf 204823)) (node (lf 93696104703966975552176150) (lf 837756398552432670) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558312547387064394) (lf 137998104690700) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178761) (lf 140752253452300) (lf 3178761) (lf 3178761))) (node (node (lf 794653) (lf 117656804573262) (lf 794653) (lf 794653)) (node (lf 140200551768223) (lf 1035922479141044268) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638257833) (lf 1130507970141470742) (lf 15638257833) (lf 15638257833)) (node (lf 3178809) (lf 120958627545108) (lf 3178809) (lf 3178809)))) (node (node (node (lf 204817) (lf 3482023) (lf 1044956070835716132) (lf 204817)) (node (lf 11611234443) (lf 94561624227868) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 116554273030198) (lf 13758980291) (lf 13758980291)) (node (lf 2056439) (lf 140752723574840) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 126452897726492) (lf 140751448539216) (lf 1140973581)) (node (lf 97318524526737) (lf 116553870327836) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704738771141) (lf 139646433181774) (lf 134704738771141) (lf 134704738771141)) (node (lf 1040507) (lf 127558584336488) (lf 1040507) (lf 1040507))) (node (node (lf 50031738740763) (lf 954862085975212084) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 954849988864278558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17047478430) (lf 138003474382860) (lf 17047478430) (lf 17047478430)) (node (lf 3195157) (lf 990876589946519566) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044227608580) (lf 1135023663256404052) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 1135002771930923054) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 1022424877887946778) (lf 811051) (lf 811051)) (node (lf 3227973) (lf 140751984590868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384593) (lf 3539325) (lf 1153025969352065062) (lf 1384593)) (node (lf 103915460059301) (lf 95662746484764) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 1135033558256894006) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 14899708003) (lf 7852564533) (lf 7852564533))) (node (node (lf 936845489248256140) (lf 86870478929950) (lf 140752388079678) (lf 936845489248256140)) (node (lf 3959840787) (lf 117654187327516) (lf 3959840787) (lf 3959840787)) (node (lf 135804653084887) (lf 8486529211176512684116) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445872513900345000124) (lf 122055186087948) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946329101) (lf 117656670355510) (lf 1946329101) (lf 1946329101)) (node (lf 139100906021037) (lf 783720899202629676) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328477483045) (lf 1022425976594284558) (lf 64328477483045) (lf 64328477483045)) (node (lf 3244321) (lf 7674701296663068655630) (lf 3244321) (lf 3244321))) (node (node (lf 56628003282983) (lf 125353386082394) (lf 56628003282983) (lf 56628003282983)) (node (lf 7822338331541218279556) (lf 95663954804782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389501005) (lf 1022421580024102948) (lf 8389501005) (lf 8389501005)) (node (lf 3457359) (lf 7674701301061115166742) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 1153035863883120662) (lf 90119)) (node (lf 88859811084653856798556166) (lf 139646903238746) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1135002771931267118) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 1044959919126413348) (lf 7449927759) (lf 7449927759))) (node (node (lf 7379454317793767374980) (lf 3473791) (lf 999900284157624368) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 1026916379263352860) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769868) (lf 8412634134196832010298) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007221) (lf 17181728956) (lf 2007221) (lf 2007221))) (node (node (lf 3422740499) (lf 1026907585385365534) (lf 8560262135479863541828) (lf 3422740499)) (node (lf 12550824083) (lf 6443188252) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 1035945568885276758) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884832141374) (lf 990876589812301836) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2080563215) (lf 126452763508790) (lf 2080563215) (lf 2080563215)) (node (lf 138551150198956) (lf 94563234922540) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076771388835266596) (lf 140752723230734) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 1153030365788028942) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3473755) (lf 140750106083354) (lf 1335431)) (node (lf 3825541157) (lf 1144039658134208519) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 9371900851529957670964) (lf 5436416071) (lf 5436416071)) (node (lf 16040730801) (lf 140752723427366) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155085) (lf 98964972404764) (lf 1153040263674527792) (lf 1155085)) (node (lf 97318524510375) (lf 102258474139676) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 1026922976333529146) (lf 14027432137) (lf 14027432137)) (node (lf 2023639) (lf 1044959921273897028) (lf 2023639) (lf 2023639))) (node (node (lf 84023517438318590189256710) (lf 1135001673023848492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675319574692) (lf 7895990176750040891422) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287332377) (lf 1144039658134208608) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105599) (lf 990896381021896716) (lf 2105599) (lf 2105599))) (node (node (lf 855771350710796430) (lf 1135009369605242938) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705591) (lf 1135001672419491884) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 15235530772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 103365099159572) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3457383) (lf 6789194542823244169252) (lf 1613957)) (node (lf 3154485291) (lf 86866653331484) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 112155421147190) (lf 14564335817) (lf 14564335817)) (node (lf 974931) (lf 103366441852984) (lf 974931) (lf 974931))) (node (node (lf 81604190059559036492267526) (lf 8926216220) (lf 1044956072177893432) (lf 81604190059559036492267526)) (node (lf 8781505959783715651750) (lf 102261024309276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 8486529206778466173004) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248886969) (lf 140752723771472) (lf 17248886969) (lf 17248886969))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 5972893717) (lf 5972893717)) (node (lf 3825655849) (lf 918821191442595870) (lf 3825655849) (lf 3825655849)) (node (lf 139103053717709) (lf 1022413881831981068) (lf 139103053717709) (lf 139103053717709)) (node (lf 3326217) (lf 6124994650483552600078) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 138547391594574) (lf 11208532131) (lf 11208532131)) (node (lf 139650795946142) (lf 1135001672419639340) (lf 139650795946142) (lf 139650795946142)) (node (lf 1908937) (lf 124809334931478) (lf 1908937) (lf 1908937)) (node (lf 3473723) (lf 14765490196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014184452) (lf 3539315) (lf 8560081975002093977638) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 963864884028997660) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1144031961552699446) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 107764756799556) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 139646432673797) (lf 127558114312296) (lf 3288473613)) (node (lf 11879686289) (lf 126450682937372) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854716100) (lf 1144039658134208590) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056379) (lf 17181728990) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776339) (lf 1026919680147488820) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648923) (lf 1026907583170691102) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 124804099375118) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 846767998940528654) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436579) (lf 117656804655190) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 9371783754641110941742) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958091) (lf 138003474497562) (lf 1958091) (lf 1958091)) (node (lf 3211591) (lf 6789095455934860443670) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 1044956069896192022) (lf 286731)) (node (lf 127005338427555) (lf 125353386082400) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 98962489393204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 1022418281623388198) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812062219) (lf 98964972404743) (lf 122058408591408) (lf 1812062219)) (node (lf 846773498580123788) (lf 98959670804508) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12322920481182758551622) (lf 102261024473146) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16443547861) (lf 1022435875420307518) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013756563) (lf 783720902088310828) (lf 140752388145222) (lf 12013756563)) (node (lf 11363716797751741530148) (lf 139646433181724) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976533143) (lf 9371981935014948159574) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358953151) (lf 1153011673955860492) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696870935) (lf 139646903238710) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 94564442882092) (lf 4228341815) (lf 4228341815)) (node (lf 1099005867797004452) (lf 124805710135316) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227943) (lf 122060555796494) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3375457) (lf 990906277566218266) (lf 1597579)) (node (lf 7046897705) (lf 1144040758115811430) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 1144013269855060020) (lf 5973286981) (lf 5973286981)) (node (lf 17248690353) (lf 124807187660848) (lf 17248690353) (lf 17248690353))) (node (node (lf 81000834017453136196747268) (lf 9060139036) (lf 1153049059767681072) (lf 81000834017453136196747268)) (node (lf 97318524477583) (lf 117653515976732) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 9298185936127558189114) (lf 5839167571) (lf 5839167571)) (node (lf 17249001705) (lf 1022435875957178438) (lf 17249001705) (lf 17249001705))) (node (node (lf 711652314142883974) (lf 95666437537838) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638441930791) (lf 9371756724247253647390) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210304249880) (lf 9371981942711529554020) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227907) (lf 999907978323214348) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552427150) (lf 1026932874152804428) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638307647519) (lf 9298113870836938735660) (lf 34638307647519) (lf 34638307647519)) (node (lf 57731273498665) (lf 17181925396) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506485) (lf 792724797103849492) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3211625) (lf 7305739405685070168100) (lf 319495)) (node (lf 3154468899) (lf 86867861291036) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 1144026463994478646) (lf 5302231115) (lf 5302231115)) (node (lf 679987) (lf 1022424879901212728) (lf 679987) (lf 679987))) (node (node (lf 96217938911371) (lf 6442680327) (lf 140750240579646) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 1144016568389681180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623764) (lf 116554675683406) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153056760913526968) (lf 138003609223256) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14563877015) (lf 1144009971790233646) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 86867459031070) (lf 12416622745) (lf 12416622745)) (node (lf 16913244364) (lf 138001326899212) (lf 16913244364) (lf 16913244364)) (node (lf 3260685) (lf 7674521152677973508110) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 139647037456462) (lf 12013854883) (lf 12013854883)) (node (lf 466993) (lf 9372080991117006307372) (lf 466993) (lf 466993)) (node (lf 893003) (lf 140754333909014) (lf 893003) (lf 893003)) (node (lf 3375425) (lf 122058541875220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384583) (lf 3219847) (lf 8560118003799113007142) (lf 1384583)) (node (lf 59926403915789) (lf 1035922479140667420) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 139646433181750) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 114361826566224) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 774706006252159006) (lf 1153029269497610302) (lf 5436219409)) (node (lf 3959857203) (lf 116554273030172) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 116554675732564) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 208915598884980) (lf 6493893502061884063756) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 102265185853586) (lf 1144013270459334708) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224227824150620029098) (lf 1134993975838244894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811043) (lf 1022408384407977998) (lf 811043) (lf 811043)) (node (lf 3326231) (lf 7674638246268285353998) (lf 3326231) (lf 3326231))) (node (node (lf 6641602578041397330052) (lf 1135024762902249558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 1144009971320078382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056395) (lf 140752723329050) (lf 2056395) (lf 2056395)) (node (lf 3375437) (lf 999883789738131478) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 990883187821690906) (lf 548899)) (node (lf 1035923583082487942) (lf 139646433230853) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 837768493180338228) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718439) (lf 1130507971215212582) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 86870344319004) (lf 1153025970023153712) (lf 11476770955)) (node (lf 34637904994343) (lf 954862082686615580) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758518798) (lf 954865382027067450) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523800679) (lf 140752723623998) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 918828890909671468) (lf 140752254009424) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 139646433230876) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 139646433230938) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140203773386943) (lf 1153012773467504652) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218076311) (lf 102259816349703) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309039) (lf 7822257251347178405932) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798918) (lf 16845864980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 972859988789870612) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 122060555894810) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1144052852273938439) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 9371972909123995729972) (lf 7047159881) (lf 7047159881)) (node (lf 140753461969072) (lf 1022431476434206768) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 774698310208405636) (lf 8926117916) (lf 990896383974686776) (lf 774698310208405636)) (node (lf 105015105904807) (lf 126450682740764) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586579) (lf 954875277631717452) (lf 6107586579) (lf 6107586579)) (node (lf 16577798329) (lf 1044959921408114758) (lf 16577798329) (lf 16577798329))) (node (node (lf 963857191810515078) (lf 954858787440328750) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424633159703) (lf 1144001175226859550) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 124809066274904) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 990910674673270796) (lf 3514795) (lf 3514795))) (node (node (lf 794655) (lf 1144026464464650316) (lf 794655) (lf 794655)) (node (lf 105015911243935) (lf 9298122878036193493036) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257893) (lf 1022418280549646358) (lf 15638257893) (lf 15638257893)) (node (lf 3424567) (lf 120958090608660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3457387) (lf 140750106165284) (lf 1368199)) (node (lf 11745468587) (lf 1144001175226662940) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 126450682937398) (lf 6107553867) (lf 6107553867)) (node (lf 2007267) (lf 124809469427768) (lf 2007267) (lf 2007267))) (node (node (lf 783713206245908614) (lf 125351036682247) (lf 122059079778374) (lf 783713206245908614)) (node (lf 3288702993) (lf 1026932871938015260) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785989) (lf 117654187327566) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153055660596461752) (lf 140754334449752) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 32437673631771) (lf 837768495663366196) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957909018) (lf 1134993975838097438) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17047478486) (lf 1022431474018287628) (lf 17047478486) (lf 17047478486)) (node (lf 3260687) (lf 6789095451536813932558) (lf 3260687) (lf 3260687))) (node (node (lf 88253503491431971867082756) (lf 1026937272199315540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 963865983540707374) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 1022418280818081818) (lf 909387) (lf 909387)) (node (lf 3547567) (lf 120960238354452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3441021) (lf 7231979452087373643814) (lf 1384581)) (node (lf 97318390292645) (lf 95661135872028) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 139646433230902) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566549) (lf 14765490275) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456909) (lf 810734803405406238) (lf 999917877283455038) (lf 11879456909)) (node (lf 3691405347) (lf 1135023662652096540) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 1035944469373648980) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664395965) (lf 103363488415756) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1946378261) (lf 5234933767) (lf 1946378261) (lf 1946378261)) (node (lf 9224227823600260169882) (lf 9371972897029367824414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859747) (lf 124807187382286) (lf 1859747) (lf 1859747)) (node (lf 3277083) (lf 1153022669206519822) (lf 3277083) (lf 3277083))) (node (node (lf 8412526040113757855876) (lf 9060483162) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 9371900848231422787630) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389501029) (lf 103365099675684) (lf 8389501029) (lf 8389501029)) (node (lf 3359055) (lf 999890386807996438) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 855787293628678170) (lf 1335429)) (node (lf 3288670247) (lf 1035953267547095140) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575462789254) (lf 98962489589812) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040927441) (lf 1022435873809694758) (lf 16040927441) (lf 16040927441))) (node (node (lf 13624270987) (lf 94567060045852) (lf 1153030368069730352) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1026919677798285340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412361) (lf 963872581281824826) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 1022435875822960708) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840616371656237060) (lf 94566926204972) (lf 140752254074968) (lf 83418980840616371656237060)) (node (lf 846777897163571364) (lf 1135033558256893980) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798001593970114710) (lf 1135033558256894042) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 855787292689154060) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014031999119) (lf 102263641866298) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 918828888023990316) (lf 8523341871) (lf 8523341871)) (node (lf 135805324288167) (lf 124808529051668) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408175) (lf 120956614033428) (lf 3408175) (lf 3408175)))) (node (node (node (lf 303109) (lf 3506533) (lf 6789149506826970382372) (lf 303109)) (node (lf 12416589993) (lf 810734797835190300) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 954865381221548086) (lf 15638012103) (lf 15638012103)) (node (lf 958547) (lf 140749300326448) (lf 958547) (lf 958547))) (node (node (lf 918828891648401540) (lf 117653515763717) (lf 999907981276004408) (lf 918828891648401540)) (node (lf 131404458746023) (lf 102259816349724) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134467) (lf 1135019264605634636) (lf 14430134467) (lf 14430134467)) (node (lf 16443580633) (lf 124809335406672) (lf 16443580633) (lf 16443580633))) (node (node (lf 3825410071) (lf 95666437832750) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 8412553054010376405022) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558312547387064346) (lf 1022399588180606988) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3211529) (lf 140752387670028) (lf 3211529) (lf 3211529))) (node (node (lf 794649) (lf 8926216270) (lf 794649) (lf 794649)) (node (lf 105015844126878) (lf 1135001672419590188) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638257865) (lf 1022424877619511318) (lf 15638257865) (lf 15638257865)) (node (lf 3277113) (lf 140749836845076) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335889) (lf 3359091) (lf 140752387866660) (lf 335889)) (node (lf 11745452195) (lf 837764092583575580) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 116554675683382) (lf 13758980235) (lf 13758980235)) (node (lf 2023651) (lf 140754334187576) (lf 2023651) (lf 2023651))) (node (node (lf 139279) (lf 138546786828293) (lf 120960776110168) (lf 139279)) (node (lf 11879702701) (lf 117653516173340) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217476) (lf 125351037239374) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007707) (lf 17181728988) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707987) (lf 98964972716084) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559987) (lf 9298113863140357341214) (lf 105016045559987) (lf 105016045559987)) (node (lf 139652943757470) (lf 124809469067276) (lf 139652943757470) (lf 139652943757470)) (node (lf 3227925) (lf 999883789201260558) (lf 3227925) (lf 3227925))) (node (node (lf 95119098552483) (lf 1135023663390621780) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161600707) (lf 1144009971319881774) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 1022425977399590938) (lf 614443) (lf 614443)) (node (lf 3260741) (lf 14899970068) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646737) (lf 3359103) (lf 1153029267886997542) (lf 1646737)) (node (lf 95119232770189) (lf 954858784151683100) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1144040757645852726) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852433461) (lf 15235530940) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 954849991481524254) (lf 1153049060707205182) (lf 1204243)) (node (lf 12550840499) (lf 1026938369496236060) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 9371972926716181774420) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139548161054572732) (lf 140746883760140) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1302559) (lf 8926216246) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 783720899605282860) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 1022431474152505358) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 990896381156114446) (lf 3277089) (lf 3277089))) (node (node (lf 56628540153895) (lf 126452763508826) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 1135002771931217966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389500973) (lf 1022424878559035428) (lf 8389500973) (lf 8389500973)) (node (lf 3490127) (lf 999903580947726358) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p38666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44be89783d09be3221c938921c9a1b05440434c799a361b9c6578b1b02b637c47708d1b0dce32bc58d815b0dca34c436c86670cba31e40b79293033a06540b88d0d0a3220a6298854c82e31a64259853f105220dc3e4888906b21764385416f82e200ac0b752939d3231e63738caf0dca34c41d38c78a5230a1c1c3528f8cca197434385c30d9e0c6c2c7528d85be4a2e30a82caa30f44dc33b91868a8b0d64941854489cf08940eb44df89be196427352898bfe1bc2943c307060a482a911c6e50c36488a942c6df05ea05748ad853f25071f2c3eb882aa5031b9435486170e3549fe37083a72311494e929871a902321ac408527d906e1ffa93dc44724f3054411f927781f6021a8c2c6e102b6461293ac7d70f9549ce3dc927190ba211a8f1c5e123c61f1a8efc6e1074e477a937c2d3054149b643f87c124d71b74382864906a949a68b98870a4c71b841c791dea3071b841c9815d24c60d5c2ef9182a4cf12cc29e52658dc205742a05263872644ca930c6e70df6196c1b7525f90ea20c23fbc87111021fda2cdc56b0b35497634b86050e05496e07980d2a43b102c2cb51ff906a47fa42ac82310aa48723b8c86d0ee149668e88066a4af220c38152558e761c0a929c66306dd494630a863690af215c2f0524f8c261c62926c615058d492e3558718a3c31b6c34c87068e671ccc439473b8dbe21fc441873b0e6621c441191e10b9e1bc28fac6df08a617f48fa52498cea463a923c2610be9491641a887b242e47fa8c6c6df106a47fc41087030e7618ec8c65243910220828ffc6df0a8214fc2eb91fe8e131b7438452418c161c2291fc6130e3d48f643988750fa1462634d8706906b1b6c43f88830e761ccc438882323111cde39b8834a47704240b65239821204da91bc6f521f948d629184f0a44f17fc9138702a46712ec25e8036a4631b9c1dd8720a45f17f4915451d84160b3a28bc51d0cc2145a916c60d0dba1a6c1d88704a4571b7437587a324531b7434b86050e09489e3d186f0a44b1c9438d522387721c6a910c2370462163a90fc5730aee084a429c82110a6487629e864b0bc1486e2f0829f10aa21d43cf52198bc221c44408852a42f1cdc41452158bfa484e36e920f0dd64846438873b104221fc8b0520f88ae182c36e863b0c7e1c0c8b7853ca41b21d4411520b88be117401b516fa2de208a904c03302d9481e338920581460f840888036a4070df41455201a3d222128ffc6470e0547f62ba8577006d47ee34c8702a3f321e43f9c85d0fe547de0b38169006d47d64418733104621fc39d88710dd618fc29e51f38dba1c128f8c5710d12163a7e8cfd102fa3caa8f7c1cf043147b613082caa3d715c48da47a3a3ae21fa39cc7390f4547a64358844a3cf094414f459b8816166a8f2c5e1104e478e42e8856a3c31b7c29e863f0ddd477e17a8354a3bb12bc27747038dba1c0a8edc53d08d61fbe41088810fdd476641091d7910221c23d0c85d0f41475610886190429474e02b82110c3246628e8c85b0e85473e1eb841a8653011411881c703e50c7e18f865b0651473602b8233055a084205bc043050e02da8e5c75d239321bc3bd51c785fe0dba8e2c615016e026413185f489fb13d427e8670a387168421f91aca38315cc2d185f4a37f071c0f851bd8d0e0c8a8ddc05907ba10628dcc5710aea0ffa8dbc23304620a2a8dac6e704b617d28d9c151089646c28d6c057235946c602b8235010d46be1df861b078546b610a8035083946ae28685070ce146a602c843f010d469e144919ca34b0d448d1c687064d4686145919ca33f0d8c0b5519d808602da8cdc86f0f09465602b9194a33308c402b81c70429465e1569192a32b085400f8086a327015c1198216800f0044003800100ce103439e87e590da1f928c8c6db231615041ab88210c82463e39d918d90e21bca8c5c6db0f821f2439d873710e220a48c4c53f0a8218fc8c3c5cf0de546161ad91838c9e150a8c0c0f701711cd60ea8734a2ff1b8c34486faa2fb1b7434d83b30e1545ee2248086a2ef45dc379887122f31cec3e0885f06aa177432851778b9a1744328835522bf218c43587c48fe31b741d6915f229a1c2a39ac3ed0cf602a42b4858710761cd43cb87f1228f451c2ef846ca2eb01ec29d517391021f028b8d1590ac945be3998882a2db1274227846aa2d721fc441873b0e6621c43e186ef0c82455a8a3c601228d450e2b4867d0bf6450a8b4c2ff064d459e0d582b1035145962b8858ca2c71dac4348754a2c31b7430584570e06191c29e515f8dba0eb40ab824b06b11f5639c87d4a2bb110c366515b82ba0d728acd12d105d455e37885d106a90fde1fb8036a2ab07b48a9c57107f616428a8c6790bfe1bb28a7c6dd229d452636e9148a29f1c1c384863b0b961bb28a4d1490e7621c4377863b0c821c1c1ab914d9106452e43a87c2a2931b743e0887f06ae19243835147815209d28a2c2ef06a9450e0ea8586a28312742b2513f8dba2084411873b0e6621c444186eb0b961c0a89ec6dd0e0e220c399882308a6180489d864b0a7944ee36e860d048e1c1489cc5e1110621d442a51378dbe12c429e513587ae10e43418685080144ce36f815d06b144c6169860d073e0f44382912f8f9e44b6440887e8dff1a2c37f512b8e6e2222894c3dd0841449e227840b091d) (ReplayFast.packedGroup 6 0x197407686d11dae10cc0a5856309462014400886910da206c3a8852f0a5a13a42b0841d07ae3aac2648dae8ac313a43728ebb00a213ac6e78ee9029a021c07b80f31aca3624045856102fe03224bcc6550cba4a9c4d285c90bca1d0c31b81dd0f0a1d742dc8ec901da2f943688ed70866052c2b18cfd083e260475d80f300a2021c0a68daf1b9e25e44de4cfd9d923b5c21986670cba13a4296881b10d220142528cfd1302146c0798e29829a021a67ec4630836473c0178eab08ce46046b24be599fa14d404380f3130213ec7744ba7855a084a516cc390a5926f608084eb0a5a049c4c6c8170ecf21b43b349798dca1b9c0bf85610786372c0c48e94927b49c4413475d8bee014c02c875d0d9624f44c0897890c321d4430865093033b2475d848d1b1125e6333805500b2197428d89bd1dae13ac75d493d80aa373a3aec0550dca1d746e7893d0666397a49ec0571c511d764c08979242626423a1c1dd0f0a26942d692a7131a28b43a186550cea17dc2b486d90cce138c1f285830dd720ec43588770dd51d0e32e8655131a1b4431685b90b9215e47228ed7127a021c09c834f029a36bc6e7803d020203ac0268ee1174e085419480351c1610041128eab085e1324033873f0e8621bc42d875d103a04640de8be49857070c615876a9dc31b9437383c1079a3a6249eced71c8a199c32e85f10bca0154029805700b2373c6c48e2905923aec28d829909d624f2659cbe50232326640c8c8790de1d72516c4a914592f96217852e945b153c7704a0fa53e1cfa4c6c6cb0c5a397c1e78e44929b040409347c39a2633642058d048f0b26942dc85c90b5a077495386e50db219742f885e50caa1e1431b87c30da232cc4a6898d010e14d4507498d8cba195436886e50952321c64c474ba3921d2a4a6c56900a6015c51c8a2d0592181434b894d131a080c5f285988f871f0c659c6e50dce2f2c659838f190145ae19d88851ddb21ac3db47c3934a1b2c3c285b90b924a9c8c98eed00da1f0c5d38e99057a45aa8c9c5e50f0a18dc07a806b134a1b2c2dc85c9254e45ae74c86e50be2179437387c307860b2410a803508363ba437286670cba068c28d85569ddb1b942f885e5010e46c40298a3905924aa26fdc67d10c721ac43186508f5321d43d44df18a5e1d54658c8691035310e43687509873206c615c8690ef92e9e37285f10bca1b9c16482c70786069477447c38dca1b9c5d34785934a16e42e485ad03ba4a9c372865d0dce19548b586d125561e141a7814d17961f0c16f8ba787823a623e1c6e7179615e40fb87c3174d2f2e1ca839b18852e9e3738383179637ec61c47c38ad21b64333865d0dce2edc3e18ba6976f1a5c3028bb70a352f96900870a976f101c38592010b2d2e9e3738383185637ec5db47c38d2e181438588871106217443a88470f8648746488ba718b227be12591de8f0b17242dc865d0caa1b4495585ad0ad21b64333878505c64a6404391a9071a0154516851b0c0a1a5c6f889ee8f0b17242dc865d0caa1b4495586e723264aa47768cb117ca310c1cf87849ddb1b9437383c11dd94aa637286e7078228b44a6898d073e4aa2956d2710f8d4aae95586e50dce32cc60683911a6628e43c28c80a5571b9451c86e70af20b8c16f8087179e0d3c1c181f7187a37ee0ea8dfa9be31c2c6f889c89007200c94fc86f0e953bb61ca8e98934b077495386650cba179432a86330c621b3c94f823f01f626947768087236201642d492ab145926964d28eed808a011c7768e0b0afe3aaa4d2c0fb0caa1974367823f05a24a7c04391b10bca199432e85a900b219d42fb86550d9e0d0437286d90dce4aac4d28a31072a0f4491e86eca5573bb471485951d754aa61018e16a54f19742f286550b8e18c4952c4470d9907760ee8e8aa53f197432a86cd02a21b3a0eec1dd0caa19748b586d0a51f1d2c4378768a2d73b842a6853119fb1b945074c998a923b82643c531141f155c77449fd93fa27e40434a0b9416283c043478584061b9437383c10f0931e68cd873e8f0b085c70b41dd83ba16e42e3928f0dce31e46438e450c5a1e1464c838305be0a0c705821d232638a264cc34f0636382c10e8e2923620b8c8c94c87843e08947148e0b06360ca263cc1dd0d9616e42e3928f18f2321c2f286371dae326477084c51b5e1324755804708f6101264cce450bca18dc37286d90dce3b8494f8c9919fe33f41e6916b24514a7e333865509c611ec2a751d18a5e331e03391d11039321e3739291251e077431687850d963b5c764843305a216e42e383411aca00ec0748c87198e118c94f84c508020f5c75d80512547052c2b192a180ce1294664ccc90e814a7e231929d8866052c2b1852f094a4a6e40d8cc990d22012663c0e9007610cc20283ff098a0f5c75d80511b5e051c033874310b620742b1852e990f359476486e50bde1b9c2428eab08ce331c6438cc9072a44bc91447859d9217bc0238043090a3aac6b28467135d077632e85e50caa18cc31886cd047e03ec22381511dda4a6c135828705063594705803b04524a742d9884f10de1e140ee830b06a14a7621584311d763aac02c8047010d4a6e3738386a53317c42f291b1010e4a5e02982ce8f0f21a43c35295944a28a4043528f8cca179437386550b864a3c319858f05060e0a949c0f5010d)) (q (ReplayFast.packedGroup 6 0x20047888be5077623cc2b988011e220eec0348077243e15cc80a8e27040624224dac7b70ae6158402386d903ba3c7432f865700ea0c2c03b83510d9e16b42b980470db23c4c954865f00ea0c2c03b8351008e1b642b989b517ca0eec83e836300d2487c00d807300d2034403a830b00ee0d447b2507d808a21066ca8df9061a39223dbc561008e1b640ee87b7108246043808069003e01dc953821107823ec483e90c10c1a1b6c45b869b04061c1450f887f0bee49228c0c841008e1b64034801f00ee08447d8880190020e6c1cf892e900301a403b801f04222004860c947129242062fb86752455200636d8045100225a44c3868705fe3c5c34d832506f20d0489889249e2f01143439168900348a4443885d108e1a5c3068043116e080c7da8f17100205f446a48b7930a19d48354841908201a403b801f04223ec402386d911ea1a8c5f2838d077e252c36d88b7128e24bc4988949127e24ec33a907785ea1a7c2599176916f01a403c8021083a01dc00f82110db61e1445b8a1f134627fc4f5867520830bd425989c18d4245da45bc2030db622dc4ce89c113ca27d446682510966115c0ad8544916f06f484088c1081622da3c2c6db130a261c4bf897512e217dc33a860908ae09443c248f580d201dc00f8211008a011c4c7894f144a28bc1e089a9072e15a4304869f040641dc82082510afe498c9568598908301a403b801f04223ec478886a317ca0eec47980690776184c03b801f04223ec402386d900e6011480a88f50d0e0bfc193837905d218cc2d6890910823ebe46a81b3120d210633a85f70ad21b6c304869f040616648c7884091eb0eec47a81b3114d3c460348077003e08440398043008a263c4a7896d145e1a1c17f8203064e0de4174892911d20b4c788817d1f5d1ede2b080470db201a400f807704223ec43db8f1d80ea0c2c03b835100d201dc00f82110cf23c744a3892f129217dc7dfc39b24553c7633c8043073e41ac1a18fbf1e3a41c40be92b6a0d726144c385f7245526d603a830b00ee0d44034801f0422263c4a78a25145e0e5c17683430ad2182434f8203136a0ce42d687bb0b321f5c42547b780d201dc00f82111f6201d418583510ac207748c087b7131e0f044a78a2f072e41aa3dbc6a317ca0e341df894b00d201e4010841d00ea0c2c03b83510f6e24bc4a4893b126a0d0c20590c08f6f19e436d87b70ddd4ade10188da8f6f21c43db8881130e268c3e092b584a2498a377c6db0ddd1ede43b887110d622043db87c1228a25c434f82031d3145161289144a30301a403b801f04223ec403a830b06a2011c36c8073003a006c0ee8f1305d24604351861317ca18cc1dd85ad01a205b47b292a9928e24bc41e890ea3034aa45124f1380d201dc00f821100e6010c00d804504b60a4478986a317ca0eec1b180d11eca23ce45081b311e53d9680a8f651213236c0d98908a02b22b40d988f89ecb0d0c10192b5202a46047b24f1380d201dc00f8211131e253c4748a2f0686080c7894fb18b721a944d24f1380863ec40be8f12a56b40540bb8fb0a56709e42fa52b183f20b4414f52af8b724aae3088632a55301cc03b82e9008a253c49482d303aa412a936c4b30a7d475e37690ffa3ae49b2877d0ff0afe43ba3fec85d0ff94a9e1cf839512614a6600e801b02e93c0e0bb817d1e0547268c787c0a32721f43ea83d0a303060c44b4cb3899232ca8afc4f70ce120f60ea883c8f2f07543cb507f9b3205f46a8506d861219c2835c203068641aa822c88b24513e9e9398e98907b17ec2b4867d05da0d0c2c2830f107a21743d64ee187160dba76bc24b24c53b2602180451d770b7c12b828c8f2f19f42b485fb05a6091c2c28271107621ac3cb4eab8b324ab41aa47fb85a61fea74cc2ed06860ce274ac5e90c6d397e0de8a129c171e843e34dcfa2be19423cec8810f3936be0ea8df89acb3aa42bf8eea99fb08747124a0f941e019a664c2ab05620dda63cc067141e02c25f2c6130e3528d602180450c6617a414649bd808a04541c58fa6936b0114023903f20de15fc83649a58c2216a24a5c555249d21168b987ce900315a40228047208a16642bf907e8ff7091c14f47f99042220441785648db315c436c475d908a21ac3fd45618ac2284a36cc6830b8616322b0c1bd11c1077637385e50be21b6437281dd134a16b42dc8561008a010c400875d093618b414687f88ebb010c02385ef090a1d744da48018ac2010c02389a50b7207742f785f70cea20042428043008e1b944a5875d136d252e02180470dce1d744d98993072a48aa400c1dd0bee15840218045134a17c4316828d1296200442a494b8086011437288011251215648c9213123d1fe62b48a03146a269c5158927138e092c34b86050bf6115c42a88750ff2210c44184950b321c2c060829d03f20b244a549798a621452429c85d107920067228e0b04da35923c2d18f10a51d767648eab08ce35923a8c6e50dce0ac41e245978c0a165a3a0c8690e82019a3a1c80703861f343c046eb89463324033456192f2195495389a50b9217943a1863703ba1e143ae85b90b5a1b6433485610d961bac2f2863710020b7c3a8498180ce31e40eb46eb8cea17dc2b4832503a61bac2c2481b907621ac43b48018dce0e0c74547519cbe1b9437383c107963a622b0cec90caa) (q (ReplayFast.packedGroup 6 0x1b945f2525b80a6496a4d2c5731349077637181dca51b095c946523f8dca48fa927c6e5249d492e372924aa3df015c8f751d38462474a8eac05723a902de07b80b68dff1b8c37f52218ae248828e7c059239d480e12d9202a473015491c52998c1647ea8e3c6e7238d46fe11891bea38708dc8e1525f812a469a108c0570421084e02b8212842b015c10a421980ae086220ec0590839108602c84208837016420d441980b2106220fc059083d44a602c91288e3b1b9438e471b8dca1c6a38fc6e50e3d1c6637287188e431b94390421780ae085a0f8c04503e10dde37383768dfb1b8c37e40bd808602f205cc043017107462bb81d087c715d41f140d580a6035206cc05301b116ae2b985aa82630154098413380aa04ca09bc055026d04d602a813481af014c06b40d180a60342069c05301a502ee02180ba817f010c05f412f80aa04ba2c7c5710b1d16a62b985a88b4f15cc2d341ef808a07ba0fbc04503ed07ce02281f283eb01140fa43ff808e0ffa1fec04707f9100e02384028803011c2004405808e10121b7c6e706dd0dc6373837086e71b9c1b943758dce0dd28a8c6db22a116462b885908df71b8c37d46f98dc61be28aec05322b93ec636d8fb0a43f015c90f51b9808e46e289ac04722691cae395801881df03bc21386eaa493034404e91d7813e17d28e4c41d0aea0f7c338504f8ce2044c827518f8bda099c1328671230312fc2608036a25743742b190e2a09f17b48274cb3828e0104659504f8bd602948fe503fa16a0f3c84847ff868620f40ea904f0b2a40fa385c6050b31125636e860b092a1c2c89587fea2bb03d483b50ef84ae03d407c82c923320a32860c3dd083541f632b865f0d9941de04f80d2a08b014c02b82c8a08315c42c786cf0476243280ac6830b861b327dfc5fb03aa09c27d8c6df0dba348a770cee100b2145a7d7c5770bda07cc1464f65889e127424a4f2b879e432a78ec69b0c1a1b741cf82031d321eec3eb888b0e151636341915d0b193c4e80d81791e353c4635386850a621b42783c5310a2d3b8635385170a320f7c20d46d78972138a36ac6d50ca61b5a755cf2702fa3f326b2c17702fa3c1a505c14f029a1b424d1c5350a35243636686cf02a20d4226bc68509ae19c2484cfdf02fa3ce2483c023004a05b247dc8fb036606dc58a48fb96de06f452a48f984960e9c8ef88ef8f961f5c82248b78db6472243fc913121e0e8c48a47c18ad6182434f87c090e72494489890f122a15ac304869f04060944755482184a21ede1d587b69003497c43947c1840616623dbc60d0f0b1b6c8eb47058ad220e43d38585061e16b41a086ce8de719d42fb86ed8db61bb22b0c5731f61124e3518be4855b1e1476485610db6011c36c84930de60ab44d0892304960e544c2869b23be1f2c3eb888b0e0a182c4e242ad8ac21bcc3c28ec90926011c36c85f70cea0ab43db839b072a25c23dbc6db0bee19d4376887111021f040228047245641643db85b921dd0ab676486db0dda21c444087c1008e1b641c6922b0f6e15cc35282ac8f6f22dc4928ed713451bce2b087851d92124c02386d900ea01cc03b807903ba1bcc3518be5077a1edc48381b714151ede3c285611d92124c0ee86f30d462f941de838d0db617dc33a87b70dda21c444087c11002208476b81b711f5208648a88ef05ea0d5c0ab889a900306dc47c47b78ac21e14764849303ba1bcc3518be5077a240c94c838713ea010c4ce88cd02ba3c0c7cd46f38db6011c36c89a9144a24a44c785f70cea472476b449390021e147648561008e1b6402281dd13fe124c379868705fe0c941a088210f6e1b6c0218045130a248c1cd90591e5609b41e8923d25111ede76485f70f6e211e1cd897f242625d23dbc6db0cea17dc376887310ea1f440218045008e4164795922b07a243bc13687b69043011417f8687064a0d0402386d9071a0edc7d786db0bee19d4376922b10e621d43e883d105a24abc48446f383ba15843c2880113fe124c02386d912c617dc33a86f30d4a25a47df89528de715840ee8785100227fc24982610db6011c36c89630cea17dc3768871110221fc76486f31dc201d403b865b12a60d441cd86cf245216e44b446f3871a48a44b485730559124e13086150db6011c36c807500e6011403b807912da289434382ff064a17dc33a890d1042197c35286a70d6e17d48ca8a2f13e218c422682cf093603044e586f30c0e102c43c87fd0925208613082ff06ee007400d816d04c20bfc1bb8155131e19d42fb80450d0e0c9436d807500e601a4010807700f2281c379887910e22174440884710423c442b99195145e0b3c34f819b1396106c7048573145e181c0238ea90cd615a46b2857f0d96487428a89f09e2317d4338844d095a150a486c8e9076e06cc48649ff8d46488a4dac7ad0f3321743cc48018f0a01d4185807706a23b241c58800855b18542dc85a9055a4aba400c04520ae3f2c18690b48f6f16e449247858ac2011c36c81dd0f6e20043c248f59dda21da3c2c65f0ae61e145f288f5254e3a5a3c2c06900ee487c32f8573071a0f041df894b0f0a251c4c28a1f0406389a3c2c06900ee487c2b986db0cea389c3c2892f1262252449d9077127d1e1636d87850406268c4ff904113d523ce22b913690031edc32f85730ac2011c36c81dd136a) (ReplayFast.packedGroup 6 0x8a492c53ad8cee4b429d5c74f0ec14ea61778356a74f09841bb53a587be130a9d0d25927414e8e09186a1272122061dc8880a7432074295539f8d021b329ced18f06dd4e6e1be86faa7331a0437d53978bfa1bc29cac10902614e4e32385d70a794e461a182ed06754e3e1ce8247269d4e36444887b229d1a4e3498670a717075433e8584a7130ecc3f553878bbe0d729c2c60d0e114e0e33b86eea7031a3437d537f8ba21bb29bec257051d4dee12b82caa6f3095c2fa537782ba0d6a9bac1d5061d4dce258853ea6e307b4193536f85fe463c8e3536d86ce19c29b5c45324c90a96062844f054a4da639c85e0a6cf1bb43d18706a6cb056c8c55363a31e0dd29b0c69122c94d7e2ed853c82e3056c0b851ff8cf21bb289fd13f23fd4d7617f8374a6b707b42c7535984060a7a9abc69f04061f04939d27306714d562b5869f10c520d641a8706a313183c8c4535384ce0dca8aac68f22a94d4633c86eea69f031430782a0a69b1d14438534b8e821d529a4c1550a8148d62579234a68f4a0c2a0534585ea0d5a8c5d18b06ad4d0e0a78134a6831ec43285207846a085a440c61b04c22202388c07f07fd1c3e388870f240e46d299fc2d307a14cf625c84e0a677055c1ab533985fe0c8a804c36302dd3e2e80481871f154cde0f68590a66b19dc96191d910fd4cce1258358a663096c1b7532f85fe19c2996d21711121c1a995c7330dd94ca633a86eca64f027406c532584b6471a991c26504ce48ca990c09723394c7e0f1828a900b12c440252bf8b6e4afa98ec3a124814c6e1ed83fca6331aa430b8718a62f44fc29e85cf0bae4c5637687a30e054c3e33f8862900b19dc664913f0a7a220c98747d78fae2012989c831105e1ccc89686ed0b961c0a988d12d0a7a4c3e2eb8702a61b00b4184530b8b6e1be436684d922c94c2690b853ea60748849818210a60f1e8c3765305839607ba981c1c70b1d4c061eb8418a5ff4b0c24e929da53a21ea97ec6ed24d20d5a2dfc6a90b7e1b3430b86a9087a112c2d352fb846e084297cd2a907fe138a97bc4c91fc94bd6906853ca5e70fbc3e680668b8b1a2437c458d8b8a1632978c86111051d1e90b8746a5df0fb496a52ed81360342975c68124a6112c36852e986f60efa973c10925cb053409752e3847e0d42970c73f0f26081296fc2cb059a097c10a52dd89de204441252db84461d0296cc26106dd1c160ea8704a5af026c06c4f2b9e5642b28edc5f923b54b56913887ea5a7220c906887ea5a317fc3764cc9a41a1ccc66452cf8e5a1d4a966c68922c94b2e04d80d2a5931a8c38c52c78a421b5238fc61b0e3d4b162a586f8a58717f437652c18d1e4afe1fd9164a57b4764377486f893a21ba95dc5fd25124ae68ec86eca56f49a41ac52ad81ea035a954c5470df14a7639b8564a51312cc942c4530a7949b62a38400a4cf08e40fb52538d021b3a924c4570a79489e26692259016209290ec4530a81476e1f68582a38b03cc06b5189848e20ea8c3c3d708394616395873090ff114c89b47058cfa1c12439c87f10e52ede36e8bb681df01440774c79807631e24dec30b137915163708544a2ef1b7c8ed515b8db6489a8abc6db22ed451636d9156a1df014c92442dd85ba43ba7d7c5711f5d44c62299184a24f0e9494241718dc205c2664c6db230d2e9e02191c493471b74898458d8ae216324a6c0ed2539252e34e921c91031b9492948758dc2456a437c607224d21b623884aa8e1715ac385486b8dce3322434c6e12289219e026894c8b2f15ac2cb48658dca252a42fc057174d217636e926c90b71a9c4d148598dbe499a273c03f09cd215e36d928890a305341a8451d84be147241bc6e524491fae36e918886b31b841ac45838ad2160a08bc03d022d076601f81d883b700fc0ed41d7807e075a1f8c04107e10fbe02083ee87e701041f940af807602ba055c03b015502b601d80ac816300ec0584129809a04a2093c04d024d04960268124823700f408d40c78096031a064c04b0191032e02580ca840f013c1034205809e081208fc03d023d08260278208823b00f408e4119807a0462207c051081d10460288410881b0144206441380a2104a383c6dd0e0d16662b585988e8b22043a247b391021eca00cc85b00311f7e42d87de8f23216c3c8474f90b61d3a3abc85b0ead1fa642d87ea8e5f21a439747dd90d21f723c7c8690f1d1dae434876a8ebf21a43af47d790d21fa23ddc7d70f751ec63eb87b08f371f5c3cd4815906e2052406c83710191fd641b87f49077217442b47ab90d61eaa405c86b10151f8e435883a8f9b1f343f1481f8f9a207a403c7cd100d1fb63e687ec905b20b442847a5905a1e923c9c82d0f251e2641687888e5b21bc39647db90de1f6a3b9c86f0ee51cae436872a8f1721b43c5465190ce19423a3c8650ca11d1642f86508bc321642f040678e8e019a39fc74500cd1cf639f80668e631cf403340198e620062397c72f00311cb639680188f971f2c3eb888b23e5208e1d6815d06ae193c36e83590bbe19242ec91f3110621d44118542a4831b7492043558dc20d521aec6e106b90d5e370835686b71b841ad46f18db61bc22a0c6df0a8114f636f853c8a7f1b7c29f45438dbe150a2c2c5690b09161e2b485868e6b180439a50c180b2430283bc05320ed124e372849297cb)))) (q (q (ReplayFast.packedGroup 6 0x53562b986ad0d25531e271848109c15226a488a8d257e1ca45458a7d0c164f0ca4454a98b5a20f2a48ce5b1502155451ed4d514791a4e25c86929cb7535451e8e5b151a52361dd84938e4e124a72dd2bf1cb63b4ea6d8a8a9cb7396c2598a829cb7535c34c8a8529221c0c44186810df248347698a7f0a46396a769d48d1505396ea6b94dd06f629d4a63869929221c0c44292bf29ae53741bd8a750d020df452c87ab0dba52a4431830f1cb63b4c36594b2a953535ca6e837b295229d2a6ed4dd27322a2aa6ed2bf29b72a0c98bc69909664c5aa6bc699257e536aa48d2bf0b965244a6b8a8d0d32536e54184b3262e5262a6cc1d52681535e95f8725150629f454594cd8966534aa48d4d5147a524454683bb250229f43038a88a9232a0ca6684b30bae52424a5c56b129553560db8a84a9a71bb48ec9248a9a31fe492454cfa7622092a66c6a114ed532e0a68134a913522438154c9889e123a37fc5470dfd4bde88492f72241454e3479152a98f0d0c53b54958d021ca437d8a770686497453a888306f60dfc8a59494a98b1c9437d54c3873647caa60c23905d152fe95f837925a22962a5ec303064d52ee07d82e8a97347cc2ec8354a96f1eac9fb8a76a96b11a424d8630a967074c0ea858f150d52c62da86110c6152be309924aa6834fdc1769340907f1fd441f54ad847a07daa55c445080952a61768a76a57f4afc54254a78b6e1b4aa52c40b2532221c3fe848ea947048419d549fa492527690b887b0de14c2e8ec853ea57f4afc545867914ea19d4543863f0ce62a0c53e9249242e21eca4e52bfa57e2a343518723249e19cc95f8a8d0e461bec53b8a7d0c7e06dc51e855515062a0422b853d104e20ac3fe9275261629d41bd837f292b525453c530ba57e2a3439186a30ce619fc33e8a7f150e4aa49858a7b10de2a22a4bc3410a421b42422c84507a1525676b8a58a57f4afc543867d14ea525454586730e521beca4f837f2946296295fd49515164afc31f8673294a29d433f8a7f294e1be45419285242e222436c84d9202a1a94a4b54a7a92a5262a52d4951516527ca518a5906fe1ca48bf549fa92a2a2c31d86730e52527aa51c8832296525454587290c8219cc37d837b14f20e54a50c24b06a9525633986750cf22a1c53a949511061ccca4ec5c30b1e07b442b8a58a92b19d4543867324ba2a242db93030ac14afe3398a7b292a220ca4e8a8b0cee19d495f549d8e52527453a9495110618ec339949f8e0e1bec1ca837b14f15276a4a888314f619cc33f867d257f29fc54392bf292f4974544549594f6525ca4a8a7ea92f525c541549b84962962a4bc677151619fc53a914b241a190431f853d0bbe526c9db9496a93719dca4cc7291515525e53c839506a95256a4a8a8b0ce61ca495454958cea2a1ca49c3fb0db1524629e921711121c1ca47c39b14ed523629e854708a629eaa45c6630641522634d8a76a90f1984369536f8dce4dbaa42c6770dd90cfe3e0820310961eec19f54838b920ab404354818b72107aa3fc10b021a508635f9420a8fb0a74102547b829a1b0c35c9479826651de086810b0ce151d600a800d091a032420694738fda1d62a38c25f041e1864163546f899251b6080811aa8d7179c242546988f217d23a1c0ed0e861282a33c30504ca0dd2a32c595040d518e076877d038605fca045461807603a4398459d8b3a106aa2fc0e500760134080873d190e515aa2ec031005a05caa2dc17d0161516630f85f4a8af05f408c5455820605dc08c54538d221642a28c43f0b42106aa27c7ed0edd5136028804d20051e9630b872085b31cfc3d282d8a8970e7c1c88397188951262b19120a88f1124223808501060d4434386cca88b04940098204a887179c243544188561d02a1fc5f3051550f623985f4a877089c01f804d027e4962a1cc147020213ac09454378a761a14352867089bb135426e8670a86b043c04a836702e550ce3af8754a863162c200542f821e19c2a16c101023150ae0e581f2a85308c41085427822e003405554258a0604caa11c6830b1d508635a8670a83f13a429d5417a82e0ffaa0ec10302f60462a0dc09501715066050816ca82f16d420d47638f121d8aa0ac3d7230e16dc2005413811603240569411a53e1d4aa07c117277e049aa06c07b0955502e0828165024e1dac3ba5409812603c4069526ba25a45cc93547cf8fa21f3c8a5912d24d5501e3709403280b20ec3e3888724d5500e322864d280347cc9ffd14d06a94ff604b80f901714fee11c81f2a7f308ec0f853f785da4fd61a1830ea7e7061c09e93e3020a1d543b58126a7e3215c9348ed6a7df18345fe53ed8b9647ca9f5cdcf10d14fa63248354a7cf0bd463853e5820a04929f1c08f01914f863b581249f5300f4020803f1f514f7e30682510f094f762198ec4a7b73abc70f85951da11d4607982b10ea243ba9ecc73f105a16ca9ebc6c70c694f5625984af19e54286852856321414f4e8c085188b2f1a5c91492010b2d4f460898036a30f10e48c353cf838a075a9e6c28503e14f2e15880f305d14f1e12d93c727354f2612d8372a78f196c1ba53c58f461bc29e1c7a30ddd4f0608b93bf990e1da29dec09502d94eee30691f2a7731eac18853b78d1a0dec37d53b58cfe0d0c17693b3822a0c429d1c39927454ec61769354a75f) (ReplayFast.packedGroup 6 0x54162b98a7915222b2c5538fa78d3e0e5c3e082031f4d540e2b885770b9207cc2e385e30cd617b42ba86570c6e0a3423f83ff29e61b2c271854a9157197c2f186570d9e53ec48648a7914e22ac04355019142228c04354ff9daa158c76354fd88f611041ff54fb85ca090c31954f98cbe178c38d8719033a05ba477c65727491f0e1d588ef10d10b6e3e1872905b553de6ad817d1b4546b61ca94dc9beb37d42bf8e4e9f5f39541e78e3a85b73ebc16d91aca5d7080c70a51ad872a3a5a16dd2eb1dce195c37c87010cbe178c33585ed0cda15cc2ba841b29ee15742ab81a3033a146c298854b02260b6c0218287016641148fe42db8cae1be432f857325d615d420d8ee70e0215740d1866b0aae146c298854b0ae21004a7b837f0bd617b42bb848505b607cc486862d05190b6e2f691ad05b608ec14654f78e020df41e052eb86fe197c041808506a24baaa7ac5c70c614a9632f865708924a92a70c23b03e549ee0a1822328bd46b632f94f524a53ebe32b86f90e020df41bf865f0dc626748d694e124f6494c9758faf29eb0904a79ce5d079e39027d7c5e329da3ebc31b94f188fe53be07c84aaa9db0b7c1e0527b933e267432f85e30cae53b4366863124f618caa76c99f0cbe19ac33685730cae171c365824310a2146464f91c929c73acc76684eb1b9153861be94e0a35b0df48d694e19d2e53761cd8c40a96f0b7c31951ad86fa0dfc8d68b3d0ae632a43028697182e1c04371838d034606940ce91f3110a3bb41c6899f133a197c2f1866b0bda19b432b8c4107820bb41a1833903f20b24143904ea35b06cc56347c386fa197c2f187c3158e32b4391871b0e3246b40d98b3ca58f056465051ad8ae632a42bb8575077a1554620821917c6323c2108c9f0406102c70d47c386fe197c2f185670ae215cc3e18b1316222a7458b867d0e461c6c38c838d160e46b49d487c9242e150429f845309622b549548af0a35b0e3417786e102ba293c1de855515662a1457e869f10d212cc6e747c3a35a056c0ab87c30e46345a3e1c65f0bc615cc2bb85750f86345c38d871916ca0ef42aa8c6904322ff468984210406386a3e1cd170cbe178c2b9871916ca15543e151ad8cbe178c8d692c70e461c6c38c819d1bdd03be24680eea84b090c1a852c78cae4b1c9d2c7290df14d6e04a91fca58f1bd41bf8c35258e4ea41e68e41050e358c0be8daca58f30d46d687c9242e1f1c3f985711a4e19ac32b817d022a33ec9548d17198a17e4229846d0a860f9425984e30a62342a8d6d1ad238706cc5b851ad86fa1c8c0b78dee9f2b20ac93a83569f1b115c2a04f8782b64ea27b6c725249d3d8e348935a8a2701342898f549b13331c29445139b12361c028804f1f0e3db47b185a10b4a144c36686cf0a0651ea7c1d16506513d8e0278f6d00a23e1c6c48d871ec6085401881cf0a26142c8d681328a271a142894f77829e50927b1c0511f0e02140408f631f1a140c20e803302653d8e0278f6d046a08dc963451380a23e1c289850f1f2525961eb84008a27144c0278f6d00a23e1c8e18f9512ca3e347bb8083010a04cc0188f6304293dde4b28f8d00a23e1c0278f6d23863e547bb94e302653dde28980511f0e00cc018841d1ec73d0c0288f87009e3db42d186530d0e44d434194b71f063d8c264857f13b125960288f87009e3db48e18f950a261a1c89a86c30d063d0c7c18f7706523d8c186857f12c9144e0278f6d00a23e1c6c48d870a26053c281843d026600cca3b85a50839144e0278f6d00a23e1c6c48d8729ba142ca7085a528ee4e94338450b8a16144c33854dd809e3db4a7680511f0e073ca6e8214a9db08cc11a8f75079e3ddaa72c77b190e045aa70c04f1eda0144a708f86a35b020c04091aca9c3470ca7094e3829a1b52a70c133238600c436a94df846a0852a6ec5a10b4a1b32a6bc1c703dd4aa634592a8a97f03dc8ce54b783e60ca411e85a8a9670c14132836ea92316ac97d85a6a913164411e91649da703dc07d848495131acc35e867094b3189c2fa47f7a9122a343fb94b714b2523c87e4a59a9122a34a5b8a8915021a6495f838d0e0e29dc44287ab29ba3b4c3fb92bf06f60df43408a7529222964a5993f6a96f2a24a6b8a80a95b12cc2a154898fee184c51e86a324612a26a448a8d29c22a24a718a8aa92b17dc99554898fee1c9ca574a898fee2a245468725295d2a263fb86a70e521a04a7486fb06f652ec544925d110a202c3d594910d9a5254298948914fd524653a8a590b8652b454381d520bd522653a8a59257e432ca4486d90b8640541f294b30a421334327830ea91329d452c8a8703aa417c72dc23b03ed1fdea488a8d0dce396c54087f705fe1a1ca448a890d2e181445188a10d4e463c53b839b23e6220c39994b729b64dbaa5bc7f706f652fc54554898d4e537a3fbca75291252445468e5b15024afca728a870fee29640ea94bb15124974a5b8884a977158495794e7046652ea3fbce5b15021a9ca449491151a4afca748a8b0bee53b454485730c2216e4a7385a7236a29f424d8407089a182c24787f70dd953b6a4494e915165244546925d110653ae39986f2a9d31a049cd54e78c2216e431854e58d4e410634185c32081538e95f86eea9c321c4921912d14fa458454154df8ae618442dc91ab0b4d536e1ba819d078d)) (q (ReplayFast.packedGroup 6 0x180465b85c51e3a11ec36c4f1d975a17ec67a8f1d19f6184ca58c5c30c613c765d68601196e17ec67a85ff19f21a242e294b119ee2bc467785710dc658e464b8f1d17e6185413085f508ea1b62a58c5b5296211ec8b24f1d8bfe33e42fd8cf522fe0dec6128f1d18bd58e62e785d1072a056c9a38358ac6f58cc34d8c5eac6b0bd462f56338b961744a004d0d847e3432b18c23903dd14162828132ac5f21843da8338ac5b163c200562b81f202fab14c43b083d589e0c992caa55b06849565625810a020c10880310265588e0f7936103e15886042807f0c2a0ba2ab2c2230afe07660e281d8a3af03cc06a956523ad587e13182c123ad587607a961b83364b2ab0cc0f72bd54bb607992ecac2f03e423f941aa90313eca40561583065582b09c5e90515584607a80d4a2f709048bd40a1814602842fa560f88f61364ad6560d81461182b05c301006d582627d8558ac0f03ec2555429838e50a2b02c0f50955546e177957f2a360c42b01c6ab17c95806393924ea65f1b9c99755ff8c360ef438d55fd855603cc8774469889e11a2afdc6590cc21b42afcc5750ae619ac32f85152b7310ec20d5587ab0e0414adc55f798861d9c06482cd801a0492162c2cd0bd20b12321c6450c86178237ec6810df957d65a895f38aaa335aaf8c88b0e1157be8fe913507ae19c418280368b0f21e44298586abdb15d42b88400abd702548ce55e98166097405255e78c2218d2aa6c1012a9950b609d942ca85f0444a1755e58116037405655e384fe17d2af0c01703b1577e1ea9566abbb50f405c55db808210b492c474b8e9602b2aecc43d010d575e0479588abab05e4046803b01da04f40c0804d0e621cf43b38771253e0494093816502c6550c05684b32ba73b5c9419284aba30644ac455cf83425022ae6c43b0831572e92c881d0a5956deadb8118ab931fb403355c78d4a169aae2c4630a95570e92c877f038554ee07c953aab8303d406955bf8d761ac4a3b55bd82ee06040e155bb8d6e19c2a27d44f082156e68b18124ab6f1d9440f852aa9cb53940e155b582f656a2ad9c445080156c68b281f2ab5f120405c45898d0e1622ad6c3d708720ff2ad5c47d095556a604680acaacf109c2064c2b827a06046158126aa9b04ecab3954cab4f08d41a855a58116037406455a38b8618caad0c43d0831567e0cd9408ab3b0424099559b812603c405c5599a8120edca925597812a4682a20c0512881565634382ff09f9564e00e8025010d0c7600d8023010d0c5e18e83170ce156360cb958ca84f4a7ca13559187b20ffa979c05107aa4bcaac7c31703e551560a194548133025c04c85f4ab1b13fc9ca458b8b160ffaa18c4452861562e14e80c6a9af08c4a6b5589891a0322ac3c18d27c5552601e9548ab0b0f542ca840eab0706649765395829e4e52ac0c0f1233955fe1c88868a25f0ef410842b58d360e6c1a1912f23e50aae15582b50be955f60cb9394aaf713ac093557981f211cc04c80baaaef040c1868116aaeb10fc2d090c09873070c61c85288b131624194557380fe01f4200803503e555c601f8141009a10dc9d7556f827a04140c08c2b0249326608c8c990a5155b601780d4a2eb01fc8ba556b843a07140ed5569897214c434284e2aacf4efc08c40058fd24964002840c820f041408387470a85559604e82ab01a9472e0e191cb02314c0621c9300a2f703ec8bd5563855e084c01680d4aac3023c063555f9e063bdaaaec3cb1cc5556e2758dccaab315fc67a545b81ca516aaabc09b23f94fce06f93f2aaab378c2b18de0a6b754a49ad54d189625342aa9c0df1afd0b6e32b82db2aa31ca437d4c218b2a3082aa7c13b2a9b040409255398afe37e2a9ad5351d4e10b47624cfdaa7233f4703554b8296050c6d05549a4b21d8408c554781e2024c0685545808a010c148554381ca550604680aaaa7f39241e78e2ea7f715c42bb93faa4db49b41ff553d9ce2158c73a553b88fe02e2a9cc229044637caa9bc041007e37faa9ac43508623a724c0c1c5130139b62ca8e6caa6736540bb8dda98f3119c63c553181ca03b46ab5427990e509aa97cc87023d54b601e80411b3554ae6a6817d1b2954a6011806b0171549e76285631da135be0258d6eaa4b024c06a4e0d9c1a38f410f8e249c1b08b41118e0c94eb10f453a4ecd9d82158c76655239b42158c6cf4de982ee37a2a90c1771bb9547e0bb810319652636093898d0a511d2e3a581c2aa3b15c42bb94e0aa3745cc3d34dd19bae37441868d8aaa3304f4093551781aa54561e081a6aa2701440268dc0aa23197c33585730aea106c28d550f9d7e158c765550d86b6177c2a1550b8ae215dc11e81f2a44b489426755099d52132476a51b9896614fa477c2e70c6d22ae2b8857508024aa48dc42db91de1bd416d837d06fe1b8c45555058ae215d426c8400aa0720b439f4a758ae615d427d841c915706f445548db85320b62455c573115616b42e385c92a060a1c17382df2a0a236c5508a8f14ea0bd41c787c104a2210ca7cd14b06a9236ea82865f0bc619ac336865711b6228453b88a32a020e3c5058e97077e0f0438c94f9034a413a46dc2ef04a20e441aa87c724e2197c2f18e97077e0f04432871929f2068c0d288db1f4e1824557894b1555236e32f866b0cda15cc32b88db11ba413aa83c34107a1) (q (ReplayFast.packedGroup 6 0x42aab83c39118115c1611982e884bf146428b86670cd6130425f805904bd5c0e1778c0ead3b0284b4e57019fc605f479e56e5adca0ddab7fc3690be95bf62da8634a4631aac2aa9230938312bc4e0425f84be17d29b9d28326e55bee31784848a8b115c0ae83930a8910162208404a783040409d93c0adf30284b5756f787724b62b7ac2db26f15bce22184048e431aac30d85550e415bc624e87f910fd5a7e02380450b2159deb3b969e8e430ef439052ef89624bba651c3ed194553960bb94e4addf071c14656ad8bfe4b4416982472d5a21e2b76c56b0c0e115c41d47b18f6221f299fc397267d5bae30a83c6ad33091c1699698add3026405e49c18db60e3c17a89c0a2af0bd433b9156adcf10dcae556e584b60e2a836c4af20d919362ee864d06a9455e2579156adc705740ab8b0e86e70ddc1b982ff07154216b629084adc315fc1f856df98de0e5c60054878cb2521ab6ec4350e815b6e13083b706e55b6617f965c8547013c02582a2adaf196c33186d2adab0d0c1e856d3a4d24b42b68c60f1075455e3509156ad9f0d0c18856cd82b65a328c1d1732486460a2d5c05700b216aab65c5f305191e4610287910ed95b260428212ad8f03ac16c56c58796424a401c80309415b0e0e382128e97023407281790e955aa60818116a7834f0409254e58206050ca7244d1807a0104268506d8ad65aa2131c033006a41b212fc26304be00dab60c6e105ea3b5c3508dcead7f0e441288358ad7b49c44a556bb871e4d12b5cd28306b15ade906914b0a865ad62ef8358ad6702540b956b18802122aa86d24322e65432b57d42f02e55ab63cc8272ad5705dc80e4b6982b62da2b54c69d10c55936180964cad4f1d04a31564d84b25932b52c5f305215a8e022804305255a863e883d0ad3f514c2c7844507f95a76a178174a6e31a449b8569b8d5a2692b4cc0a90c0209cab4bc08100f60ba205dc0f701755a567e3817d1e415a4e11f82e887b30f64230569183f23a62b47c25b05fe0de41ba532586f24c92b46c4b12d17115c2a143f78d220fda23bc4770be94e9e1dc93a6ad1315ac34f82032c5d5a1e2298542ad0b026405c5683a7ee2aea2a8c4c50aa15a0607b80beacff179c241567d88861002b3dc5b72cf31a942d4567783ce00da904c02f241159d61ec83fcace70edcb2b567180ce201c250566f9f6e05dc80c441780b2105c01b566d81f257aab35c0a3012a121a861d42f02d942f68618fbd099242f2b34c4b10a85599e147959b26f5130e02a8053035d0f861f084c2a4b70b1c92d82ceaccb0c140188376acc7122c24380472415598636f84b110c10fde8b2942303ce0fda852c591291207ba84cd0a51f6e132484c565f87424782b2ec261076e0dda898c3a10e11178622985e1107649d44139130a5eb47ec25992f51105596e04a80bcacb3094417a82030f730ce414f87a10f714ac6308863525622692a45c65329154c7e12c931e987f30fc1ca838f18c530fe64e839b187d595e13091c6acab532c19156538d3644b48b991f30bb2498a97ec6f310e245cc89686750bee4bf41ac86492ca317648f9564f8bee19d42c2564d83c607429b4c45726d24d3ab25c25b0515592601894669f7f0b4c1238fbeac8f0944379926924c55916376887122e60e5434d92630bb258fab21c61504ae0b7c1638329051547ae43885d923d559060ae87090e0e17642eb86470a8900c6016803102d93c360548f0ca4c3096c930563fa60e47ca99dc2ef2675528617794a0854b183c1524107896e041aa41c5c7290550de2b99436a6c71b9c9b1539d8dce4e725dbc56b176d472e0a191caab6f051cadb52f3884a4bca002c051000951ee2b9947aa31f1b9c8c751c980b247228bbc45322ed1f2e34d87caab0f0634ac355958dce5652615c1051855574607195d0abab0414aea55bd827a56f2a3ac0e328e9517e09e945ea94b182ca52433f8d3e0cfab1ec4410955500e2e99402a5ab12c496a52ef8cf64bbaabbc1452aed575e07195d6ab13038cac4558588625612abdc1412af54d6e021935aaac703ccab154578286515aa09c0dd282551be0a0946ea8cb088ca325415888a5052282c14f0a0957a622f95e8ab3303c4acc558f8476563a2c5c4450b154f3e10e93ceaa8705e4aa1459d887e16724a5c60712954f1e1be93c6a79b08e49e6470b8d2e1c2a433c13b10cd2196355886490bf08cc42f48378c2620da53cc7f714f1560604995808a27012c289496588722592a92c0f12a49541622195048f4b1aa43d253378d224cdab1dc43b2181474e0e391d2a39f10e48e751bf808a46fa3e5c3a70f96477ab05c3032c1532660a38c98908b0e44422957ea6fb0b7c9be5635a4ea21f437756018d4658028f5d17306a917160ad854083db07b464b85c5184a0bbc57885cf0ba233bc0ad934706b51716b1a8cfb0b8a47ac67c96378e4a4e061bf9380a3d717142fb8cf5196f170c7b141ed8b8a58d467d861304b658ec67c85f70bfa33d465b91eb2c6e58f41bc81ed266e11dc148563dac7658d467d8cf90bee33d43518727208158de2fb868319e958d6b1e8c972c6a0e54b1b563d8b8a58ec67c85f719ea333c2e18f63184a33bc9a8873b10e2490c8b0563b8b8a58e639494e88b8b2eb42ff8cf90e52171278ec39502b61f2c1ac45c5975a17ec67a85ff19f2) (ReplayFast.packedGroup 6 0x608690b8889105649d4c0fc3950bb160761d192b50406382c14f581b847a07c2c0cc30504ca0ddac0bc099016d60567fd81871ef5604e12382d305f95dd6896924309665dd48fd459b8c0e166ac08c6972629603e34c9314862719fc08a8312b01b17f48ff580b8f564fda9b8c37905fe4dc2c04c095006d601e32786470c7e5db61ca91ebac665db48f586eca6071a1c02283248b531aa430b93030b5160169349792b007013c4c05801887e106abfac5692fe920fe2fc883f23b55ffe0e48268affb17dcb9f57fb88e218c2bfcc27b297d581e31896070c655fde84d857f20955f7e0de8b20ae0b03cc1579704ae6b0e6cb9a5311a4864c428b7c8f322de5f7abfac5fb23115fce22f94beafe30e841cd8a40afdf0e7c384579987361faa9c2c39f270952163d18708a0e717dca42483f907e5e627bcd08d1ef20a6483953e9a26e485c9c645d98e121c1c2ec93e8afdb0944b685405ac2618da8efc6dd0c16113ca024dcf8dba0bd46e791dea5fb0e5497e57298d365ca2bf5c69910095fa634b8804afcf5e2c8ed57e58a46429ab5ed6bd104d5c9634d9724a47b48f4968480190021bbabf1c42d0dd543fe3068251075643fc9c157e1a3e61e8c9c157df8c161c0abeec4572f9932be65792ef19115f6e34197d98c261a8c2c65503aa0616c2bebc43d08395f5635386d2a4f3191c942458d8b86568c80a858d0c6249e436757d3a75650b2be8c67525a15f3e7c9818720255f3630592f4af970c6c36a51778c0202a48bb57c98e524aa29d2c8f3022a12c49124ca98d024e92565cacb19515f1e176867f10c1530e34d94c2af8b12e42988518af871554b0051958a8245bc3f5420b84164652565c1bd15950a9e11981cd054e08424c0c21d130151163b5878f28895f0604580c6af7f0a1cb0c57bd826a04bc3539476af771a0437c57b98886011c02980f31a195d4e8538fb90992426a85dc3cd21751ebeba987ae84cf0bfc37382612ce60dd4050816c817b02f4b2d826706e95ede3128098af6b00643bb8162af67597433692872e255ec61ee8460af5f12cc924481bac9e206c37957ad82b63e32bd5c8330ac95d5e30a825705be5d5a507ca0f2a851d1630a825705be1d141475757aeae0b22bd4c1012a915b4eb698ed6a3e3114c41d4823a3e2535c2d443ad875a208aa7dc2e529f55c4e3739712adc310c4b70566584ca5992ae8c08f2ba151d62139474af4f1a64bb856f58dc65bd28edc67b23b54e2e2fd938aa4c30df4930558f8396563a387c6e70e1d57be02c95eeaf4b050caa457a3ae3203cc0d757a18bf25e62bb0c2f52ec24ad28f1c25123c64ad2bcfd27d0f915e7622384aaa9370944a4d579ba42e23ca279c051009a13cabccc3ed2f2f1274234579590621592a05c08f2815503e080940eaf2709441aa57918a2e10ecb84578f85be0b22bc6ceed28055e2e40d86ecaf1316b4bc0578787ae0ffa9c3d14b241a4e1abc2c68f22c95e0e16f8634a96f1854a5b540b831a502abc0c49b0c69532624e94c8adfb1844b7e498d828226329c3d3870a855ca617a86e109625ca2bbfc3c103594b4e96991f2ae3b5c74bb8566784ae599abbec3e509c95dee8e7851aac8310dc3a0482390464534b20577984ae185416f82c6aeef49d444587c9242e12cc8f997758bae150abb9c61505914d160ad9344aee3182c8f9572585ea0e9cb92576f84ae0b223a2d59b059110562dd86ad0c2210542d342f78ade0bdc3a2567784b60ba2348c6912ced5db6b19963ea7db12c49f6576b82b62d92bb4c10b026d22de45b83548b6b18442da53eda7da17342e9963eaecf179c164534d8ad24d34379576580aa014c0d353b9a77221dabb1c24b0f9553ee11d961329f55d8610187c52ebf3bb419c575d896212bc682575b80fa033606692dea6bf21dc438886324864d7abacd477026d5d5eacd828ca6ff452c399937f06a95ca693f9729110a174c4315755846e085a9f6c6db10c2218c441887727d95d4e40684ceaea3183442ec85d22de47ea346c68d06f64dbaba7c0a102e55ca636f8703110a5ca4441574d82ee3f72a00c3ab0c1a0944a00574b90c6209429e5749a2e620e22dac5b50c655b4622b96d08e3b156438e57478dda173cb3457458bd20a3aba1c2ef0ca14fb69f686ecae8344b48b994b88f6f092c2ff87b6ae7f4ae447952b7a56e1bbaab1c2332ac5470e8e18b16ae7b58acb408636ae771aac338573995aa0fb458857378e4a1be2b9ac60b2e1d5cce9aa87c4acef5a7cb3b5731863219c29acc24705a64d62b97d12d0f293f160bb8fc4864f0114193572d8bfe591291ed23d267d52d62a990e8a71f0e7c9dd521b85a64e3a901d2030c56163a3c1c6ad26c50bf62b586090406486a17dc2fd05f61cac3c181d6a58b1a34962487f8bf20fb4229861310fe209c42987f323b616b4a5a572b84ae0b7cb33572990c65c9e906935e8ca31b743285725ac665912b91c5571fc94cb6996885cae2f1834b8b5721962a5c7e3798b109f573eb437a8faaae3b45bc92454038f8a500a328c5dd0ca2218c93a9403910a52e22eec5dd28055c6e1cf8be2ae3306bc0d5809b01a95c5e3058becac6b58d443457158c1a0e7c9e191f2ae2718549235711a1c643542648fcaae1f17fcb1f570d8c2a4de2b85c43f0a2d5c2628c8517097e106a864d0c9079e))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac33685710ae615dc32b8ed1085e309c10a95f902723894038807901060d44c33831b1b56138c7038147099233fc631873919f6340c2c08bf7036e2d844c08bb12da6327471eced52cb9260618d8e070616013c13582df130203ac71e4c278abe08d4712823f1c7a08ec7038ea71da2178c2f68573184e5d246d584c917621ce41368e4117ed5b1e37a838a984f157c7688ea70cd6195c271855f1b5609ac2af82351c4a013c11f8e3d043610bc0208573028e132439c96c68273157c7538ed1085e01042b98577042a389402795f9184e09acba4978f30ce04e41a8830b063636ac7038147099226044f080db010d04e6027842f0082157c1a085710ae604e40a68dab1b9a132467f8d0118c6340c39c81ff066a5b1cc3058678abe3a0abc7c5e30bda15cc029978f29b55e2e2f695450bc6021c173863530ce0a2aba4c66b0cae138a613c55f0aee15c40f88e070ae608547128ed11d4e19ac32b8dab09c6132467f89e313c22ec439c81d517ee309c1a7808705c65e2aafcc55f2a131ca477554db932228c41018950a92b197c32b890c9cdb39b470952eb899236aa8fbceeb1d5215fc7044ed582ce05a48fe4e8f9cea39a42648d9498cf19eca844bfb9c32119c6a24beb8bda19b4a6d83c0941706741ba47399a02080c631455f8d8e15cc2bb8243042a16b42f185ed0ae21ce42af8a19143a349c63b8a0b17d6611c1a7950b186a20f45e482db05be0a2c14682c92b320e125f5c5e30bda0b8c16480f50c6d282e2e385e30e7217b42b985770486085416382cf01e6157c63b85711a4e287450c85ad010e5de41a78bc9107a30d22afc7390d8e1b2c2b98577048608542f185ed0abe0b1c31694fe8abf1ce436385730aee090c10a85e30bda282c31682c90abe0694773455f8e7217b42f185730aee090c10a8a0b0c5a0b2407a85c70d8e1b2c5f595110abe3b9a5f5c14d2b264b92505c6c70d9653fa39cc7390ae615dc121821514162faa595cbdf07322caa505cbfb1415313e2f6866d0aee15d44a78bdf12a20e3c5f391f706ed1ce650585730aee090c10a85ad071a0f0439c8bfb8d9619ac32b84e30d8e15c436594ff089219ac2ba865707fe2fbe23d84e08e7315cc6958c0918ee5d2430487c10406212c39c87fb1c260de45e44a0b98ce2fbc5fb8c0914161b1c36583c7189e3a3c5fd4c6794161b1c3658c7718c60f1c6278e8f18cd2fbe50586c70d9615cc2bb8243042a16b41e083c717de389c1018d01189e343c747c5231da9313e36386cb29fe1124a8881a32bf12fbe2b885731a56349c67d97490f8219ec9db8843292a34b2505c5730aee090c10a8a0b17d734ac6048c77072e4baa505ca0b069e1b1c36582430b5a15c45f594ff08922fbc63d8991131e318c04384a918b620fc6274bef872e3a5a5f5ca0b069e1b1c3658bf729fe25444a785711816090c2d68449010e12a45f7883f17d5282e2ba85712b661b1c36585730aee090c10a85ad0cbe195c1a8808314165d24a888e2730ee3a3c6eb8bf6b0ef1b2c36385750ae256cc6eb8c629d1f15cc1018d011a1e0e5c2918e8eae9330d46958c091f4e31daa50d38b2e925282c3ac17d02f2362ac39c5710aee616abc5c5e30c6a38f42b8857700fa03e40f8978ab0e3178c31a86c70c6d33568b68cd4afcf353473484671ce154262fb97e69baf54246d64dd59baa0f3c6eb586f830e35aac36c07700e60ba2c35c62b1d0d37f61f284e29b3337f4725830d1b3161a632f86570da618a436857dfafbe34aac33c0450bda0a3c0f480f9010d619623e83feb0c715cc2ba8503083937ce6f9857f1c3161868c986f296f72dec59181b51a595e2e703826d1ac1160ebc585829c833584ac082c89ac73824720826d1ac560062b985753001617e22195ecb0bb15c42bb828330b708e40f858599c0a15fc7504a0f9aa637740728143141d615e0069456aaaf0424aab4e319c960f3c7185855836e06f452b5853987a2c8c08a8d02a6df17a431943278d0e0c9c9b75293888e4a4ac28c69722dd447e88f8563222d43ee87d90aa9f5b04540ea8faca1f70f3487d56e5adca0dc2787c043008a3eb40be8f0e93f3011448f89f913a2257c0ea81150e523eb2c27c54d21d14ee69dc86ecb09b14c4366584b8a621a9c25c814d30935decab4475d90de1d744a558478b8e1724043510ba2263e3c246910aaf2b5e549068733250a18fc961499f933e06f445958458c2e1aa42d5584388ae4bd2c20c5b92b8d49be123926eb07f1a6c1cd8e98a78b17fc1cf93c5277560f61cd9228b07719e49d987b10ddd4b3e96780c88b531a0c2db85a8b0730f3486755d980b25762c1bc2030b36210c8a592b4b06b115c42c893d0b3560ce0a6957ca1bf43447e384c921bd60c61ca94a0ac5f0bb433f83432c5d15161288544b03b1824c0e582f849660b61d597778c1a1e12b2bc6992eed59461bd96569e3f05f478f538783063e021aec4b32eee4e1c1ae88832ca15a2e259968ab05748a4900870ab05310ec20e57618c821bb22cdc69d0b355ad634f9760a61f12c49875133872a1a64259815b0a865ddcb5a4e0b84a24d3c7059132b04f0e4484b52198ad217dc90c86f2b04b21c437856458cea5912c11c3950f0b1e14c11864127fd608e8f9863b0f094cee1c9933aa97322243e482f50d3652e2994c5f92651) (ReplayFast.packedGroup 6 0x2ddc2c0c5e30bda0edc94b8b7886570cac455985d0b0209c4053866d0ae2195c19282d107060b7c6058c0d17a60d0cc304b7b97de2ddc5bcc66d1c7922ae4558b7916f632e61db8b77b0aa470a455c32b0b022de4455866d014e2fbc5bb838497df4c0c4b64b77814e19b432b8b7706492dee0538e3096ef17b42f190450cd619b42b985770aea466416482c70786033c0cf819927a122ae185858106562de46638cb90ae222ac58e81b316ed22ae185858106562de45f78cc719720bb433e834316f661542fb88ab162d331e5f781550616160419585ed0cda0ddc1c24cb9876e0e125f7c30b16f2160419585e30bda15cc5f79199058e029c1c283631ba92fbe18585810656029c6cc8dd117d70d8c1c24b69adc62da452b4bb182ba462a45bc24b116d2de61388b2f951a06f460448ab82ee4ee22c0c7290b020b6c053865f0cda15c42bb86570d9e606c1924581865616040538e5d014e22aa517c19f022522ae37a8e548b0316043948e968b0309c445583430b0122ae19582db0701161e2b985770afb08dc10a432b8cae09c47319551014e39242be8343014e0cac2c0cbd3076e2cbc0d98aa48afb16042be8dbb014e15c42b98577078605fc0ca819f1bb654fc6bb808f10be037c70980c70eaa1e1c1958c37187a30649fd86751bf25b4c9e7457d8b02029c72485ed0cda15c42b985770cae0ccc7098215233208dc8db83211bf23a0c5c18c37187a30642be96d28b03029c1a18e488abf36d46e685951b810cae3368657064509c62b98577052a08642c083c11c2a080c0538e4b068630ec2af82510ae234bc195866d0cae5e4c3e387990b0e34cc16d8bcd05a617ec13881d30649161e2b98577052a08642c083c11c2a15c41018d2f2c8e157a2c0c5810406161a2c0c5730aee0a5410c80a71c1e0d0c33685ed0b020dd42b888ab16422c74552860906f20dec5398b230ff653ac3cf48ab8b020a542b985770432374c0bb8d8e8b0315cc2bb82950432160470a83631c25160614a857329b6080c5178ed516f206cc590455f9596080c5f343a38d3e18241d196588a5f128494d852e8273020c0428350814f04e4053855f0cbe195c2c08139014e1ca4455458188861ca43664139827234b40de8b228273157c2f181390b021b2431845818ae215d4053813908860ffc2c080470abe178c2548d0d0d9218ca09cc0a70ae6473c09c4a27944e10dc21a8ebc944f4f7476841398272161e2b997de8273029c613855f0cd6195c9ed8587144e04e439c8a318882285e27095ec827310a40288c270abe04e467e80a70ae215d4518840308c6052c2b180ed142e4a82518c42900a228c2513c42900a2309c2af813919fa029c4268739144e1524518c4c50296158c076852f142e331a513c55f014e21346138739144e0fe42a64a278ae215d4af683ff13e71314231894c909b15c42ba94fc8e733b142ca8e1c8b0f309c2af813919fa029c2b885751d6e386c7008437009e00fc2c395ed080611042318ead1d6212046aa80e92545161e26280a70cd615c42ba86570b0e0ffc2318bef129a3ab22c3c0a707f2153c7584581984e157c32f866b0ae215cc02a8059145228c42fb86750a4e1b2428d89f3139e533450445278b023baa09cc23b0aee15c40f882db2a3a0c6c0e980a707ca309c2af85e30ae60d3c09c84cb147234cc640978b088218d416f8c0d04060e5c70a8beb1c45132e2fb86750b0e1bca09cc5770ae208ec0f8951d0636029c613855f0ae628a4697978b087239b474140a7814e04e418d951c82731ce436487390ae2213463d85731a5e289c613855f19fa54dc05381390cd6195c2718cff1a4e2fec66a85271a6e368426584c71d961bd469893830b6621dc427935523360bb45d845278a4e32e266acbfb1b363a7c0a38cb983824f625fdc431086e3a7a5d8cbfb176255ac70f84c91b1d2fee6ff956b1c31213639c85730272309c6f98cb917f626042ca842b0cbe19ac32b86c909c634045fb8d2b1d3e148c3948d0f109a146c1858850909b15cc699867518fe309c6f9855f19fa0d0468086c90b622fdc426884f1bfe1e2c8cd81c5040e48f49e74cb9869a04e46138df317f626042ca85730abe178c11f86331972340463f834118761ca41768d3330762c8265cc55f0bc608fc319866b0cae1b242714c278ae615dca6f4bfb8e721ca433586570e721b2427181390ae615d4c2c85532b72157c5fd80a70682178c2f585ed0cda18d424282d1050e5efc1c396932cba0ddc47d838d30c12fee2f185eb09523b4c31a49819d3615fc7004739814e157c2f1863330ba18c407d823f0cbe511c2b8907d02a247dc94a40a78abe197c32b87390d9a1ce409c866b0cae138c0538e8f13012fde2bf8bb19c0613246c649818ae233fca9c8e68814f19ac39c865709c617ac2b885730aee466411d81f1014e18bc9e682df090a3a3c6808c6317ee32e41018bfb1c39029e39c87290aee15c411d81f1130254741a780450cd6195c271855f0bc617b431a828f014e03e474789e319f6021c2538d03197217dc37988790fe633524c0c66b0cae138c2b88e8f19fd1ce62af85e30d921ce422386308e73054409c855f0bc615cc2bb85750cae1b2431886330df608fc07d82152b260c7415680372bb228c42c0ce270b2a3ae209cc55f1dd61b242af8ea70082)) (q (ReplayFast.packedGroup 6 0x15dc19481f51c3209ac46d40e7828e3a7407684e70ec20b6402a80171c9e051401e85710aee1ef471a884f1bfe0114aab8ddd0206045c18583292a1607d47348e191d4e09ac1448d0f1aa64a7c073484f89ce1d843de8e35028e3a7407682d900aa005c7278145007a0c34abb81171bba002400995570e7a010c8cd8d5304da075a3dec055002e393c0a283231bfe0c34abb81171bba03fc427955689cf051c06184e68b6308cc157921e89cf00f40a38e9d05b2005c727814524b2013c70c80171c9e15c427383291bfe0c3445444e78cda15cc32b919906490b662118433084e331c74f40e7811a039c0554147802e393c1e787bc81a3080c4514017802e4a7c06882d91c6a283c0758a2f0286051c8cd8c87079a3a3473483630b6257ac92f826b05b637fc1c2830b09ce004c08b45b1828e0b6471a8e69079a3a341b180eb141e050c00b8c87253e17b46a985b10156509c006830b18320a341c04a2f81f203d46a98d7b0b62022c0554a0f828e03440be8d532c2e3a82427c075032604ba3f3c2b12b050b6616c80d0828f37740a38d5301a2005c94f95430b621ef671a82d98c5e3aa20a3cddd02060b640688017190e54840a18117061654746ff87bd028e08941148e350c5a3a9a3dec0d10f7a1b2c7538cd51ae11ef607c80431d3e2fec5f784291d4e053474d824323510b6602782d8828f03446ee8103002e321ca908143022e0c2c0a38e35047e18b43179494828f050c6ee803d01d61d043aa81471af6585414c82d9984e38620a3c0430cd619b42bb857500a6024c01b81132b9e3a8a068c03d0cd619b42bb8575184e386402780c3028e38d410f8143079a3a3416c8295053235ec02987bd0fce010c0788093006e28bc06847e78f7a309c70c81471c6a087c0278d01007a354c2d88a0e8f7b051c71a8c271c3200f402780c3043e050c1e68e8d05b20a646bd829503324b5a16ccd010e821d542f582d904d616c47548e691aa656046bd96151bba596c1b184830dea0e1a2d8c5710aee09ac13693f91bfd051e0a38d7b0b62354c0458017184e3864061804f1a023a7494f803d0286302c0be8dff2bca08743a0877d0eaa1f9c0c587bd1d191f9e064849d03851ef60bf8d37030636fc9738ddc8b63051c6bd823f184e3864061804f1a0200f42b88577279a03dc6ff821d1cd20a1cbdf82e91bba0a54047814303061d043aa80c68aa3040c6094147828e309c70c8017018616c46808143190e4a7c2f58d53090a05f43de826b05b602ac0068ea10aa204623decdff043a03cc11f82e927960a547468cb909260e6c05345b1aa3a0c6c7344147989e39a200bcc27007a386402781471b7e04ec3de8d710e7a005c061c0ed1d39005e00b8e19028e36fc09d87bd007a013c6b8873d020216c414a80db0ed2111c21d8e9f1d3655ec0bf80c301ae35ea00bce19028e36fc09d87bd007a013c6b8873d01da3a740a38d711b7e38643c687e70b62111c21d84491d3e3a6c75384eb28ca165400b84108b6338640a38dbf02761ef401e804f0ed235c439e81010cbe19b433285730cae16c474f951123923a6ca1c8d992af516c670c81471b7e04ec3de803d009e1da46b8873d109e197c33686650ae6195c3658ea71b5e13a48e48e9b0b2a16c26d7c1010276219c0948d99866a3a3469b80eb1c6935c62b9857508462fbc3658ea70856106c74d4bef8846197c33686650ae6195c74f84292a222fba680ce9d086654d43658e9e828f3aa470c81471c6a087c027803d0d8e3a9c66a814301d61cf20a3cea91c32013c01e86c71a023a9c36482231d3e051c39e80ed0c5e3a723dec2230f7a3a9a69bc1871af603cc158958303023772687c04f04461cf23dec6c71d5116066cd85811c3219b42b9865706821ef419182031bfe0c941868aa09973013c6ff9537038a4b823dec34106461ef41998dbf1b3637fc0e28657028a54b4110804f0cbe32e47548d010e621e2c103862b1d4e165474d8d0f087a1b4a687c5730aea10742878ea29a0333543158ea699ab108c5fd842b198f618c74d43238cda195cc2e832327f51ef66cd8145044237fc0e2830d040a1e2c3de834a997303ac71a80df01ca39a46bd8d53189f024c05b4c19aa3a366c185817d1827050c08b4c0bb0ba39a25f7d1c91d352f56110833304092e4e1e78e3496f70b3c2c082ca96f30e6c4974b2f87362f524c8c0df01d635c2455d55d1c9109c60c081831ad1029e4558271014e0e64c2a8b70814f09c44558b2f13222de4053838f18320d0c1c28e48965f2cbc138838d189e26445bc85ed0cda0dbc1958ec907152cbe455839704e126464558271072e2644138838d189e2caa4c8c271071a178c2f685731322466416382df30e52646053866d0cae0c924c7c399071e2d02455cb791322263c5ef80a705be2e4cc3988ab0ae231ec053866d0cae0c8459748abb0e619b432b88aa96f326440538b790c5639741e5827096f35424053865f0cae16b439486ce9323029c1388991079638aa4c8c3cd04e1263e4c7899104e20e342f6866d28960e741bb8ed5166d09c61388c7704e206f455d4b2f9b5e304a455c325071516062b9857704660852195cb7900ae1602138c27111560cac59780a70cda15cc2bb82e1042a2fbc605834312de2dea605c27106562cbc0538cb91c952fbe053866d2606) (q (ReplayFast.packedGroup 6 0x104c6ac8c190e7214bc757801508c653fc75e80ed2a96548c39e817d253e321c05680b1001a09ac08b830b2d8e54f200ac0130b5e21347668ebd01da15c42ba840307fe1314041954b2a461cf4033817d28be207494f87ed2a923714aaa800d002a55f405684e9093a559a209c0130b5e21340028ebd01da306451385710aea1204aa5952308060ffc262807f087214bc40e941b2aa9001600985af109a104c00285631832004c2d7884d144e33542978cc7029615c42ba8d77007a1cf4033929f103e28c420184c51ae214aa518c0130b5e213466a85631d9a052c023865f0cd6118c2408d5702fa28c4af28d7f00a6555c0cd851b0ab135de00280130b5e2134a9144a58e7a4a7c6c240059832004c2d7884d144e33542b88575000a118c20184a51aee366a6d7c17f2995366e297814b098a1ce48e84d778b5e004c4268a27183233542ba8571000a118c20184c5094a35dc1ff808300fe14bc0a587112b3602e401580891b3600f440e87411b12377c6b5875509d213acac48db102fe04c26cdc14b1b3a362c6b38df11b3135de297814b002621346b88d9f007a3622252c013109a354cacd9530800b004c2d7884d082616bc009884d144e306466a80050a5e052c6bb8d9b0e72019c403884d094a367a6d5c0f32c35366e009884d0902367c6ce848d2b36359a6bbc5af002621345138c1919aa14bc0a585710aea00f439e80670e824a7c64388070efa001c6bb8481080613148e84d77802621342528d56800f16bc009865f0cae05f4a2d81c3015a5794135817f01120034a2b8117098a0c2caf6807f0d9a034cb638d76800b14bc0a58013109a011c2b88575000a1314af6840300e21204a9887390e7a019c94f880709423ab46ab8d851b3e37840be80ad2bca001c6bf84eb2aae370a6c2c1792b511ce601e803b1a7514be6138d7a800b052c009884d000a1ce42978d7189d2052c009884d1d5a01442758ec11b860534abe8de11b3e20760bb8d708e73004c426841381b6354ca9880932b5d00160a58529102e1f9400280ed01d6354c7568e37082616c439c40058a5220746d780051d5933565c98012998f004c2b991cf002616bc4268ec501da549c0a58a270ae215d475b80511b36358401d8cc70e7a1d0494f877d038605fc66a95ed080601fc23180ad2bca02240698d8499ab052c00985af109a549c6cd8d61198e3b140768a271d6e014401d87410efa070c0bf873d190e30642628d891b5613a466a9457029a03fc0984d9b9d6e014400985af109a3b1407695270296289c2b88575090236ac201803d098a362439e8cd5190e283ca2a8dec9ae3040caa44cc782fa36aa518c17d002616bc42680e50ae655545188c0ba39e3ab2518c103011a00ec2b8857500a25104aa4874d098a331c05645af8cd6195c0098a31002616bc2f5848717f516be0098b4d0b5e285e0768ebe8b5f366c76e8d710ae2004c335865709c22594aa58b4d1b36289ca87865f1d96368c758803d00a2285c6f28a0f0a36302c2d74a178ae2004c335865709c225947588b4d1d7e35c45fd84632a96285c6cd8a272a1e36fc6e684e91db21d0c6c081a102691d0e0c187429b9b004c5a6950f1b36289caa58d711d7e15c4335865709c225947588dcd0a5a3b2a6e6c8171962310ca318d991b0116be2b88573160216bc57f4dbf9b8e302c6154d71802619ac32b84e12bda01fc2b889651b362d3476e8d711b7737940bb8da29ae3283caf595131ae236ea2d7c5af2b9536eea878ecb2a96289c6d1803d1cf20a2470282292b95285e009866b0cae020c50b4daf8866128494d85289b373b2c2b88575002611141ff84632b6613145a6894d1d7d36660c195d69a8f03ac0728d469af701440278e1a9ae3302c7584d5381da554a69bc5730aee1cf467e88ab10be54fa3a1c48d0e85340601e803f1b193356768955b1d6d331e2318402997334343674c898276503a60cc65f0cae1b4a609c13b2f51302e76584eb1b8d2fee33585710aea195c20183ff088613825f7c7130ab92e4e2b991ce969b15c42ba844130c928be760848d1d65160e33a85f70b051c462b88575012a120438895ae941f0154084884e91b713a42ac47bf8dea15323dec6f50a9d1606a0880aa89cf32fc644815d16990d2e093876f05b3207c29641d7851a0e2a0a3c47f0aa504a623f962a8027004c6cd40e78ae615d4c1440c3976a02a465d401788fe152a009c0171c9e2e4c061801301ce05f46a940e78186004ca9097bf1cd1030e00b8e4f0456089c71a83231bfd004e0a380171c9e05140098dbf020204a46a981d7022e030c07341d7802e393c2b8857706160c346ff8e69051207d2094c0131b7e04040a38e9d002e393c0a285e301d2039c08b830b061a37fc191950b0c69039e080804d1d3a005c7278145007a15cc2ba875b0ec21d9c92c84232a6a109c74d841d09d204a419985871c31004e0a38e9d002e393c0a2803d00aa0b6427387bf0ec203b40738d7b00961cf48cd87bd1bfe0c34abb81171bba03fc00981d7109e354c1368e350b020d2a427c5770aea010cc0447bd828e3a74076803d05b2005c727814501ce35ec025873d253e139c3b080550bc615c42bb8575008a0c8c3de830b022e03fc0068103006e377404a8d53015609acc0d86348f7b005c1918e350096393c0a2803d0ae2) (ReplayFast.packedGroup 6 0x15fc6f98df5066636ca02dc43b2a21001e02d80e506ba34fc030953101be34e400385b11a8a18b46b085871aaa16542d78d410302128400283d500a6036c33685730cae34ec2af84eb1ab2111c68683231a920c946a1830d066630422d7d61d1abd157ea27886686bb039402d80072a6218b46b080df1a7216c46a285871aaa165425080532aae0d72250c0050ae215cc0228a1f0afe350a1aec0e500b635040038d4d30ba016c072800701be34e42d88d451a860014a98862d1ac215fc2c38d550b2a15c42b9835d1aa206145b981a11abd0d7615892ad1abd016e00380ed00b6354c6278e7084e318bc366405b800e037c02d862f1b0d016e02d96172c3a3b620b0c00507ca26042ca8df280bb1a6c17a835c80b7014c021809323fa001c2d8862d0aee15c49e6805b01b619b402e80d5052a21ac1388587094203fc00285731b6236cc6da8dc10abe07141ea9465159605843c645878ae615d4adc44a1800e573c6278e7e84e3001c316862f1dd5058600280410ae215cc0e2857f0e5a058468c405d800e024c029804323fa15dc2b893cd01fe54ec00385b100ba017c06d8e051c4237940e2818101aa0a541588e91066a004e3c88124800f03ac07689911a8e38dc049953b1c7500160038013000a54147d786c91dbd02c636294f280c74a7c64398570159001e0318013000a54145fd846330be13140588d5b01ca3354758800704e23792003c013000a54140318d5b01ca2fec2f584870c5a3b740588143007a001c231842b09423604af2874d253e5104687822f1c42309c72a44a180260014a828bfb0bd6018c243862d1dba356c058985f098a011c02985b12aae388493d8dc687ff0394138d45527563612031c013000a54146d183ff2f7e004c002985f098a541403185af1b02379476c945514ea1d6c7588c431b31018e0a183ff2f7e03dc0098b4d000e0014c2f84c52a0a110c023866b0cda014c04985b123fa03fc089814f30c6021c6bd8eb1043609040319549084e10ac76240638382004c5a680052a0a285c1ff97bf00262d3400380052a0a2fec23182711b3e362c2c38d6703061ce43ac8c43100e1de40e1806309422e4c2468d9c8e73004c2b98d99239e36722c3c5770ae24f34009800504e236345a68d9f07fe5efc68080070886011c335866d00a6024c2d897b923fa363c6c88113009e08740a498631b3a109cb53427181ee004c003800530be1314023827100a6024c8fe80ff239605fc069427187fe5efc07b85770ae24f340098b4d000e0014c2f84c50886011c2c38d0d04e21ce43a18db10aee15c49e68013000a03dc02384431a1a0ffcbdf8dd1169a37843368657064a15cc0a79863010e09041198dd31bbe37b42468c208e87040c0c191ca8e73050c009800530be13142218d731ad635fc6b68d69044e618c6be8051084e2072138c013000a617c262812104e1161e0a18013000a617c262805500b2161c39c82718202472c138986e8e73004c002950517f6118c6e08d691b62109c3a143ff81ee15dc2b893cd00262d3400380050886011c05883ff2f721ce468645878026161c002473980b2015c02480551aa6004c00295051d6239c4009800530be1314a8284271c0a371c710821d18250ffe0588143002600142bb8571279a3404003985f098a5414420811f0ec20ffc0e085af1c0a395476c822714ea3ac40288711884e49622d7c013000a2d342c3d5051d7d0ffe0098b4d07fe03b473843ff80260014c2f84c50162001c0a185770ae24f34420811f190e1d7c5a685731156217c738986b1d06340421a8d0f1a6e518c6b740b180260014a828da2800f004c002950529ee001cbdf8013000a541473c400780260014a828dba800b004c2b885750b5e213400284452b660ffc26284630902001c388894d1b4205f46ac4007802616bc4268005088a15c4003862b29fe15d493685ad0e71001e00985af109a61c400380130b5e21342b88575000a11141ff84812a6256cc231926d0b5a15cc2c38ebd1b4235647298e1f1c7200f40be822b009e1ce40588427239e3aba39ccb110b062c522c3c0130b5e213400284450ae215d41ff84812b66118c2628587129a1c466ab817d1b3d161e00985af109a00142d685710e22160c58885870e711c462ba8571002616bc002844524da213458a87110e73158c71b4587802616bc42685710aea001422283ff090254c423195b30ae6235c58888d30b0d1c4600985af109a15c42ba8005088a0ffc240953108c649b4ad9857311c6237c58a85878ac639446ab822b016210a460540078b0e00160028007044630646138e0d184e33f4c2e8e12800f001460c80072a3a0c6c741440381e61f9a00acc271c19001e6138cfc800b001466a8eaf183214bc00a80130b5e213475e80ed1da2289c2b885752a96368401e94410e7a1df43a68c870e22131420184630902001c6ac4711800a3684aa58c1919aa14bc00985af109a3af40768a27103a378c39c87111ab11ce600280130b5e2134513954b1b423af40768c1919aa14bc01e873d190e3b4475794410efa00540be945f28ae070c6e280ff082705fc9724015800a004c2d7884d144e15c42b98ecd0826356400a918712ca143c2628dc528be548a058c0130b5e2134262954b2a461cf40be929f015a0034aa44015802616bc4268a27000a)))) (q (q (ReplayFast.packedGroup 6 0x11ca2986e90086215443596a32d4a5bec156486b86f221ac2e885cb0bee26843e5898490d7131c470889704a224d242ac86b10a9237e128977691a71fb446988df0bfe131c4a48935926a484c49f4949808e1834ab486f110e244b491691fb12f9225ec168896923f0eac3c24897898e4a9c44b87849223251c498892f0cea5cb2470c9952426266a46fc6872d3e275c33a84c7126e0b4c1cf87b730c226641a082ff2605234e3f684c711a624dc4ae860d05a60ad44bd48d3898e1644469892d12c618341cf94850de5234e2c884c70cf2234c4a392d103aa21dc3d593f7125d234e306915110e244b4bf748c792ba16444b148c1898e4eec8f988978c1624d23f6c7ed0cee131c497839f00ee007c10880470db215848354893840660fa448c0470db2158450f47ed873601dc263801f04221a6c33b86ef10e244b49c792290ac22522328c2ed132d131e76484c68bbb0114b51831f05a20d04c3044c78ca2131c3f685dd0cf619dc448889311a6271a448c89711225d8c30588c1138922b633186870e5216e446f92528bbb225c3288911098e22b434d87ed0bba238440188d311aa22c42b4824b1b9e12c446345dd8ca2244472f84c7122222b446985dc92330e6c76b927511161faa2eec8970736247c2ee8918923f06f44ce4919912e1a6c3f6824b2ec6373c30584b1137d22b626387ed112e262c4698971115a25fc258815b304214fa488c911112e25fc34d839b2e1e182c4df4911a5a221c448887ed248623cc4ba49118fda225c419c69b100919463f68651124e19dc4e0891f2ffa2462328c4c711a62454489891f05ea1fb440189230cf6225c1cd869b09621942263c7ed112e1b7441985690cf6131c764891112261a6c1cd82ed123e12c4b30962f110607e49148a26898f20cc4b989bd03aa1fb433d856900ea01dc1a884c7115926f60ea826b0fda01147d687291379131e3f688970dba0114023869b06864d047d284c7209925ce4b9896b0d021ca413588330af21fb4262889700ea01cc03b807912a60e6c4f289692452220c90688a713f223cc4ad49e58d4a16e4486497390661fb433d889725a221c4896979912a520ce02388330db2258a419c9c110661fb444b807500e601dc03c88c113fa27148b7869b1309230640189c69067011c36c89ed13091fb603a8073008e01dc03c87ed12e655a44f28833100627a44fe97c9135e12cc44b88c12509279602386d9130920ce4b987ed1382271c41988970736011cab489e513d127b644b839b0bfe454433c887724563bb450f983f03f215824f2c89710ae2776438912d23c1271e02386d91445270602386d9142d26b60268c1292e71fb402386d913ad22d635285b90d991fb651888b50fd9240e9069284916b22d444b80472ad225f4379898b2f9225cc4bf88ad08a612cc97a8605130e3b24394891329ce126c8bb48b5808e55a444b88b513ca1bcc50997c9135a27d422984b30a7a230690b88892f3122d602395690d0a2d34441920d0de62704be488c109ca271c2568043250a22d4481817902ee3bea460d7c9008e55a44e389dd116a4a2446049dd808e55a44818155008605e40bb955f0dea3bfa4e3c1bd118d270650180472ad227b490697af138d1fb64bd8b4d12f628c444288830f56452c4e0891b0fda286c4cc49c193825f444ee49c19dae27040ea82ed0cfa4fd23f6c7ed0de6277250dced7143528c644b8871225a28c4bcc897a969b5e6444b4a31969a28c25b9c7290a9d2d3644b869b10e244b41cd87069463011cab48871225a225c4be929912e9289e2b0892494373b2448d49c192ba26644e08f1694330e6c4c24a179d92248a4e6c2b5131527064ae837b133126ae22992f48b230114023868f0b21265e2b48dfa932312cca4f4981adea0e024bbc6530cc21392481c53f0a8212cc22989aa912f225c46b48e38cee2702466cf950a7d225e44b88cd037a06cc4814897912e23361de8492912f23340db889691bf0c5437d48d7943206f447448d386f63c5a45bcef702f23e6a455c1491f75225634e852308164772449c9a11006269a448c9851006262a3f6c37d0fd921ae2fb85ff1245217e1bc8f16909b19dc2ff88b68b03022c06e85812f8120ce02386d890071a24b4f47ed84ae55123d2c05700a617cc2f382ce8b47579424688028b430f5403392f30fda1314a0f840c892315fcaf096e0882f10e4bc3404980963d4c0278ff7289a372c6e4804901e603d420b82b9058217d4aba8634882f012c7a9804901ea03cc03e804f1fee513410b85a30b4218d2024c04b1ea6013c7fb944d1b96012406a802f005a027404f91c12d92106a024c04b1ea6013c7fb944d009201446e58dc905720abc15e82c12c3e3ffc2fa80d3089a55d41ee8635093610ecb1d84190b4a083410787a5082e273444a849127a61ff429088330aca286a20bd44d109a25dc44983a7082e207c4cb484d8096012402884910c161ff444387030d362244043853527a5207e0b383072cb9201e40380d50b46117c04e85f4900f03d421d956d08351f9e15795630b46475a0c8c1912ac11e4607195da8f1b1b8c37383848efb20145624759957e19cc34086850d062b345608ac92ffa2b123a1c27b26411ce634d8aa68b5f0a1c1c544a186de05ca1aec4c92a99016e32f866b00b6146a030c00507ca) (q (ReplayFast.packedGroup 6 0x3612410c29b053241e2401cf711ed20a5c7bf47ef897a05b23f6c6a70d0a61323e7c01b0cd24a1c923479d9f9605f47924787805e00cc0b946a9879e42ea2fcc42f07dd17865b88b35074e2cf22eec19525cd16ee01f93ae8b231a1ca5e44c78282049a235c37b22d110763e49275242e21f42a182ad8b9e1bc2134c01b010e343412086ce8197006c07d917b197101e62e1942280ef4d14941968680e7006c02a8e28808f038c24680ca808b140c7bb80330839010e198954e807319dc95c96688043184425385bb0c61006e00d803911ad007eb4c879910f24e5a00ec5f30909006e00d87270559006e17d8047003a1c8c00d401d803a0dec4ce81bd1161006e00e837b008e131c00f802100f2006c30b86a926324a0403b9490803711ac2d686e100e60074263801f00360dec1bf826930da011c3718043008a01e465486130c6e21b42fa8d6312260bd4439446b803a131c1bf986d03fa011a22ac38f2d6901de1df8555083101d6128981c803b007403a8073098e1a040238723273661b4371807700f211541b083510c2653cc654863710da17d222ac493008d114633e9374803b011c263801d05470efc249401d808e1c8c351868100ee01d41a886d1003e007418486e300f232a4432853b09a60e0416d8670808f1ca401c84c7129e011c15189e1255255a450389b713e24a24413879908a225b49c089292d3223a2228c0390546278450392a9136e011cab489f1251220ac93a88270f321a044018a25098e253cabf8fbf13524e6c49442a38072281c01c89cb0dbe00e44018a25098e253c4798457104e20acbfa927512524e04a74896d2afe26a214fd7a10fde23ca137c2030b35084e36f85e083fb184c319411f945a070a034c2ef280100e6034846b04260e7c0fe82470c1a0b4c228938f110e1e8414f8455054649bc13584c730da010c01c8045008e1ca48258fb921363c6c71f89a3044e09bc06e808b028a05f489d8465015a1d343af87870e82047c1f5956a88ab07e42b08a2b0406262a228c0690d36262c34b869b03fa09ac26387292976261a109c1fd08d60b4c1cf860d00d2084c34b8451100609ac263986d008a1ca4a5d904b03aa287a228ca2b138e15847df81f90f2a1e743fd421388d607f413584c730da01a44d1938f110e1e647df89c710061ca410988d483fb07f403482fb124e5a8c16882ad2a8a18ac317845104b6269a228c2fb08d6183403484c7003e011403b83ab08a225ac18f821113160d042b0869b2cb228aa228c46b04a20eac306806905de55fca0087c70d2a1a5c3d092b114550bee340955083fb11ac306806903fa249c17d82510f96262a17dc46b0c1a01a40218045134e096c42f828d12d60b444e64213879e3c3c1868fb883fb17741be85910dc611ac03c8ca90e521a440fe8acb12ae084c2d68fa712e1084e23587290c1a28d416882b512e107f603c86e30bba32a439486910b22200c02180450f9e0a349b785ad0fda11ac1d5860d04a249ac41c801f00ee131c10980470bf207f434c8697112226cc4f591db2ad2276a0fec46b07561834128940724d620e401c93bb2802221c32082ef24e22564447896312d2115422885850b3207f417d47cf80f21b8c65487290d220b6c13c82d108d609441d587291952200c371860d0fda17e4a03844d0bea18843e7940105de2564227895a8f9f11ac1d5860d04a21f3c34a950724a517e600f8077098e084c235882105de500434b88910bf226ca410c9590bf2258a3f6c46b075618342a38709110648348a5886912ba256c479895e8f6f5fecb0346918c2216e495785613082539c13c91c108e2581a2eec89b037a24822c8c46b0c1a0dfc1bd891504a21f2c489446d8e524e02235c4c700ea01cc03b80792a0206f44a142758756237a034c0470db201a442385dd098e09d4496890f128e0754263890f0dd2010c02288a107163c3213ac84704ea248c3798871225a48b4489427580d21fb413a88c722a221c4896922d130909d6123860d0bba1b7403a807300ee01e4379921910f2214c13a80a908ca450c45342758de621c4896922d10f21e642ee82470bfa09d40ea895280d3211c2ee8463098e01a4235846d1222243a236c8470bba118c034846b0bfa183423689231342091c48f446d908e1774231806908d617f433a846d10422452236c6750f6e1bcc438912d245a25c2034c069003a006c01085910d2111ae17f9303068217743f684c70072225c446890f126e251c450886b16f21bcc43c87f3015219d42fe970f30c206f42eb860b05ae0b540dc846b2fc611b244bc2ff26060d042ee8897124623544d180a90c765ab244bc39f0c1a0bfc98183410dce17742fe87ed0cea4204c30963f05a61a6448d892529aa2472423c045108e1a1c44b837922d1225e4238047266e17742fe84c7112e24c44d0860d073e19d4b1f869b12e1225e02393370bba17f426392a711be251cb22892e908f1fb4423486b898e011c34c9569127517763f685dd108f21ac44b8591143217dc4234897898e0e7c49b486b90d6172c2fb88c70cf24f0c384486b90d6256c909895e90d719e44359307118121ae02386990d2e21acab489b924262742435c02100f210644f588558c2261022eec8d3098e0114023945310aa24cc4d78917073e19d42fb85dd06f24f7c4c94855808a) (ReplayFast.packedGroup 6 0x43ca6e9c20330693746afd84e29b9f03cc0434dcd82ae293cbb58b3c82af055c9638ac682af055c0ae8b069b8b3f642b18fdc8c2f00ac18445b78c2e16da6e1c057046e021a404c2ef0962056ca8688089b830d6c441925c9b7f435420290dc9b6b0534bde4db3839607d26d8d42f0ce24c340b94ba9896612c45d44da1aad2105c4344d9f8cf619fc61b4d9ba892446243ac2f5049621d22c2c67b0b09363e1d88a789b1b3c8c0be8fc89b1715fc5364d87855e41d26c2c6a72f8935fe353970b0d9935de6bb9707195935deb8d83ab074e2f6a6b9c34124a5208e34d83388e0b17ec38245b78d4a16dc4114d7189b25bca6b7c033006a0c226b6c31d2b2605ca6b4cfef030e3d7a6b0c085010214ea109c24b0c02084a6acc601142517162bf843127b10aee15d915d0be90d6e8a5920d02b6171429f85df06b5355e2e7863f0a79354e33f93a49aa33c7c7e04d49860207c26a3c7132c0135161dc84929a8712c4b174bc38cee5d1a536cbc3037a29b269fc07b06a134e61cc82ed0dbe12cc09188610f6a4e421b8c30702ce0dc211ac211046a08dc3674d3791e62baa68cc11524493436910821092470e6c34d82f5124658ccc12496b88a625aa680c24b3045335611e82430649331e2fe949d251132e61ca91f3229a4ea262cc31b03dd313e2228c2187b61002609c6130e4a18c21a5c0f904fe0264aee414182820d2a608c0e92b69174e2eb85d32e950636082818d02c9302e2b886830ce1031e9848a3480271bc437785cb0c764952007ca350e0e1c2490b9392801b087ca228755018e0034007801297f708e41904bf78d3628d490b86dd096214f42eb85db23e65f1c4414b938d4a16dc5bcc6830d9d28d69c68a34969b10ecb024a3591121c2451a88890c161fac62c4a35995228d45a686f5111248a438387090fd61a5430181bd156e16ae34085b9255e539c2d592530d9a111c0a880ca969b0bec51ac88910f628d492087070e1218ec2e586ed18b128d644487ea94631a9442a85b9080e1b3429084ee945b1a942dc92af134a2432010c0211435249e17d854c901320243d3867f022a249ca4b84ce94575ae4b464a2782b64ada512c2312d85286e371872905f6286c6544a238dc618442fa4a1fa2c6569250dc6912975269612082331349286634584e28b3f167c8cc4a178c021e643f980a9228d284e36f91f0940f1a8c3684a0384760d424fec39523e6220c8a587330dde19048a249f987365c724fac6a32bfd27c64a5920125311d1e36d84b10e8e23ca4bdc3b112f50d6e327835a93db0dec17d44d1896213424f5c67927ed27a6006800301c64d2c064418f820a063c0b149e586664f0200dc01b25250cae00d832a93c3006c76a49db8036611a4ebc01b2bb1274600d97da8b1b006c2c649cd80365f624e5c01b2f651e0e00d87828d1b006c346425f8036097a1fbc01b07ed271e00d960a938b006c68649c1803657ba4dfc01b22f526f600d93229373006c9b149b780364f4a4d9c01b273926be00d91808e1f006c38749a98036463a4d3c01b209d268600d9204933b006c943499b8036482a4ccc01b2465265600d91fc9327006c8d8498f803646ca01bc01b006d021e00d808693171b9c0b7497b840625ea4c3cf2504da415a4c2c6132dd525fe335977d000925f6372973a92f7166c90097a692f3085c90382370da925d633586610cce1964bac49738036111c93b4971827e04924b6c15b232125ae1cd919490ff19ec43f471180a21c424b4c6df261d228645094288fcf16c43f3406381ca018a248c2290921258e5fb8004864f0bfc19343a98752382a4afc03f3005257636f97ec92b719dcb9f493b8cea24ea3c8c04b0f2125662fb964492af0e6c4c74931874e52e2493c67f12611a263448926922f04ec48b455182ee1542235c68708d5011621e804483fb1c940fe495381be58524a7c0dd2f8125263439338928f1a1c99743218d0e0c82024c04d0091250e34592f8927f1b7c9b4487f8e4a21fa49dc6db269924de33b93ec926b1b7c9af49338d0e5952083c6df020d24c617793b2925f19fc9d9492d8cf258d2494c6df2da1249e901939a924b0f3cb6249238736594a490c4492901247e02092f2923b0e3c9a2491b83061d2a48bc101022d245614296188e2303b4388446788ce20e2489d0fd03163e4a488c3cb2169243e399914b05de47fc2e8835491d31a64bb648e183063d4246fc6ad0b55235e25c88d6908f12e4298884691af016402a85310d4e146a469d25f2c59231e02980550aba234c463890513ee270c22b88d72482220c90688e11ea6237c0c0968d13a9238602c8055030e400c246900491bf27dc482805900a601547a981810a8612cc78389e691af014c02a88d5831606247a948c7918e06dc47e48d38aba273c463c05900a6442a460d09d079e42fa458c2df2b01228600d861523321a942dc94b729ae46fc343858c9137068c09843258d0e0c9244bc1772aed224627f9342911f1af43599476825f053409781350a2251da446c4b32e390a9e42a85610ae6077495794e700420a9c8dd8a588b7b16f495547e9a2ba035c069809d0c2a17d2252c03b094910360c0812680231d5c3f480c900221032439c42d008203b40a4873c90d700ec06e873090d312e4353897890bf1acc35e942e908f1a14270483981ca))) (q (ReplayFast.packedGroup 6 0x26641f14ef5829e56720a2c1452a9120760a1881c9d8756c4a158ec29de706240c38f7c9c7b086c10b8e3c9d733b1475c4eef807a00fc01d8ef49d5b0dac3384ea99d523ab24bfc65712fd15fe800900f0afe3fca131c41b0aea098a775d78506513ad60268eb49dd33d6c0c38fea9dcb3d3c0c58ffc9d1b03ac7464ed58c364b7a767c10323953b261af86709d8b08b4112822b1d7a414a75ccebd1d7107d66d981f51d8715dc3384ebd9f0638f275cc227045e412275ac04f00963d1a756d0510452431a754c227045e4172753c0570466021a752c1811ff138d671a851a9d4750cc4a948ab829622aa750c5e30e35373e0298dce9c53406c78d8467213538967128e29031606247a24e9f866a553274ec71b0ab53a6e343834d0da507860f083249d1f014c07880869d1b037c0768f6e9cff08e411f83249ce3039406f8eee888b11141eb94169cdb016421c80869b17015c736426d84da362a1efd30108320f7c2724e6d938e00dc0e391a29cd304f40a58f969cc70af4a144131ab7e04c272fc14f026539660ca92389bd7321c4394dcb8a1e04da6d4c68322c901266d481431dd217bc37386e31d8603b42b18ecf1db615342a784c509b2118c7528485085a012475a891f07aa0fbc3ec87cd0ece1d94a2a8deb02de02540bf817301fe042408d8dcb2a9e0d143648e5880933b0c2168463098a03b437380490d8a1b247728e59045e002c6f581092d65002e0a19455103a1d8400587df07dd0126761842d098a03b437380491bd61e1c21e865d2f8a1062024cdcb0092050c0bb881d0302553436483471cb1394e43393bf285926262ca8333131139462f28e4f8d8a18d2725c15b157539262f584849c8303a4398874118861d34ad2849d015902ee14280ba9c7b38f4720822d043e41ba720ce3d20c2088c8444e3d844208bc11590669c7741c410f908a9c73071c8e649758a1225d271bc22f2db938d60cb85149c6308cc1084e2ba6a600da063c4b1018d22de78188b69c533fa40c38f589c4b06140c181811e95003614c800c9a1b05e40bb8efe930f060c0c08f5292bf06cc5a848f991f22cb40de8a3e91f306dc0d98a9c915b5f4c055489d9eea123484f47f583a226ba3f5c72310c91f8e779848d1e611c2e7a1848d1fa9165e113822b209516164c3909083ff11b43f583170dc207fc5598a6b115a01e41258ed716262c443e385fb160e5bb457141ff836e1ca432d866305f60c5436785ad0da2148445687eb062e388c17587f511f207fc55d8a5d04964ffc00741ff83fe2c8448c8a6e83ff0bec03c830b0d3e343444e8a6d14e628d493f85972c66500c39b856511061f8c8f480ed084e06fc8a5870b12be0d5c0ff8fab0b0a2072686c6e104963b5c3e39275111649fc58e85fb2dda2baa47ccab114d22c2c47c8b0e8feb22b418b86630fea29345588b0b10ca57fc57d8ae1306e2a0a3fac7eb00f222b418b86e11c460bac3fa8a5d156e2ad412585fb06aa2aacb7687c68feb0c5c711866305d61fd493a83551dae526caff8a3a8feb196c33182fb062a1b3c2d687eb00f222b418b86e10fea294451d8a530bf6092c76b87c72dda291a3fac84b10561b8443295ff2936498c3e389cd2f5e1fd453349cd95ce1f0453e47f588ae5ebc57f97f515011fae18c82fa8dd303e4b42431785fe0c5c566872905fe2b1c18b8acd0cc6196c56286e925522af43f586d11e2214845618abf251212743fc47eb85fe0c5c566831505f51ba637482ff158a0c5c566938114be2b0456386630dbe22cc32d8abf08ae23cc41381b7148657fc53c97f5139a2b22374c2ff158a2b1c7118acf146a485c3fa87eb0dd22b023f5c2ff062e2b349c08a5f0cde196c9548abd0c024a245618531157e138c1f297968dd3388c51a921705fe23cc55f433f87ea00da18bc2ff1c462a9c18b8acf0fd6220c39988570de6297c65b8ac8862f124c6a38663249e0bfc56383171586155419f431785fe2afc2498aa706020c0c331865b09d21ba418b8123148657fc53c924f0e2e2b14bd78e251a1a297a374c1370346493a18bc2ff0dd2198caff83168dd32b1c19fc1b714850c5e53c82ff154e1a8456284b30dd2388c337866d0cc60bac334893b20222b242a7854d2582454c2d68317067e2e4c5654e27852a0efa686ca79154e209c90b927110f61bcc5648f631a1a16b43e0967b159538962ff82470db6115c3078e251076209c43c92490c7e4b42712c64b0c7a534a6e9cdd31595388e17f8e1f9c3e2a9c1c6839b09262b3a70fc38d09260e3c1ca8aba9c3b12cc96e97ae93a3092c2ff976106a91636341858c92971c9c4e844978816252cbc484968b571a942d54e1b933646d270cc679245d1f3e33687ce8f0b092c3c24e158d0e5cc2709c6192de90a863cc87a1142609cca0982a0984317fcc17401b80a6006a26ec4430d721b0cac7867109ba30820f7c27f039207ba707c10508660502705c22f007a0514a204e07891a5744a39840e80030134afb80c900021cc2701c4812835380607c84412b5530e60a58c389bff0abc8eb48e985de19e44744013a62221c40094dfbb04244ca6fad347275137ce09e814b09e11fc634c87f09be33e740be8f049bdb3f340bb90288c2f00b430b4de3839e08526f0cb2d167a2c94a508b6a9bbf06040c38f5c9bbb056c4664dd58aae) (q (ReplayFast.packedGroup 6 0x345c693815b08ae17dc01c5169a2d245de0de8b0ea2d323cc90b887b037a4e0c59151658962338c33b938310ee202c26683e50db232d41f68cdea2c7338c64786772e4a31528a6d123218b42a436490c4a28f451c68a8ca10cee5c94634514791e6445cc108caaa28b332ca6886112f01332e479916f30421a5c5654cc191e65bc490b8ccb10f64e0a417cd231a3a33044179382a287126c25494d11412021a85fcd231a6219ec8994c81a8d618da4aec6f30bee257443c4c7b990231bc85f8c7aa2770d3404351338962489c479510d8c2a42ea651c7290b86276c25480b5194623ba1edc0790db244341ed511980aa06a288bd20f24221bba3d7c1150f5d44363658b7926c143be1ad839521851ebe3d793b4a18b0f3c86250c787362fda861c883001d2d2e99a8b43169642fe2fb895aa17718cc31b84a913b541f694e93828f872a5c5608af50f8629fa46cc8b911b2237430585f730210c4e08a81d5099e193c1894caf8bee29b2651d46b0bd255cc146492f85da24ba641cca3190532966578ca4905f47e4bd048018aca2004417863f0c764c42400c8010ac928868fb862d0ae215cc32b907d210e01642938a20a1730e7c1c88acea16f40941af81a6a13b06bc80284c309f240846d84a1f943e121a849d5e52822253a7cac0531f29423622f80d49f231e347648384943f1174b5847e39f22443488b848d143d1c2e2f3848728d613642a642b38e1605f43f142a985520acc2fa50898dc61a9c29a8681285e09a40118172a10f1a9c29a80ca9f1f40340c38f8ea0fb197c32b8c270d9d157e213855e9c0f109c70350798dee1532838c5ef090941be2aa9318a0d7056c0634fcd9886253a6b4cfcd1f71073e0e78234930f261c6b4502f8a621a9c81784849fbb05747ee50679316430a7e1c86700221db2206c10508193d4608493bc81d3109c0744321a40e0c82455c1671f85135626a8f5090eb050c45543a5874a21d2734c0a302e5228602b88a0881b04f4206486b809621aa031c17d00c5316609d946c96f7178c5bd4a23828639a210ec5731445076610e81d8927f08ec62c470f86d61c3a065c4470195168e307893e894b039425240e981d2168a831c679277141861cb981293831b9c4e04de79bce369282eca4d14a6295c52a97e91491414e812816e9a8339546d18d411c094146372904ca09f1b8c826c5352f794126075891ea08f06bc2618109006d40e61b183c09f0b01440258f84a06f1554925503186be5dfa817d67d12ca12fc28f50298d362a3a802c1a709fe06b27f1cfe5200a432a50fcf3d1fc63e448088a1f10cd3e7e84b8ff90662422a354c6a91f3e425a7d6c32905193af6371837d1f5a05ca75ccebd1d714096373936ca0431b9c1b389e10ce10636047818c9feb0cc41978ff4a01f1a143675005861a417a1e4d0fd21960f248564f7181be03ac7b84f2d9e5a3f4a697cd2f210e0f3485c5003828604626f3c1771bcd400602a81a911313f1e7e3817720493ff681b81771fbd0c86a14821906020c827fbc1431f7935760be8d5c9fe73e94b364ff187c607da7f7c43107dd122624485f303a2266a7f5c6cb207d3fa61c3838505120c927d1c289064a2faa0efc33f03be3e62785c2bb21dd34366868f0b1f453f8637c838496f31a1c365834d06363d4448643db9c2a0f6c5bc4fdd896223324e6c9cd15552de6b3e943116f139c60758e709fb351e40d447178dca1c5c7ebc67106d65a727eacff90312425a756c7151d593a7e84b8ff920d23a7c7dc4fcd82fa3c6a7e1c1691f770c1401b4fad85b650ba79acf3502fa3f6276ad2811da93eae0bb90269f4b0a042fa4f9b9f3642ba7cfc3cb211516162c28a3a82f705ec7924f9d8d461c72785c17d1e153e6e8348595213d3e6612c828c908b0d0c42242b1856247127a6c0f704d13ba6774818303023d327b0c2872d013d567aa8f61030e3fc27cbd7f7215d243633886cf062a24327aac18303023d527cac0f304d13d4e97483809d4b3a9480d4ddf9fb205dc81848e19ea6377c4704f6f9fc605dc81d4821903a3ee2401c82110063dbc849437386e60e1a7c9cfb902ee406a18cc31926093cce7eb817d1e653e0e242854e9eb742c41e7908c9cbf00ac72f41ef8b1e45940f78476827f04fc7ad4f7fb0be3522052c45f014902f617f80bc9cbf397c0d44de3a332378c1924f3b9fc205f479d4ef19de23d027becf1902fa3eda6a4c5eb09050f8e6a491bc867f266c19f83e29c5752cc1b88e2a9a93352418f4f7786c60e1a5bdc5ed16f53dbe14e90629e2f1b94a178f172df13da6038806d0a753d8e8de831f0cda578a7adc33300193d6618083249ea7377c7f64f5188860f6cb164f4f806a085277dcfd702ee40ba762c3cd216d3ae675c8ec5208e08a48444d659aca3e7c0bc8efa9b3b00146ce8d910292247a6a0c30d11f134eec3a8d3b02ee35027a5c2411b9d3c06780817d1f313d1e11c8dce904320844014f2d82fa3cb23f7c0950fdd3d160d981bd12090a462f682909e6350bc1b1974e9e3f17b41474f17877605b2787c48301713c367e1817720413c1e81c81771fc13c1637296f89e0710f420f427d84fa17d2778c17d1de1036604f80d89dff56740d74d2f879e0f2c84a4b378ad215ac6974b3192ae2cc41ca8b369def564c18e81748c37186c16443e3806e) (ReplayFast.packedGroup 6 0x27dc6348b07185a2eec6888ce7276a18543d683eb17f90c4e25888f3104a202c3d5880718e22acc6078b8f0cf60c4a403c69b13f10f9e3949041255e1a041f387af037a2ac23d7d799225a06f45348a9b16120bb438243e7a2de1a6c34b820b837a2ada0d8c10706aa148410581b117960d54083820b03620f9c9c1887710e23bb489687af100d20be1cf9228900f1a9c2678c530ac221540fc84f7307e251c60e47afa66a5e6462341b18362133c6708c5519c6181434b839b2fc1133e1f3938310e244b4bcc925d18ad0f9e0de8ae88417041c305820b07ce133c33b9117197a31a434d839b0bfa58fa267cc751a2a330c34d839b25a50f9e10581070c160d5429083e7099e19dc88b92ff173e312434d915a899f133c65f8c6d22824564bcc44cfade245bc34d8c4c87cf1a9c1bc81eb10aa18442dc92af09f6140c27b86350d763e44bce80f5035d082e08383550362082c1bc81eb0f5e2c1c68a8c2d07ce31a20f5c1eb099e45ea105c3550416041a3d7c8f3242e222488b8c75307a34a2105c1b10c1614d429981eb099e31b45028bbf1a3e0e6cbcc88870f424d645ff86152e2609841db881f058e5d6c105899a899f4e0c438912d24ba5e6463541eba22e45bc34d869718f9041e298810719f614c46484107820e339408381ea883b33ac5758c5b18460f9e1768343307507ae0de8aea820f0d5429a85310d4e14840838ca90e520dec1be854b20821ca495781eb07ce28246378bc1185e34745878ce7068624bc30a87ad18020fae3cc8fbe87cf367c36f84b111e6115c41388251016133c1f3811527622aea1f3c96f186e2e0c67397f50c2a2f4a083c3550a423ec40838d2d1a2e2c5c63b86770962115c1f383790f5e30d21f3cc771a5a1a9c1c58bc9128e0bfc2ff84f7007221540aa8d2b2cba30f2083c3550a621a9c2998521020e0f9c1bc8c8a87cf0e2c4a3882f26361b62083c53106aa14840838379083a0b5e6cf8c7b05ae348c6178d1d161e045417683430bee418a16bc4b111e6209490b880b10f6133c9c1985283d72c846908d53187506c635388550c22237c95781b109ee1aec810410786aa14c4353854d0a6a14cc290838b2b2a251c25684f909ee2154403810700f2170c0f591430c6a510cac082d5835e0d8c0d441078c0e2154298854d0a422cdc63d869f020e4e0c438924311e645da083cfb11a4628dc5198bcf1a6242fc47984570bf619ec1f383eb104e40347ef90a91076041c09d82d705aa09241269184991710744174c3da0c23022403cd331a422f342ff949e883b01e436c81d307ca107433b9383226621dc637980b185d10766918c3d0cfe44ca0d8c6e70d4e158442a86110b72237c95784fb0a0613dc31a89cb0d7619c4254880706be06c21edc6dd0d2e4bc492e4355883a1ca4957853107b60d546458c9719de33dc1ca8ccf0d2e5dc4441920d2f5a2bc2645c729255e14c42908c9d199a33446458dc115b9327639492af193a0e54c10924111121cdc2b281bd09362bbc57a863724921a5c30a864f280229fa64ec1bd15810d561ed841d0e524abc65485310d4e1a0429a8355193a152c4e18ae319c233646478ce702b6202430284b1072a1854b5b8c1f17da1e7c1bf8ba526b2315264ec729255e32a4353854b19ba0e543248b0713ee344c673861517fa33a41bf8ca3193a30b2674cbbb05a601d46344ce78e5242ea324c4b111e65c7441586490d2e49d41ab815b1625337639492af19422b2c258869729ba5c72649c67f25a90d561ed841d0e521a043718c9319ba0d540de8ae086ab0e5429084b1146a003cc108737110614f42b2914b0bbe126c1aa863905d61b2c27e8f2a99bb06f455f4c938e524abc34086e30a4245148c083952482222439b8565037a126c58586390c6e1a5c36586151e562a0c27e82eb28010f6e29883db19f632460de8af887b710741ed8c8d995a345c67287290d021a9c58b88092d9a30d4415837f24ea2f2476b8c7687b7107439492af0a621a9c37186810a6a32346748aeb19ba324c40486df0962308c62d82f5123a1f149aa867b07b6339a646cca90e521a04353854b18c632341bf8cf1192228246178b0f1802328c64ec1150cfe35cca8d4c9191e632744159275192133c630a96f5198311c431b4c9d97a620245464c91ad7e55fc0ad8aa4991b4abc6468a091a422f046378607071e3b5c3e387a126b244346004c8d91e620ac93a8c8d1922185431b86330952276c0de88ec99232a3448e8bde991b5afc95a8e4a98c706f4567441d883a14c46318385070e32dc6468cf515e2325c67c8cef02b64bf2646c531191a324464e892318ba0ab6c038395001e6084441853d0e660ab264ec531191532462988cd2991b182c6469117192a0e544fe92410c7619249bf8882991b148464d8cf1072a608451a92490e6e191c32785652802126c5fa86151c9e18da631c531193a340c6798385070e2be465b8cff0de621c48b9891d18c51076660841c9797459466c441d883a458c5e58cdb191a19dcb928c5297972f2c6648883037a003c1ca8abe97972ba45e5906b1921107666e8c9319d62bac258815b083a5aec62d4cc18a42451c8b4482f998220ba8a3d147228a45ec9c18871225a49041ca9181837a2b128bdc1bd1619451666585b9228945a61c28387196e45a46968b17195a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d43538533083a0d8c26181f507161a1c4a38f9509f206ba20ec17f0a6a14cc20e838b05ca0a1c0fa8dcf1aca400220ec5350d4e14cc34389471f2a1c5a16bc41d20820b5a3e1c5350d4e269430888df12e6539a348c61324610f1634f82032c5d0ea639189fe87071b9c1c1909c86131b9c29a86a70a663e541848383a00a0d9c27e43098a6a1a9c2998f952139009e08382d10a6a14c435385330a420f1437286130e4e2f94b009037056213fc1c186812d3a009cb1b82df03ea267c18488ff13a626ec1d4893886133d540dac89911ee23f46a98900804f1b94b00868109fa1c9c30990370d4e14c45f2838d0a6a14cc34882e105c6564c0438027133e0c240ff87c3036a23fa3e1c1b511e223f4480824b0d7f056c51546918e4e3d4c5f24383878a1a9c3938be5020e184c81b838305be0efa1c1c3c50d4e1c9c5f281070a6a580427f8613206e0ac41c686e50a6214cc1c1868709fa0efc17582e105c6021c77b899f0d22277c47f8bb113a51a467aa890b109a23c21e2c691020e1afc29a86a70a661a043948f950a6205bc3e1904f078a0e547aa892b001e20bc441835b149124ae7ca8f5515e520be1ca906b304223cc52343c58a6a1a9c2998f95133e09a417183c51c4a06f452147c38d7e1a440b781070a6a1a9c29986810e52413c3e18b690aba40f23e1cf95133e2d041348e2505c60f12348c5330a6a041c49581f50d7e1ca43718ca90d220b7c1bf882f0a6206f445c88c919961f0a495c1070d7e14d435385330d021ca47ca86e307021e8c30a82e105c65be40438055035213f40de81fe905f1afc3948681020e14d429886a70a6620bc1bf81f511da25bc4cf89e310122822417c6bf0e5214c43538681020e14d4299882f13c620fe13482e30f4520be08386bf18c61ca429a8533105e0b84171808712562824125908911da5d940ad838d1456273a417c6bf0f47041c65485350d4e14cc34087291f2a1b8c29883c1200a5efca1796f91cd20e042a586210c4e12145bc92528d7f041c29a85310a661afc417883f03ea1e8c43fc2e105c6021a41fc99f13a60ab44ef47a3907e1e8c1568bab18422fc23d1cc95172e2f8442b839f0f46003a41fcbaf19362fd4306976318c120be2998535020e1afc1c382e505be0b9c0fa89d7133e215441f9383055a21c44a08a01225a20ba41fca051996272235fc1070a6a14c429986bf13c61fe60fa83868d7f041c29a85330d7e0e1c16f8cb703ea28a44cf8951141228e4476867b07220944513471789f206a235fc38305be07d44cf8951147225bc1c8892c83eb0b941738086820f07d408385350a621a9c309872717ca580443284f509fe1afc34081fd0e2e18dc2e4801b107e1c9c309863703fa172400d87f91eaa2d923fcc7271eaa1c9c30995a3120a2dac673887f16911afe083960109fe13d4353872717ca184cad1886503ea14d429886330c6e1afc2e4871700361fe441fcf5516b91fe62d687f91a2227dc68a8c67290612a465e47f99eaa2dbc4828b4b0952520a273c35f09f907d60fa81070dca1a9c309872717ca58041af84f5284218ca14fd20d0e6624ba0fac1070a6a14c414f872303ea184c43281b7195223fc673854a83eb041c14f86810e461b9429a85310d4e14843098be51eda21940fe95a320a213d427e8fd70b5a0bac0fa84e7036e2d3c4808b6719ce20fc5a344e78e46184c31b849b17ca0e347ee87f9096223cc94288fd19ce2d0a0fac1fd0b921c8c30986370036568c290899f19ce5bcc0fa8b3b19063ba20fac1b703e90a7e08386e50a6a14c43538521146e0a7c309872717ca580427a84ff0c6618dc35f85c90936006c7eb84e71eaa2d6c47f979513b612a45a244e79eaa2d7a14fca37020e1b9429a86a70a42184c3938be52c020e3427a8637053e126c83e429f966e568c31986370b5a5084175829f19b6281468d89db107e12a465f429f89623f74466890b16ae2dd44ed829f0952139a59bd5a30a42267c85d8ca4946f5f0c0834313aafe4a0c4794107820e14c4189880b90162d740d98af0901706f40db8a4886ab333c88b8cf88627041c1aa8b7710160dec51b8313036e2bce0de8a4c946f157439492af0a4228dc5778af303662b8a579c3a109625c7434b81b316252bbe2588b51165a293c924867f1a3128de0db8729215a0f340de8a352f36291a519cd1516ca4e0c438912d263a33624fcc5d72261202e08381b08f5f1b2c31c44cd8cee12c4924895b104a17dc4058d27099a0f9436c431396ca06cc58341f596724bbc59f41b18a6215742a6914c820f0d5429a85310d4e041c0d8831303ea333c0de8adc83eb1ca41bd9041255e32a42a5837d0d021b740fa89d503da33bc62f8bad19ee339c22b861520c22fca0fac1f50f5e31720fac1f5037a2ab20fac6e70736201c256867103ea06f41af905915e629940ea8a96862714c41898ccf0a6233342988c512f32220c399839b146a485c2988cd3125f1bc46ab86ee862714c41898cf9222e33ba1f5c67918490c4e298831307cf06f457743138a62445c0de8af68363041c36e83550a6a14c43538521036232a4394837b06fa152c957904106260f9c6708c5519b2337c60f8ba50ad61a5c258867b29b10f9e394868107ce1ebc62943e787ce06f455543e787362fdc0de8a9486271ca482083e70626) (ReplayFast.packedGroup 6 0x197436949618d321a6c557495181f2506a4a0d7b7297d24e68ce847d005a588a49bc5ff195d24be2fa80992ffd24b634c869b18c924ae5ce8bbb1bf62ed2494c5ff1a01249654e8cb71621242e1ca91e11106452c39989d092030d3c89d48ff869e0d3447848fd8cb2198436648f793b61b32478c4a9094e021a46fc0832819236611c962284b3096401b48c7a226158c88d484d83c6468a41fd20f262d20beb47819d26491ffe2ab90e48ff3524c58847e981ea5e723e1c5e70c6d1ede48495eb1ff91e8e7f2817d1e7d1c5e838946b2df11c2625480fc83c30c040f0433f81660cfa339d43d0c6d171678a817d1f65168e05a84a91901165666280a9179113e61168225043e410a27bcf4305323ed227ac4f51f4205e477e44f582fa05dc78444e78c4659fa243c48709ab188c2fa42a192520a82267c0f50fd113363098636883b55e42fa43c5a02240ec79e813d020a20e49478126870724947629084861310ac218910083bf57a40ef42d79fce061c7ab4269884e10b4880420b81d6039478c41b18896111c31c4107800a10c42128eb6804f082c01381b1004601ac08382db233a14c429995ed0bd61bd42a584850aee15c403781f10d4e178c13486cb0c6614cc29895ed144109a632b86cf0c5a06d20d8c1b1041732a408341b1820e14cc29880272bda178c2f586570a6a1a9c37a854b0362339a083c829020e009c00280410a6614c4af6857104161b143648edd1caa08bc0a4800704d261747029859141a1712134cfaf004d082e4148edf004d06d62f186330d9653ca0d8ced304d1041e08385310a9a009c47d8007000a010429995ed0bd615c476f86c50d921c9c76e8e55045e05240d8985d0c5e3814c2c84830b8a26c44fd933513b1041e298854d004e15cc76f86c50d923b7472a810700aa015c02c8dc71c42262475841078a62009c2a68edf0d9239543628edd0ae615dc29a8533020e0cac10c8e21036a13fc27d8dc71d620ccc2ca820a836b009c298854d1db1041e3fc8fae804f009c08385350a621a9c2998521036a1b9c16b868106f60c2420e87291f2a0e0c5f284e72c010e0e2ae83832f9e2d721c1c55d2f9e2bbc5b24309820e0b5c0da837b0d4e1b9c34085350a661ca47ca830909ce0e0a16bc1b5004e041c16885350a621a9c29982d7078a33bc4ea81ed16ba07d45d684cd19f61c9c5f2894b13fe0e3467a8bf3199e15a412385a2899b0d5467743c5804e06d435384cd00ae28544fb85610db612c4508856b099e1c9c5f2960113fe0e34aca8983128a0f144b044cfafd22872266c10705ae14cc29a8027036a1b9c35381f5099a184c3938be52c02252c1af836306c20ac427a84ff09f65654971942110aa499c267919711c22c945b68b3516d61ffc59644cd804e0b5c29084cd1466148401382d7099a13549c1911710e2490c8968b5113f244da26ac2d711f5133668b8d2d099a339216bc1b5004e041c16885310d220b5c26a8cfb03da33e46128c5f0cf20e6c1a191930dd913560da802705ae1a4427b8a15143a27dc4c184d512c113de2998535020e06d416b84f689ab1a6c1cd82ed126d0b5e16b8106863b4fa466485d711061c220dac0270a621a9c0da84f509fe0c7426a86e30d021ca4338816f05d615745f2838d0ce6267c48284f913ed19ce353872917ca0e3408385350a661a047ca802703ea252c134908705c6304c97485ad1eaa378227ccfdd13a90c760da84fb10aa009c298855509aa13e44cf89f71386275418e8c8c89f313543948681036a155408385350d4e14cc0fa883e89ab009c08385350a6214cc2a687f9004600944688173016e35920f5d2752be106d601381070a6a14c435385332c0207ac0b781b503ea0e1c3408729209e3e543e18987167a2d745a88b6516e20c761ca864883d71a9cb0081070a6a14cc0f583870dc61a043948f950f46185417082e32df2446404341eb85ca0b9c0fa8dcf2b260c7402a8173035106d602a8053004600944828175130d009e08385350d4e14cc0f587290d023e5401386e7036a13d427f84fd06be42dc41b855c836b009c29881eb1952152c08385350d4e14cc39486811f2a0df41bd86e7070606d4bdf8031120e409483389a12c62421c05084850c4213520dac02703d61a04353837b020e14d429987291f2a0e0c20e85310a42261c0da86a7004e07ac34085311952152c7b6837b020e14d429987291f2a0e0c20e826905c613e433789a9078e0dda27cc53503d61ca429986810d4e041c7a690871f2a009c1bd86e7134e41044ce902e87071b9c16a838309f23b2227bc1f5071507ae01381070a6a14c435385330a4207ac2a684f70e4e2f94b008363056213fcaca88e1071607d40dac1b511fd13de298854d004e1b9c35381eb020e14d429986730d7618bc312841d118e605c0fa838b2b2a251c17f8e7f09ee373c42a8f8f12124172339c53103d615742a69122899f1b9c3db85f4883b1b9c82641eb804e041c29a85310d4e14cc348854d05ae0e2c172828705ce0a0c0fa8dcf1d4e01e402a82d50ac213d433981eb0d760e0a16bc5350d4e14cc4a382ff1cfe13e46e7959505a907ae08385330d4e14c429a80270d221534290841d09f6565442a838b050e07d416b81eb2e0222f20f5c1eb099d0b5e16b8c908ce70d8c7c88d650ce623b446c88e4883b)) (q (ReplayFast.packedGroup 6 0x2ebe6348bfd1a2660dc66c49ab8a8e2c1c4d58ad497574c5c5834b9f86860bb41cb9688970712cc68b4b79870a3f1a5bac61516d30b7c31b4b678d321a5c6834b5f9aca1bd445b4b5b99765a645fc4b578cc651e2324cd050d3219225a7c37d27912d2e64f8c852512328259fcbe317fa05c45fc43c991061cec39983c89437495461649e782aa21724b9d15718ed1e8e2ca965b1e41192665e8bbb17fa4e3cb9796988c7b155c01045a38d324954bba85cb304914168ec885687931bcc68842a1ad762f6a010d601004102d63648382804302d41e48b1711a22bf458386990966141415091751ac22bc4bf58b151952152c01082e913962b1c57183952e39008639482df2c722a140108ac7073e192457142a1962e1a6446885390a6e0a844f3887f0e5229ac5428a1b25524e3c123860d16262b54443856b1ab10a8658b869911a20b440bf8b1513ce21fc5358a850bfe4e3c123860d073e221c98a863d054114161e48b1715fa1a6458380b50a4214148ba8d6115e25fac58a8729167e0ba430a8ae30b56168c70e450582aa0f2457e8b07162e234405a85390a6e21fcba88a84879302d428283c91ed245d46b087a30e520bec5a582e90c2a459c0a7853b12e653d25a5c28709e91e8e05a85050e520becbdf87a2967f32a42a582fb2f7e1ca416f963905061e1c03c967d167e111ca3594f4967f45d429d814f09c90f2628280b50e520bec9548f61079213d24f3c2e503ea373c88c43c98a0a32a4269872925520bec29b8539016a0f2417d8f610e522cfc4f38b479b4e05f46af4b3f8d6a3bd4b03861520725e8a4f3c2fb0e521a04371902507025be4310890c8a0b2d1c28285370a722d1c05a89e7167e13d25a3c0b516962d1a1e4c2e505ce0f240fa4b4b8a6e14e405a89e72c3236347bb84c31dea21fcbd149e785be07d450a89e7143a27dc34c971724a92d1e2a68b4592125efc8724b43890a27ec8389025285e39a25a0cdf102f205dc77c430190a206a20f1c385070e0c040f183249457566c0d649459222433a282c54d1ff902d605a85050e522512282c505128b06c429d81511e5514162a690c489cb0f04b8c41e9812a3af4af541b592121bd46c640b58a721a1405a81e90dc61ca49548f2b036a1ae43658fd90fd218e20f4c0b5098a05fc27281e9207a42b40758ecf1fc907a627280b503d2141431c8ffd08fe13d2272c5210d92139458b8afd160e34bc34c84b3071a1c1c442881109de101c57188550b47102c58944e58d6214e436280b50d0a1394872854f09ea11fc72886350bc61854a928fd889cb1ac436280b50d0a07a47fe84d309ea11fc72886350bc618543389525206206b20f4c54f1ff902d60f480b5162e055458a84e50b4642b2492c6051625168e87583cd21fa45241b18ac689cb1b242728d2f1eee2882272c6c9016a2c5457e8b1702aa13945638d2f06c62d02272c8e925fa249205ac0b503d31ca4954850503d10f266b68363098507a617d87290c7218cc30a87e903d23bd41e081ae83d33bd416a40b5968643ac05a8b43079102d65a180b503d240fc365936f051e4abc342863912a212a423e84e5296e14dc29c8a2b29f625120f4cfeb0c724dbcb0b828e816b2d0c0f481dd0a6e14e44bf85a312120a041449435016a19cc30a85052a4a0254342863908fa25dc27286cf097640e44c981d1208d168e2d186cb121250d47d183828b4718e44a8890883d3134c2d18b4503d214163658f2a83d31a1429b853926de52dc319828d0bc614141bc81e91ad914161c28beb02ce40942829718968b0774b0b94350c7218dc2f1942096871b243588b4314421a147bb8387098640842698ef505aa56044844b4396862d0687286b10d8a1b2434284c509b2153c2318b412c9625247758b450ac23c0a5a0c7872b422d148de86690cda043cb7c8b4102e52d1675c908f1f92434c86b814320912d0e35886c90d0a2d0c1b184c32042134c1c14b438d922d0c48494351fd12d0e36485370a722d142a78d2f03320f04384861504ae5dbc6b6823105190f263428539070e0f242698b432e010f261b184c320421ae41e4490d8d9e0d344864b45870a14dc04a854f286a05cc05a8fe9004a24025a1d5812b3a0b525a0c0952e892cfeac08e5f297d2cee342853903ba158435281cf286d168e26c85a30a9d25164a2808696733eac7e54b379dfe06b2579c265060a07424dec66f137904fe17a936481c3038409f429b85360a748324aef8d4a011251cc5e70c6128de34391bd1467198c3674a2b8cb219843674a298d161bea508c9c9251525ee68b815b1959251650889e7130628744e1897b1289289e2058e1c944342cc1e7908e941b060ca094a09844208ac8344a058276507464996a894034acc15482e893ff195c3358dfd000927ee00283e51c9126f64de837693f35534a1683971f9a1d6a4f1c23d1fe107260e4985a93bf1104b3a49d9a2ba189cafe49d38bce18d24e8c437086644520c5c47f009251a20c2c18b030a4e1a0c5d02b03163d7a4e7c6c12b7527262f48634817702ec142802d2c6126eec1c909092e30cc44b849b1a1fa062480949a79f02061c7ff49a59356330a4cfc6d50da21a0ca55405d9a2a34246558c7502b60172001c7b10dd90006afb80010e621d5400193e09313578c4b7c0f92c564c84a1e46558caa) (q (ReplayFast.packedGroup 6 0x2f1c2d18bba82e3192432189f102e221c42e5860d0de2301a321cd09176a4f145fc40c386f21ffa04fc05d0042027c061864306560edcb89844d0f4a155c4e581550f2a201c65487290a8e11d497b8cec900f12cc2a1921711124a64bcc8c548f2b341466c868119521ca445a8471147224ac689464380ba027c06196390042190c2319717100e246c3ca8c2892375c5c3ca8bf905a60ad46324795ae2e1a6425992f513e247ec42e85df0b9e115c3ca8887110a2fb43d08811073e0b4c9378df3123609ca403cbb530862e92321cd05185a2ff45dd8699100e268c1a087290b861b52061c09f00ba1b9c50d864306561854b748b671706030c5ad4b8386565c4c22684b325ea14f4305921711125e645c78557196a02a45a54b67977632f40548b5b8aae2d2e79f8f390dea3c8a3cdc6050569190e3248b4b176a32ec5fc8b5b048e1804229860d073e1e6c321913c96971a642598b4b110648349428c1b17422fa44d1834318952d2ebcc938f17b5286e02e9639013d1cee1a189a2813f017404f838b16961cec3d8c32b103e0edcb8994b30f4a266a39dc09f0f621cec6848c33180e1a6450d89a29697027c1c58b3f8a9e1ffa50dc34318e9027e04f805d14361cec6848c071a2a1a641cf84b32e3a338a50dc25b0dce0cac40f83b70c2a0b7cb869779208a266c0e3828d0ce650f4a3489d313fb1b1c1c1473b93fa34145fc873b270927f634c89f110e21bc49a885cb1435027e02e809f13fa34246038d150d3218340b849fd93fa2cfc438409f84b61b9c19583b705be5c349469779013e566c1ec828d0db20ca259fd12d248627c46828cbb17f249e49c749fda72e4d4460d497387f625ca4f8c699225a1c0c3068bfd09664c424eec9dd10e2215c60397511a29277634c912d2eea4fbc38147b1978e2eec5da87b11701269634c870302e2220c68a873310ad25ee30a90450f9d25ce34790a491d32214441972712d1201e5dd8bfd1a224e3cb978fbe8f6319e498b4357873631a20b8d255134901763d8805d195a327c64b84af194231044038c8e80bb1ec402e8d0b27aa25ec68b8c7705ea0e3c466405d8f62017401086810e5222d45b3839502e233b46828d072eba056c30296b7110647ca0b8c3950d021ca445a8b6705f605c46778d132eba15ac1ab9381177631a4b60867b1a2201e42e197ca86af5d741ca86e1185a0d5c474492b8b5a27c23d8c05d2f921ec45a59217111232b4bcc8c4091d331a463291ad181e056cb2b8f868f6301743458729255201740108729116a1ec46858c77198a25ec68b838f177d1ec602e8729125a46b43d893811256092c47486051a0e05c468948e99e3a2f2a3d8c05d235a0bec39483810f621854a5b82df0b8e18dc16e84aa8f632d9c59f80690f611bf67f086fc91c70694bb747b1985237ec616435785ea19fc9da91790f4d017602e8cad193e32ac1ab8c972fd632821abc05d195a32ac1ab91ad0f62329c65b80790db2524c5ce81d307ca32142ff86f1142e21e23d8cc9f195a2774379435780ba31046568c9f0d3232ac60b91ad0cf20d5c65380792926074c64293f70f6260321abc6f3210221dc5658eed2d22158202ec35700ba34b21abc8e91a16238c1c6835712e633ea1abc8e3071a23a463b82f513fa21c48b9897b06ad238e4748d0b18ee2e0c4718cfa970723a463b89fd10f221c48b992b5181218545c180790db2524c0e983e5198a285c5e482df196e0e14b334b8398ee27f443b8d0b0d420bd43708d270ad219d45c1886293fb1bcc6939493272e33124acd4931a4d23a64ac88e916ce0e344fe8c030c8258ccba0982493fb0e344fe495991d20e340108bc1125a15842dc86a503f225643438ba70da525661f58958978323a4010892d071a1a145f848e9804224b44748c01180a46b460186771782317c67b8cb70c0a2f3a602c687125a15842dc86a503f21b4c8d68ba786822e9c6328c5f2fd631a2600d1ad180223a44968c030cea301465b9493070e153c8664c059a4a344439d922898075c94639860521025c3c6388cb7171d30064748021235a1a1c4968bf18ac216e435281f90da60d045d38c6518d2056c2d14ba785ea5e3441148e991d224b48d689fd93fa2566b92970323d523a64ac83eb2e4a23a24acc95900422e9a474cc6511d2303a5d3c5730c2a15842dc86a50d0a08343698351235a0e1403d8e651aa22e9cb4294932c852f8666b91171a0927f633c8c310c0a27f24acc92d1aee2f844ac8bf117b63014b9286050cea5d8c6018cb716fd2fc613a940121fe17f42fb81ed05ea312ca498c7092b31584a14807912b209d4a0085f727cd25665ed895918052f865f082ef05ea303a5f0d40123d619e45e8405d98ea0e9c02e4bcfaec62eb25e5cc692ec62eea1f5c67707d52f0633b867519e91a0e3528683294d2efe2598076975f18345424b3b96be343231ec2612ced14fe23884d480431484010863d0d462ebc39195ff09262cec1dd8bbf0a7e57cc6828c9f18ca115c0ad9347123914fe150853e975f18f42908493071a0eec1de8b3b175e2efe57e8ae315662b1c542983716252cee24983bd0e4e158442a95a1167600d46b0912e967714dc25d8b3a975f04fc64f853f991e31046508acb0d42289a09fc2a11a0a342409f8c6485432ebc259815b0a7e20ac93a96bf0541) (ReplayFast.packedGroup 6 0x3af44db836903ee0742329c6530cb214625e9c99b090527464e8843522390c267f68f5d2032038480b41bb84ae2f4c14641b99f52233c274817f1f0a2fc43638f07061206e45df81bb2882572c3aa903327c63e225f8c3cf0c8500367808ef1001a1712250c66f098212825f4c12b06a12f8e0ce838297c33bec5ecc5631fb605dc8194803858a200c6038bed17fa445c60445018a02457a5dfcfd302ee40b25d5cbbf175644442189102977f10cc5df4bd3a6f6474c1624bcf9a9e05f46cb40d59c2603525e5d08d09092f0609c8992977f10b421a9106975f50a48e991ec8fcf0a0c3f381d0975710bc21b9104974f08b4b734ba5a8ba26dc096817297071a9c770813912b12dfe29a8533010d2d9e150944b17a52d6e80f81771f812cbe1cd869b22d6530a51cd5252efd286e9718a03234127c67e290229357059c4d549e79b66072c85242a1872a0a824eec5631c1d161e3c3841b0876473c38b858713f5270629884b90d4e38d44d5c16913812696be188ce8feb01f410b44a1812a128221fd2070fea2a22131c43f04c5265ea2e81731cf20094a1786bb136d2576a59945c90d355a48e7886892b3145c7708519087e521a49ed76512551d0e07b874328d124d62398ff289c3138423a84e2925b01f469f492b870a0e2cb7298190cda0c1c70d492582a214ea48dc6c9118d242e30a972a8317185412b82df0315233e0de80208c130b4c12385c18d3e18242e0405d85da0d0c02e48cb80f20a0cad14807896637723dcc6152dea0b7c654872919811e961c082fa8f47185416f87290c6d1e661c093988b571ca430885aa8f2b3f6c0be8f368dfb158c86d41eb875607acbc94649a4c206749e34645871642420c5c18b051d190eb558fbc8c7f1a743508c7e8b9f0e7c1cd8bd88b83080c1cb82ed06861ee22d1c6850da5166e12384570dbe166c323864b22725dc22cdc4570dbe4924b8e88270c8a46222cac3970c124d62257c45706860bb4bcc888511061eac906853d0c7e0c440bb8f8c87ef1a0437e407782b601da1abc68706ad0f26a3c866109c501de1c78076841b08342e0967886af240436842f3829a51e2150c39f165d004e34c84b3002509be25786e105de19fc9f5413f85a218ca061c56912b9007e00f948d00422b8c57e801f158e04fc58980c3092504fe00f8613027e1c942d5413f8042007c58a813f077a2acc54292b524ea21f401088d1003e1c9c4a582a716224ca456a413f8926007a061c3bd150a60dc5594021803e523401040699a2631a45fe8fa71859008600f8069004204fc6478ca1193e1c9430980c30b562b2a09fc01f00d2008409f417185be4a34bbc970d2b364664b65413f827e1c942498681077a281c1a082a102e2319209fc7250c2616aa061c6a308ae12cc39186810d9a14f42d696bc80d3007ca46801f00d2124c1c683bd027e327c6508c8f1882030c49e97ae82e3327c683845517f1030e565826f17c501a600f80212c02124c393819d077622d415386870a9e2de202ec6a104060e5c939859a803f007c02e8069018627b454e40c380d20d4c02e801f119e2bf44658b17004205fc58384b301862bc434087290cfe22d4589856b0c0a0f6c97a885d05e20bcc22d84592f69030e3458ca90e5226ac45a892480d3007c58b8ac700ba01a41ca8afd0d321c1c441914b08da29ac76b8ab280d3007c5638a9d05de017458b8afd0d321b741ca940300d22a1430a8b070e0e12cc441899722962c44c188a6b0e520b7cad1405d803e2c1c02e80c305fe2c5c57e869902e229ac1ab8871225a5dd49c781552cba2a121abc857162905c600f8b070186017457e8b1702e20de41ab87b1175d0d5e4f3968e8187007c58a8afd162e2b1c061890b14d5030e00f8ac700ba2c5457e8b17160e0e54c1091e12fd64a244418af115aa1ccc8aa971e80bb007c58a805d1539027e33186d080bb19e400f8b1717562bf200fc05d018627b404f80c3186a007c67d8729022a5c8a00fc0c32f92007a061c01f013e342c0618bc91a5a0d5c9d686f312b233ea1abc3571a2d030e04f8d2d1a1601740618c3526e2349c68b85f70cea1bb41abc87124865ebc67240c3813e34b468586791a2e12cc63b86a105da24d49a8401f803e1ca404f8cc51a2e114c36f802100ba342c00f80c31792165430080a70d0222d46958c7720c2302430a97132e7a155c672912908163cba061c05d2c72007e04f8cc51a16017469680c31792345c259835705fe0f24b2e801f18110f266968cc502aa5a1c90b887b272d0d5e2a78cc507161e8c5e48d2d186a0e2cc0696db10f23024195c7992d31030e02e854f0186027c6858cc51a2e34b461a8679257509ce19583b72e261e944e541718a9e030a054c45723ca5eba04fc05d013e27b4054809f125a017417f835702e20cac40f83b72e265974226845f0f4a05541398d09100e3452139cbe10b46336494c83c90b860fda0b8c1710c86192468a8c070966091c169938f110e220c3cc920d0a7a173c139817913b919262ff86f113e221c21abc92d264a4dc4b47838d02aa1c1c441920d0792342468a968b19c505c65e38bbb16fe183492a40a9813e01744f6805d013e24b417f854f018605c4b2e81552cb602a46848bb51a0a491442b40a9876e19244d2860b0152168c67140a9997a02a41ab8f268c93)))) (q (q (ReplayFast.packedGroup 6 0x2764678507001a200c32486a70d024e641fb80270d9a090ca128be91156152c35386812732009c366824317d2509449682db0c921b8c2aa90410b561ee404c83c12a2e216c0d3802d013a117c0598c4f29c217d41468627179522ae25c92a92ad2111442d4803919e00342868d0d1ede12e43428531298e153a3fac7ed0b721a9c25c95690a625dea3dec00d1a19141e283800d0e86233a3c6c0270da11d0e35386810da2009c37d45c5876e16be130928a8a0f233c283800d0b5e0e2c14385c48b5f233c00685ae8c7b03b4aed409f8cb6027a2e2c5c52e010dbe505836e8b8b3c442a645af9e22613a286c54d1edd141e00688cf1e22153486444e7ac2e1e7223bc54d1f8d0c1e2a68d6484c70fec34784e283df158cba6903483bf1534b80412d8c6e18e43089754813314342838262801b233c0ef800d013208fc5f486c90ca618ac3178625025a24b460d86a70e52211c48d85190cce19acb7c863d03de5a541c582d505be475a0f7d61928360a1414381ef08ee437c82a90e72ab24342096c8cf001a077c04c812d047e2fa41838d64825b08fc5f48c1a813317140ef800d168a02646b28099001a3f1c143872907150266006862b119e02645af812c887f475c0d4409983be003404c85af03590266006862b0c4a233c04c86e7039a139ca9941cd81ee073204cc00d0c5618944d288cf07820b7c1c094bf2a6604b43718098860f16bc0d441df801a233c0ef83070e861ef4b4a87f50f1a36ac971872900da0e141c5816702d20d9c1b4928d050610fa3fac307119e1d0cb4a8027060e233c3de87432d2a1e34006862b0c5e189435387290da6521c60c8e35070a028489a8bf909165ec23dec743060e35923a1c7290e86003446785c5060e1894364854d13fe12e434286a72ad238d44d58385179e5be23a1c00d060e077c3129765116e2d7c49587bc8b8b233c006862b0e5204b2183c1df119e00342d78307047e2fa40d396192f7e09ec25086252c3203dca0d85c5050a18bc36486a70d7a211c03c8e3500b225946a484830bde117433888ab2df117162e286e305b61d0a2e2c6c90a9a168e34294c6860f168c00688cf0b5e03dc0ef862b134a17140cb96192f7e09ec94682e5094242c486683070a662dfc29a8ea71fea06f44c14307908e1a9c71a96d702a639b499883068b8b00343158625119e401432a8c19302e3f1a2d7c8b12a49168e467800d0c4a168c37186f50b5e1d0c16d96192a6516be37180f72d020b6cb4245a38c5604b22bfc041007e416a0efc19d001a18940ef87291a7635943fa854e89cf1bd4096c8290d4e04b20efc19d001a233c39481df0b5e3f1a0efcc010a9d07363a19684825b168c2a64113839a5bba077c6e30225003639480ef001a04b40ef88cf2d2a2fac261838513c205a41b4838b051a0d9c3c6802709860e0c5018a89025626bc5c181c70ac104b646781df01de003409686e70d4e211c2bf86c90d8e1af409c892d2bd6506c2e28beb0512130c03c89e1204212fc20084e7126a18d22e2c92d2bd6096ca0d8139012a565c3d88a1b285204ac2b08ee08aff077c077857f17d60e0a2bfc1df1eb504b60778095001a077c46796b3025a0e1473d86a7132d13e60a48ff6801b03bc0ef88cf02fe065c0cd819d09f239c4b4a8f7d1d560e2c1c28369004e3c041468a23175e171419a800c89f3233c35380ef033a065c0ef884709f21b2436386bd027224b4af5941b0afe1b9c12d89950c6a184427391cf1c6a12fc46984a08aff0e14b5984c1136d13e60ef8be301dd06e697d95e7043103be07781df1ff9044e31186e881df233c4d281df16ce3f1c1c58d6501de06840d1850f251a5b9442a91ef070604e44018623127a53ba077c1df119e3f1c1c5825b004e1a9c37384e9051201e44e5835f076e0694089966f108e288c07789951d1a3bec2bf86c70d7a04e44968bc130e2274475a84f91f2246ac25f8bbf17b210040dc8fa9091a572c7c449958c46016c374d43d0dd115fe32183cf2cdd03be51188472cde01e42748083010201b40a986c71e0e08b421f802f005a57a4200821111be3ea475a85611d1a3bec5d5841b24b24f645df8bd90eda15fc077840d1eb910fe35e8995087e46ac42a49cbaeca069cacd89cb2a490c26184901c96cf077c5bc4803a00a2f8440143f98c4625ba0efcb7303be30145b388cf0e5218a435385b90d8a171c2a684b907f238d2600c54d090255a25b3c1df0c52187460289fb0feb233c5af88b718020e2c1c2847523690fe68e790c10909077e46781df18061fd439483f908f630021fccb6707f2303c2a647f588fe12044e486350c2a184460084810dea4b3419487f52b2d300e60281df16be22dc2a6838b070a4b0412d8fac87f311ecaf391ce83bf300c0ef8197119e5a6c39488690a99077e60188cf025604b402a969b0e52153425c88690a6255a434294c70342143c1fc8709116e021c0ef838a98371ca460bcd850a99300e60b847b1806233a60bc635119e5a6c6028b67239e1ca42a6870b0d4e12e428d4c0f897213643538e34980b233c2408c038e523006ab4854c8dfb1bf48704bf98dce5bfa5f8c0051b3a247c0be8d5496cf274c24243078542512c61f8b6717be0d0c85e411389820c1c08949b79cf639e46d846598a2e01644db41f78a32130433780a12e9e) (q (ReplayFast.packedGroup 6 0x2fc20fbc59d01aa009c32f85e30e36155a070c5730aea035401397d7000215dca9d8129004600ac16d81f68003000406a800d01c2178c33684210d920c941918634884303841edc5e30c61000606a865f0cd615cc2ba84210002009c299952b2a66283c20d851e800310845a380d5084215cc2ba97d701c2502423586c90946283c000832d8e4e029a000d5131006001c00283e52a6a159c2b885731b4e3b0472b8eb31dc6360c6e4848d045e061c0008fc309da2d4c5aa832d0af60f6a251c4211bd2369a235cee708430354210846b004e54cc32f866d0cae05bc4838bef136511ae21087270ab5108607080d50ab21fb401381efa732613a070c0d50d8a3b9c06a86c50d96178c33680e1001a0c940a0c3230c6d038606a86c50cbe178c070952b1a76009c2ce8e9c81c3035453a86c50d9619ac2ac84ff0e863c4442d80e10a9a3dfa070c0d50d8a112c32f85e30cae54a47a6863681ab035476c80d5168e038406a89ff0cbe19ac2b98575028e283c766851900421084335865f141e146476694e32812335c5178d8281c303544ff865f0cd6195c69d95331b76051c2a68ecd05b61bd4ac086cd01c2600451785150042257a06ac9ff000a15cc06a94f71d9636ec50781412c3a016cb148da31b8e3ac46c084c909d6061c4678b588237132408d414181aa53dc6dd8a0f000a3b2c21783e50bd6120cacd935b01fe07bc2748dc71b02543c0c3814083df0354a7b8dbb094600141f280950bd63c3c0f787270aad07be2f188ee81ab27fc32f85e30cae03540a3952b1a7616742a6854b0dea1b3436892a50e3612a4121807300b6155a0a3c14705b604a206ac9ff01aa1ca42a640e19ad605dc6b340d593fe00141f2865f0bc619ac32b80d50a9a0b6c37d81ef2c3218da06ac65f0cae1b3436894ff0cd615dc69d95330e1a22c416d958111a6038406a855508d6600428d81a316f635dc74b40e18cbe195c36694ff0da2090c45888d31a760b6cac095330cd617b433685730aee60042ae851b01c20854972885100564ba405b861a91a700842ac48b193fe1532248d19b0fb61242386c289127d1646af1892e8697184c37286872d6622c42c8870d122a18dc1a5966c850b0a14a60482981f211fcb424803827a05246db47e78c2a4b7a3ebd4291eb208423dec76d098d1e6e2888509128d1bde87a856321f119269df8c588b3b0674804450d8dca184c283ccc10be913de3438b56895f19a4087974e894700141f2965b2cda3522250ca091c7511de309867281b303642fa42d785ae060c0c08f48887f109c20787d709450cfe21d94f0860f184cb4280f911dd0ace31292b2846b10942178eae83ef153c19f854c83bf184c2ae40e18d563a844be409d9c6635e47268e1701c236f2034ce2b02d200da006c8cf001a141c034809d004e1b0c37d409d80d20034467802721d2233c414806980d2233c2838235047e2fa428b80590ca6003404e81df0dc61a9c36685190cd612fc9cc859d0566026c75e90412e0a07da159d167087d077e04e8069119e141c11a823f17d2145c02c80d5001a1a9c0ef8519060e199c337809b182e19645d2969504ca1f9c1c54235919e0034283806903be1a9c06a809d00a608d434086cd04862fa428b8519097e0acc0cc809b0cb22e9449682650b3a51441639718856703543de4235860e064c60b970083bf361408a87ec813b233c03486a70a0e003404e81df0dc61a04366824317d2145c28c81af0cd612fc37d83630b3a5be20efc00d119e141c11a812b284a1fb406a81de846b0274467806901aa305c0d78beb2d2907a60be8fce81ab233c00680d50a0e01a4891892d03d2506c2d1854c83d31a9c34081e90df503560348507001a233c49686a701aa560405f83010b46090c3668681071611da06ac507119e01a4006809d1ede566c2d180930d4e04e449684790a9a1a0406a86cd2e1204560959424813b233c28380690d4e003418082430d9a1fb4340850c80d3003446784a10d021bec01381bd00d2027446782350a0e24b4af5819b0d4e003425086810d9a045431686fb145a0b44373942500da27841b391ab0aaa3cd41598ce5183e31543cd8ce0822b233c0348507046a003404e84a10d021bec35386cd284a01b40b489e1204a26bc1b38369033606742d78114894301a404e8507125a57ac006838b0f3908d604e838100d2141c006879d125a57aa0f7c6f71686152a034c0690f7904562d5904112f2396c0e84069919e141c0068069004e14c436186fb08ed01a646784a110061a04353800d0d9a141c1218be9013a24b405f9581034e0edcb49919d005a08d4bdd8129255216b42aa8f931bbe07bc2d58069022a2f6c5f68bd1095e302208ac2d309ee2e0408a8bac894302740068799013a233c1c48fc708ee168c2a7409d801a128404e819d119e234c32482db2732009c35386810d9a1b8cb7c86211fa20f346b448d38942233c04e800d0f3a0e140ef8167138255a2250c8cf0d4e027400684a10dc6192416d8681116350bcb5944a1813a067428388cf001a22c4496941b0942009cbdf85a30a9a43ea2d1c4b90b451286496941b04b6059c04a86a7032e06741b794b30942286c32d866d00da054442d86cd1c36531c4d5854d0c3e2f4a458c09d0a0e233c00696b3070a043c26090e91d0e3a2c2a689cf0fd9) (ReplayFast.packedGroup 6 0x4b7c484180023c1240ec0011c2904c600081308577000415d44dd80021372401c0011bfd1efe000974e825f000409747858002217a3a3c001111d133e00084ce8e1f00044be470d80025a12360c001302d1a4e00097bc84cf0004133467180025aba336c0012e25028600080a08cd70004b8646658002251a155c0010555197e000942e8caf000452c450b8002142a329c0010d2518fe00094768c3700049bc45f5800251fa2f6c00128d117ae000943c8bc7000438744d78002135a2eac001235513f600084fc8ba700048da45b1800217d22d0c0010ce115ee35383568aef000437386851e2236d46c24575957e248c55543a7874e2ae22b9d7dd160515c653991511549159e1ea84108a6723a48be452f873e523a293c3a71b1d13e630a9782894700d40168460892f00043728eac89232b645548893152501a6a59806888d7460cc1244219b1659321edd2230fed0cb61ca8aa6846f08dc6f14323872a290a0f4c1e91e510b6e3288b1c85230004360812e837338c40dc41eb8c1a07aa13bc26112f509b61cb9358846b5da4499420d8cb6279a0fbc1791419015e299805683eb1a6431f41d78c3208320e4c46f13bd058613b81c8828301042d0411f8c0e125a083c04b1c81039e0a5811e81ab1a8469c4009801227a2065c5d50ba502c633b8746814f014c80040618bfe1e1202dc6851ba1015e3298d7e802b1a7444640078202061c8e5400581f6111c4e2400180b602c40658015014e1b14000805700aa19b42b88323064a21044aa896700c23a0a000c0a7016218bc06580b10646016c420866d064a000400283e5000e35244bf80050ae22a7c54b83ed1525001e02d80e7124e00141f285eb01623b4c23180cb0646016c420866d064a005405386c5000215c42b98575098a55a429b85392fae3a9c54f8aa119fa058400380d5123e3ada073c05b05f600542a985370a72032c058832300b619b4192800103ea5a0423540cb816215dc2b994df047e005436581510d92000432f8657020e03ec06589d701cd041e00a86cb0d920f6a073c5730a4e2372058c05b002a029c364953e814f3a1c02dc0e700b60054013865f0cae25fc0538f7f0c5a05042238924814f016c2b98575002a009cbeb80e7014e000405886c90d8a18bc0838ca930ba3d843368325000a0e2c1358ebf09f2356c754800718f1039e02d801501621b247d740b19dbe016e32f865700b602c4073862d028318bc36740e781ce0054058849b004e1bd42908001065a15c40a0857324ba2c645898b01163e159434c86752625050644188890e661cdc2b2972081cf016ca7940b180b6197c336865701621b3c37a80e706460c9400283e50bd60e2c1438f8281ab050c06a40e78bc602c431a40e181fe04ca06ac1491b2102c602d80150cbe178c36280d501620384964859d0e35038600a86c5004e155c77340d58bc60502058c00100b6005436280b10ae615d401397d7014e00147638e091b5a37bc72e82271bd655da058c05b0162005202dc5730aea005401397d70d961b242488001000a0f942b88c270a4e47dc58c4015802a035402d98692a1d035600a8c19000219b406a91bd2a16210454e40d5802a195c32f86d10c3661a421040a781c216c46bd405b80b60054a9f86570cbe0054368862b1831016e32b865f002a186c368401589461b1c06a82db03ee552c00a805b014e159c3178f1e814f029c3178e2e814f0a44363826c80b70354aa581f705b6128c507805b01ce08d42978015000e1b1c002804107ca197c33586650ae215cc2bb86572cda029c11d8ec3279a0c2ca6f8e0d0e7a321c0eb40a78bda18bc145401599521b1c00a80a6892300141f2865f0cd619942b8865704760c6c76141d7800a3b2c6d1946f1b8d029e31781d7063600042f185ed0ae615dc14694df070e3ddc16387f70e4e029c1cf8e90802b001c2bb80f9141e5efc386966d2836016c135846301ce14bc11a8edd000a010400a873d09223812251c0d51dbd09b600285711a9a37e41368e8285b7035476f81f70c5e035476f86c7000e27fc00080051d96368c6f2842f0992005445d881c828f15641dd855681ab22c417d82db13fe07dc0a380010cbe15dc32b86f5127e1b3431680d483af17b4a8e81d681a3034445741f783ee543c0fb8421800a0f946a489ff000215ea0fbc1f7084253fc36389ff29fe1efc336854d0a960b6c4fd95eb0ace01f403d91a4884307dc25189ff000223442bd89fb109e03fc21044a393fe000400283e50ae215dc5788b110af627ec38689631bae1b1c9758ed083ef07dca9e89ff03ee1efca7f41f783ee128c30dc9ff0f7d15ee00285712e722bc22b3c00507ca15dc11d962289db068ca6544a393fe000400283e51bae2bc211ac235000911ae148800507ca17ac24285712fce37e456b8a9303aa2982210c001000a39d46598d9483ef001473a8d952a3e376a070c051009635f206ac00507ca375c6b18a648003000406a952b2a66585c73c40d581aa0004223802701c225fc49294f701f219b46dd925f064a00346a040e181c22d1c0708d3b01aa009c000865f0bc658742ce907f03ee1bd438d80a70ab600341bd8b7b054107de0708d3b0b3a0354ac68007000258742b98575004e5f5c336854f0a9a07dc23184c50d921b144018b7b0ab2003419283231c7a))) (q (ReplayFast.packedGroup 6 0x109c216810da14e427c84d84fb2601042e85681b71396429c08684e90a1e427c7dc803d026e10a402884db0216572a09bc0e501be3c6cae78f748217272c08685110216422c250822f0b2e42bc2c486d08217042c209410d821605fc09b410b8212406c0c18f751f263ee4086810b01fe00ac01989cb214e05fc72280d300fe01ec07a90a30ac610cc09a84e90a2232642629753181610024e5c17f112242b2346c0db01a5136e0a18fb8892f136c2698496818f1a1c34689b9071a031a4dac69b26cd265e2ff895a91770ca4bb744a3894607ca3f8d81b06490a1607b82848f07009cbea426f811e04043bc877b18861d9c3b88c872ac2219c0b18917285a1a8413746ada332071c8ea95c68c93041419a8124820f022c02580e50076041cae145e3814205b22dbc54d143d150e7888685025e1fd223bc1a520ed11ae324886688a322ec35183eb8d4e156a1aac4b90d161c3a136ca4f064258020acc46b192e07b417d815906f630920accc5f04da0c2c0ac8cfb03da0d545f98bad05a6091c17683430b820ec467b85b719e90ec67df89b508a109b60ac8cfb08d6325c4c181ed82b233ec249815919f607b4168861304da351c319426d88d6325c0ac8cfb13aa0d541368bad07762d740f682d117e60ec46128c5f0b5a3e9c2dc8cf687631b9c309825b0b620eec34382ff06f25a3c98f828f1342178c23b95470e1e125c2a48e591f1d07b60ac8cfb0d46317c1c6826d175a07b4438887d24861f5430983b12daa30921d8c46b192e1b9c12d85b1089a5a3c3328155095a150c67741ed84da2eb467c846b192e07b49b886f319e90c862aa801e84db27540ac8cfb129633d467c826d10f21bca136c46b192e056467d849307762d741c6835517e60b4c12387a1269e333a0acc15916ba265c2358c9705fe1a1c0ac8b5d06aa2fcc30689d5003e0fac67c8c5f06f61a6c1d891f319de220c906826d0f061ab40aa8665095a150c22b8cce84db05645ae801f07d633e41aa8bf308d6325c62f83b10c1a1a6c8f988870f420dec4ea8cf7064209b45d6968f2c9a05a44a043eb82b22d742358c9718be1a6c578800d06aa2fcc1f58bad26e233d433a971487d70d545f98c5f0d364f120f6c1ed07d505660ac8af087d70fac37641598fe233bc0ac8ca919de0d545f9860d03da463467c47f18a9a33bc0ac87f1110648347c68cce8fe30d545f983b5245216ac67b435586aa2bc400689ca86ab11ac64b89ed19de1fc41aa8cfa8fe311ac64b8cf905fe1a1c0f696f7274e1a8c0aa88b1095a33bc98586f088d71fc44e78cfb13aa317c393894b19ea591c2358bf2939f1fc44918c5e8fe32704612868713aa33e439485ab27324e0467b8bad139e18143f886a7004e1d0c3668341069e0d349628c5f08aa23c44ed8bf305c649423f8caf119da007c3f88b5c939f33e43948af10b5633dc67d86a318be33ec4e08c2519f24e045d6824b24c61f1c3d0859517e657fc4e5c1b316b911ae35195ff08d527064e58ccf13822d724e5c30b132d27064e087c9242e33bc0ae8f8c93834cec578446b96ba07b42358cee8a6745cc896981e8197032c29949b7895a16824d5c8f312b620ac2e889a5a4ea498a370c6e123c5265e0068af0818f055406349958cf21bbc438912d27111f461a18679056a0f442e5932b0fa1262665d81bd15a1260e39194e88e6f1a9c34284b90b4114ae54181bf94f2228c5468395150a4afc1568a8b0a561cdc0ae8a772e5229fc95481bf14f91cde54288a3151a28d490b80c714fe4aa490e8a7a8a57228c5468a8514f20ab4a4c41bf9306228c5468a8514f20e5451a921711e6182c93e873714f653247b291411f1a07040df84292ac21d54658852a930729e44518a8d072a2a1451a92172f5d25ee95e853c914729dc4bd8a810d4229e417a86e1257e228c53e8a830966252c543856910c62094bd7497baf8628f2485d3810a9d0d2e16281b884bb5b5c315809e8373512c12e40bd92fa02f4b2d897b1f8d02f617d854f1f8e00344be80bd2b3606744a8941b0696242c173931f037243347bc825c817b003441780bc92ff18942d8497dad2a25ee17d854e92ab0e6c558425d8542255212cc25d04b111be23785b08023038c246801092f30de44a4496f959e0e3c55d49678cbe05b2061c0c31501166e305859a85530aa431b49638ad219f406a495f82422cba4aacbdf071e2f9a4a3c66b22ba4a324a0c6a7135e199249fcadd155a60dc57a493d97324e0460a43078c260c1cb9e44e789ce2ce2061cb0315be2bec56180c315fd1e6e04d961080c7018c40c400180021e6a414c001105124d60009458869700041a546e980021ba2257c001095d141e00085068a1b00042864477800211da183c001060d036600080d889ef000427b453f800214fa159c0010565062e000818a926700045fc4501800214020e6c001039924be0008fa481df000407743f980020fe2179c00105e50f2600083c8921b00044864171800205c23a8c0010ea124ae0008a00924f00044ec491b80022502477c00112dd135600084d48e2f000438b48e980022622469c00115111646000859091a300047c842a980020aa220ec0010839121e00084868ce7000433948bb8002414a458c0012049223e0008f0a911b0004a3c485f80023c5a42dc0011e6109f6000827c909f) (q (ReplayFast.packedGroup 6 0x19c426993b70a99080605f901b215635a4b0b90a3027a05fc2b18433004213a429688170ece07164338fb8808f02fc80d81c5068204f4006830b215605fc7dc8d69007a553cb0b87690eda428c643875718b213140a0804709410506025871102821e4484f95ad2135011e05f901b215635a4b0b90a3001a1a1c060800902fe39143eb8de3052a186402390ad213e06742d291ed109d07161a08121001a42ac0048e4506663e7c8348d690fae0adc15f85ed1216596a05fc0bf011e05540bf8fb91f26040c1008ff9038a1d6c3b890ad02c6068cc1341c59f72050c0aa8f932d520c2c1008ff9038a002442886a884033ee40aa8f9301be03040bf8e3f0242069c1c682010ef21d9c13780b884033ee4081814302aa3e4c05f808f01be05fc0e182070eaa1dd4064816302ca08043b48c8728aa0c4cb544201817e09443078155018204840d3838d0206050c01e808f01be012c0bf840d01720bd442285510ec208048f394f90f3d080627481fb0402496400c842308120f4c20c909e840f3ee40a181551f2605fc3af876b28aa5aa420680b9098a148c185834309d2429c84581f782a2051609c853a817f0554060817f1c8638fc4a987550ea61d7c3b58773017e07e40a28ff9034e04f420680b9071a1a847dc8f9328aa5aa46a1818c828b05547c989531f72050c3aa875f2d520c2c05f800910a2422c44b904b06522e4c8cc40bf92a6023c0609069017e0b140a28ff9038b068c856414582aa3e4c0bf8fb902861d543af96a90ea61dcc08194550cfe0594258876b1c8638fcaa78337028a4d020a4c333017105163a987730eaa1d7c0aa817f1c8638fc7dc8f930286040ca2a96a9112e058c0b284b12f8e0e3cb5040bf8a5605547c940b9827a4f92022c00d0a55002602282070012406c0ce90ac801302fc05c8009001711fc8554009828a3dd406f80bf0172055400481492146118c10d8563215a42ac853848109f6426c6b0842d098a002c7dc4149803e3e4c27480df185608220a2c0bf017256040a481452a49052623c90aa828b01141a08e450c360b0c354414188fe1204851863d213502fe0228341017e1aa4083c1a5215902fe7ba85131e3602e42318009008a086c0bf814903ee1d2c252849f214616f48e7909b086210bc85790a7124242b205cc009008a01f4042817f02823dd4255814902aa086c03e80852146051405c8f1b1e26041a05cc0bf017200bc20c84e9038a08267fc850f2159071606f81052a321db4a1d90910512412a0a2c42d0866426c85395ad09b242aa0a0c009169a428cacd8f1b043642b40d08ff9026e5752004c2092036050484f80450682086c03e808502fe002478d8f13028a3dd411e90a3084e57540e28ff8847b05fc042807d0436011484f81410412002478d8f13028a58147ba41458292051425590a2828b109c0834009a15601140a48141213e086c042817f29e2566c2a790a31eea0514213889d001105160a0909f00a2011410d807d010a02fca78959b0a964e048518e8d098a003421381451f710826856819d008a081e1a086a8838b067c3544141a156050478d8463213e01141a0821b029203940e290a308f6426c48f84c52ea63584102c027207d071684f805102fe109c25294612036310c0e295a503b3277c7ba41c593be22720a0c463213e01440228341043611fc24090a3213610b4020814901da07140a08731209622743c5823d0462549485690691f360a540d281a11f3e08220e2d09f07aa01042168051008a086c040807d010a052407688730e621f6c3c596e1215e370c83481c502822274a92829503b10506028842d0082086c39887e5123e020404295df2ce20504bf241d9808a086c5ea82051ff20cbc0cf9096808b020403e80852116264c11d824320d2412c85781c5008a043410390a303b2427c32284632156120484d8f9707aa0fc43f087d90f261f94a329585052a549444e4645a146090c086823b209601f40428081132641a410d807d2836406c26d80ed007e013c3988c431b32272a0ecd08b040e428c0768243008a043411d904b007e01f40428081132641a4027821b09b61cf48cd81d92836406c32295ad098a2082322d0af2096426cab2826b017d0766845823b0486011485590af03b21204bfb41d9a116090c022810d0476412c01f807d010a02044c99069009e081c85180ed0436136c39e919b02fe55ac185800d2b86158c85690a709f624940ec92a904d61912103c045010a53c4855410da15e10d421890a31c02426a022d08b00fa0214040899320d2013c12190af1e36011426d90ad034606747fc901b040e10dc218842b0219081e10d807d010a575425290a308c612aa022cf1b0476412c01f807d010a02044c99069038a090c10d817f212e01147ba89d9040e3fe24ecc17f043601f404280811326090c11d904b20d2071401f8f1b212e01147ba80e5215e04f44ec90a72ae21db432489e1a036277e0cd90ac93b3048403e80850102264c6b48e9f098a26ec01389248f1f3dd4103c1a1215901160729069009e42bc045829d2b161d543c7947d040e0cd42c98f9b1ff2011485389d5829659024e8c30b0019173e2e796de939f197cb5949cbab363dd22cbc4e92601162611484138d5a412a085c10b1d4a42b47ea859d2121100611482232096398c83441378866) (ReplayFast.packedGroup 6 0x1e003800900521ebc8534009817e406c84886a90b3a42b2003d0ad0052429c005903f0216011c05f901b0d8626ec00381071e36002472284cf1eea04341b584fd0ab1002e01490a7017e406c855844700120324013853b09a6002c85640c9800e011c004810b017e406c01490a7020e3c6c72281510d520d8c08684cf1ee9001e05f901b000e3dd4b0e90ac800f02fc80d8029214e00240038ff9272a04f4102400788c600a48538007038a111c46f853a800f041c78d808b0052429c8558fb909360394023810b1c8638fc26284d9000e50b4456909b0eb618042328c430192253c8c497aa821b389c8494107a15602fc80d8029214e002472293bd0222043c083903f0d721b0c2d04107817e406c00490ad277a044400540bf82aa3e4c05f84c5026e04f47fc8105009a00a48538151024a041c26d810b0d9642bc0868141124a13a461581270eda1d5c2dd904b04763a3c7ba940b27e653440c790ac828300a40d890a6827b00a485380091c8a052209bc029214e002409b8ff9207e009c9a14137a11604940838029214e136c02681370846111c221844b087a428c84d90af213e01041178e3707aa019c3aa903f0f9a366411e8f74826f041c845804d024a42ac00484db02163ee401e8a4f281253c47ba90a3026e02e49e095870eda0d2424f9258826f00f409290ab017e131426d8343068e5aa40a08760824b04dc78d808d02aa00a485384db02163ee408182071ff204f41008423088e10f4851909f1c5257543a687490ed6310c3b881252b12058c0ec8f74840300a485380bf098a0804492413da116042c7dc81031e36002426d81070076081c7fc80bf026e426c10495b507d2085c3ba875507da055471490a30db204f45b54217809a040c3af876b0e8215441a2812484131d34104876b0171081e7dc8137017e131401490a7001239140a781492116081c102853a840f041c0aa8029214e111c225843d214642bc84f8e291c161d320a4c14f0d861a4a09bcf1b215602fc2628029214e042c0048e45088605247fc814f0a76009c81f81370a9a45fc26e4149820a00a4853844307ca42ac08380bf098a136c08582011ac224948458fb9040e04940a49069041256d42318d7107fa2e4c7a742098e9a1d7c1a18550840f04140468769253e321c3b995b5140a0592100c029214e07160139090817f42b40aa8f931f72071405f41d9868e0e3c845909708021b2c85741c58052429c08584e909fe394c7fc418f8052429c0048d992c12427a09ec02902160024722849b0aca133c4188f75241a452c04780c912a6058c0b292490722193cbc9413785261612083c0e51e36002406f8f7501261a32014c047215a042c0048a4f0ac6428c85580290012042c0238a4f2156158c85190ad0a4239145248685020e292c3f686a71e2212e414884e30a3611ec222410789d242b405fc0090ab100a62908009098a5d4c23d8441080a0ff4014901512960faa023cd69215a3e4c8558009277a0444848800b88a21a1483c4009808e3dd44f080471eea04dc851800b1e36041c3b9929f0012429c05f8ff902fe041404681791072058c23190ad034a581484b8441071e426c1ae8fb8826f002c083929f0012429c05f8ff902fe04dc80d8e2913ba13a42759301213d002e00490a70016428c2b1818e8017011c7ba813d0012429c05f8ff909d6427c0058b4c831f080409ec0471eea566c00490a7017e3fe40bf81372036277400590a2826f011c0ec4107817e3fe40bf8769038a1da40839097017e3fe40c7833520d204dc3bd8009214e04f40238f7502fe391427484eb213e549415c82c1040e428c07685630042070a103c5eb1699063e05f8ff9008e3dd40bf80b913c104de78d80e50ed21dec05f8ff9027a011c7ba817f1ad2070c856819b034a406c84b81370171002605f8ff9027a011c7ba817f041242b40cd81a52036425c082826f0ed204940048f1b1e2604de046838f031e081c3ba4009808e3dd410b90a3215a069405f8ff90336406c082817f027a09bc3b481251f3e054484b864920d204dc076804d001203c474789d7131e110c857909b0082162439e426f8ee6321c94f80bf1ff2011c7ba8217214642b40cd901b020a14840bf8fb91f2651542a8867f061609bc78d808d1822119c96a816484df011c7ba90ad034a425c1e5908b02a2002409c8e8e847b024c078959b234e118cb70904a842f011c7ba8009003605443548107808e041c7ba4209817e3fe40238f75001205fc10b90a3003605447dc908b0412010c083909684133ee484580471eea1d9c3bc823d01ca082211ec0bf1ff2011c7ba83cb2b7a425c0cc901a842f42b405f8ff91f720404076813d009a011c7ba800902fe066c0d2813720363e4c84b95bd23960f2cab78c2b0efe1314845833509d21b2c8ba815120d242bc4eb85bb0825082678d80932a7642aa05fc78f008f42b402380bf047a406a023c047004e42b405f901b033a085c84b4047817e406c85582092146585c78d90ad033a425c0cb8ff9008e05fc7dc89f9098a5d4c23d854a842f011c06080090aae3b544519281053a085c834423d833a26ea104d0a7008e037c0bf85630866039c100c4e9003d011e05f901b008e3fe40cb90ac808f42ac05f901b1c8a011c8458d69012a08048539091001a1a1c36586b9121a))))) (q (q (q (ReplayFast.packedGroup 6 0x9601282b714390096b008025056e0c82012cf45004901ae01080be8047009401181bd1429008e0128f4500d601b4037826f00e235b4012806b0046003417d837f05210ade0de802484df009413789ed001909be483826f004a01ac0118b4f0523467459d426f804a01ac01182fb0e5253a41b1919d1a1903460a0855a814f45c438140598d324cb202ac335059a562a029c5572e31009601280a705f62392012c02500a622cc06880a711ca01b4035806f00e222bc02a889f06fe229c1a18059078209b63718ca90e5206a630a81c880b30344c2283bd11ba11542954055915e009402988b301a23b5c3e392750f42222c02a9845077a23742ca852a80ab03441c6805911da215491488dc80a7034405388e500da01ac02c806f00e20edc1be837b0a5622bc44f88a705a6091c2e0826c804b03440128023233e22640d4806b00e201b403788a700a60154457835106860b5a0d4c89901a2029c472837b0786029c472805500a61c8c7aa40d181a22264bb28155119206a424988ec835322e43058f8d242e2224381869b115d0346029805501a23892053c29100a6015405382b71131029e05388ed0522014c02a826f0352130c46e8155071a1a5c41a88c8856f241c4c34291814e23b413788dd0d2e0a4446b88c9100a22f2148c0a70aad09be02c885481a305fc48340a7b08a237405388c504de580414888c911725d941de80d130690a46137819d092509be44c890700a6015413740a7804a008c0298055014e22640b6826f8e4e3d52053c025004605fc348855502e6029a136c85511b908f63058928846b068c097421788ae1904327897a82d71a8c391939e821f043c7dd816a821b0bd41d1810d26ad084e1cb852a840f29745c296510019081634389c70b41080618b865283b319fc83641c996ea52dc33582df255e0b74224886c838f2454b4a41c59de63b920d8c45f005609640598486831f0e846224141831e151c0a0868b03be15741aa94c50e4a580c0d88d6f0c2e11844c083be83630c543a1418f8a621a2c99e414985a6001a0a0c68b02821be4391855c828315740a0868b2989050625c855d0d56199437186f50fda3c4414888ab284904fe52d8a9b227a2a4a092c6e30e6d048e0d980cb824a013c57e801f01962b1c1c98123153a2acc9d187b5229637349d4412381961ca49c08a6b024a013c563839315fa2acc09182f50d423b5c3e292751dda2044445833b0682050458b9229027d050634386e30d46281c29084f103fe26da09fc5ab1625032e0658b17024a2bf40278729276e2a7434086a329d20ea41ed8a6b048e0b4c55985c127460bb458987b30e0a16a458840cb824a2c1c0278729027e2b5495493b70196056209fc125160e007c380855b0e52049400f8afd009e2acc091813f153a0dec11a9012827f049457e84b3009e4e8c48187b4824b04943948f110d161b8c25c86a70fda55a42d68531255204fc05f8141162e0e842d590151626105c5db812f0a29049609f81590e522c1c9cc81491b9a4dcc0924149827e02fc394939902b22c1c0a08b1706f6032e54e8ab30cfe12c434d82ed0195050609f80bf0e521aac571814102b21a0458393990962115c29e882710561e8493a812527360f6c90d8a6a824b02fc6e68ac7072604920a0c72915c64aa456a844f06aa1a2c355813f160e53145f281ff06be0e3454e8dcd1bea2b1a09fc17f04da1ca409f8159255212e458b86e30d4e14c439b8f110fda0bac1a0956915c61114305851b12be2aca09fcb170b562c4c34b8b0722de2b8a09ec827110e458209bc7cb156504969d49333153a0dfc53541078e4648fa064d8050dd902fe05f8b712c02041c17d8b6f01921562083c0bf16e2293c24987270d46041c5928125167a0d849118b35165204dc5b7838b0db60324343866516c612b4350813d16da0a9c5188b490656204a09ec107164a0b4c12380bf16e224144a58b6b0bf6124c1c686130dca0bf422685b0826f041c59280bf16e21a8c393922316520b4c1238b350b564edc5b685c11659049659a8a4f020e0d4c1c38681070202fc5b88493071a1c9c35186e505ea04942d083150e862d8c4038b64824b0d4c2568b651b9a2332086c5ad027d041e08380bf16e2042e2ac9600820f02fc5b896010e4e1a8c3728a4f16ca03245b786812c7258dc3a18b3d165a04bc40487f51381032605f8b710e4e2d94b0084e92bea115c482894b16d6124c1c68a4f0bee1bcc4ad896d10f2056459e92710d0a14c43f683b9116a2cd42d68b290f822db205fc0bf02160bec2d5963906fe2db459e8b2d0d2e18146e68cb8817f02fc59e8b250dba032408582fb195216ac394837b16da2cb434b810d0a8e15dc5a48b6516c6114c259853d104e20940838b6b0ca22cd2086c0bf167a0bec1bd8729195203243738125165209843368615021a05645968b25149e2dac0ea87351692141c933905e824b0bec1bd8b2d0b562db4592824705a6170459a410d8db20724a58410b96de2d4488b8b64820f293c36c807929260f940e98a1716910326380855c817f2c9405f8b6f166a27bc93a887d10ad02fe5928a4f195216ac5b6856b0c0a02fc2a38b4904262d9205fc3530e021784592824b02b237345b2937306b1013e00f8a4e808f189c4954029804e45d2005c04f25b5002615e81c725f5) (ReplayFast.packedGroup 6 0x57fc061421d9586051c5828323043a14aa191c147160a0bec34086a30dca2b0c191826d155e03bc5338381049607fc2d084ad224e2bea0a3cac306ca2c0c0a38ac286cb0d941ca8adf08da1ca42d58a67160215ac34b837113124aa457d916f15d90dc61258adf0c02477a1b2c3530dc61c0454c83650a5618543948ca905f60e0446587b92dea2da4a5b88290b92128c75d436585762c1210ec21d15322abc1a184550b562c0210ec725052a58dc53382d3155e01d4a5d8b0080d30dc403441ab87362aba0a3c923155d04fe58781ab027e2c8c2fb814712b62baa09fc1ab154a15e40a38d9f0b5604fc57541ab801a2dda09fc4b10dbe2aec59094cf11e5014e00a82fb19521bd42a3805309120dec250837d001a1c0434a86630fee183437185ab0e6e155c0d5838d23e622147768491027e121c0df889314dd06ae37186630e6e198400680cb0d160ddc2f4821d2c0e1ad42e18943006606ac09988df1b35087603f80830a6e53d422083c92e31014e1bd84a109121c0434586e3094a0fac2d0835f06ca32a42a386f508a2171c371868b0b42014cab484e30aae14e444681aa80a7151c34586e309b2564410e809f0d9a24b4a12984b05e6014a1f5c48906f6003425087f70c1a12e41f58961071a47cc44288831dda483465484ad0a8e1bd426985ab11fa12442d6928515362ac47d38b0a894b0dec65486f5208112861bd82610cda0edc13983eb30325974331849f8c2a1ca42d5833b08a2171c2be9591249a286429c83a289130dec006837d091214ac30a83b72cba09cc331883714e62a9455d872906761144a548b1c89130dec006837d09120eec5398aa515760b4c12385c10b562c82244c37b001a0df42d5849316422aec53986091549121e558913d14b911863528664837f1a6c39d401593da32a4b1c85ab0e5211840f2854b101600345328af50d2e4974441920d090e06fc1cf89a315ba00541a0874315d9121e3368273089a4d22233c1bd01dd1186052814795f200340d98b60814b1c8c9cc89830d461a0437186130b5632a419796010926152c1dd859d06c20d7c230850d0bda02942d08147232e499c0e882c487b7170c31a420195222b0c1008ac086af0d5c04183da846b12e47888531046a6122230c751084618da229c5ad0b721d7456544518d0a403c366815125c624b4bce8638889f06f4295444b850217aa127c2c50a3d024694284b7096a114c2a086df0c1604f441d87f30ffa02448b685811ec902460488251049e5ed2222c7232731108e07a888e88271c9496243e78a9632a2191c72313e907961f381588263009c0a7813081df03bc52a814114ae104c438912d2f322902077c0ef0a56111451f814114ae079452182bb85de07aa15ac3c7169d07960a08a5701de14ac3068445147e58e451d82d3056a2902077c1e501de11143d241e5948e095c16f86150dc60794bbc82c905761e8a0f2c0ef0282295c2228a3f064649044428eed03f260fc52040ef884628ec225837d22fe098430a866d05be4df434480ef281207944e996fd0afa5dba225c42314760df422286150cda0b7c9be943f281222ea211c445147e050452b842314a219f40ea8a4127ee1e9c896979888471ca465486150cda108c36c95a301f611044364445888a11b451d44458282295c39485ab276e294c52186052ec62902211c7292961104e20993971489104e42b86f314762944209915527062922209d351147d0506393814088034c94b4786870dca028442f42638572186a0a0c10b0846104c2d684010282295425c85312ad2098c1f28444884710040a08a450846292c2a788468847108c52644458b062942211c14114aa4aec33a832f14a1104e20084130fda292a209c8db2c0110065248a47149a23cc90b887b02822954197907314a1050635187250802184c38c81410ab107f6392816b201e304c00281fc880329241978a510cf6184c39287190e36293436f84b1148e156447988250e864e642d5802714a605ac2e3810f147e4ec4520410f85f60d3c96292e907460dfa011c023021d081601182048363008c0d840c78046031a12cc02304b10ff6011894080d3008c0344005804600121f6c0230af50d5e011835687d7008c4de43e9804623fa1edc02311ed0f1601189008753008c47843a3804621fa1bfc02319cd0d76011966286b3008c7a643518046122219dc0230b190cde01187ce8667008c4ed432f8046252a195c023138d0c9e01189c48627008c4df42fd80460c9a16bc02313710b3601189b2858b008c4d742c3804626a2160c02313410afe011899c8573008c4cd42b78046266201bc023006d021e011808684df1c9c0374135a1ee158c879406f8c264b2413783790dca184c03788ef0952118c24983bb06c20d8c44787150b6219940a3847112ea13a447083c480df0bfc34386e5026a01bc27e94ae826b4edc17f8135223e0adc37286ab0ca6153215bc1351b36090624983bb0ab104d601186130c6e18c4120826f0dca1b041bc93b705fe124c1dd83b9017e0ba409a807f0d56194c4a585b6826b0ee41b193cb2d2e04d40a3898684df008c17f86870c261b94137806e8523402c2b1900684df2194355870f137213042f1407189fa051a037c4930776042a036d1b90a82114c4c4402589ce43a2011c2b7004a008c4fb91171385)) (q (ReplayFast.packedGroup 6 0x1da43a487770172038c6a580f1012603cead78e7681c705e441c954302c6574c0b240bb8ada15ac2af406781c600ec73380331b720134087856f0ada1cb402f8769091a049c2cb8e6a80bf15bc2b692ce801339bc21980ed0ac6364c01d8e67006636e40048d4b00ce017c27484eb1cd602ec26295ad090239da05dc0331b72040403591ca80bf00cc6dc886700be1dba033c0331b7205fc0c394091ae9002601e817d0012010c02f4009821e1e0400481c280bf043c16c40438076399c0198db909d213ac9808e6a807700ec0218e730ad215b4217805e809700cc0258db8808715a42b6803b00863a04218805f87e613141f884630a9639da025c181030e37646ba961d1cf9010e3628e84807701043ec87cd0eca010c217842d086239cc7378e811b261d9c0198db9009a15bc2b6810100761cac0bf8187011257046ba403b806636e401d954f122e0d0c3658e468087364c02087cd0012012c73987d90ece1f940198db9009a043c2b7856d0ad60404395805f00ce03cc0698d751c5a022c6a580f70086391c00283271cde10f4735848d081d010e0198db9044e08840218df71c2238e4730405f8f9a1d943f08789006636e402f80eb01ca03b47168d4b1cde00ec00289171c8e0c2c73b814108fe02ec6fb40f3806636e4004886709d2553c3b2804d021e019c0698e2d01e639842018dd90aa251541858345098a07dc72340f381e600cc6dc954f020225c419a8e471c220abc4c794291d0208a46fb40d3845608b472386cb1d0100260198db9009a043c0c08187031237646ba8e61080638b40758067043e08b41128e111d0200246fb404b8f9a1d940198db9021e364c080811b0992400ca2b830b0076352c0068e6f2812158c6ba8187017d00ce0198e67008215bc2b680d302fe364c73e81a10346065c6ba8e611bb2012c06f808f020605dcbda872d0ea60e44ab0412f8796391a069c12f01a6364c0198e67021e10bc26481370fb61f3440c87650a52515427492391bb1034e6c980331cce15ac0998e6f0076034c739842f099204dc73e87d90f9a1f943b294552006376407f92391b9613a42b38e6a8267158c097ce7301a7224473e403381a600cc7168d35079e391c742874725c9034e01980d31c59048607c808681c300f46c940d39cfa068c1e68e60806700cc3178e84807f08fc0ab403b82fa05dc6a58dd92c2e39da019c0330076364c0be81771a96376473b80f71c0500ee7378e730ac600e2019c0331c8e39bc69a814f088600ec740803f0bea04ca01fc4ff1cf900ee0a780ed021e15bc2b6822f086a00fc6fb8239010e373c07b8d751a96012c01d946101160484070872a807f08bc01f81211dea37646c981410ec6225a019c14d047e00cc0398e6d088639ac6c98e731cde158c076856d0ad604bc6a580d31aea123421f40d38126034c0d08e7c825f39cc737856302fa00e2019ce6f01e635d4019812f1ce500ce0a68d350ada15ac73e88912b1a13fc0d18dd90266398470380331cd651ecbeb412f81b6053473785631b2639f49718d3506161a1c097817f032e53946ec4157888203ec03941418ade15a418681da826f15b42b484c907e504862818e6b00a2043c090842b2b9104862b6856b09d2140c735842b0821043e0a18d9281b31a140978f108197032c1d983af1811032e5ed83b518ed03169cc826d0b8e043c1c04039818a14ac09b8b070c2a013c0bf80cb0282036458b86e509265804393832f0cd60ee40e48b11089a055c2ac85f70072211c0f640d9960e013c06c83ad158d03660658141160e013c1d0831d03da03640908afc81b3032c0a08b07009e0e8418e80d903d904de583804f019605040ae8b1707420c740f6813715fa0366b2f8cc701b2220a09bc141009e057458b80cb160e0e8418e81ed026e2b1c090c4b90d4e1994090415d818a14ac09b8d45158d04de0658353070e013c0bf835302de2c1c0ae83ad204e1c9c58b4121953a265455940c5818a2c5c306804f073a032c0a08b07063a44c40f6888323ea0366399837c818b0484563804f073a050436d86130d460cbc5598b1106ca15a42fb80c504de100456a8a6b048e0a9457140c5960e04845638ab3153a0d0c1978b1105da0ec4535804f02fe1b9c309829504b603640a085f706ca1a8c39384930196258c57e8ae3018a256c0f686850e6e12e446881cf1ecd04860908353052a013c0bf82a28243094458b860d026d013e065831103da013c56380bf02422b8c1908b17160e0504299921510e20df656a86f30ff10c460278ac7017e04841908b17160e05041ca831c809f013c05f812115c62c1c06581410dce0c4417f882f0e6e29ac4cb81ec862302fc0908321162e2acc34d8ae30c162a7492b80bf156604841908b170736050458380bf009e04845718457241a44dc3d482ed0cf20c8458b869b0c1613a48f988851dda0d0c9c88e5306210486027837d1566580458b839b02821a6c35383c9097236143328121153a19e49c883eb91ea1bba1e4cab32c022c5c1cd8141160e032c18e81ec86fb580458b8ac70282248c55943718d4e40546d0436583f2080c2b08b128647119c05f42b580a60ad210ece2300c20c5a0a3c54f09bd031e17f80c68283032c58a413f827e2c72061cac3155e0bd41c7821d1606051c5828afb176205043518727065e) (q (ReplayFast.packedGroup 6 0x2c7fd803f008244acb0e80f5087612ac874902708f60604b888e52808300fc01590e300163fec7e58101027613a4291930121aa04643b087df225603d421d95cd09560f4c23185f8807f00ac01f912a806700e487580330f3a567c59c403fac3a10ec01f4033807200cc274800b302a01aa019c0390056438c0058ffb1f9604040208067131a60540bf8032808300ac8718433004a4372015d0eb00ca00ac005804102fe4b5cc0a404180c2437407680650056019c046879d21d20104acf84d91ef64354044805502de156c24b8f9c80ab002c7fd8fcb027601340ce800d219e25741858c590eb61d8462187672bb6015410d8062811b0194015806700163fec7e5954d01de067404640658056019c03090dd0a42002c7fd8fcb204e2ce40c094551ca655343ad86a118861dc40328f7b01de0694046c213219d01960c080ed1b32063470e93e2806750243ce402b852a019c7e5800b1ff6023403280bb0056409c59c81812a9a0d1c85a86cb21da00cc1118d87212100ae14a808d0176002c7fd819b0126062401590ce81270a5404680bb0136066c04980671f96002c7fd8e8b017206f4729954d09d20d1c2ad90b50d462204361865f02e902ee033800b1f963decc0a80bb204e034c0ce832281a7019c7e5800b1ff6433c4dd89110d9643b41149057122a3c943ce89f881773a8ca2a40b980163fec7e58101239602fc0cd8b38815b06dc01c409380c203b486e408da1d2018486e80ed00ce002c7fd8fcb0202013404697a5036606f40358531008102362138435085a436487690d509f61364a0a408980163fec7e58101027613a427d812721b21db4008c4270021019e26281ee80830104028406180ce409c22390e929e23c947e58061098a0ffc2318a290a9d01862238067007e012c813800b1ff6060487494f11e4a02347e5806109d2249485a8209015a118c17d8552807f409c7e5803f21d1019e012806709d2024c05d808901723c92044c46300163fec7e581010276049c3b4929f1d160394af280ad1ef6022407a90e908e24b2cb088199055626ea05dc06709d2002c7fd8fcb0126394c26282fb296902e6b0b90e88127002cc0a961d21d5019e01290eb2c3a111c005981501de06748678067098a24944884067a19e002c7fd8fcb2a9a0cc485a80051375018e108907480570ac415e802b000d01862068769253e571441c40518df61532005c00b21d5012e07280671e490106340854c807f53c40bd402b843e41d2005c093017600ac069805121c644ac874806100c660cc2769027219e36bc025814d0296144c7bd83cd212208fc01f80fb062601cc86a90ed0876010405c81910eaa002c4ea907504521ab482b40b9852a0a74b12907480c702e4031809301dd018e0db80d280a301440d0889080a35634813814f0056024c7bd818300a243647e581430206018c27690cf079a424400290dd2bae1d543af811706164b8a031d58d204e3dec0c180931222433c0d180ee80a3053c0158e8b087a14ec342805115de1a140a7802b1d1618fc44d894480a31ae4179404b834203ba015c0bb012613a427f850f0a22438c86c814b00a210a47e5803d005642d406f80dd1e4a012c1e7909121d2018c0708d890a5220641a4952e81c313144cf971080c73f2c87184291d16118c031971108f611d486e80e91ef60aac8e240638296018c294404ba1c610a4028814b1d1644ac874903f124e03847bd846308f6579486a97110e9a1f7402540e1a16a3f2c01e90e30c5a43b4117873f274220b42629711080a15e42d940dd80563f2c27f90e30a1e4364214851109d202ec04980dd225643a4b0b9027020656dc700971081bb3f2c871842909d243a406e84c52e2212044cf40df805602e206ecc99187203fc081817f277a409a015cfcb09fe438c28790d9085213a405d8093005605fc0cb81a3204e433c0738103079a44ac848803f2e2256da015c4ff0126034c89592e7204e03bc0c192e51ef600acae040d3812600e205dc0e501be3c94ae78f7a8173068c4a2409396721e740cb8f50811f45fc2a94061885e10dc214806121aa43b486c847b082e56e431685b480cf3a2c07680eb01be43748488f7b2b3611cc155952480c310a421790d907ae435202fc59f0cbd012e1ea842507dd010e55b8abb14ba1814030403b8ae22c8a019c22d01d626b2004c009009600cc6dc8d930202017c7398043098e1da42b6856f006636e46c9810101c20134396803b1cce00242208e011a96022c73b8d7508f6581202fc00900be35d401d8e670fd211ec73b405f8ada15bc0198db91b260404070804d00ce352c045872d0ed21d4c395808f1cd60024087805f0126219caa7894f08120a5443581fb1c2250a46fb80d3044e38b40028e4680bf00cc6dc8d930202038402680671a96022c06e80090096017a047c03b1cce0024b078e7680cf00ec7338e010013038473e8067011e066c0048e731d0a2fbc73086c9025d024e74280331b7239f40c48e6102fe2fba033c08f1cde00cc6dc8d75030e364c08080670116352c73b80091ce639bc01d8e67006636e426c84811c0656b473580bb09d245d2047ce6f006636e46ec81050302024c6ba808f00cd024e6ec8093011202346a580f1007603cc7334093806636e40c081050076399c026856f0ada192c396872b0032) (ReplayFast.packedGroup 6 0x49c35382c305ae1cdc17e85a10a9212fc09791bd2346177404385d501da58740ef885523320b241e3872711fa583449a408787520bec28b843b010e03e4b4a960d09aa037a097c31304e1049e038960107520bec59f40718482155a002c2ff0d0e1b9c09391bd23460544002823b00361b2c364936f1142471c4c282c9078e01c49644127825e471c2f494b3264a0bfc093412f888e0bfc097819d023212a417d854f21c904be17f968f06ea519c2f48127a37a468c002823b03e21b24ad1411b847e2fea08cc3c52379045e6cd801e821f0e5452f4103870e002a080c797163903fe4b7839b065903ce295852f072e2aea076c2ff05860dba075c00d0121038e23589d11ca5034e34386d30d4a378a054cfb71f660a647a0405581363e3a01dc1ad030a02fa00ec05514e60cbc01d8a6300120154539801d14e229b433a8937299a211c533405580aa524c5364055801200ec2bc8ca914e224dc9098a628077002401d8ca9161900ee53485ff15c200ec587860b047a2b143738055043a524c39b8b0901a62bea02aca69012219e40548ab08077002400e800f01c500763459736801f0e1c137838a8013151c0048b0d14d2003c5878ab110ae21c48b98ed7158a1c9c137838b0015002600e800f15760074007800906a600ec18b86e700aa29cc39b8b050d4212cc47388eb0dbe00e442b8871248646e442c949308b6116458e867512760bdc17c80e7836e5ed200ec01d0077151c1c580e30a8e01540488679001e29cc01d88770f56524c58e80dd83aa5a0a02ac0090a8e003c591948d11f5007613780098012030c259854700aa2b34538824b003a03bc8938ab8803b003c2a3805516461a8c00480c314e21b7c57484572f5e209ca498727163657fcbfa852a8013151c02a8ae908ae12e42a38055159a29c4125800f16461b9400485fb1636184c34783fb2582454ca44870f041a072c175831906060ae406e800b0b6203bc314801d0e421642004cacd14e2002455c40dda4ca4a0c9bb400988ae0024077926525060e92004c7210a56183c37083870011015634280eb0d4e14c406e86e50e4e0154b0040dd81ce003c5399493163a1bcc438917301b903ae0078547018603b453980eb15d503b61c380e281cf003c2a38a5f159e2afc07380c301d71414bd740e78eb212e438783170712038e393800a801f003c07180e701d6297c2ff9493159219d41cd89b481d703ac07380e301e6524c49b80ed14d903cea4980e301ce03ac2ff80ed24262b92076c69b0cea26d489f85270766055413980ee81d7039c34d80e314d2456c3058ae081cf2ac40718a5d0bfe484c55540e38a8e003c56680e30a8e2c3429580e716065f7457440e78a8e003c53880e7159a2c3437384b90d4e1cdc332830512e62c6c2fd859b15d1039e2a3800f159a151c07185271571038e3738547161a185419b8ae90e6e15ca007c0390a8e038c5868a7101ce003c441914b13de2ae2073c547074e038e4918aab1246445c558409181c62a9454d8a9501222a5c814916e812300e407580e701c22a440718aa515362a5422b88a5115232a42d582fb0702151c550982104d64994549856b012103ae07380e11522038c5528a9b152a115c2d58aa1072a608429e86970c9e58ca073c0e3154a2a6c54a8aa3242a20fc90980ed1525038607980e715465f2407380e11545039e07980eb0a561b9c54a8a9b01c62a9433682bf107e2a6439b80e681e72a4c075852b04c21b9c54a8a9b01c62a940798a9901ce1a9c39b84b9060a4854551866d05f60d7c24f40f395362a5422b80e32f9a2a92075ca951536038c55280eb154603cc90a8a9281e72a6c54a80e3154a03ac55184570c164bd490980ed953217dc54f949301cd03ae0718aa5073e0a5454a8a9b027a49043d08883241a23cc7c6815500a60ad4077921b14b503a60db80ee81c71c9c47c80e313ea14aa071c0e315322a5454780e91542080cc1a8a9a81d323e454780e325020eec5488a9b04a203a41538a9281d3038c54c9289134a20aa073c0e1152e038c5528a9b154640a440240e38c261c9c81b88f881c32a5c01c8ca905f6038c07080ef153602942a58a9509622a441c0854501cb1ee429540e38b562a8454b8aa50d2e2a548b78a9a81c31c944328a9515322a3c54d86a10a46289c2d58aa081bf00e46cd91230752153a06eced71575034e33a980e817741ec84a82991f0102e632d8a3281571a1c1ab40a98d365cd2036c46300d9024e3728306811f188c20e408d8d4607f2045c39b0fa1022633484f680cf03e449c40658dbe02a2031c92f1ec5018629b8539010d015624988b50469012e37287270a85010635385a0807f0cac102884d058900ce32e86670a3100ae353878c804b50c42c584b9298d002e025802b006644ac03090d9087600fc7bd80330056438c0058ffb1f9604040268e8900826054012805520065534274852521d21d6c3b0930108325e9419f8c430e9e1f7c86a83d3068e3c94ad283ef07e6022c232894f01565fd43e9933e80c300fc01590e300163fec275804100ab3f2c0058ffb302a00947294041893600ac8718fcb098a5c4426490e908f6023c6df403fa1d600cc015803f21b244ac01590e300163fec275961d01ea409c0158fcb00163fec012818121d2394cb88847b2c7900fe019802b1f96)))) (q (q (ReplayFast.packedGroup 6 0x1d40618afb06f61bfc4c48aaf12d6055402980e880eb07fc0928065808e005456089191559011e394804700721a0437d80ad000e0104032838101860c2c013874310ca0fa407f817f1b361bdc0d1829119123712032c075276e131400385ab014a01945828adf30a22c02032d3b70b5601d4048803900ca431c5559851156d01d69db80910d021bec0038afb0d4e009c3668ab10b5a405441e8b0880cb4edc04884c50d4e058c0724047898a0f9a003c72900ca001c02340658e52011c274804100ca185430886132c4214ac2ab841f073e05f48874065808e0e3424980650c6203ec02380f301fe0b8433693b7195211c42a580610daa04e443640658b5a011c1c680410926170c70f93b701c201d4032852a80eb0e7c0808a7280cb011c1c693b701c20d4c03284b30dbe124c2d5866d089a14f4413882503ea214c0428abb00ea5fc2042c39b05b501d602093b701c2081c9c580be80cb0e342498955161d0166020830b0f49011e65482fb008e48dc24984e90aad012e00e8a60808f00e40238059009628d490b84b30a7a177cbd786990e0e220c8a5926315550166394804b0072011c51a9217096614f422d84590bb65ebc02c81410d321c1c4428815101a2afc0aa817f096600e49db805301c2148c91a867f12d213cc08284d105e25ed2025c0470d321c1c441914b110e1e840208a69009605041db8ac51dae2ac2025c0410b562c2c534852b0b2a2ac2023c047161e58040238b0f00ca0b44025852b0b562c2c05683bb158a01d455840658e260104534804b029214aa025c039077a03a2023c04700961ca40208a730a560b4c12385ab16420f049db80e10b822aea025c041008e29cc0258acf15763b5c3e492172f5e2baa025c3b70281011e39184e9008e0ef4085404780960104309852b010a1a1ca6286a30b560cec0238065154e374c55f408580821e62032c52b2936193495a8a5d155602fc30785fb00c9011e2d58613096613a437187c90296485c2d6853d02d602343198631089a45d46b0804680970eec39293b700950106394826d010a05540868041270253a40b780eb001a030c295813d2ea242e42598157159d001e1e68006827b2c3c15d8ac4810b05440a2830b0e5253a41fb8041027a030c0a180391b364e64135912103063f9481e81410382148ca2a87610e9e55045a5847f2b3653c4042830082a304340208556828b04f4236809082871ca408680410aae04f49c0809129d20fdc9cc8039207a3f940a181c1007a060c3658151224a051426284d928aa442464384311a1e569c8414145a7020544020814483073cac1418fe2827b1ca49c08115801a0502086c0410d461c8cb1b810d001a1c744c1813c821b124c1c6826d0a5616ac3099637012201044c180c300721c8c1fb810d022a02342a385ad029655fc55e8453157d052e3e387c924e2485cbd789cc821b2b145588b0b0686043208ac6df09660454177957f127e1f143e481d9242e23cc573411595822b2c553867f173d015e4bf828e8083015cb1c846d008235bc08a81390b56106a08ac7290e85015e02b80410cc619bc28d802705f5015e236811502810106020846d0e4611143a1802702d6090c0a0855520de2fa402b8ee0807f1b8c01f40418dc61cdc23686e30282003407583e700822c3c0f286810d4e19fc2d084ad2c721ee40a58ac505421a5cba1404188da003402086a701cb04fc3949040808311b400680eb01ca58e402040e585de07ac0724041958216ac5659851157d00fe3408040806b5a3c0b483fc805b00d4016803e83030c5404f417d95d62c842058b0482f7198c35c91bc82f34ff43744175829e22320b2c95716620e4c0c741638616058c13587a482c70c2c24983bb0095045639482fb0d021a9c0138743022a1b320b0c56b0c0a284a025d601014a012c038415d8fd62e2a0abc2ef1199053630a82a8829716ac585414181da02b60568322818b580408583c30d460efc8d782fb0e521a0402580270e860314366413d84da0efa09dc69d144d04de18a87368177021c05d41338636481c0e8412f8bd62542088c6150c69041e34383150b41008e463812f013605b4088816f0046153c2a6868509c219b496b402381364824011816f2812041c6cd8135036a1bd496c80f2825f402437e41278a9e00242a6411b8d9246f200ec01d14c9022604491bc81db06cc19140bf98e206f455a40518c3a16c2027c005009e18dc002804f0c7216e42e382ff1d2a0dd48e38051130a06540ce8ee1022d014600282ff0c721b2c8de404f85fe013c30991bd000a0144a7a83c480a3013c30982ff00a2046c05f91c7000a52c48d183bb05ce59240f840bf86da124a028c2ff234600140288374809f0bfc8d18005009e02fc1ba404f85fe468c002804f238e02fe2f48051a9620582027c2ff06da03b4028804f06de1a9c1e382e30155013e002805105fe46f42ee84031b3602fc02880051b360bfc8d1817f2ce6013c142879c80a303b427482ff237a177420180050d0e1b9c0a8812709fa140433084b900ae0e8c1ac83c702fe01443f141278d721682076c2ff06da03b487540bfaf9e02fa076c36f0ab5037e8ae80f50cda035a043c29b1ed60a5c7b94005800a0d3c4a44005810e0d3400286870b925f5417f811b00e22882043c2fb000a0bfc34386e70752) (q (ReplayFast.packedGroup 6 0x1a7c373809702e20e34058812f83f2466474c964b06f20242058c7452eae0de40e989eb0121000e16f861516421a7c5758607012e04bc0a497792ede56649be837901220bb4058834315b617f4001414985be185412d86e703f246642cc828d0b5a035637484f8800719e4bab81d300060c3a058c2ed012e19e407786e70cd61a7c575856b057e2c3c05880d5028f2be439b8b04825f0b7c30a825b0dce0edc40f8171249a098c13981f923323e6409785990b5a13e2044d1bd0112053cb6b414585da5b3a0a1cb0f037a345a090d61305265014a7d86330892048209dc261264d04e609c819b033a065c35986bd0d921b1c39385570276146c037813d069a0d3c1f48143251a1854508884f0746586421c9070828751741088561026e161a09dc7270276155a09ec665027712e405b41398e4e157209bc0b7298e01ba093c1010df9001e0038126824b001c0a34123800e4a42089c007182d043e00381e2821b001c385410b800e3fa2082c00706e5040e00388fa8203001c1c340fb800e2ffa075c007161903a60038a7081cf001c55c40e5800e2c0a070c007159903460038af6818f001c58f40c5800e2ba205bc0070a9902960038bf4812f001c5914093800e2f72046c007180d02160038c0c80ff001c5e34077800e0e1203ac2b305190046275801080e708b4a81406f800e153a036c007016e0a1c04b837280d7001c21e85390752153c1ef40599d2a025cbfc4011802251d43de4053800e0e2a023c625014101061bc804e801f010400783b707721574891400f84c2185437385eb066e0ddc96c8047000e1c7c007961d05be06ea023c0070c2a098419b837725b212a402385572c3a4a34004838a808f001c336861504c2117c25386e70bd60cdc1bb92d9008e207c15c84a900a618cc163947102260e2c1e2823680a7001c2548615066e09841bb84a725b219b422f86e70bd6011c40f82b900a6589c0bf82df10060e2c1a8830b0636242484190cb1fca27948094053800e098430a928d035e0b3c28e838b00e6083c6f140478cda09843738615128e133c92d82cb0466001cb32838b0582118410a40418c2a120c245863716ea5fca01fc007020500ee003838500150056003854d0dce0bfc39b968f002a007c00381bd024d0056003968f01da049a003c01505f61ca4003800900a500a6467814080131a9c01380aa800f005417d81410e5200240038029119d007603d807f071a0072014c6e3026e1d0a004c03b0282005417d837b0e5200a40c0800900fa01ec654854b07520bec014807f0e5216ac6cd803f033a1bdc00ec1b90c2a0e8cbad4009802a0bec003803b06f600740048cad1a2e31dc0ac824b071e1afc672403f80fa01ec654854b05f600a41d487291b3632a42ab8047007d00ee03d872905f6005434380070dc6184c351849310b600ec209837f0d82343201dc493002a1a1c39486e30d460bec309885b1952151c0498d0d000d00760a0801500760bec1bd872919521c0434380410dc6155c3538743004e041c1a786cd202a12e426085090b8e313c2a583e9003a01641bf8c810c2a5604a8a405987463d2ca8a403b802a1c0402c82fb06f61ca42d58ca90d0e001c02086e30d4e1d0c0138869020e1b3405590150a96130462784a9003a366c27a958108f200ec0a6977e80b3233c00340098012005608a8006801327b40048007008200545dd8ba1173a0bec3948b8f00ee048c256806b007e009c0c04009995200242748053800e0054091806a802b06f40034009802a0024003804100a60bec2d5837b179a2f148778aca80a71ca400a80090616001c02093b700a62ee45da90ef1279014e34386fb276e151c36f800700821b8c3538743004e405408383e90d9a29b425684c1189e00740238159173a2e3c33d891d05ea5cca023c00700821b8c6cd855d0a123434ac08479034e05341e0401dad661c5a00ac007008206f45dd400980821c9403792a909260e34004810b077a16ac00a8bb317362e8c5de8b7d306e2e3200ac041000e00845d4801517322e5c5ca8acb0a4604ea00ac041000e056c1ad88cd101e0bd40ae8b89170e22545c840098e4a124c43280c4800f005400380390e4a219407440078012001c0208a66802b0024003804114ce00240208a690072007400480410dc60054532873703fe01040048a6509721a9c34082fb00820e044588052802b005400480410d4e011c0878a5f096228d490b853d0bbe175c3e58a5c808f00240208a5d218e02441bd80c6803b00540048041007229a407783a1146a485c00e88f314c5007601c8041001229a400a80ef074228d490b804b14ca00749b5808514bd0056004804114e5002602c8047000e0104371800915da079400a8ac115f21aac340872327322b741c0802b020e2ab42568ed700cb4a0c9244009801201940b18090801301640038041160a002402c8007160a01b45678047010901b6032804106a61e92032c06500b21b8c0038b0503fe1cda032c68b000e0194061837b298901960ff835480b301d4048805900da0194380804700820214004c009108d021629886a709721a2c17d872911620dc402980d080db019401c80070082030c45f88c315f60d4c2d58ca91602002492e8989110e220c3008161241a0934124928500da12d425b80e680eb019401c8047000e) (ReplayFast.packedGroup 6 0x269c04385cf01622174595407780de008c3428463098a042425e8f8b09c611ec4a681c480471a140bf816f1316026c06f816d004601dc32f409382fe244c4d8809b247501de01c806f0d0a198409b84e103d219b40654065979242045e2403b801a002a01ad49303c9003e01a86a7001d00b625d84bd08420ada00cc39b0125002e01680990016019404b80190cba1a9c35286af0186039c01d80c724fe14ac441914b1dae03a427c866b0936031422694a48087020c03d853507d900b603280430032197434a86a70d4a03fc01d852b04ae185416f866b089a050401691992ede5de40609129034a01ac24d86e926fa01dc18d88c102fa12542ba406b85be18545ba86af0c6900b630a82570cba00b475d86af01a90196351801880870194080804301fe01aa021c38d0132019400c86a5008501ae00390cc80cb1c9c01f404b8cf2012a00cc00b0e4e026407f80a700ca01ac00c8abb156e420409d80bf196e024200cc0a70132248c04c82f500161c9c053806500d600ec2958b2115d61a7c064887122e6498cb5d85d104aa094c00c895b161d00660058727007614ac053806500d6032443c87fd0fe62bac59088eb11ce095c16f826b01322be40678adb29262c740a1893b1322057c25684b501861cbc00c872b0a621d343b087d9015e036414581d309963fbc40d40d98d0a002c39380a700ca01ac01d852b00ee0c2c08e94c700ee3aec69e881c819f1a1401c886f093a11a406183e5097214c427140c98de64e0c58e8af900f232dca49919900ee1d12035c0ff0132010e021892327e229ca032c0cf10aa002c393803b0a5616e406484f90876075c2b080a701fe00e404c813b0122019406c866900d603e4070c3c5021501ae34384f909363aec18d80d30f061484035880120fa079206cc68709f210ec12b86150cd61ba41ee8ebb08320c6c3c140cf90aa002c393803b0a5616e406484f90936101c2b081f9014e03fc04c8abb019e2bac0a189ab08ae2be434285310da60d0406c85d10b96498cbcf848e81b30bd4378949f10ee191cbaf40cf81862bac98086d9163a17dc4c881428193215400587270ac207e405380ff013203245398abb1dae5b4c17a87c50c7619d433b8eed06722c7457c83410db21a0c2989300819300e404c8923055a2ac2053c00b0e4e00ec29580ff0132025c073869b05ea24c4a0188151dda029c2b081f9104660fc1a080910192246407440c98b721a1c369852110aa101c0058727012e1a6c0328783018613bc25980ea814f039c0058727012e00ec29580390132031c30287cb2ec6091407480c900ee002c3938039007614ac0738099012e031c302976301d21a6c17a80ff28063bb434380cf03f260ac41185ad068213e4369849b0a42029a067c00b0e4e00ec29580e7012e0264302976301d20b7c3e585df0d360bd407f940323d224c493e86152ef25934bb783c30182033c0cf81a5018a126408f8407049e030a064c2df0c2a0a2c8cc97790e8a5dbc1e181a503164392032c25726fa18542dc885509f210ec37480f90cd2046201dc09904a2038404c803b256a49d443e888b0de64e0c9168af9163a524c9cb8ada8077026455d8275029604bc2fe887115524e0ca498aac801700fc00580d900ca580424986130a5602641df80e7018a155401d80c30d0e60dc06385b9054e16fcb034065ac02124c1c6832f0a5602641df85550186032405f8b0915ca4ad42598064819317dc33a964701922ac410b8aaa8017036429580990292002c03b8cb702962c74b238aba8297094413a860d0bee1f2c05f414984a2038604b80e70c1a1f2a06cc1dd0c2a00fc16f8b750cd6095c01692af0dd24df403b831b11420b74bb7977908ee3caa04cc149159e03840a580990cea03620a5c0e10bee03661978ac881332afc0a58149159e1a8c372875901c22b144ad94d3299a2b0425680c30402580439380d90a620c2c3f6851b116a02620a5cabf02922b3c070832f2c022b242aa8ac50bee19d4a6680c2829303840a48abd0bfa052a0a4c14901c2524c56485f70297038455f9213158905260708ac10e721df209dc90f11061764934914e825f09441d5860d24d503be850909902b1012e96191512706012a058c0b1073a0e645eb40b1964e0e5c599405f82764b5c1bb402d8c2a095c5ba86e91d75003e37383790059000e55d8003001e18a430a825b0dce1ba49be83791d76017c058846f1b520ca2007c61504b61b9c001866b1576017c2378471001d000e0a48abb01de000a058c6e705be185404b97792ede0edc211940909f24df475d85ad06f2074c048867927ee1eb442992712c9e000cb7e8b1c80bf025c56d85fd00be1d1405883790f56024443b91fe80bf0b7c30a86e70cd604bc048868706f25a3c002943f04ce017c27c412f812e2b6c2fe82df0c2a096c3738679025e1bb443b87ab27ee074c14686e9029316e427c412f812e19e40fc86e7164205c434f838d07d63a62077c2df16421a7c2b5825b012e1b6c421884b241a1ccc3d487bb02922c3c07782730f6205fc1db815506f249345e1809103f219e41768343028a218419e84b301c503be59086e702922bac3038b0f0cd60afc42587bb109249f4421920d089a0b7c30a869f01de23cc57c8399025e5dbc06084990e6e05f20a4c84b0f76210c3d482df1642))) (q (ReplayFast.packedGroup 6 0x9c0054025822a077400a800100325a3c03181b9078203e45ad8009002f005c2ad401983ba000430a81a9011a2dd200bc02103ba0054000968f0d0e018c0dc83c12a4a069c6f68025002e11fc00c402583ba18e437b86b502e9006607c8e012f3a049200ac00100a6184c266808d0a0e01ba000c059000205040068075020100060a0801500b20004a468100802b003402c80f702460bfcb2e805480030054006868702fe560402c80532cde006414a81010dce0bfc02d80270d4e199402084bf1ee2017c321832500565f5443a87d7045600941fc85c70b72014402e80a91df64304000803d221609a47c288c70dd5017e00a8059001a016c013805f1df62f640068059063601e400c810100b6005437382ff00a604141c6966f1ffa003434385d510aa0b4c03f806514d9016e00680150042016c02f8efb00ce1b245ec40678f5e447a02fc3e92c55016e010800d00b2006408082ff0dce014c0828295002a1a1c0bf9581064a50a402d8f6f00ba068c46386b102e9017605481770611016e00a800d00a658ac07c847d08e6023c474861f00b6026200cc00d0032016202dc0670daa25dc6b0401982025b6400c401580b2003400a810080b322dc7e381291e1a016459c8fc70d9202dc03789f313e1016645b8fc70252014c08a935d237a0c7c3348059146e1c9c48d8111078206e45ad40598b86278a029c5f10bd2016c0298fc7116e0734477932100b227241ed807d0d8e05041f1800c80a7016c029805b00be040413282ff00ba01ac03ac0151ac901ae2f485f111de1b044e4405f80b617a42f88d0d11de016202dc5f30bd217c42e9866b0076017c14082791aca018c39384cd00de02dc9b784a908f60fa402d85c900c1018e1e081b91681017e2f985e90ba600ec2f88fc7116e09ec13f806310520d3c9eb812080bb1b1c2e187f080af0fa49eb40559cfe0ba2025c3610782095c080404199aa3a6a01cc1b9078243f201ac4bb016d004e05b8685026d002e03780b7026e02cc15b40078cae0a32001c1410016000c0758003006a025c00980e9000e14ac306839f270a221c3d087fb03f2039c2ca804a800f004c00380030072010417f965d02aa039c0018035012e0e6c51a80a7242e0344336844d295a211c072404b8ac2031a020c013000603a40488035012e039c0df834305da5e642958261076e02ba01ac0030206523400540138016000c0098097291a040a009c00301d6031430580350e0200e42ae8013105e483c07380912f320e6c1a182ed17ee221459787ab0186051201ac00301d6000cb0080970072004c07281410006580404b800f01ce024434d979907360d0c1768bf7110a034477694a31b09004e00197dd0189000e00980030072010457d81ab00ed004e01a800300262b8201ac003107e4a644418733272e1bcc9c18ad3006a2c22020c0411562000c34d839b0096050400586e7008229a400786a7012219e4045808505da0b440fc8561161660f470c9081040602c45698b090a5612b413b8c0a80970104001804b0736215c438912d24822b82025cab10083000c01c8077222e0e6c55540038282002c001804b04de00e40208a7310ae21c492185ff05fe1b9c5878055160a264457540558e6e34dc57c404b8016523456d8b0f272e21c4921800b00060bfc3739289266a051a001c0ad012219e4005804b04b60154a468003157603cc1a1805d10ee21f402b87ab0faa009c9fb83d103a60b4403c828d00be04fc2d1806e80bf5234423813e80bb4d440484057868621dc43e87ab0faa4fdc1e881d305a2592a025c00b291a02445398679009621dc3d58057163a01e40e9968280af21dc3d580dc80ab024433c800b291a2c1402b8b2100aa215202bc00b291a2bac001852b00ba2aea02acb0515d64c0436c8b1d0bee5334587404781c200ea022c6130d462102018c1012379008e191825b0dce1c9c011836706c600c4946804500aa04247a8816d0146011c050855d00ea184451280bb0a56032448440558646157402a4045864604c435d804500ab23544d34023805e48ec01786e700461ac435d8966805f096c37380a3012a015a011c727005e156c3ff87270646096c373964900de02dc29f802306d6015403583c680ab1a1432f85a109ae0ae43f78484805f1c9c37386a700aa59242ae8113005e196202ac7270d4e0c8cb24806f0aba015432c403186c60d9c1bc825b01be502402f85e701b2035c976807d07b600c414640d985be3aecbbc83db0651017e373866b00bd03561b18004814b02dc03784812ad2156201dc03b01da002a046cfc71aca112c0bc4085b07e1ed43999350808b13f42ad401980325234373804505fe113c604801f0e6e2f6c5fe883302b1010617f8041105e0de4002811b0df9006600c88cf0a5500660228691010a006417f86e70e6e023407d80a5037a029a067c68702661e0a065cf2d00223c02064c023016d00c601881f280db5efc03640c382fe038a060c38d069500be01781b0817f1a9c4ac406780ce58aa058c6db110a220c43187330b9a1bb2057c39b110a222c77687d510460f440fc82d12499029e2588a35242e492406240998d0e02ac36784470789024e2f99766810f0a0c1924077853e430a011c493012605fc018898b02aa008c03b816d2832178c023928b0c06184443492390432) (q (ReplayFast.packedGroup 6 0x4c369866d0265004e00380110cca003426980b4800b001c332800102ce188c002893305820f8400980150a721b240f0801b166d005634386d307d20492009c007000200141b481690dce11bc1ec4011801a1acc0088383000e050435386b1003e00443178071118d004635886af0d661a9c330800d000e0504a468001016e01bc00883690aae34bc00386e70d0e189427085b08023001c03494b3238e0014a4583f511b22722006c00700020bfc1b1811b0002001c06a8141033a06541b1800d02261bf400f400d8282001c000819d06c64392005c007006e0ff401a87fe800f00640a0800b00761a1c000800d000e00442f2865d0cce0774a2e86c90d8e004c00b80490c6a007c28a801500de161c2b08415074638c200ac011002e001c0008019028200340ee86c90092007c019810902e6004cb359695002a007200bc0130032003401d83e900420072009c019001a00440ee86c90cce001c0098eda802300640068011004a185400b402580220064006803b00020fa44a8802192fa005601d810106363aea008c019001a00ec00081b9078200441f48951002900460088007003200340a086b30d4e1ae408b401180761a1c00089cf0022007600c83c1037200560378eaa802300640068017000200ec343865f02e6026c00380a3139e0d34a2e82110ac20f040dc814102fe002c1ae84850b0e043405b84d710d20c54ace8dd51ffe3e04878801121c1001e01d8019001a0d340a0800b0d0e00040ce8007017a0ea400a80170c2a06e42ab8d510d4e273a00bc03b0d0e00043df884f0f0a1adc318401580760064006834d0016050400380bd075200040ce866903ba39948d181390d8e06e40e38110800f00640a0800103360674006803b02024a340dc800703ba04e474940078032001c3538556800f00640a08001033a066c080928d037200ec006831b062a51743c386870cbe273c08382591d5601bc1608007016e135c38b400d801a005412e803b004a00c200ac00d007e15840a0803900420004005959d007600f400a819b003a0ccc00b96d7237a18d408097790f350076000819b01ea007409a40158282003401c8021007a00fc000800b2b3a05fc01d8687018202740208333008603e437b86af0029010e755870900dd0106000800b0282003401c959d004200f40d7803b0d0e5b5c02091bc807b00fc0008199033a00f201fc03b007e172411896d7064900fe01d8de30b72034a01ec3c10c2a00ec164976f007e012c09391bd0c525b5a01cc00b00761a1c00086a72faa1b442dc8333046e1874315801d00720f040ca8199033a024c12f403980761a1cbea86a70da218a431585b9046e002c1998001007204240c996b301f900e601d86872faa1a9c36886290c56002c19985b9000200e40cd80be80731a9c0bf803b0d0e000407e809d139d005630e884e801b05040068027119d00360069695007646f418196b30001003601d91bd016e14c4334803b02f61a1c00089cf0aae3632005c03b0002020403d834f00160404af583e3237a170cb6b85390019002e005803b0d0e000400a862b0c42077401c86b5109d00e600580150c5600ec1a7809f00490056005803b069e0054b6b8025864a0a0c8de40158076002c1a78539002a02e40438a36802b006416f81b929da000431280b7095e43340858eaa8017006401d834f0d0e000400a85b90c221a943698539016e12bc005884e803300ec34380450001005600a8539016e01ec00a814f0032005c01d834f000212bc8de810b121100660a08015010200ec1a78de30a7201ec0418001033a066c05b80c11d564334a1a8046802b050401d834f000200540cb8152802b050401d834f0102000400a8021003204240c981950fce06e401c81350c4618a473486552dae022413e8324803300ec1a78152802f050430a84e4802b00ec1a7868700021a9c02197d502561874019884e801b02dcb4a400ba37a36940858d5c8003005c00580190cd2179400a8141001a00040ee8057064a46f414484f48033005c0378de6802f006400b806f1ac9005e0a08019002e014c01285b1002a0034374959b0f86274cbb986c70b7208da00bc019002e002c0008141001a5a3c03183c11455009600b800102820034b47861500de009200cc0170002002c0a0800d2d1e006430a8a3900c5006600a800102820034b4780530b62117c22e832b00323f1c6b2810b00ae19ca00cc00b00a617b427a40178016580200ac00b00020504006968f05be580400a400b8002002c39380172d1e006416f80148033002c393803d016e01bc00c84752ad2155a00cc0510016005c00c803d00de02dc000968f0d0e1c9c3358063078254942ab8481200a1b5a028c00b002e006401e806f00025a3c34387270bca19a402b8325237a0a2402085b900c608dc471977880831e0c2ab403d8016005c00c80012d1e1c9c01e80251bce19aa012c1b9004900f60008d651f8e0a24b4787270bde179c04689d30d8e16e411b810b021e0c0c15c870d2eae0074012c3c11bd9006600080172d1e002c39383c302ca2d040528dec802f002c393800d0ab9002e00c800b022a000417282e72d1e005435180ab00c202dc7e381231ac9005600094ed00c606e40368b5a801700640ee8001002a009409681152d1e593403181b907822d6c6f680170d0e) (ReplayFast.packedGroup 4 0x3022a001c0028979000e1b9c0028379009e0bfc00080230e4e003c3ff80b7005e00b44694005800e00040a0816905fe1a1c002804f06d20d8c01483fd001200ac013807d116a04cc30a82e3019900160038141291a00040b38169001a004433280050026002c03880148017001ca59800a802b18ac31280070cca00040b382ff12660f8400a85390a6e1b241928f47166d005600080070cca24cc16086870dce1b4c1a7831b166e200c5794013800e0504002862f0c560004b0c8011001a05a417f8687027a0ff41668783004e0c6c3ca8f3315e65c14778890902fe001c17f86870dce00040cb85d501950016008800d000e001409e89fd000a001c17f800d00221a1c166802700020504161816907fa04f427487830636004c00a85c528e2064cac097911446082c3ca8eef1e763df478088c7009a2e9a00ac6870f060c6c000800702d20ff400b802705fe1b9c39b82c3019e164c30885a7082a142c4b283c505aa288c2bf80db0f3603c40778bab1e763c0402680728027001c000816907fa0bfc34386e7033617542d78855019d00160038071001a00143638d2e800b050400f8011001a001400a95e70025005e34381e70b1d005605b88c722ea1eda009c007001a050400880051392471c4e98665000205a417f8687056e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38666 : (runProg 6 (evenMask 217) (s38666,get4 s38666 0) p38666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h47 h64 h74 h78 h91 h96 h103 h109 h112 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38666 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R Z7268 u46 46),(R u1 Z4 1)⟩,⟨Z928,(R Z4632 u109 109),Z928,Z928⟩,⟨Z1762,(R Z5291 u109 109),Z1762,Z1762⟩,⟨(R u53 Z2763 53),Z6374,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3881,(R Z7617 u64 64),(R u68 Z171 68)⟩,⟨Z1110,(R Z4775 u78 78),Z1110,Z1110⟩,⟨Z1968,(R Z5508 u91 91),Z1968,Z1968⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6561 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4092 u109 109),(R Z7799 u46 46),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z4871 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z5782,Z2223,Z2223⟩,⟨Z3211,(R Z6760 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4340 u91 91) u109 109),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5081 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2580,(R Z6086 u46 46),Z2580,Z2580⟩,⟨Z3475,(R Z7006 u47 47),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7356 u30 30),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4676,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1817 u103 103),(R Z5368 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2892 120),(R Z6434 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3982 u78 78),(R Z7674 u46 46),(R u65 Z218 65)⟩,⟨Z1153,(R Z4794 u78 78),Z1153,Z1153⟩,⟨Z2052,(R (R Z5559 u109 109) u112 112),Z2052,Z2052⟩,⟨(R u57 Z3015 57),(R Z6614 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z493,(R Z4162 u112 112),(R (R Z7847 u47 47) u64 64),Z493⟩,⟨Z1336,(R Z4897 u78 78),Z1336,Z1336⟩,⟨Z2242,(R Z5831 u109 109),Z2242,Z2242⟩,⟨Z3263,(R (R Z6844 u30 30) u46 46),Z3263,Z3263⟩⟩,⟨⟨Z749,Z4398,Z749,Z749⟩,⟨(R u32 Z1563 32),(R Z5131 u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2649,(R Z6150 u74 74),Z2649,Z2649⟩,⟨Z3540,(R (R Z7065 u47 47) u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,Z7492,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4736 u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2918 57),(R Z6490 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z281,(R Z4014 u78 78),(R Z7717 u64 64),Z281⟩,⟨Z1174,(R Z4816 u78 78),Z1174,Z1174⟩,⟨(R u121 Z2125 121),(R Z5686 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3093 124),(R Z6662 u47 47),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4224 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z4978,Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u47 47),Z5966,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3353,(R (R Z6897 u46 46) u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4526 u103 103) u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5171 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2701 124),Z6206,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3589,(R (R Z7128 u30 30) u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3835,Z7567,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R Z4756 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5471 u91 91),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2937 121),(R Z6533 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4042 u78 78),(R (R Z7760 u30 30) u47 47),(R u4 Z340 4)⟩,⟨(R u120 Z1215 120),(R (R (R Z4851 u78 78) u103 103) u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2185 u74 74),(R (R Z5733 u103 103) u112 112),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6700 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z619,(R Z4288 u112 112),Z619,Z619⟩,⟨Z1475,Z5020,Z1475,Z1475⟩,⟨(R (R Z2453 u103 103) u109 109),Z6022,(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,⟨Z3417,(R Z6931 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z892,Z4586,Z892,Z892⟩,⟨(R u65 Z1703 65),Z5225,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),Z6270,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3639,(R (R Z7168 u46 46) u74 74),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R Z7284 u47 47),(R u1 Z9 1)⟩,⟨Z942,(R Z4648 u109 109),Z942,Z942⟩,⟨Z1770,(R Z5297 u112 112),Z1770,Z1770⟩,⟨(R u53 Z2819 53),(R Z6398 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z175,Z3885,Z7641,Z175⟩,⟨Z1119,(R Z4779 u78 78),Z1119,Z1119⟩,⟨(R Z1975 u118 118),Z5530,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2977 121),(R (R Z6567 u30 30) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4102,(R (R Z7816 u47 47) u64 64),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R (R Z4877 u78 78) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2228,(R Z5800 u112 112),Z2228,Z2228⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6776 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4352 u91 91),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R Z1551 u78 78),(R Z5092 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2601,(R Z6100 u64 64),Z2601,Z2601⟩,⟨Z3495,(R Z7027 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7366 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4692,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R Z5383 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2902 120),(R Z6448 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z248,(R Z3987 u78 78),(R (R Z7682 u46 46) u47 47),Z248⟩,⟨Z1157,(R (R Z4801 u78 78) u91 91),Z1157,Z1157⟩,⟨(R u120 Z2072 120),(R Z5567 u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3036 121),(R Z6626 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z517,Z4186,Z517,Z517⟩,⟨(R Z1340 u74 74),(R Z4930 u112 112),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2264,(R Z5845 u112 112),Z2264,Z2264⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z6853 u47 47),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R Z753 u80 80),Z4418,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1567,Z5148,Z1567,Z1567⟩,⟨Z2661,(R (R Z6160 u47 47) u74 74),Z2661,Z2661⟩,⟨Z3564,(R Z7087 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3791,Z7510,Z88⟩,⟨(R u53 Z1030 53),(R Z4741 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1863 68),(R (R Z5446 u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2922 57),(R Z6494 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z303,(R (R Z4020 u78 78) u109 109),(R (R Z7729 u46 46) u64 64),Z303⟩,⟨Z1178,(R Z4820 u78 78),Z1178,Z1178⟩,⟨Z2151,Z5697,Z2151,Z2151⟩,⟨(R u124 Z3097 124),(R Z6672 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4234,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1405 32),(R Z4995 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2395 u109 109) u112 112),Z5986,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3372,Z6906,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),(R Z4548 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1611 32),(R Z5177 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z6222 u47 47),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,⟨Z3595,(R (R (R Z7134 u30 30) u47 47) u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3854,(R Z7577 u64 64),(R u68 Z159 68)⟩,⟨Z1070,(R (R Z4760 u78 78) u109 109),Z1070,Z1070⟩,⟨(R Z1945 u46 46),(R (R (R Z5481 u91 91) u109 109) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2941 121),(R Z6538 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4046 u78 78),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),(R (R Z4857 u78 78) u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,(R Z5746 u103 103),Z2189,Z2189⟩,⟨Z3158,(R (R Z6708 u47 47) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z639,Z4294,Z639,Z639⟩,⟨Z1481,(R Z5035 u109 109),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6034,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R Z6967 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z901,Z4598,Z901,Z901⟩,⟨Z1723,(R Z5251 u112 112),Z1723,Z1723⟩,⟨(R u117 Z2745 117),(R Z6282 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3645,Z7179,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R (R Z7289 u46 46) u64 64),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),(R Z4656 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1789,(R Z5322 u91 91),Z1789,Z1789⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6409 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z192 1),(R Z3915 u91 91),(R (R Z7651 u30 30) u64 64),(R u1 Z192 1)⟩,⟨(R Z1127 u118 118),(R Z4785 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1999 u47 47),(R Z5540 u103 103),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2981 121),(R Z6586 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4126,Z7835,(R u65 Z431 65)⟩,⟨(R Z1311 u30 30),(R (R Z4883 u78 78) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2234,(R (R Z5817 u109 109) u112 112),Z2234,Z2234⟩,⟨Z3246,Z6806,Z3246,Z3246⟩⟩,⟨⟨Z719,(R Z4368 u91 91),Z719,Z719⟩,⟨(R u32 Z1555 32),(R Z5097 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2611 u118 118),(R Z6126 u74 74),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3503,(R (R Z7033 u46 46) u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7387 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4708,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z5398 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R Z2906 u118 118) 120),Z6458,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨Z254,(R Z3994 u78 78),(R (R Z7693 u30 30) u46 46),Z254⟩,⟨Z1163,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1163,Z1163⟩,⟨(R u57 Z2089 57),Z5579,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3084 124),(R Z6638 u46 46),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z541,Z4198,Z541,Z541⟩,⟨Z1347,(R Z4952 u91 91),Z1347,Z1347⟩,⟨(R u124 Z2271 124),Z5862,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3323,(R Z6868 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z757,Z4491,Z757,Z757⟩,⟨Z1571,Z5156,Z1571,Z1571⟩,⟨(R (R Z2691 u56 56) u60 60),Z6170,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3570,(R Z7096 u74 74),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R Z7518 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4745 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),(R (R Z5454 u91 91) u103 103),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2929 57),Z6510,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z328,(R (R Z4024 u78 78) u112 112),(R (R Z7744 u30 30) u46 46),Z328⟩,⟨Z1182,(R Z4840 u78 78),Z1182,Z1182⟩,⟨(R Z2161 u46 46),(R Z5712 u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3101 124),Z6682,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4252,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5005 u103 103) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2399 u78 78) u109 109),Z5994,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3382,(R Z6913 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z859,(R Z4558 u109 109),Z859,Z859⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5201 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2725 53),Z6238,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3615,(R (R Z7144 u64 64) u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R Z7587 u64 64),(R u68 Z163 68)⟩,⟨(R Z1098 u30 30),(R Z4766 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1952,(R (R Z5488 u91 91) u112 112),Z1952,Z1952⟩,⟨(R u121 Z2945 121),(R Z6546 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4052,(R Z7779 u47 47),(R u68 Z361 68)⟩,⟨(R u57 Z1244 57),(R (R Z4861 u78 78) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2212 u47 47),(R Z5766 u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6727 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4314 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1496,(R Z5041 u112 112),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6054,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3441,(R Z6978 u46 46),Z3441,Z3441⟩⟩,⟨⟨Z913,Z4618,Z913,Z913⟩,⟨Z1735,(R Z5269 u109 109),Z1735,Z1735⟩,⟨(R u117 Z2750 117),(R Z6292 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3674,(R Z7187 u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R Z7339 u46 46),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z4670 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1813 u103 103),Z5339,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2845 117),Z6418,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3976 u78 78),(R Z7663 u46 46),(R u65 Z208 65)⟩,⟨Z1135,(R Z4790 u78 78),Z1135,Z1135⟩,⟨(R Z2003 u47 47),Z5545,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3011 57),(R Z6600 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z462,(R Z4146 u103 103),(R (R Z7841 u47 47) u64 64),Z462⟩,⟨Z1319,(R Z4889 u78 78),Z1319,Z1319⟩,⟨Z2238,(R Z5823 u109 109),Z2238,Z2238⟩,⟨Z3258,(R Z6825 u46 46),Z3258,Z3258⟩⟩,⟨⟨Z745,Z4382,Z745,Z745⟩,⟨(R u32 Z1559 32),Z5106,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2635,(R Z6134 u74 74),Z2635,Z2635⟩,⟨Z3531,(R (R Z7049 u46 46) u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R Z7393 u46 46),Z35⟩,⟨(R u68 Z1008 68),Z4732,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z5410,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R Z2911 u118 118) 120),Z6474,(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4008 u78 78) u103 103),(R Z7702 u47 47),(R Z276 u78 78)⟩,⟨Z1167,(R (R Z4811 u78 78) u91 91),Z1167,Z1167⟩,⟨(R u121 Z2112 121),Z5671,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 Z3088 124),(R Z6650 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z546,Z4216,Z546,Z546⟩,⟨Z1363,Z4967,Z1363,Z1363⟩,⟨(R u124 Z2284 124),Z5954,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3339,(R (R Z6878 u46 46) u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R Z4514 u103 103),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1594,Z5164,Z1594,Z1594⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z6193 u30 30),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3577,(R (R Z7117 u64 64) u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3809,(R Z7538 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4751 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R (R Z5462 u91 91) u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2933 121),(R Z6524 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4028 u78 78),(R (R Z7753 u30 30) u64 64),(R Z333 u103 103)⟩,⟨(R Z1205 u56 56),(R Z4844 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2173,(R (R (R Z5725 u103 103) u109 109) u112 112),Z2173,Z2173⟩,⟨Z3105,(R (R Z6690 u46 46) u47 47),Z3105,Z3105⟩⟩,⟨⟨Z603,Z4266,Z603,Z603⟩,⟨(R Z1471 u30 30),Z5012,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),Z6010,(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨Z3390,Z6923,Z3390,Z3390⟩⟩,⟨⟨Z887,Z4567,Z887,Z887⟩,⟨(R u65 Z1692 65),(R (R Z5214 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R Z6253 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3632,(R (R Z7162 u64 64) u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R Z7601 u46 46),(R u68 Z167 68)⟩,⟨Z1104,(R Z4770 u78 78),Z1104,Z1104⟩,⟨Z1959,(R Z5497 u91 91),Z1959,Z1959⟩,⟨(R u57 Z2953 57),(R (R Z6554 u30 30) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4062 u91 91),(R Z7790 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1251 57),(R Z4867 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2219,(R Z5772 u112 112),Z2219,Z2219⟩,⟨(R Z3205 u118 118),(R Z6739 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4328 u91 91) u103 103),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1531,Z5050,Z1531,Z1531⟩,⟨Z2560,Z6068,Z2560,Z2560⟩,⟨Z3469,(R (R Z6997 u30 30) u46 46),Z3469,Z3469⟩⟩,⟨⟨Z917,(R Z4626 u109 109),Z917,Z917⟩,⟨Z1749,(R Z5278 u112 112),Z1749,Z1749⟩,⟨(R u53 Z2759 53),(R Z6362 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3682,(R Z7237 u64 64),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R Z7275 u47 47),(R u1 Z5 1)⟩,⟨Z935,(R Z4642 u109 109),Z935,Z935⟩,⟨Z1763,(R Z5292 u112 112),Z1763,Z1763⟩,⟨Z2806,Z6382,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z172 68),Z3882,(R (R Z7631 u47 47) u64 64),(R u68 Z172 68)⟩,⟨Z1113,(R (R Z4776 u78 78) u109 109),Z1113,Z1113⟩,⟨(R Z1971 u118 118),(R Z5524 u109 109),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6562 u30 30),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4094 u112 112),Z7803,(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z4874 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z5788,Z2224,Z2224⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6769 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4344 u91 91) u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R Z1548 u96 96),Z5087,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2581,(R Z6090 u47 47),Z2581,Z2581⟩,⟨Z3488,(R Z7015 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7357 u30 30),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4686,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R Z5372 u103 103),Z1818,Z1818⟩,⟨(R u120 Z2893 120),(R Z6438 u47 47),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3984 u78 78),(R Z7677 u64 64),(R u65 Z219 65)⟩,⟨Z1154,(R Z4797 u78 78),Z1154,Z1154⟩,⟨(R Z2055 u56 56),(R Z5560 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6618 u47 47),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z512,Z4166,(R (R (R Z7850 u46 46) u47 47) u64 64),Z512⟩,⟨(R Z1337 u74 74),(R Z4903 u78 78),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2243,(R Z5837 u109 109),Z2243,Z2243⟩,⟨(R u124 Z3291 124),(R (R Z6845 u30 30) u47 47),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z750,Z4402,Z750,Z750⟩,⟨Z1564,(R (R Z5140 u103 103) u109 109),Z1564,Z1564⟩,⟨Z2658,(R (R Z6154 u46 46) u74 74),Z2658,Z2658⟩,⟨Z3543,(R (R Z7067 u64 64) u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3786,Z7499,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4737 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z5429 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2919 57),(R Z6491 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z289,(R Z4015 u78 78),(R Z7723 u46 46),Z289⟩,⟨Z1175,(R Z4817 u78 78),Z1175,Z1175⟩,⟨(R Z2131 u109 109),(R Z5691 u112 112),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u124 Z3094 124),(R Z6664 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4226 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1395 32),(R Z4991 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2320 u46 46),Z5974,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,(R (R Z6900 u64 64) u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4528 u103 103) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5172 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6210,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3591,(R (R Z7131 u30 30) u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3837,(R Z7574 u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R (R Z4757 u78 78) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R Z5472 u91 91),Z1924,Z1924⟩,⟨(R u121 Z2938 121),(R Z6534 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4043 u78 78),(R (R Z7762 u30 30) u64 64),(R u4 Z341 4)⟩,⟨(R u120 Z1218 120),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2186 u74 74),(R (R Z5736 u103 103) u112 112),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6702 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z620,Z4290,Z620,Z620⟩,⟨Z1476,(R Z5022 u112 112),Z1476,Z1476⟩,⟨(R u16 Z2472 16),(R Z6026 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3418,(R Z6958 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z895,Z4588,Z895,Z895⟩,⟨Z1706,(R Z5228 u112 112),Z1706,Z1706⟩,⟨(R u117 Z2742 117),Z6274,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3641,(R (R (R Z7169 u46 46) u64 64) u74 74),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R Z7286 u64 64),(R u1 Z11 1)⟩,⟨Z944,(R Z4650 u112 112),Z944,Z944⟩,⟨Z1782,Z5302,Z1782,Z1782⟩,⟨(R u53 Z2820 53),(R Z6400 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R Z7642 u64 64),(R u1 Z176 1)⟩,⟨(R Z1124 u118 118),(R Z4782 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1976 u118 118),(R Z5532 u103 103),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2978 121),(R (R Z6568 u30 30) u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4116,(R (R Z7827 u46 46) u47 47),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z4878 u78 78) u109 109),Z1288,Z1288⟩,⟨Z2230,(R Z5801 u112 112),Z2230,Z2230⟩,⟨(R Z3237 u47 47),(R Z6778 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4362 u91 91),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5093 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2602,(R Z6106 u74 74),Z2602,Z2602⟩,⟨Z3498,(R Z7028 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7367 u47 47),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4702,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5388,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2903 120),Z6450,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z249,(R Z3988 u78 78),(R (R Z7684 u46 46) u64 64),Z249⟩,⟨Z1158,(R (R (R Z4802 u78 78) u91 91) u103 103),Z1158,Z1158⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5570 u112 112),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z3037 121),(R Z6628 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z526,Z4188,Z526,Z526⟩,⟨Z1343,Z4936,Z1343,Z1343⟩,⟨(R Z2266 u60 60),(R Z5846 u112 112),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3317,(R Z6855 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z754 u80 80),Z4478,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1568,(R Z5149 u109 109),Z1568,Z1568⟩,⟨Z2665,(R Z6162 u74 74),Z2665,Z2665⟩,⟨Z3566,(R (R Z7091 u46 46) u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3792,(R Z7511 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4742 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R (R Z5447 u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2926 57),Z6498,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z306,(R (R Z4021 u78 78) u112 112),(R (R Z7731 u47 47) u64 64),Z306⟩,⟨Z1179,(R Z4821 u78 78),Z1179,Z1179⟩,⟨Z2156,Z5707,Z2156,Z2156⟩,⟨(R u124 Z3098 124),(R Z6674 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4246,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1418 u60 60),Z4996,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z5989 u30 30),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3373,Z6908,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),(R Z4550 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5185,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u53 Z2721 53),(R Z6224 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3596,(R (R (R Z7136 u30 30) u64 64) u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,Z7579,(R u68 Z160 68)⟩,⟨Z1076,(R (R Z4761 u78 78) u112 112),Z1076,Z1076⟩,⟨(R Z1948 u46 46),(R (R Z5483 u91 91) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6541 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4047 u78 78),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1235,(R (R Z4858 u78 78) u103 103),Z1235,Z1235⟩,⟨Z2198,(R Z5752 u103 103),Z2198,Z2198⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6710 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4306,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1485,(R Z5036 u112 112),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z6968 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z905,Z4602,Z905,Z905⟩,⟨Z1726,Z5257,Z1726,Z1726⟩,⟨(R u117 Z2747 117),(R Z6284 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3647,Z7180,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R (R Z7291 u47 47) u64 64),(R u1 Z15 1)⟩,⟨Z966,(R Z4666 u112 112),Z966,Z966⟩,⟨Z1790,(R Z5326 u91 91),Z1790,Z1790⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6410 u30 30),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3931 u103 103),(R Z7656 u46 46),(R u65 Z202 65)⟩,⟨(R Z1128 u118 118),(R Z4787 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2000,(R Z5541 u103 103),Z2000,Z2000⟩,⟨(R u121 Z2982 121),(R Z6588 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4130 u91 91),(R (R Z7837 u46 46) u47 47),(R Z436 u74 74)⟩,⟨(R Z1313 u30 30),(R (R Z4884 u78 78) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2235,(R (R Z5818 u109 109) u112 112),Z2235,Z2235⟩,⟨Z3247,Z6807,Z3247,Z3247⟩⟩,⟨⟨Z742,Z4374,Z742,Z742⟩,⟨(R u32 Z1556 32),(R Z5101 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2613,(R (R Z6129 u30 30) u74 74),Z2613,Z2613⟩,⟨Z3505,(R (R Z7035 u47 47) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7388 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4729,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z5401 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R Z2907 u118 118) 120),Z6460,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨Z264,(R Z3996 u78 78),(R (R Z7694 u30 30) u47 47),Z264⟩,⟨Z1164,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1164,Z1164⟩,⟨(R u57 Z2095 57),Z5586,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3085 124),(R Z6642 u47 47),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z543 u91 91),Z4206,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1349,(R Z4957 u91 91),Z1349,Z1349⟩,⟨(R u124 Z2276 124),Z5868,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3331,(R Z6870 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4494,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1572,(R Z5157 u109 109),Z1572,Z1572⟩,⟨(R (R Z2692 u56 56) u60 60),Z6178,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3572,(R (R Z7103 u46 46) u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3801,Z7520,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4746 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R (R (R Z5456 u91 91) u103 103) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2930 121),Z6514,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4025 u78 78),(R (R Z7745 u30 30) u47 47),(R Z329 u103 103)⟩,⟨(R u32 Z1184 32),(R (R Z4841 u78 78) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2163,(R Z5715 u103 103),Z2163,Z2163⟩,⟨(R u124 Z3102 124),(R Z6685 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4254 u91 91),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1447,(R Z5006 u103 103),Z1447,Z1447⟩,⟨(R (R Z2400 u78 78) u112 112),Z5998,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3384,(R Z6914 u47 47),Z3384,Z3384⟩⟩,⟨⟨Z864,(R Z4560 u109 109),Z864,Z864⟩,⟨Z1659,Z5207,Z1659,Z1659⟩,⟨(R u53 Z2726 53),Z6242,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3617,(R (R Z7154 u46 46) u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R (R Z7593 u30 30) u46 46),(R u68 Z164 68)⟩,⟨(R Z1100 u30 30),(R Z4767 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,(R (R Z5489 u91 91) u112 112),Z1954,Z1954⟩,⟨Z2946,(R Z6549 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z366 68),Z4054,(R Z7784 u47 47),(R u68 Z366 68)⟩,⟨(R u57 Z1245 57),(R Z4862 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,(R Z5767 u109 109),Z2213,Z2213⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6730 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4322 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1497,Z5042,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6058,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3443,(R Z6979 u47 47),Z3443,Z3443⟩⟩,⟨⟨Z914,Z4620,Z914,Z914⟩,⟨Z1736,(R Z5270 u112 112),Z1736,Z1736⟩,⟨(R u117 Z2751 117),Z6350,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3675,(R Z7211 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R Z7342 u64 64),(R u65 Z20 65)⟩,⟨Z970,(R Z4671 u112 112),Z970,Z970⟩,⟨(R Z1814 u103 103),(R Z5356 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2847 117),Z6422,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3978 u78 78),(R Z7666 u64 64),(R u65 Z212 65)⟩,⟨Z1137,(R (R Z4791 u78 78) u109 109),Z1137,Z1137⟩,⟨Z2030,Z5549,Z2030,Z2030⟩,⟨(R u57 Z3012 57),Z6602,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z464,Z4150,(R (R Z7843 u46 46) u47 47),Z464⟩,⟨Z1325,(R Z4892 u78 78),Z1325,Z1325⟩,⟨Z2239,(R Z5826 u109 109),Z2239,Z2239⟩,⟨Z3259,(R Z6828 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z746,(R Z4390 u109 109),Z746,Z746⟩,⟨(R u32 Z1560 32),(R Z5107 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2639,(R Z6138 u74 74),Z2639,Z2639⟩,⟨Z3534,(R (R Z7058 u30 30) u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R (R Z7394 u46 46) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4733 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5411,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2914 57),(R Z6478 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z277,(R Z4011 u78 78),(R Z7704 u64 64),Z277⟩,⟨Z1169,(R (R Z4812 u78 78) u91 91),Z1169,Z1169⟩,⟨(R u121 Z2117 121),(R Z5673 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3090 124),(R Z6652 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4218,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R Z4971 u109 109),Z1364,Z1364⟩,⟨(R Z2290 u112 112),(R Z5958 u74 74),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3341,(R Z6879 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4516 u103 103),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1595,(R (R Z5165 u109 109) u112 112),Z1595,Z1595⟩,⟨(R u120 Z2698 120),(R Z6194 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3579,(R Z7123 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3823,(R Z7542 u46 46),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R Z4752 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),(R (R Z5463 u91 91) u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2934 121),(R Z6529 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,(R Z4030 u78 78),(R (R Z7756 u30 30) u47 47),Z334⟩,⟨Z1209,(R Z4848 u78 78),Z1209,Z1209⟩,⟨Z2174,(R (R Z5730 u103 103) u109 109),Z2174,Z2174⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6692 u46 46) u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z609,(R Z4270 u103 103),Z609,Z609⟩,⟨(R Z1472 u30 30),(R Z5013 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6014 u46 46),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3412,Z6924,Z3412,Z3412⟩⟩,⟨⟨Z888,Z4570,Z888,Z888⟩,⟨(R u65 Z1694 65),(R (R Z5215 u91 91) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),(R Z6254 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3633,(R (R Z7163 u46 46) u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R Z7602 u47 47),(R u68 Z168 68)⟩,⟨Z1105,(R Z4772 u78 78),Z1105,Z1105⟩,⟨Z1961,(R Z5498 u91 91),Z1961,Z1961⟩,⟨(R u57 Z2954 57),(R (R Z6556 u30 30) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4066,(R (R Z7793 u46 46) u64 64),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),(R (R Z4868 u78 78) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,(R Z5773 u112 112),Z2220,Z2220⟩,⟨(R Z3206 u118 118),(R (R Z6744 u46 46) u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z657,(R Z4330 u91 91),Z657,Z657⟩,⟨Z1533,Z5056,Z1533,Z1533⟩,⟨Z2574,Z6070,Z2574,Z2574⟩,⟨Z3470,(R (R Z7000 u30 30) u64 64),Z3470,Z3470⟩⟩,⟨⟨Z922,(R Z4627 u109 109),Z922,Z922⟩,⟨Z1755,Z5284,Z1755,Z1755⟩,⟨(R u53 Z2760 53),(R Z6364 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3683,(R (R Z7256 u30 30) u64 64),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z7280 u47 47),(R u1 Z7 1)⟩,⟨Z938,(R Z4644 u109 109),Z938,Z938⟩,⟨Z1764,(R Z5293 u112 112),Z1764,Z1764⟩,⟨(R u53 Z2817 53),(R Z6386 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3883,(R Z7639 u46 46),(R u68 Z173 68)⟩,⟨Z1114,(R (R Z4777 u78 78) u112 112),Z1114,Z1114⟩,⟨(R Z1973 u118 118),(R Z5525 u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z6565 u30 30) u64 64),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4096 u112 112),Z7806,(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z4875 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R (R Z5789 u109 109) u112 112),Z2225,Z2225⟩,⟨(R Z3233 u64 64),Z6770,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4346 u91 91),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5088 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2582,Z6094,Z2582,Z2582⟩,⟨Z3489,(R Z7018 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z7358 u30 30) u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4690,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5375 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2894 120),Z6442,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z225,(R Z3985 u78 78),(R Z7678 u46 46),Z225⟩,⟨Z1155,(R Z4798 u78 78),Z1155,Z1155⟩,⟨(R Z2056 u56 56),(R Z5564 u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6620 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z514,Z4170,(R (R Z7852 u47 47) u64 64),Z514⟩,⟨(R Z1338 u74 74),(R Z4914 u112 112),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2247,(R Z5838 u112 112),Z2247,Z2247⟩,⟨(R u120 Z3292 120),(R (R Z6847 u30 30) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z751,Z4404,Z751,Z751⟩,⟨Z1565,(R (R Z5141 u103 103) u112 112),Z1565,Z1565⟩,⟨Z2659,(R (R Z6156 u46 46) u74 74),Z2659,Z2659⟩,⟨Z3550,(R Z7084 u74 74),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R Z7500 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4739 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5430 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2920 57),(R Z6492 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z301,(R Z4016 u78 78),(R (R Z7727 u46 46) u47 47),Z301⟩,⟨Z1176,(R (R Z4818 u78 78) u109 109),Z1176,Z1176⟩,⟨Z2136,(R Z5692 u112 112),Z2136,Z2136⟩,⟨(R u124 Z3095 124),Z6666,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4228 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,Z4992,Z1396,Z1396⟩,⟨(R Z2321 u47 47),Z5978,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R Z4530 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),(R Z5173 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 Z2706 124),Z6214,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3593,(R (R Z7132 u30 30) u74 74),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3840,(R Z7575 u47 47),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z4758 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R (R Z5474 u91 91) u112 112),Z1931,Z1931⟩,⟨(R u121 Z2939 121),(R Z6536 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4044 u78 78),(R (R (R Z7763 u30 30) u46 46) u47 47),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u120 Z1221 120),(R (R Z4853 u78 78) u103 103),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2187 u74 74),(R (R Z5737 u103 103) u112 112),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6704 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z621,Z4291,Z621,Z621⟩,⟨Z1478,(R (R Z5029 u109 109) u112 112),Z1478,Z1478⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6028 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3420,Z6960,Z3420,Z3420⟩⟩,⟨⟨Z897,(R Z4594 u112 112),Z897,Z897⟩,⟨Z1712,Z5233,Z1712,Z1712⟩,⟨(R u117 Z2743 117),(R Z6278 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3642,(R (R (R Z7171 u47 47) u64 64) u74 74),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R (R Z7287 u46 46) u47 47),(R u1 Z12 1)⟩,⟨Z950,(R Z4651 u112 112),Z950,Z950⟩,⟨Z1787,Z5312,Z1787,Z1787⟩,⟨(R u53 Z2821 53),Z6402,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3907,(R (R Z7648 u30 30) u46 46),(R u1 Z180 1)⟩,⟨(R Z1125 u118 118),(R Z4783 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1984,(R (R Z5534 u103 103) u109 109),Z1984,Z1984⟩,⟨(R u121 Z2979 121),Z6570,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4118,(R (R Z7829 u46 46) u64 64),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z4881 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2232,Z5805,Z2232,Z2232⟩,⟨Z3243,(R Z6796 u30 30),Z3243,Z3243⟩⟩,⟨⟨Z716,(R Z4364 u91 91),Z716,Z716⟩,⟨Z1553,(R (R Z5094 u91 91) u109 109),Z1553,Z1553⟩,⟨(R Z2607 u118 118),(R Z6114 u74 74),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3500,(R Z7030 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7379 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4704,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),(R (R Z5390 u109 109) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2904 120),(R Z6453 u30 30),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z250,(R (R Z3990 u78 78) u91 91),(R (R Z7686 u47 47) u64 64),Z250⟩,⟨Z1160,(R (R Z4803 u78 78) u91 91),Z1160,Z1160⟩,⟨Z2083,(R Z5571 u112 112),Z2083,Z2083⟩,⟨(R u121 Z3039 121),Z6630,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z532,Z4190,Z532,Z532⟩,⟨Z1344,(R Z4945 u112 112),Z1344,Z1344⟩,⟨(R Z2267 u60 60),(R Z5852 u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3319,(R Z6865 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R Z755 u80 80),(R Z4486 u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1569,(R Z5150 u112 112),Z1569,Z1569⟩,⟨Z2666,(R (R Z6166 u64 64) u74 74),Z2666,Z2666⟩,⟨Z3568,(R (R Z7094 u64 64) u74 74),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3793,Z7514,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z4743 u78 78) u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1871,(R Z5452 u91 91),Z1871,Z1871⟩,⟨(R u57 Z2927 57),Z6500,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z315,(R (R Z4022 u78 78) u112 112),(R (R Z7737 u30 30) u46 46),Z315⟩,⟨Z1180,(R Z4824 u78 78),Z1180,Z1180⟩,⟨(R Z2157 u46 46),(R (R Z5709 u103 103) u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3099 124),(R Z6678 u47 47),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4248,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1435 124),Z5000,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z5990 u30 30),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3375,Z6909,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R Z4551 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5186,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u53 Z2722 53),Z6226,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,(R (R Z7141 u46 46) u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,Z7580,(R u68 Z161 68)⟩,⟨Z1088,(R Z4762 u78 78),Z1088,Z1088⟩,⟨(R Z1949 u46 46),(R (R Z5486 u91 91) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2943 121),(R Z6542 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4048 u78 78),(R (R Z7768 u30 30) u64 64),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1239 57),(R Z4859 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z5754 u112 112),Z2204,Z2204⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6712 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4310,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1487,(R Z5037 u112 112),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6046,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,(R Z6970 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z908,Z4614,Z908,Z908⟩,⟨Z1729,(R (R Z5261 u103 103) u112 112),Z1729,Z1729⟩,⟨(R u117 Z2748 117),Z6286,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3651,(R Z7184 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,Z7321,(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R Z4668 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1799,Z5331,Z1799,Z1799⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6414,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3971,(R Z7657 u47 47),(R u65 Z206 65)⟩,⟨Z1129,(R (R Z4788 u78 78) u103 103),Z1129,Z1129⟩,⟨(R Z2001 u47 47),(R Z5543 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2999,(R Z6592 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z459,Z4134,(R Z7838 u46 46),Z459⟩,⟨Z1315,(R (R Z4887 u78 78) u112 112),Z1315,Z1315⟩,⟨Z2236,(R (R Z5821 u109 109) u112 112),Z2236,Z2236⟩,⟨Z3256,(R Z6814 u46 46),Z3256,Z3256⟩⟩,⟨⟨Z743,(R Z4378 u103 103),Z743,Z743⟩,⟨(R u32 Z1557 32),(R Z5104 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2623,(R (R Z6130 u30 30) u74 74),Z2623,Z2623⟩,⟨Z3527,(R Z7036 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R Z7391 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4730,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),(R Z5402 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R Z2908 u118 118) 120),Z6462,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨Z270,(R Z4002 u78 78),(R (R Z7696 u30 30) u64 64),Z270⟩,⟨Z1165,(R (R Z4807 u78 78) u91 91),Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R (R Z5656 u103 103) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3086 124),(R Z6644 u47 47),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4210 u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1358,(R (R Z4959 u91 91) u112 112),Z1358,Z1358⟩,⟨(R u124 Z2278 124),(R Z5914 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3333,(R Z6873 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z762 16),Z4506,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1573,(R Z5158 u112 112),Z1573,Z1573⟩,⟨(R u120 Z2693 120),Z6182,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3574,(R (R Z7106 u64 64) u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3803,(R (R Z7527 u30 30) u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4749 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1881 53),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 Z2931 121),(R Z6518 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4026 u78 78),(R (R Z7747 u30 30) u64 64),(R Z330 u103 103)⟩,⟨(R u32 Z1193 32),(R (R Z4842 u78 78) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2164,(R Z5716 u103 103),Z2164,Z2164⟩,⟨(R u124 Z3103 124),(R Z6686 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z599,(R Z4256 u91 91),Z599,Z599⟩,⟨(R Z1469 u30 30),(R Z5007 u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2446,Z6002,Z2446,Z2446⟩,⟨Z3385,(R Z6916 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z882,(R Z4564 u112 112),Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z5208 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2727 53),Z6246,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3619,(R (R Z7157 u64 64) u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R (R Z7596 u30 30) u64 64),(R u68 Z165 68)⟩,⟨(R Z1101 u30 30),(R Z4768 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1955,(R (R Z5492 u91 91) u112 112),Z1955,Z1955⟩,⟨(R u57 Z2951 57),(R Z6550 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4058,(R Z7786 u64 64),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z4863 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,(R Z5768 u112 112),Z2216,Z2216⟩,⟨Z3200,(R Z6734 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4326 u91 91) u103 103),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1498,Z5045,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6061 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3445,(R Z6981 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z915,(R (R Z4622 u109 109) u112 112),Z915,Z915⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨(R (R u117 Z2752 117) u118 118),Z6358,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨Z3677,(R Z7223 u46 46),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7349 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4672 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R (R Z5365 u103 103) u109 109),Z1815,Z1815⟩,⟨(R u120 Z2890 120),Z6426,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3979 u78 78),(R Z7670 u47 47),(R u65 Z213 65)⟩,⟨Z1146,(R (R Z4792 u78 78) u112 112),Z1146,Z1146⟩,⟨Z2032,Z5550,Z2032,Z2032⟩,⟨(R u57 Z3013 57),Z6606,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z465,Z4154,(R Z7844 u46 46),Z465⟩,⟨Z1329,(R Z4893 u78 78),Z1329,Z1329⟩,⟨Z2240,(R Z5827 u109 109),Z2240,Z2240⟩,⟨Z3260,(R Z6838 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z747,(R Z4394 u112 112),Z747,Z747⟩,⟨(R u32 Z1561 32),(R Z5108 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2645,(R Z6142 u74 74),Z2645,Z2645⟩,⟨Z3536,(R Z7059 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R (R Z7396 u47 47) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4734 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2916 57),Z6486,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4012 u78 78),(R Z7708 u46 46),(R Z279 u78 78)⟩,⟨Z1172,(R Z4814 u78 78),Z1172,Z1172⟩,⟨(R u121 Z2119 121),(R (R Z5680 u109 109) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 Z3091 124),Z6654,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4220,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1365,(R Z4972 u112 112),Z1365,Z1365⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5960 u74 74),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3351,(R (R Z6880 u46 46) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4520 u103 103),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1599,(R Z5167 u109 109),Z1599,Z1599⟩,⟨(R u120 Z2699 120),Z6200,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3581,(R (R Z7124 u46 46) u74 74),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3830,(R Z7562 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R Z4753 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),(R (R Z5465 u91 91) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2935 121),(R Z6530 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4032 u78 78),(R (R Z7758 u30 30) u64 64),(R u4 Z335 4)⟩,⟨Z1211,(R (R Z4849 u78 78) u103 103),Z1211,Z1211⟩,⟨Z2176,(R (R Z5731 u103 103) u109 109),Z2176,Z2176⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6694 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z615,Z4274,Z615,Z615⟩,⟨Z1473,(R Z5014 u112 112),Z1473,Z1473⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),(R Z6016 u46 46),(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨Z3413,(R Z6928 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z890,Z4582,Z890,Z890⟩,⟨(R u65 Z1698 65),(R Z5220 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),Z6262,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3635,(R (R Z7166 u64 64) u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R Z7604 u64 64),(R u68 Z169 68)⟩,⟨Z1107,(R (R Z4773 u78 78) u103 103),Z1107,Z1107⟩,⟨Z1963,(R Z5501 u91 91),Z1963,Z1963⟩,⟨(R u57 Z2955 57),(R (R Z6557 u30 30) u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4080 u103 103),(R (R Z7795 u47 47) u64 64),(R Z384 u80 80)⟩,⟨(R u57 Z1254 57),(R (R Z4869 u78 78) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2221,Z5774,Z2221,Z2221⟩,⟨Z3207,(R (R Z6745 u47 47) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z663 16),(R Z4334 u91 91),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1535,(R Z5065 u109 109),Z1535,Z1535⟩,⟨Z2575,Z6074,Z2575,Z2575⟩,⟨Z3471,Z7003,Z3471,Z3471⟩⟩,⟨⟨Z924,(R Z4628 u109 109),Z924,Z924⟩,⟨Z1760,(R (R Z5285 u109 109) u112 112),Z1760,Z1760⟩,⟨(R u53 Z2761 53),Z6366,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3684,Z7259,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R Z7282 u64 64),(R u1 Z8 1)⟩,⟨Z940,(R Z4646 u109 109),Z940,Z940⟩,⟨Z1765,(R Z5296 u112 112),Z1765,Z1765⟩,⟨(R u53 Z2818 53),Z6394,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3884,(R Z7640 u47 47),(R u68 Z174 68)⟩,⟨Z1116,(R Z4778 u78 78),Z1116,Z1116⟩,⟨(R Z1974 u118 118),Z5526,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6566 u30 30) u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u1 Z401 1),Z4098,Z7810,(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,(R Z5797 u112 112),Z2226,Z2226⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6775 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4350 u91 91),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5091 u91 91) u103 103),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2585,(R Z6098 u64 64),Z2585,Z2585⟩,⟨Z3491,(R Z7021 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R (R Z7361 u30 30) u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4691,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z5381,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2895 120),(R Z6446 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z228,(R Z3986 u78 78),(R Z7681 u64 64),Z228⟩,⟨Z1156,(R (R Z4799 u78 78) u91 91),Z1156,Z1156⟩,⟨(R u120 Z2068 120),(R Z5566 u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6622,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z515,Z4182,Z515,Z515⟩,⟨(R Z1339 u74 74),Z4928,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2255,(R Z5842 u112 112),Z2255,Z2255⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6852 u46 46),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z752 u80 80),Z4414,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1566,(R Z5146 u103 103),Z1566,Z1566⟩,⟨Z2660,(R (R Z6158 u47 47) u74 74),Z2660,Z2660⟩,⟨Z3563,(R (R Z7085 u30 30) u74 74),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,Z7501,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4740 u78 78) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R (R Z5443 u91 91) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2921 57),(R Z6493 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z302,(R (R Z4018 u78 78) u109 109),(R Z7728 u46 46),Z302⟩,⟨Z1177,(R (R Z4819 u78 78) u112 112),Z1177,Z1177⟩,⟨Z2145,Z5693,Z2145,Z2145⟩,⟨(R u124 Z3096 124),(R Z6670 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4230,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1399 32),(R Z4994 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2391,Z5982,Z2391,Z2391⟩,⟨Z3359,Z6904,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),(R Z4546 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5176 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z6218 u46 46),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,⟨Z3594,(R (R (R Z7133 u30 30) u46 46) u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3841,Z7576,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z4759 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R Z5480 u91 91),Z1937,Z1937⟩,⟨(R u121 Z2940 121),(R Z6537 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4045 u78 78),(R (R Z7764 u30 30) u46 46),(R u4 Z346 4)⟩,⟨(R u120 Z1224 120),(R (R Z4854 u78 78) u103 103),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2188 u74 74),(R Z5742 u103 103),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6706 u47 47) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z637,Z4292,Z637,Z637⟩,⟨Z1479,(R Z5030 u109 109),Z1479,Z1479⟩,⟨Z2507,(R Z6030 u74 74),Z2507,Z2507⟩,⟨Z3422,(R Z6961 u30 30),Z3422,Z3422⟩⟩,⟨⟨Z899,(R Z4596 u112 112),Z899,Z899⟩,⟨Z1720,Z5234,Z1720,Z1720⟩,⟨(R u117 Z2744 117),(R Z6280 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3644,Z7177,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,(R Z7288 u46 46),(R u1 Z13 1)⟩,⟨Z956,(R Z4652 u112 112),Z956,Z956⟩,⟨Z1788,(R (R Z5320 u91 91) u112 112),Z1788,Z1788⟩,⟨(R u53 Z2822 53),Z6406,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3911,(R (R Z7649 u30 30) u47 47),(R u1 Z186 1)⟩,⟨(R Z1126 u118 118),(R (R Z4784 u78 78) u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1998 u47 47),(R (R Z5535 u103 103) u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2980 121),Z6582,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4122,(R (R Z7831 u47 47) u64 64),(R u65 Z430 65)⟩,⟨(R Z1310 u30 30),(R (R Z4882 u78 78) u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2233,Z5810,Z2233,Z2233⟩,⟨Z3244,(R Z6805 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z717,(R Z4366 u91 91),Z717,Z717⟩,⟨(R u32 Z1554 32),(R (R Z5095 u91 91) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2608 u118 118),(R Z6118 u74 74),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3501,(R (R Z7031 u46 46) u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7384 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4706,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z5396 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2905 120),(R Z6454 u30 30),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z253,(R (R Z3992 u78 78) u91 91),(R Z7687 u64 64),Z253⟩,⟨Z1161,(R (R Z4804 u78 78) u91 91),Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z5575,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3083 124),Z6634,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4194 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1346,Z4951,Z1346,Z1346⟩,⟨(R Z2268 u60 60),Z5856,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3321,(R Z6866 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R Z756 u80 80),Z4490,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1570,Z5155,Z1570,Z1570⟩,⟨Z2670,(R (R Z6168 u64 64) u74 74),Z2670,Z2670⟩,⟨Z3569,(R Z7095 u74 74),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,Z7515,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z4744 u78 78) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),(R Z5453 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2928 57),Z6502,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z321,(R (R Z4023 u78 78) u112 112),(R (R Z7740 u30 30) u64 64),Z321⟩,⟨Z1181,(R Z4825 u78 78),Z1181,Z1181⟩,⟨(R Z2159 u46 46),(R (R Z5710 u103 103) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3100 124),(R Z6680 u47 47),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4250,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1436 124),(R (R Z5004 u103 103) u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z5992 u30 30),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3376,Z6911,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),(R Z4552 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5192,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u53 Z2724 53),(R Z6232 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3614,(R (R Z7142 u47 47) u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,Z7586,(R u68 Z162 68)⟩,⟨Z1095,(R Z4763 u78 78),Z1095,Z1095⟩,⟨Z1951,(R (R Z5487 u91 91) u109 109),Z1951,Z1951⟩,⟨(R u121 Z2944 121),(R Z6545 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4050,(R Z7775 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R (R Z4860 u78 78) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u47 47),(R (R Z5761 u109 109) u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6719,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4312,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1495,(R Z5040 u112 112),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6050,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3430,Z6976,Z3430,Z3430⟩⟩,⟨⟨Z911,Z4616,Z911,Z911⟩,⟨Z1734,(R Z5267 u103 103),Z1734,Z1734⟩,⟨(R u117 Z2749 117),(R Z6290 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3671,(R Z7185 u47 47),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R Z7328 u46 46),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R Z4669 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R Z5333 u112 112),Z1805,Z1805⟩,⟨(R u117 Z2843 117),Z6416,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3974 u78 78),(R Z7659 u64 64),(R u65 Z207 65)⟩,⟨Z1134,(R Z4789 u78 78),Z1134,Z1134⟩,⟨(R Z2002 u47 47),(R Z5544 u112 112),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3010 57),(R Z6598 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z461,Z4142,(R (R Z7839 u46 46) u64 64),Z461⟩,⟨Z1316,(R (R Z4888 u78 78) u112 112),Z1316,Z1316⟩,⟨Z2237,(R (R Z5822 u109 109) u112 112),Z2237,Z2237⟩,⟨Z3257,(R Z6817 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z744,(R Z4379 u103 103),Z744,Z744⟩,⟨(R u32 Z1558 32),Z5105,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2634,(R (R Z6132 u30 30) u74 74),Z2634,Z2634⟩,⟨Z3530,(R Z7048 u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7392 u46 46) u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4731,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5407,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R Z2909 u118 118) 120),Z6470,(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4006 u78 78) u103 103),(R Z7701 u46 46),(R Z275 u78 78)⟩,⟨Z1166,(R (R Z4808 u78 78) u91 91),Z1166,Z1166⟩,⟨(R u57 Z2102 57),(R Z5665 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3087 124),Z6646,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4214,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1361,(R Z4965 u91 91),Z1361,Z1361⟩,⟨(R u124 Z2282 124),Z5935,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3337,(R Z6874 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z4510,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1593,Z5163,Z1593,Z1593⟩,⟨(R u124 Z2694 124),Z6190,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3575,(R (R Z7114 u46 46) u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3806,(R (R Z7530 u30 30) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4750 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R (R Z5459 u91 91) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2932 121),(R Z6522 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4027 u78 78),(R (R Z7751 u30 30) u47 47),(R Z332 u103 103)⟩,⟨(R u32 Z1196 32),(R Z4843 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2167,(R (R Z5718 u103 103) u112 112),Z2167,Z2167⟩,⟨(R u124 Z3104 124),(R Z6688 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z602,Z4258,Z602,Z602⟩,⟨(R Z1470 u30 30),(R Z5010 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),Z6006,(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,⟨Z3386,Z6921,Z3386,Z3386⟩⟩,⟨⟨Z885,Z4566,Z885,Z885⟩,⟨(R u65 Z1689 65),(R Z5213 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),Z6250,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3620,(R (R Z7159 u46 46) u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,Z7597,(R u68 Z166 68)⟩,⟨Z1103,(R (R Z4769 u78 78) u91 91),Z1103,Z1103⟩,⟨Z1957,(R (R Z5493 u91 91) u112 112),Z1957,Z1957⟩,⟨(R u57 Z2952 57),(R (R Z6553 u30 30) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4060,(R Z7788 u47 47),(R u68 Z372 68)⟩,⟨(R u57 Z1250 57),(R Z4866 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,(R Z5769 u112 112),Z2217,Z2217⟩,⟨Z3203,(R (R Z6738 u30 30) u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4327 u91 91) u103 103),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1499,Z5046,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6062 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3446,(R Z6991 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z916,(R (R Z4624 u109 109) u112 112),Z916,Z916⟩,⟨Z1744,Z5276,Z1744,Z1744⟩,⟨(R u53 Z2758 53),(R Z6361 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3680,(R Z7224 u47 47),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R Z7353 u30 30),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1816 u103 103),(R (R Z5366 u103 103) u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u120 Z2891 120),Z6430,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3980 u78 78),(R Z7672 u64 64),(R u65 Z214 65)⟩,⟨Z1151,(R Z4793 u78 78),Z1151,Z1151⟩,⟨Z2035,(R Z5552 u112 112),Z2035,Z2035⟩,⟨(R u57 Z3014 57),Z6610,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z466,(R Z4158 u109 109),(R (R Z7845 u46 46) u64 64),Z466⟩,⟨(R Z1335 u74 74),(R Z4896 u78 78),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2241,(R Z5830 u109 109),Z2241,Z2241⟩,⟨Z3261,(R Z6839 u30 30),Z3261,Z3261⟩⟩,⟨⟨Z748,(R Z4396 u112 112),Z748,Z748⟩,⟨(R u32 Z1562 32),(R Z5130 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2648,(R Z6146 u74 74),Z2648,Z2648⟩,⟨Z3538,(R (R Z7064 u46 46) u74 74),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3782,Z7490,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4735 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R Z5421 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2917 57),(R Z6489 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4013 u78 78),(R Z7715 u47 47),(R Z280 u78 78)⟩,⟨Z1173,(R (R Z4815 u78 78) u103 103),Z1173,Z1173⟩,⟨(R u121 Z2123 121),(R Z5685 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3092 124),(R Z6658 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4222 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,Z4973,Z1367,Z1367⟩,⟨(R (R Z2318 u46 46) u47 47),Z5962,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3352,(R (R Z6882 u47 47) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4522 u103 103) u109 109),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5170 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 Z2700 124),Z6202,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3585,(R (R Z7127 u64 64) u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3833,(R (R Z7565 u47 47) u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R Z4754 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R (R Z5466 u91 91) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2936 121),(R Z6532 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4041 u78 78),(R (R Z7759 u30 30) u46 46),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u120 Z1212 120),(R (R Z4850 u78 78) u103 103),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2184 u74 74),(R (R Z5732 u103 103) u112 112),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z618,(R Z4282 u109 109),Z618,Z618⟩,⟨Z1474,Z5019,Z1474,Z1474⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6018 u47 47),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3415,(R Z6929 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z891,Z4584,Z891,Z891⟩,⟨(R u65 Z1700 65),(R Z5221 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),Z6266,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3637,(R (R (R Z7167 u46 46) u47 47) u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R Z7611 u64 64),(R u68 Z170 68)⟩,⟨Z1108,(R Z4774 u78 78),Z1108,Z1108⟩,⟨Z1965,(R Z5502 u91 91),Z1965,Z1965⟩,⟨(R u57 Z2956 57),(R (R Z6558 u30 30) u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z387,Z4084,(R Z7796 u64 64),Z387⟩,⟨(R u121 Z1268 121),(R Z4870 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z5778,Z2222,Z2222⟩,⟨(R Z3209 u118 118),(R (R Z6747 u64 64) u74 74),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z705,(R (R Z4338 u91 91) u109 109),Z705,Z705⟩,⟨Z1544,(R Z5066 u112 112),Z1544,Z1544⟩,⟨Z2576,Z6078,Z2576,Z2576⟩,⟨Z3472,(R Z7005 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z926,(R Z4630 u109 109),Z926,Z926⟩,⟨Z1761,(R Z5290 u109 109),Z1761,Z1761⟩,⟨(R u53 Z2762 53),Z6370,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3686,(R Z7262 u47 47),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38666 ok38666)
