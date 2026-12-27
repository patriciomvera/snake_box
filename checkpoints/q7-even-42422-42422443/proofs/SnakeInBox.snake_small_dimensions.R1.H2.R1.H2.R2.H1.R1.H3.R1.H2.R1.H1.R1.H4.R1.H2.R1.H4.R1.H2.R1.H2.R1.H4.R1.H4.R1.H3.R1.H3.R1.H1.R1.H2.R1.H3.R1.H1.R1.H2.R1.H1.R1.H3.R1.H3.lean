import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38115 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 999895885305741348) (lf 90117)) (node (lf 55528894341157) (lf 774706002561171486) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 9371909876321398472788) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 7969660050658608447502) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1384581) (lf 9060335621) (lf 8560172056890246201400) (lf 1384581)) (node (lf 1417261) (lf 1144008871808253996) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 1022405086275698708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718439) (lf 999907978457432078) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 442375) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788950) (lf 1044959919931719728) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056411) (lf 990900779605344276) (lf 2056411) (lf 2056411))) (node (node (lf 7969822190145161576596) (lf 95661135872028) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824107) (lf 1135033558256894006) (lf 12550824107) (lf 12550824107)) (node (lf 139103322218701) (lf 6051252709085342334988) (lf 139103322218701) (lf 139103322218701)) (node (lf 3490077) (lf 6789140497428692369440) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204357) (lf 3359067) (lf 6936768496512700645414) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 98966650126366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 14630551642) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 6125039686479826386958) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 918821194462494750) (lf 1044957171957956668) (lf 11476787339)) (node (lf 130304007577765) (lf 8265123224305089069100) (lf 130304007577765) (lf 130304007577765)) (node (lf 794701) (lf 1022424877619511318) (lf 794701) (lf 794701)) (node (lf 811091) (lf 6051252713483388846100) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 638981) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 8043699249423435006004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 124809065988158) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 999887088273063958) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537319477261) (lf 112155286749212) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107373) (lf 117660227125306) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479638) (lf 999889286625263628) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227943) (lf 6936768493214165762080) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3424615) (lf 828759092620623920) (lf 565253)) (node (lf 3825541159) (lf 117658348077086) (lf 3825541159) (lf 3825541159)) (node (lf 860233) (lf 9372081023002843512934) (lf 860233) (lf 860233)) (node (lf 1958091) (lf 999889286759481358) (lf 1958091) (lf 1958091))) (node (node (lf 918828891447050372) (lf 11543830572) (lf 122060556255302) (lf 918828891447050372)) (node (lf 26941189316623) (lf 837765192095285294) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 1022435873407041568) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 990882087907393556) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 14630821978) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 126455917625396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 127558584336488) (lf 119311441764553) (lf 119311441764553)) (node (lf 3449251) (lf 6789194535126662774806) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 981896874993221660) (lf 14966595743) (lf 14966595743)) (node (lf 69823216672815) (lf 9298122895628379537484) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 999900281741705228) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424565) (lf 7231970441589584003104) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204807) (lf 3187075) (lf 990899681972748336) (lf 204807)) (node (lf 15637815465) (lf 9297942734051098345516) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 1044959917515800588) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 8560081961807954444302) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206178758790) (lf 98961281417223) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071953480082866318) (lf 9298077843139431333934) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 134704738771141) (lf 1022420480646676518) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800679) (lf 7969822183543728963604) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 16912449541) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 117653516173366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1558312547387064394) (lf 6124985642184786214924) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211535) (lf 8560136009401529499670) (lf 3211535) (lf 3211535))) (node (node (lf 10805829785) (lf 14362001436) (lf 10805829785) (lf 10805829785)) (node (lf 4765294659) (lf 14362001486) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 990900779068473356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277117) (lf 7969885240535582031904) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3457357) (lf 990893084097576996) (lf 90119)) (node (lf 95119098552483) (lf 9371720695450234617886) (lf 95119098552483) (lf 95119098552483)) (node (lf 954873085387358340) (lf 14227898452) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274537) (lf 5903633721598635327502) (lf 7047274537) (lf 7047274537))) (node (node (lf 1646737) (lf 98965106622492) (lf 1044956072177893432) (lf 1646737)) (node (lf 33538393350157) (lf 9297996777246626889772) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097415308) (lf 1022418280415428628) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 893033) (lf 122060555796494) (lf 893033) (lf 893033))) (node (node (lf 1543675923) (lf 112159112151116) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 918833285130797108) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 1022425979412856888) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347516) (lf 122060555845652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698143883) (lf 98959670804508) (lf 14698143883) (lf 14698143883)) (node (lf 33539064504349) (lf 918836583800078394) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520908) (lf 6936696424625011425292) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3490079) (lf 990882088712699936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3490139) (lf 990893084231794726) (lf 1335431)) (node (lf 96218610196643) (lf 10603642910) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466154191170060422) (lf 9372081016405773746266) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 720654009865863182) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 10604306462) (lf 122059078811710) (lf 1155085)) (node (lf 103915460010125) (lf 11543543852) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 138003474464790) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 6936696429023057936404) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840614172431630340) (lf 138547525812302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 1008905279020580916) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1022435875822960708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783983) (lf 6936714444521079078934) (lf 17114783983) (lf 17114783983))) (node (node (lf 1279055281468375052) (lf 119852807667740) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685058221) (lf 12483067962) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621446814) (lf 747674508118507532) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3457325) (lf 7969786161343779700768) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3391851) (lf 846773491130138672) (lf 1613957)) (node (lf 7046766629) (lf 123155906297886) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1022399588180606988) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 6936723447322287325198) (lf 2056395) (lf 2056395))) (node (node (lf 43432789811215) (lf 95661135872005) (lf 1044957173837004888) (lf 43432789811215)) (node (lf 91277957880799342247591950) (lf 963865983540707374) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12544308436063486623812) (lf 1022408385884373028) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 747678906165018644) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 15033171973) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 9372080995515052818484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493385) (lf 6124958620587021942796) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 7305703369191469744150) (lf 3178761) (lf 3178761))) (node (node (lf 10671546511) (lf 116553870327836) (lf 10671546511) (lf 10671546511)) (node (lf 11732696719070832541742) (lf 1008918473428697164) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1859683) (lf 7969840193544191967244) (lf 1859683) (lf 1859683)) (node (lf 3211577) (lf 999902482107170848) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335889) (lf 3416479) (lf 999917876343930928) (lf 335889)) (node (lf 3154485291) (lf 810742496161595436) (lf 3154485291) (lf 3154485291)) (node (lf 981896882577490058) (lf 1022408384407977998) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 138554371571884) (lf 846754799432466446) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 3288473615) (lf 12080021509) (lf 3288473615) (lf 3288473615)) (node (lf 3288719405) (lf 11677581358) (lf 3288719405) (lf 3288719405)) (node (lf 121510330671253) (lf 124809335062566) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 846758097967349780) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 17046741118) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 14227767350) (lf 12416622761) (lf 12416622761)) (node (lf 14832853195) (lf 666609714825691148) (lf 14832853195) (lf 14832853195)) (node (lf 3178773) (lf 7969876227838769135638) (lf 3178773) (lf 3178773))) (node (node (lf 1008894837821472912) (lf 15033171996) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624729795) (lf 14630469710) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 8560262104693537964044) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277119) (lf 990910676015448096) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 990895283120865316) (lf 155659)) (node (lf 6641602578041397330052) (lf 7527055295275178770462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 119861129461846) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638249672) (lf 6936651389728249266190) (lf 15638249672) (lf 15638249672))) (node (node (lf 7379454317793767374980) (lf 123151744991239) (lf 122058407657532) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 981879282807193644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 43435743043599) (lf 1022435872601735188) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 6493929535256949604372) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 112159112331340) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1144013269854765108) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1044959920468590648) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549853) (lf 6125039690877872898070) (lf 16980549853) (lf 16980549853))) (node (node (lf 102265185779850) (lf 954862082686615580) (lf 102265185779850) (lf 102265185779850)) (node (lf 68723570860061) (lf 963872580610670650) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862875) (lf 990879888347234316) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 6789149504627947126816) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3408225) (lf 999902482509824038) (lf 1597579)) (node (lf 783718705347707014) (lf 9297996769550045495326) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 138553498501216) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 990879888481452046) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 810742499852582956) (lf 127558113624126) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 9372080991117006307372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 1022407286104293408) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 14228168788) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 117659824472116) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1022435875957178438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114833121) (lf 8560027923010472411158) (lf 17114833121) (lf 17114833121))) (node (node (lf 34636831121423) (lf 139646432886812) (lf 34636831121423) (lf 34636831121423)) (node (lf 1135011022429913260) (lf 9372080998813587701818) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556769312) (lf 7231916387398939181068) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440943) (lf 6936804522011184791584) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3408241) (lf 990895283926171696) (lf 319495)) (node (lf 11342766245) (lf 126454441230366) (lf 11342766245) (lf 11342766245)) (node (lf 1044953874296258756) (lf 1022413881831981068) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 893029) (lf 8560036925811680657422) (lf 893029) (lf 893029))) (node (node (lf 81605370723237347941498886) (lf 837765197128482862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510375) (lf 1144009971319881774) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311307530437) (lf 1022424878559035428) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852564565) (lf 792714902438805524) (lf 7852564565) (lf 7852564565))) (node (node (lf 963853893275631750) (lf 1135030259721961479) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 963872580610506806) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905638552) (lf 7305550241306580729868) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293449) (lf 6936804516513626652694) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 138546787237916) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 138552156323916) (lf 1548465) (lf 1548465)) (node (lf 1859779) (lf 882782497342472204) (lf 1859779) (lf 1859779)) (node (lf 3326265) (lf 972865486348337184) (lf 3326265) (lf 3326265)))) (node (node (node (lf 598057) (lf 3539325) (lf 846777889176649784) (lf 598057)) (node (lf 11611234467) (lf 98967589650476) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 124804099719182) (lf 121509793849541) (lf 121509793849541)) (node (lf 909391) (lf 120955809021966) (lf 909391) (lf 909391))) (node (node (lf 139277) (lf 102263507337270) (lf 139277) (lf 139277)) (node (lf 11215841098488869093392) (lf 9298113871936450363438) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8117540287063797563540) (lf 1022420481317765168) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781975) (lf 999902481301864468) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 10603446300) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399019) (lf 14362001462) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709890978005) (lf 8559955859918876213260) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293461) (lf 8560181045397803286550) (lf 3293461) (lf 3293461))) (node (node (lf 11476967587) (lf 139646433263644) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 15033172046) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 5534689832924518449166) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178821) (lf 1044956070567280672) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 8560262117887677497380) (lf 548883)) (node (lf 810742502202318980) (lf 9371729702649489375262) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217821732469624815622) (lf 138552827412566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541313192) (lf 990874390923231246) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1155211) (lf 1105948) (lf 999917877149237308) (lf 1155211)) (node (lf 95119232770189) (lf 116559775957036) (lf 95119232770189) (lf 95119232770189)) (node (lf 647245) (lf 1022405086409916438) (lf 647245) (lf 647245)) (node (lf 1007735) (lf 7969669061156398088212) (lf 1007735) (lf 1007735))) (node (node (lf 1466515) (lf 117656804573262) (lf 1466515) (lf 1466515)) (node (lf 33538930286629) (lf 8264979113515059462196) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 124809469460540) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980353213) (lf 720658407912374294) (lf 16980353213) (lf 16980353213))) (node (node (lf 119859250872458) (lf 12080021532) (lf 119859250872458) (lf 119859250872458)) (node (lf 68723570745373) (lf 1144016568389845050) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612375) (lf 6789140486433576091660) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227941) (lf 990883188224344096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 990910676418101286) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 9371864810638310735902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 598085) (lf 17046683748) (lf 598085) (lf 598085)) (node (lf 1941707) (lf 6789140487533087719438) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 94567060324396) (lf 8560181070686570725444) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 8264952088618760306734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 1022420480244023328) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 6493992585651732906004) (lf 2023603) (lf 2023603))) (node (node (lf 954862087250813060) (lf 1035945571099918422) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025301) (lf 9371927873127721943092) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 124809335472216) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17047716064) (lf 7305658333195195957270) (lf 17047716064) (lf 17047716064))) (node (node (lf 1288063580436160526) (lf 12482723868) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 34638576082975) (lf 13690847308) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101321433) (lf 8560081960708442816524) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 990893083829141536) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3391859) (lf 120958090723376) (lf 1368199)) (node (lf 11879653541) (lf 6641611587432091074604) (lf 11879653541) (lf 11879653541)) (node (lf 5302214723) (lf 1022425976460066828) (lf 5302214723) (lf 5302214723)) (node (lf 8389501029) (lf 7231916388498450808846) (lf 8389501029) (lf 8389501029))) (node (node (lf 6420178585566483398790) (lf 954858787440328750) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 918829986730311726) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 124809469263908) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 999895884231999508) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 819207) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 112155421147190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 8559928838321111941132) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8560117995003019984918) (lf 3244301) (lf 3244301))) (node (node (lf 10625473221738958618640) (lf 14227767324) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1515681) (lf 14227767374) (lf 1515681) (lf 1515681)) (node (lf 107598678076773038304280612) (lf 1044912086343729164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 7305793446681575456800) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384583) (lf 3441023) (lf 120958627594296) (lf 1384583)) (node (lf 12550791339) (lf 94563234922540) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 124809334865934) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 999906878945787918) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 116557158711350) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 123156980039726) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834291348) (lf 1022435874480783408) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007707) (lf 120956211675156) (lf 1007707) (lf 1007707))) (node (node (lf 14563877013) (lf 1008900880973791260) (lf 14563877013) (lf 14563877013)) (node (lf 11585104750433446281258) (lf 15033172022) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053766869) (lf 675616914080448524) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227927) (lf 1044956069896192022) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 1144052852273938460) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 16912449614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 6789068429939049660430) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293509) (lf 6789194542823244169252) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 8560081973902582349860) (lf 155653)) (node (lf 88253503491431971867082756) (lf 8264916051025648255006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 119860995244116) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 990873291411587086) (lf 1908841) (lf 1908841))) (node (node (lf 1646725) (lf 94566925828124) (lf 990910677626060856) (lf 1646725)) (node (lf 26941055131685) (lf 837764093925867564) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 1022407285298987028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 8560181040999756775438) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 954865384510095418) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 139649654702126) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713690646) (lf 1044931878828441648) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056379) (lf 8560181044298291658772) (lf 2056379) (lf 2056379))) (node (node (lf 12550660243) (lf 11677319196) (lf 12550660243) (lf 12550660243)) (node (lf 1126003273486450858) (lf 16912449590) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053717709) (lf 6125039685380314759180) (lf 139103053717709) (lf 139103053717709)) (node (lf 3522845) (lf 6936714450018637217824) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597573) (lf 3391835) (lf 990888686185218086) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 9297969747952281223198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 126458467762266) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 6493974567954688507918) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 86870478929950) (lf 972885277557686334) (lf 13624270987)) (node (lf 103915728511117) (lf 119858310889516) (lf 103915728511117) (lf 103915728511117)) (node (lf 794697) (lf 1022425977131155478) (lf 794697) (lf 794697)) (node (lf 811059) (lf 6125039689778361270292) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 1089614) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 8265060178308352278580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 15235514430) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884832141374) (lf 8560009908611962896406) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 33537050976269) (lf 5234933788) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 119859250413626) (lf 16980091067) (lf 16980091067)) (node (lf 1008928926708973726) (lf 8560027917512914272268) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260711) (lf 792721499508572192) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3457383) (lf 990893084902883376) (lf 1155205)) (node (lf 7046766631) (lf 119857371365406) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 139654889193596) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 8560027918612425900046) (lf 1958059) (lf 1958059))) (node (node (lf 918828891648401540) (lf 1135001673023848492) (lf 1044956073117417542) (lf 918828891648401540)) (node (lf 34637904994319) (lf 918829986595913774) (lf 34637904994319) (lf 34637904994319)) (node (lf 8043744303020015894674) (lf 124809335013408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 8560027921910960783380) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 14630838362) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 9371981916323250487348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 127558584352872) (lf 119311441764505) (lf 119311441764505)) (node (lf 3482023) (lf 6936768487716607623190) (lf 3482023) (lf 3482023))) (node (node (lf 88521357582479) (lf 13690830876) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672799) (lf 119860458373196) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101304993) (lf 8560117989505461846028) (lf 15101304993) (lf 15101304993)) (node (lf 3408183) (lf 7305757417884556427296) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335879) (lf 3219847) (lf 8560172052492199690288) (lf 335879)) (node (lf 15637881001) (lf 9371729710346070769708) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1022398488803180558) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 828740400922951694) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 954862085975212084) (lf 1187857) (lf 1187857)) (node (lf 1071953480082833550) (lf 981880382318821422) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311307415701) (lf 1022424878693253158) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 990893083023835156) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 16912523388) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 119852807864374) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350227) (lf 6493920523659648335884) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244303) (lf 120956345892886) (lf 3244303) (lf 3244303))) (node (node (lf 10805829777) (lf 1144031961552699420) (lf 10805829777) (lf 10805829777)) (node (lf 13356277955) (lf 1135024762163740750) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 8560181039900245147660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309885) (lf 990900780410650656) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155655) (lf 3457359) (lf 8560118002699601379364) (lf 155655)) (node (lf 99517145063587) (lf 6641611579735509680158) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 126458065109076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258185) (lf 6124994650483552600078) (lf 7047258185) (lf 7047258185))) (node (node (lf 1384601) (lf 8925921308) (lf 1044957171689521208) (lf 1384601)) (node (lf 33538124849165) (lf 9371783753541599313964) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214727) (lf 1022420479438716948) (lf 5302214727) (lf 5302214727)) (node (lf 892977) (lf 1044956069359321102) (lf 892977) (lf 892977))) (node (node (lf 10134659219) (lf 112159246368844) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 963869282075590708) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1022435875017654328) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756220) (lf 1044956069761974292) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14698373279) (lf 837768490630152220) (lf 14698373279) (lf 14698373279)) (node (lf 68723570860085) (lf 8265060181606887161914) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763703500) (lf 720652910354235404) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3522847) (lf 999889287967440928) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3539291) (lf 8560118003799113007142) (lf 1597575)) (node (lf 127004935774371) (lf 1144001175226859550) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575462789254) (lf 15033204832) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811083) (lf 7231844330904412749838) (lf 811083) (lf 811083))) (node (node (lf 24740957921293) (lf 1134993975837704199) (lf 120960775290942) (lf 24740957921293)) (node (lf 130304812884133) (lf 126455380754476) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 124809469149206) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 720657308400746516) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840616371656237060) (lf 139647037456462) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996995749) (lf 12080234548) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571222) (lf 124809335308356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783967) (lf 738672806421889046) (lf 17114783967) (lf 17114783967))) (node (node (lf 1302559) (lf 123151745204252) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 126456320278586) (lf 16980091061) (lf 16980091061)) (node (lf 1144036915530088606) (lf 6789194529629104635916) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3522861) (lf 990888685782564896) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3457387) (lf 7231970450385677025328) (lf 1105927)) (node (lf 3825606697) (lf 9298167906335885885470) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1022405085738827788) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7305658328797149446158) (lf 1663147) (lf 1663147))) (node (node (lf 43433863667727) (lf 95666437537838) (lf 127558248792168) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 95664222945326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 1022413883442593828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566565) (lf 8560036929110215540756) (lf 8389566565) (lf 8389566565))) (node (node (lf 118208171532435) (lf 15033475168) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 918836583665713206) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622493337) (lf 6493893502061884063756) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211529) (lf 7969786155846221561878) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 117653516173340) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719070832476190) (lf 123158993305676) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 827491) (lf 990895281510252556) (lf 827491) (lf 827491)) (node (lf 3227961) (lf 8560136014899087638560) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598033) (lf 3441021) (lf 122060556075056) (lf 598033)) (node (lf 3959791659) (lf 7896017206044386557996) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 1022413881966198798) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 990895281644470286) (lf 1957999) (lf 1957999))) (node (node (lf 139279) (lf 12080685108) (lf 139279) (lf 139279)) (node (lf 3288719401) (lf 1135002771931119662) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206549) (lf 124809469280294) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 7231970434992514236436) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 17046683655) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 1135023662652096566) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 7231790286609372577804) (lf 14967070931) (lf 14967070931)) (node (lf 3195157) (lf 990899680227917846) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 1135030259721961500) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1135026961187029070) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 122060555780108) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 999917875270189088) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 999902482375606308) (lf 286731)) (node (lf 774711505958748292) (lf 8264925058224903012382) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687948871) (lf 123159664394326) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638249640) (lf 675618013592076302) (lf 15638249640) (lf 15638249640))) (node (node (lf 1138699) (lf 229381) (lf 1044938474622795836) (lf 1138699)) (node (lf 97318390292645) (lf 11543363628) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920480632667160590) (lf 124809334915092) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958563) (lf 6789077440436839301140) (lf 958563) (lf 958563))) (node (node (lf 1237139) (lf 13690830853) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 837768491972378676) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 1022424880169648188) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549821) (lf 6493974572352735019030) (lf 16980549821) (lf 16980549821))) (node (node (lf 119857371824266) (lf 1008905279020367900) (lf 119857371824266) (lf 119857371824266)) (node (lf 33538661785629) (lf 1008908577555464250) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195679) (lf 999887087601975308) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 6936723457217891975200) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3490145) (lf 8560136018197622521894) (lf 1335443)) (node (lf 8486285992611741450374) (lf 9371783745845017919518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 598087) (lf 139653010145376) (lf 598087) (lf 598087)) (node (lf 1958125) (lf 999887087736193038) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 94566925910060) (lf 127558247841854) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 810743594062610478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 1022408385615937568) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 990879888884105236) (lf 2056439) (lf 2056439))) (node (node (lf 954846693886673028) (lf 14227767303) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447573) (lf 9298122882434240004148) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 124809335324742) (lf 1777753) (lf 1777753)) (node (lf 2089213) (lf 6494001593950499291158) (lf 2089213) (lf 2089213))) (node (node (lf 34636696838159) (lf 918836583665713180) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148527) (lf 981896874993238092) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212121) (lf 7969786150348663422988) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457327) (lf 828750296527601696) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3457393) (lf 999902483180912688) (lf 581639)) (node (lf 11879653543) (lf 138549069316126) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1022418279878557708) (lf 1663051) (lf 1663051)) (node (lf 1024109) (lf 6789194530728616263694) (lf 1024109) (lf 1024109))) (node (node (lf 81605370723245044590043142) (lf 837765192095219719) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 102266258800686) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311307530389) (lf 1022425978070679588) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852564533) (lf 7231916391796985692180) (lf 7852564533) (lf 7852564533))) (node (node (lf 963857191877664902) (lf 1144037459715145824) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855654) (lf 12482723894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 977398781112287384) (lf 7969633027961332547596) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326217) (lf 828744798969462806) (lf 3326217) (lf 3326217))) (node (node (lf 18144022470681) (lf 139646433083420) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548449) (lf 139651667968076) (lf 1548449) (lf 1548449)) (node (lf 1859747) (lf 972854491232059404) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 120957016981536) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 990895284463042616) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 9297969755648862617644) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1022424877082640398) (lf 112713566560397) (lf 112713566560397)) (node (lf 909359) (lf 122055320649742) (lf 909359) (lf 909359))) (node (node (lf 3288604689) (lf 112159112134710) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 117659421818926) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 1130506872374657072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139654554501334) (lf 8560136008302017871892) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14563877015) (lf 1144001175226662940) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 14630469686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977997) (lf 5903633720499123699724) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326229) (lf 990910675344359446) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 15435874332) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 819278) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 5903624714399380570126) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195205) (lf 1044957170078908448) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 1044956070835716132) (lf 548899)) (node (lf 1368103) (lf 810734797969588254) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 139652339056726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638003880) (lf 999881590177972238) (lf 15638003880) (lf 15638003880))) (node (node (lf 11476770955) (lf 774706000279355399) (lf 8560262131081817030716) (lf 11476770955)) (node (lf 103915460059277) (lf 963864884968865836) (lf 103915460059277) (lf 103915460059277)) (node (lf 647241) (lf 1022408384944848918) (lf 647241) (lf 647241)) (node (lf 974947) (lf 990874391325884436) (lf 974947) (lf 974947))) (node (node (lf 1728659) (lf 123154362794062) (lf 1728659) (lf 1728659)) (node (lf 33538930286613) (lf 102266661453876) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 1044959920737026108) (lf 122609976631447) (lf 122609976631447)) (node (lf 9335178535360133824700) (lf 7231844335302459260950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 981886983952547978) (lf 1135006070465789980) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 11658617006051033448476) (lf 954865382295502906) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 122610245099679) (lf 6936714439023520940044) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260709) (lf 999890387479085088) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3457381) (lf 122060555993126) (lf 106501)) (node (lf 1384489) (lf 10603839518) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1144052852273938532) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 738668408375377934) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 954857687928700972) (lf 8560262135479863541828) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 98967723868206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 124805307678752) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 6789140490831622602772) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 14362001413) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438467608) (lf 124809469689944) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 7969741119849947774998) (lf 3162371) (lf 3162371))) (node (node (lf 1288063580368977934) (lf 1135009369000722460) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 69823216705583) (lf 1144026463994495052) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 6936804511016068513804) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260721) (lf 999900283083882528) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3424627) (lf 122057602351152) (lf 1630343)) (node (lf 12416524453) (lf 783720896786710572) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1022435872064864268) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 7305703364793423233038) (lf 7315693613) (lf 7315693613))) (node (node (lf 711647915559436422) (lf 11678031918) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 792729753094504590) (lf 8043699246124900122670) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 121510599237829) (lf 1044959919126413348) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443416757) (lf 8560081965106489327636) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214797335) (lf 15435874309) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 981896874993221686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558312547387064394) (lf 5534689831825006821388) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260685) (lf 846759197478977558) (lf 3260685) (lf 3260685))) (node (node (lf 87046200935750735069642768) (lf 1135023662652096540) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1450145) (lf 1144030862041055310) (lf 1450145) (lf 1450145)) (node (lf 107598678076771388835266596) (lf 7969876222341210996748) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 7969876233336327274528) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646727) (lf 3473791) (lf 122058139222072) (lf 1646727)) (node (lf 11745452171) (lf 963864884029079596) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 124809469083662) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 8560172033800502018062) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 119855693643830) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 9298167915131978907694) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 124809335144496) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 122055723302932) (lf 1007675) (lf 1007675))) (node (node (lf 12416458905) (lf 11543085084) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957909034) (lf 1135030259721961526) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103053766861) (lf 990874390789013516) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277079) (lf 1044957169407819798) (lf 3277079) (lf 3277079))) (node (node (lf 8338730055520019054755) (lf 6641602572536254922782) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 17046683726) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 6936642382528994508814) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 6936768495413189017636) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 6936804524210208047140) (lf 286725)) (node (lf 88255274378863047984037892) (lf 94568603549726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 9371927890719907987540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274597) (lf 999880490666328078) (lf 7047274597) (lf 7047274597))) (node (node (lf 1253521) (lf 98964972404764) (lf 999917876880801848) (lf 1253521)) (node (lf 33538393350181) (lf 8264979109117012951084) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472097464460) (lf 1022408384810631188) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 990910674807488526) (lf 17114718383) (lf 17114718383))) (node (node (lf 792721505079378060) (lf 12483338298) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959873587) (lf 9372080992216517935150) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 1022420481854636088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072701) (lf 990910675210141716) (lf 2072701) (lf 2072701))) (node (node (lf 14698143891) (lf 1135002771930857500) (lf 14698143891) (lf 14698143891)) (node (lf 1548349) (lf 17046683702) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329612) (lf 6493974566855176880140) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3359007) (lf 738678303980027936) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138823) (lf 3440987) (lf 8560081975002093977638) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 837756396002263070) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 138553095848026) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909411) (lf 6789122473134578204686) (lf 909411) (lf 909411))) (node (node (lf 1400971) (lf 86868129726471) (lf 122058944577598) (lf 1400971)) (node (lf 130304812916909) (lf 123156845821996) (lf 130304812916909) (lf 130304812916909)) (node (lf 794641) (lf 1022435872735952918) (lf 794641) (lf 794641)) (node (lf 679987) (lf 6493974571253223391252) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 638983) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025196665124454420) (lf 112162266251316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 127558583386174) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884832075838) (lf 6125057705276382412822) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1279055281669775380) (lf 116553870131228) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 139100906021045) (lf 123157785346106) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194654) (lf 6789149493632830849036) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3309863) (lf 7231916398394055458848) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3342697) (lf 999900284157624368) (lf 1220741)) (node (lf 3288670245) (lf 9371927861033094037534) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 1022395190134030348) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 6494001589552452780046) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 1135001673158066220) (lf 122060556402776) (lf 1171471)) (node (lf 34637770711055) (lf 95662746550318) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 124809469231136) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 6494001592850987663380) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 123152013983751) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002839869819446395028) (lf 138550545711156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 5460875833932270125068) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 792716001950433302) (lf 3514795) (lf 3514795))) (node (node (lf 122606352326807) (lf 1135019264605519900) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216607263) (lf 9298140910026889052236) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101272225) (lf 846753699920838668) (lf 15101272225) (lf 15101272225)) (node (lf 3424567) (lf 7969840204539308245024) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598023) (lf 3375485) (lf 990900781484392496) (lf 598023)) (node (lf 8560118009301034123428) (lf 6862999537914772619308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504387) (lf 1022405085873045518) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 999900281875922958) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 1008905279020367879) (lf 1140973581) (lf 1140973581)) (node (lf 1071952929991475342) (lf 1008901980485697582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771093) (lf 1022425978204897318) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800631) (lf 999900282278576148) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 16912449543) (lf 5972893717) (lf 5972893717)) (node (lf 1405154423445192728) (lf 639030) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967087323) (lf 6789068428839538032652) (lf 14967087323) (lf 14967087323)) (node (lf 3260687) (lf 122055857520662) (lf 3260687) (lf 3260687))) (node (node (lf 15100813471) (lf 14630469660) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 1144031961552699470) (lf 13624713411) (lf 13624713411)) (node (lf 108202919607636519910162470) (lf 990910674673270796) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3162431) (lf 999907979665391648) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 846766894060372004) (lf 286727)) (node (lf 99517413499043) (lf 783713200205316126) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284611965060) (lf 138552693194836) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258153) (lf 6493929531958414721038) (lf 7047258153) (lf 7047258153))) (node (node (lf 1646745) (lf 9060335644) (lf 882808885621538876) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 112161729380396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214671) (lf 1022424877485293588) (lf 5302214671) (lf 5302214671)) (node (lf 860209) (lf 1044957168870948878) (lf 860209) (lf 860209))) (node (node (lf 1220755) (lf 963882479503720524) (lf 1220755) (lf 1220755)) (node (lf 12148170915) (lf 12080037940) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 124809335210040) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436586065690684) (lf 1044957169273602068) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14698373267) (lf 918833285130780700) (lf 14698373267) (lf 14698373267)) (node (lf 33539064438813) (lf 112162668904506) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232471756) (lf 7231844329804901122060) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178785) (lf 8560027928508030550048) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3318163) (lf 846767993571999782) (lf 1204363)) (node (lf 127005338443943) (lf 7527109338470707314718) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 126458870415456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 7305631307199385174030) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 1144001175226662919) (lf 122060286918718) (lf 42333143965709)) (node (lf 130303739076749) (lf 138550008840236) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 138003608682518) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 7231844334202947633172) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 116557158842452) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 1135006070466002996) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 124809469526084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114718431) (lf 990882088041611286) (lf 17114718431) (lf 17114718431))) (node (node (lf 18144022421519) (lf 442396) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091053) (lf 138550948364346) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 6936768482219049484300) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 999895885037305888) (lf 3359023) (lf 3359023)))) (node (node (node (lf 122887) (lf 3285391) (lf 7305757426680649449520) (lf 122887)) (node (lf 7046832169) (lf 10604019742) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1022407284762116108) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 7969741115451901263886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81604190059559036492267526) (lf 95661135872007) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 11677384750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308434414017740820) (lf 1022418281489170468) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566549) (lf 6789194534027151147028) (lf 8389566549) (lf 8389566549))) (node (node (lf 711652314142883974) (lf 15033171975) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638441930775) (lf 102259816349750) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905638600) (lf 6789041407241773760524) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227913) (lf 990888685111476246) (lf 3227913) (lf 3227913))) (node (node (lf 14966579343) (lf 6711525404) (lf 14966579343) (lf 14966579343)) (node (lf 12685090977) (lf 13691027532) (lf 12685090977) (lf 12685090977)) (node (lf 843875) (lf 999902480764993548) (lf 843875) (lf 843875)) (node (lf 3277113) (lf 882793492458749984) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335897) (lf 3473789) (lf 1044956071641022512) (lf 335897)) (node (lf 3959808043) (lf 8043591158634331406380) (lf 3959808043) (lf 3959808043)) (node (lf 5167947789) (lf 1022418280012775438) (lf 5167947789) (lf 5167947789)) (node (lf 909415) (lf 999902480899211278) (lf 909415) (lf 909415))) (node (node (lf 2214731789) (lf 12080021511) (lf 2214731789) (lf 2214731789)) (node (lf 3288719377) (lf 1144009971320078382) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 1044959919260631078) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 7969840197942238478356) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 1144052852877934716) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 981902372551442486) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967070923) (lf 990873291277369356) (lf 14967070923) (lf 14967070923)) (node (lf 3227925) (lf 990900779739562006) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 126450683117596) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1144034160575987790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 1044956069225103372) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 8560262115688654241824) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 8560136017098110894116) (lf 548875)) (node (lf 810740302977712260) (lf 95668115193886) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98530627489893313900199942) (lf 14362116182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541313192) (lf 7305586271203111387150) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1006739467) (lf 1089564) (lf 8560181066288524214332) (lf 1006739467)) (node (lf 97318390292621) (lf 1135001672419491884) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231113) (lf 124809469132820) (lf 5302231113) (lf 5302231113)) (node (lf 958547) (lf 6936651393026784149524) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 13691297868) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 7822257255745224917044) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 1022435875286089788) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980484317) (lf 6789122477532624715798) (lf 16980484317) (lf 16980484317))) (node (node (lf 119859250970770) (lf 98962757812252) (lf 119859250970770) (lf 119859250970770)) (node (lf 68723570810925) (lf 12482887738) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 8560009903114404757516) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178789) (lf 747685503234785312) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3514795) (lf 120957419634726) (lf 1597587)) (node (lf 1035920284480454790) (lf 918821190637289502) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 15435874404) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 8560009904213916385294) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 837764097751072812) (lf 990900782826569796) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 6862999539014284247086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 1022413883174158368) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 999887088138846228) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 14228185172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 8265123228703135580212) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 124809469542470) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089185) (lf 6936723451720333836310) (lf 2089185) (lf 2089185))) (node (node (lf 1288047087694561294) (lf 981886979388424220) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 34638576148511) (lf 112156897558604) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321437) (lf 990888684440387596) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 7231952427191074488352) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1171591) (lf 3482023) (lf 8560136023695180660784) (lf 1171591)) (node (lf 12416524455) (lf 139648580960286) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1022420478901846028) (lf 5302231115) (lf 5302231115)) (node (lf 893005) (lf 6936768483318561112078) (lf 893005) (lf 893005))) (node (node (lf 96216999387275) (lf 918829990421299246) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 9297996778346138517550) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785989) (lf 1022435873675477028) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852433461) (lf 7969786154746709934100) (lf 7852433461) (lf 7852433461))) (node (node (lf 963857191810515078) (lf 819205) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407855638) (lf 1135009369000722486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 990869992742436876) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178765) (lf 990893083158052886) (lf 3178765) (lf 3178765))) (node (node (lf 53328528793629) (lf 116554944118812) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416589985) (lf 9372081008709192351820) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 120955674804236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 122056528609312) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187975) (lf 3383707) (lf 999902483717783608) (lf 1187975)) (node (lf 11611234443) (lf 9371756731943835041836) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 1022425976594284558) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 1044913185855356942) (lf 8523735143) (lf 8523735143))) (node (node (lf 270353) (lf 8926117942) (lf 270353) (lf 270353)) (node (lf 11879702697) (lf 8265123225404600696878) (lf 11879702697) (lf 11879702697)) (node (lf 9002984002601856041108) (lf 1022424879364341808) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024123) (lf 882786895388983316) (lf 1024123) (lf 1024123))) (node (node (lf 10805780629) (lf 810742494416699420) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751533025091634) (lf 1135026961187029046) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218715) (lf 6124994649384040972300) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162391) (lf 999917874599100438) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 16912449564) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 15435874382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 6124985643284297842702) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 6936723459416915230756) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293529) (lf 1044957170347343908) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 6862999530218191224862) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497987) (lf 1008926170010091610) (lf 118210990497987) (lf 118210990497987)) (node (lf 909421) (lf 8559964868217642598414) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 810734797835190279) (lf 122060556173372) (lf 13624254603)) (node (lf 103915728511141) (lf 117659287601196) (lf 103915728511141) (lf 103915728511141)) (node (lf 794703) (lf 1022418280549646358) (lf 794703) (lf 794703)) (node (lf 974931) (lf 999881590580625428) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 6711525383) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 9297996781644673400884) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 124807723647038) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 7969714098252183502870) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 1144013269854748700) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900734476825231388) (lf 116560715481146) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 140202699612319) (lf 7231862344203410636812) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309861) (lf 8560036935707285307424) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3359079) (lf 1044956070969933862) (lf 172037)) (node (lf 2751782949) (lf 1144001175227056158) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 138553901154406) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 7231862345302922264590) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 1008900880973791239) (lf 1044956072983199812) (lf 774698310208405636)) (node (lf 1433647) (lf 9297969756748374245422) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1022424878290599968) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 6936714443421567451156) (lf 2056403) (lf 2056403))) (node (node (lf 47832447049751) (lf 14362386518) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 9298167918430513791028) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210304249880) (lf 1044959922616074328) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227907) (lf 990883187553255446) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 1144016568389681180) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705567) (lf 116561923440716) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321377) (lf 7969822179145682452492) (lf 15101321377) (lf 15101321377)) (node (lf 3309873) (lf 8560118000500578123808) (lf 3309873) (lf 3309873)))) (node (node (node (lf 57349) (lf 3252619) (lf 1044931877553029168) (lf 57349)) (node (lf 15637749925) (lf 6862972516317008347180) (lf 15637749925) (lf 15637749925)) (node (lf 5302214667) (lf 124809334849548) (lf 5302214667) (lf 5302214667)) (node (lf 8389501005) (lf 990888684574605326) (lf 8389501005) (lf 8389501005))) (node (node (lf 783705509597364358) (lf 1144009971319816199) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071953480082866342) (lf 8265060175009817395246) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 134705007239381) (lf 1022413883576811558) (lf 134705007239381) (lf 134705007239381)) (node (lf 138554908508340) (lf 6936804515414115024916) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 3825410071) (lf 15436128358) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 13690830902) (lf 1515577) (lf 1515577)) (node (lf 190223699632210) (lf 5903624713299868942348) (lf 190223699632210) (lf 190223699632210)) (node (lf 3293453) (lf 990895282181341206) (lf 3293453) (lf 3293453))) (node (node (lf 10625756950164884619280) (lf 1144030862041055260) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103366442483872) (lf 117654455763022) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 990899680899006496) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1044936275599540280) (lf 1187973)) (node (lf 12550758563) (lf 11543167020) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 1044959917650018318) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 7969885230639977381902) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 8926298166) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 11677761582) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 138003474677808) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 1044916484390240276) (lf 2072827) (lf 2072827))) (node (node (lf 14563942553) (lf 1135001672419213340) (lf 14563942553) (lf 14563942553)) (node (lf 12685107379) (lf 819254) (lf 12685107379) (lf 12685107379)) (node (lf 123709890928845) (lf 999881590043754508) (lf 123709890928845) (lf 123709890928845)) (node (lf 3293463) (lf 6125057710773940551712) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 6862963501421172195358) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 1144052852273938510) (lf 112713432342723) (lf 112713432342723)) (node (lf 8781695141208057757862) (lf 666610814337318926) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 7969786163542802956324) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 7231952429390097743908) (lf 548869)) (node (lf 88255274414894044227608580) (lf 9297933719155262193694) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 918844288368394372) (lf 123159530176596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 8559955861018387841038) (lf 7047274569) (lf 7047274569))) (node (node (lf 1384593) (lf 98959536390151) (lf 122060556140600) (lf 1384593)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1022413882368851988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630382) (lf 999917874062229518) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 1135009369739460666) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 837768490630168628) (lf 3959840803) (lf 3959840803)) (node (lf 122610110882003) (lf 1022424879901212728) (lf 122610110882003) (lf 122610110882003)) (node (lf 1711436586065756268) (lf 999917874464882708) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550660235) (lf 1144009971319816220) (lf 12550660235) (lf 12550660235)) (node (lf 33539064504365) (lf 1144052852273938486) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520916) (lf 6789122472035066576908) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3408159) (lf 7969732118148251156512) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204359) (lf 3473755) (lf 6936804525309719674918) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 918821190502891550) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035937878814244998) (lf 139652607492186) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909387) (lf 6936696425724523053070) (lf 909387) (lf 909387))) (node (node (lf 1663115) (lf 1035914782559158279) (lf 120959567183934) (lf 1663115)) (node (lf 130304007577741) (lf 9298167914032467279916) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644405983100600336) (lf 124809334931478) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 111830139851395718072385586) (lf 6789122476433113088020) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980732527781374738436) (lf 1105998) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740197) (lf 981883680853704756) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 1022425980218163268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544902529086) (lf 6789140491931134230550) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279055281669775372) (lf 117653515976732) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 139100906021037) (lf 9298167921729048674362) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144037465621479582) (lf 6936723446222775697420) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440941) (lf 7305703374689027883040) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3359083) (lf 8560118009296671146032) (lf 1351813)) (node (lf 3825541157) (lf 1008893184661258270) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1022398488668962828) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 6789149494732342476814) (lf 1859755) (lf 1859755))) (node (node (lf 25840603766799) (lf 810743599364210734) (lf 1044956074325377112) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 954858784151748654) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 1044959918857977888) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 6936723450620822208532) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 1035951066443415559) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 139650057355316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 5903597691702104670220) (lf 123709622509721) (lf 123709622509721)) (node (lf 3383707) (lf 7231916392896497319958) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326799) (lf 1144026463994478620) (lf 122606352326799) (lf 122606352326799)) (node (lf 11732412989545260630046) (lf 9371927886321861476428) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1013431976714764448) (lf 7231970430594467725324) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178809) (lf 990895282852429856) (lf 3178809) (lf 3178809)))) (node (node (node (lf 204817) (lf 3391869) (lf 990910677089189936) (lf 204817)) (node (lf 1400875) (lf 7527082324569524437036) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1022407284896333838) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 8560117990604973473806) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 98962757812231) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 1035923578652573742) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 1022435873809694758) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798679) (lf 8560117993903508357140) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 17046683653) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 138546787237942) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832853203) (lf 6936642381429482881036) (lf 14832853203) (lf 14832853203)) (node (lf 3293455) (lf 1044917583901868054) (lf 3293455) (lf 3293455))) (node (node (lf 15100813457) (lf 1144034160575987740) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 119853479051342) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 999917873928011788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244351) (lf 8560181050895361425440) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548871) (lf 3342673) (lf 7969840206738331500580) (lf 548871)) (node (lf 99517413531813) (lf 6862972508620426952734) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 6789077437138304417806) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646761) (lf 116557158711324) (lf 120958896029756) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 9298077842039919706156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302181903) (lf 1022425976996937748) (lf 5302181903) (lf 5302181903)) (node (lf 1657385143260479536) (lf 5903633724897170210836) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12013707411) (lf 981896877879017548) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1135006070465806388) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 124809469427768) (lf 135804653084887) (lf 135804653084887)) (node (lf 14020088513050675347516) (lf 6051252714582900473878) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698373259) (lf 98961281417244) (lf 14698373259) (lf 14698373259)) (node (lf 68723570860077) (lf 9371864826031473524794) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 7969714092754625363980) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 6494001599448057430048) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3375457) (lf 990895283255083046) (lf 1335435)) (node (lf 127005338427555) (lf 102265185058846) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 9371981940512506298464) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 7969714093854136991758) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 783720902088310828) (lf 14899970110) (lf 42334217805837)) (node (lf 130304812884109) (lf 139649520484396) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 1044959918186889238) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7305631310497920057364) (lf 2007251) (lf 2007251))) (node (node (lf 117110136316053) (lf 14227767301) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 116560312827956) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 1044959921273897028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443678942) (lf 999889287296352278) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 34636831121431) (lf 138546787041308) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100905971885) (lf 139650460008506) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288929) (lf 792710504392294412) (lf 6510288929) (lf 6510288929)) (node (lf 3408175) (lf 8560081971703559094304) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3375473) (lf 7969840213335401267248) (lf 188423)) (node (lf 7046897705) (lf 1144001175227236382) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 1022408384273760268) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 990883187016384526) (lf 1941613) (lf 1941613))) (node (node (lf 81605370651179753903570950) (lf 95666571755566) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 1135002771930923054) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510599237843) (lf 1022420480512458788) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389566517) (lf 6936768486617095995412) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 15033491552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 954865381221548086) (lf 31339772698647) (lf 31339772698647)) (node (lf 8265118743802991411352) (lf 639588117061419020) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260681) (lf 999895884366217238) (lf 3260681) (lf 3260681))) (node (node (lf 999887088878010510) (lf 639004) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1548473) (lf 126457528238156) (lf 1548473) (lf 1548473)) (node (lf 1892579) (lf 8560136003903971360780) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 891800691847708704) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3506557) (lf 1044957171152650288) (lf 598041)) (node (lf 11745468587) (lf 8264952087519248678956) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 1022420479036063758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1040495) (lf 8560136005003482988558) (lf 1040495) (lf 1040495))) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 3288703017) (lf 116559910174766) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406084) (lf 1022418282294476848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783959) (lf 990895282047123476) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 86865042718748) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1035945568885194806) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 999880490532110348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 999907978994302998) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 819228) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 123152013983822) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 1044957168736731148) (lf 135805324288167) (lf 135805324288167)) (node (lf 3547567) (lf 122060555943968) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3211609) (lf 122056797044772) (lf 286739)) (node (lf 810742502000967812) (lf 9297942726354516951070) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541313192) (lf 7969669057857863204878) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9597722763) (lf 229383) (lf 990910677894496316) (lf 9597722763)) (node (lf 103915460059301) (lf 1144008871808450604) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510207053) (lf 1044959918052671508) (lf 6510207053) (lf 6510207053)) (node (lf 958515) (lf 675621312126959636) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 1135019265209892940) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8043618184630142189620) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 124809335242812) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980484285) (lf 6936696430122569564182) (lf 16980484285) (lf 16980484285))) (node (node (lf 119859250970762) (lf 1035926877187244060) (lf 119859250970762) (lf 119859250970762)) (node (lf 68723570810909) (lf 1135009369000886330) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162911) (lf 6493992581253686394892) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195173) (lf 7969741125347505913888) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3375461) (lf 122056931262502) (lf 1597603)) (node (lf 1035923583082487942) (lf 112160789856286) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 16912449636) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 6125057700878335901710) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 94563234840583) (lf 999907982081310788) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 810743595673223214) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1022418281220735008) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 8560009907512451268628) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 1008923973335646294) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702591025317) (lf 119858847760436) (lf 134702591025317) (lf 134702591025317)) (node (lf 103971162662587912732344344) (lf 1044959921408114758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072801) (lf 7231871356900223533078) (lf 2072801) (lf 2072801))) (node (node (lf 1288063580436160534) (lf 1008908577555300380) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 69823216705591) (lf 1035940071326990412) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 999895883695128588) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211569) (lf 7969822190140798730272) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3359091) (lf 972874282441359408) (lf 1237127)) (node (lf 15637749927) (lf 9372080983420424912926) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 1022424876948422668) (lf 6107537483) (lf 6107537483)) (node (lf 892973) (lf 792711603903922190) (lf 892973) (lf 892973))) (node (node (lf 96217938927759) (lf 95666571952174) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 9371783754641110941742) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785941) (lf 124809335046180) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 990888684977258516) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 1089636) (lf 1253401) (lf 1253401)) (node (lf 93696104703966975552176150) (lf 1144016568389681206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008925627771322520) (lf 999877191997177868) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195149) (lf 999900282412793878) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 1035944469373550620) (lf 53328528777241) (lf 53328528777241)) (node (lf 1515697) (lf 981901273039798350) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280644) (lf 122055186432012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 1044923081460006944) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253511) (lf 3408255) (lf 8560136028093227171896) (lf 1253511)) (node (lf 11745452195) (lf 837764092583657516) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629957) (lf 1022435872199081998) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927759) (lf 7305793436785970806798) (lf 7449927759) (lf 7449927759))) (node (node (lf 401425) (lf 9060335670) (lf 401425) (lf 401425)) (node (lf 11879702673) (lf 119858445107246) (lf 11879702673) (lf 11879702673)) (node (lf 9003002017000365523092) (lf 1022425978875985968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 972858889278570516) (lf 1040507) (lf 1040507))) (node (node (lf 12416393365) (lf 837764092583575580) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751533025091626) (lf 1035951066443415606) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 121510733455565) (lf 6493929530858903093260) (lf 121510733455565) (lf 121510733455565)) (node (lf 3211543) (lf 122060555862038) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 17046683676) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1144040757645852750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 6493920524759159963662) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260741) (lf 8560036937906308562980) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 6789194543922755797030) (lf 1138821)) (node (lf 56628540203047) (lf 8264952079822667284510) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007083520195) (lf 123159932829786) (lf 127007083520195) (lf 127007083520195)) (node (lf 893027) (lf 6051252710184853962766) (lf 893027) (lf 893027))) (node (node (lf 1171595) (lf 86870344515614) (lf 1044956072446328892) (lf 1171595)) (node (lf 97318390243469) (lf 9298122878036193493036) (lf 97318390243469) (lf 97318390243469)) (node (lf 630857) (lf 1022420479572934678) (lf 630857) (lf 630857)) (node (lf 974899) (lf 8559964871516177481748) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 9060515918) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 9371783757939645825076) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068487) (lf 124807857881150) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884832141422) (lf 990879889018322966) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537319477269) (lf 102258474139676) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107381) (lf 8043744288718243676218) (lf 12685107381) (lf 12685107381)) (node (lf 140202699579551) (lf 7969732107153134878732) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162407) (lf 6789194540624220913696) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3408231) (lf 6936804530807277813808) (lf 303109)) (node (lf 3288670247) (lf 116558836432926) (lf 3288670247) (lf 3288670247)) (node (lf 729161) (lf 139653412798566) (lf 729161) (lf 729161)) (node (lf 2056431) (lf 7305649321597894688782) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 11543814188) (lf 999917877820325958) (lf 918813498284261508)) (node (lf 34637904994343) (lf 9371756733043346669614) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 1022425977802244128) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 7231862348601457147924) (lf 2056371) (lf 2056371))) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6936804533563976614036) (lf 12080414772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 15235530972) (lf 123709622509781) (lf 123709622509781)) (node (lf 3416479) (lf 999890386807996438) (lf 3416479) (lf 3416479))) (node (node (lf 10805829775) (lf 112155421147164) (lf 10805829775) (lf 10805829775)) (node (lf 34638307647519) (lf 117661435084876) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305049) (lf 990893082486964236) (lf 15101305049) (lf 15101305049)) (node (lf 3375413) (lf 846764695037116448) (lf 3375413) (lf 3375413)))) (node (node (node (lf 139271) (lf 3449251) (lf 7969876242132420296752) (lf 139271)) (node (lf 12416589993) (lf 95669054717996) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 124809469067276) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 999895883829346318) (lf 8389500973) (lf 8389500973))) (node (node (lf 783713206245908614) (lf 98964972421172) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781442908838841073806) (lf 112161863598126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237781) (lf 1022418281623388198) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 7305739396888977145876) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 15435874311) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 1135019264605519926) (lf 31339772813353) (lf 31339772813353)) (node (lf 190223699632202) (lf 6051198665889813790732) (lf 190223699632202) (lf 190223699632202)) (node (lf 3162383) (lf 999902481436082198) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164750401552) (lf 117654455762972) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1597507) (lf 1035945568885194830) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 7969885229540465754124) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244349) (lf 8560172043696106668064) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1253509) (lf 3539327) (lf 7969876246530466807864) (lf 1253509)) (node (lf 12550758539) (lf 1135001672419295276) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472097464516) (lf 1022399588717477908) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 990900779202691086) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 1089590) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 126455514972206) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 124809469362224) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089211) (lf 8560172037099036901396) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 1144008871808172060) (lf 14564139161) (lf 14564139161)) (node (lf 12685107371) (lf 15435874358) (lf 12685107371) (lf 12685107371)) (node (lf 139103322218709) (lf 8559964867118130970636) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326231) (lf 6493992592248802672672) (lf 3326231) (lf 3326231))) (node (node (lf 55528894308389) (lf 7527046288075924013086) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111478853827) (lf 117661971955796) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076843046387410583718) (lf 7231790287708884205582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 990888686051000356) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p38115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3412882530cd6190c31f8633043623bc342868116562aec5a086530b9a2c3411c81f70bca123458d86851576190c31f838322ae1cb482d448d8dd21bd41368305091a0dcc1c2838f22e112362e687d50fb21cfc3a187af107e212c167848d0bcd179637a83bf0766288458d8383070a0e840c58a71166e09a422d8631108e212c3a3874310ca209c38784918d2a1582246c4910c610b2616682c914e2190c31991648593123416485f3168d0b262468699167e196c2e5866b04361a143408b2b15762d0413482e922ce1b9c59882c90f5e1ec439f874110922104318848b0bc90b2616686811682459c3428abb1656095c129866b04360b240658a210b3e41ba246c2cd04ae2cfc32d85cb04a619ac10d87b3168e1a143408b2b15762d0413482e922ce340c2f1883f10821cfc3a088490f6218c424682c88f672c34166825104ae095412987b307820f0c1db8abb14422c6c11683a316820f748b381c1214241bc142901c8f671bdc1668b3f0b9619ac10d872710f221ec3a0874310821ecc8b48abb045a45ac5a0517d90be21028b4c2cd0cd6190c319821b22c629c48b2c3ad225d458e13482e9058d0b3610d9163059a2aec117868522ca2d1a8afd15f0bc545965a086e10b9a19ac38f88790e8221048b550f58c8618fc1d18382859b23bc15e82cd168e1a0411b44a98826179a166cb2b059a2cdc22d91630be612a437c81f703de19ac321863f04362c341e0872710f61d0c3d990f5058e09b41c18b1aa1eb190c31982e705d245c22f9c6e5161912a61c282cd166e19ac25485f3163512a61668b370df219ac10d84a914e209a4586915707821c9c8aa82c6a1e7157c41ec631104e215442545f38df209b41dd90f30e4d12a61c2871f10e621dc3a3873f10ca208c2548b45074e43d458d44a98df2156c34a870a859b458c019802f0cd6086c477883d168217ac2fa85f30d061a0455d8b2b168e2c348b486e509524594598917b0b2628840708155019604f470e868d059945ee42c8b2aa2f30c141b951658b1e216624e8b3a89532c3437286f722d219ac393887710f221f439f87410e8a1f5442c87c50f12459425484b909662cc45978b3f0da2172c353830522f145965869165166245cc8bccb1b22ef062c51080cb22eb04f40dd517384da0c141bd5165961a23bc293853102e604ec0a6835b03160c1458d483d907a1ba4586483d967e45945a286530b9a458c0f7866b0436181436585e3107a1d1c41b884f10ca176432986f50cd6190c31987090d1e0e1414282e722e30acc538516f8ca645b637a8706a2cb17348b181f70cd6086c8b2916b8bc6459e3028b3ea2cb20f442087470e8221e48b39165165d45a61e283bb1442062c58d51678cd6190431f863d09661b5c36386130e562d1c38fc6f70e3d459659f88370b9a190431986d10c0a19442eb83ef07e62c942bd847ea2c723bc8a9516190ca1c1a8afc6f710821d0443c871ea2bb20848adc87510c90b3637b872722aa0b328acc8550f65455e17483a114e145563d9885510f5454e11886830469454602c82310d060f528a7c36500e645363e6874f909a1d3a8a5c3e3084d0d26023825103de085219fc33f0d620d2205ec043054602f28a4c76b10c61e3a087c111021e1b1a8a3c30b0705451635c86c50a4d450e283850f0d8d3f8621f84331fc145068a08f9f049e3eba8a0c24b049a3ef289fc43f08823fb289ec04502ee024289dc5cf0bea193289cc1ef042544de19f825d0c2d44d61a186db081144ae02d912aa26717442035131a24a1934380819aa25f094c12882b29fbf110421c8fde9fb310cc21c8fd8a25b10cc65f512b87d21092894c44508fd449e12682491f3e0a7c7c051258e0609cc3264f7d9efa3e7411e8f8c9efb090c1248f7ca247016412a8090a2430434098511f84960d8288ec10d02ee04c2887c26f0cce1184326451f848a004c00082850406443c17845198a3e1464363511b80b6112404851198b9e1bfc37686c6a22f0aa48885115821a0cd40985113a22202fc33382b2a223010c05e510f8f6e1e5e431879687ab094488743cd87aa0f34824510f80b207bc11a510d80b2094c11b47fd90c21ff23c3c7d510d21e1a885c7472213219438751078dea1f4c3ed87470e8a2194414855d0abe1a54310870ea20b0ee4881c0cb0371201e1008393100d1f5e37b86e507861c9a30fc61f0e1e21943a387d310ae0dcc31686a68c3f187c31186a706e6216c42f87d6900f0fcc36880af0b96176c41c87410f4e201c870862f08dd44060c28189007143fe43a87d2a1fb1bdc18286e506f6439c390482f90ea20ba87dc73f10ed43e637b87d50fb61cfc3a2887710521c7c313855ea1c3198487050f78cca0eb415b50f58dee0eec33e826d0e4a43ce8738376a1bb172c369865b21b943c61858346a1df1de442e8762a1db1bdc33d845b0e3e1a742ad50eb872608040918ebc836f04f40db50e98d9e197c1ca8708a1c71bdc871874710ca1c2c34886970e460dd4873c87721cb21a43ea50e38dee1f4c43983750d3e1c8a870c0af0521437e1818372a1bb08042ed50db889a186286cc6f71042208c3a3873f10ca21dc383861d0e3d435e318887710d2212286ac30506f1434e1888234a1a31be4256855aa19f21d443950cd8dae1c6a309c5790add1846308808f0c25) (ReplayFast.packedGroup 6 0x17ce1778b1b0e662d141c1886510ea20848cd85f287071bec32783828be71bec2af42ef8c7617cc59b8b2b08b618e41778b450dea193c2af882110ea21941c1c63f0e0d0bbe1648b4705de1cc459d42ef85922d1c17788ef10b21c0c39687190c9a1b0c1c1485990b223be331919e90b30b245a382ef0e061cb432685cf167e2d0430886051a811cfe43488308be70b245a382ef1656164442c44a98b9a12a2164cb2b0cf60b24411873f10ee17ca3d6d1af0f59212637086750e3d1eb637b91bc8e8b03f406d435b827a0d6a318c4130bc10b261648b450dee0bbc3188565166e157c310862722c118c637b82ef0c6246748da8b371442163c58683c311dd1c968d991568c630b248d345e58d620c44277840100710b264cc85e5157609e4177870311d60e8c1c18313161a0b2431886330cc6199417282dd164a29c40e680fd013e02bc51080c303260f0c2b28dd48c631c0c1d185e5157609e41c186b10cde2c3437286f705de1c6c2b291a1166d179637b867d0bca47443928b450c621bdc43387ac8e4b0e8c318c5e50cfa1bdc31887890e8a21f439247279df2067c7e946318bca1c9c3188b3710922882477cb31144223bc58691ab220704f47b14849933221245988b2b22ee2c32424c2ef0b1e2cec59581d5220518c633e86f70e06476c5a291c90e7e208c42491870aba18c486684ad165d47262f2867d0dee47228edc5e50cfa1bdc8d98724a3a31cfc8e4c8770e49470e22680908c63193c3318665164a29c459f845704d2172c318519fa3862c92393c72703162cda393c5e50cfa1bdc58686e5233e1c9a8dac2ef0b26165c5958b371662116c2adc4af0ab546263c9916b8e9e01ca3e5c85d0f95207640e87cf905a1f3a80ec4af0a0123b629f91d091d317c430b484b8cde45823a3c66f0e3d15d6425863085df472459b917b22d615d45a286f5203a462443787450f0221943a388730ae62c942e185bf133223ac47688e90316063c51091b50e6a0e841e883cf168e29c4060866f015e1f5c0d48d931b6e37046f3816101ea0bbc21f914ea36b40748da9090a2d7472459b870311de23ac8b5864b04fa09fc2b7818d236312fc01c516ba2f6472459b870311de23ac8b583830e6a0f3c5a382c9207642bc843834b161945ae38186c5062245ac2b7501d93320e148e48b3722f61c0c47788eb0e6a1cdc5a38b450dee19bc329839914e209cc0c5838314421b14188901d22d621cc2b787470ae246c28ecc6cd165d475e39f886689231be422b865d0921475613c864ca3a71cd45a351618df246cc8b09156a31f463c40a51d1896214aa8e7c6b10d8a13ca8e6c70304f21a141c186b90e5d472637c917b23922d148d98735168e455c329866f22c3208438f87470d2245828e5c8751041455e37c855f0aba189c8ab51c98e6e45ea8e3c273238b1c0c1c151c3892e2caa8e0c6f70e4946fe044808d03d146f63918b0ca37719ec39251b983aa3f528d8c86523622cba8dbc0cb1ce51c8e3728722a3671bd443988770e8e1cfc4328823236520ce3a28832a36b46d455d83bf161946d6381827907061ae458683c3168e1a14397514d80e645341b351b38abe157431086950e0d46c63668706a35f0f0c58651ad8226064a8d5c11302a91eb61c283a10f5946a624e8b2aa34f1c7439c51a58cf62caa8d1c6d709e5468638f919f90ee1cfc411919d8abe466e22d8b2aa33314d428051978e662d128c3c55d0abe12b422b8b2f0b062c922a8c65f230e1c7a2a6c54d011a154225bc4b5096e00e28cac7030e5d1eb6538865f0e1914be8ad87ac8a5314bc35b8528a32719f437b86e507821c828c8c21f2069463e42f8878a31b1bdc37086750e41462e13086168bcf17342f351898e161c34366865d165e15f459251878e861c328c2c5cf0ba608ca423c747108e18c2387c70f230718c44328875108d20a63a28828a30319748bfc6f722fa1c1c876c8650e8e208443990eca2fb116c33d86f70d221a5438f90fb0ab545c64348822a2d7029c0c684650071118e231845f007143ee87d8822a2d300d40c942c984360b24139827914e22aec33786f70bca1c948aa916290a30e9c33282b285930b242e4cb2509322caa164c85114e21c0c164821b0cce17248b4864d08c22cda8b4cb2b08b619bc37b85f310ee1cfc8b448518cde17cc5958851166e116c43b873f0dee45a6411855ea2bf18142f145c98cde17242e78b3f16821b84302915ea2cb45f443c51578d3a1c7a428c499164a195c33786f70e060b2447788eb08c2062c510818d031e2664681864d0cc62d141cc885110ca1d1c439901d8fae2c32681c5d10ba600e2428c6630e1a2d12427c6e30e3d2106436880990aa20222f9c5f30e3d20fe347886710d221423ead0cf109d1ece33391248f6304f4282449190ee1cfc41188730e8e219424887068f5f19bc3a0c6f70e4112360fb8238859b09e417042c9891a2d1c16482cd157617961e08b0c859b0b342468b470be619ac10d822d16821c7c43c87411082179234cc3b716190b2631982cd05922d1431f848d168e17cc37a866b0c861a6432f8a71225e0e14390870b0e87456c43946998c660b3412882c9168a18fc2468b470be61bd4129866b0c861c84439874710ca1c241c282b314e20e644cc463f8d962cfa2f2c66b0b9a45aa246c2c9168a)) (q (ReplayFast.packedGroup 6 0x449e17d82f901214456089814ca227163c87ec4b90add438e07e80dea1bf0f8c214487588ae43422f2c3130bc9218e01d91bc8aa31bd42a84861809244d230fc6f50c3d1c1e37a870690bf010c88946318dce18c242ec24f224d215e1c890e290ab0edc87e48538df6437a426c04f235d21162e691e4906b1bdc8ad455b8df2156a27cc03f09f120b63399162903f0ecc8b947238dee1c8a401c17722290dde37d83768baf172c2eb4125807a04922f0c5cd0bc1081601f8204840700fc10143f780820fda1fac04107e90fe602083f8816b00ec05a40b1807602c2059c03b016502de01d80b68287013c0a14141809e05020a2c04f028904fe027813e825300f409440cd809a0332068c04d01a1033e02680ce81a70134069422380a2088a112c051044908860288220825700f409543fb80820fea103c03f040d089e0288226824f00f4093441780a6105a20cc0530831105602984148837014c20d46a790ea1a9a3c2c8750f091fde42687f68f4721343d1479b909a1e6a3adc84d0eb51eee42687ba8ecb21343b24801909a200a00ec85d00391fd642e87f48f4321743d0477990ba1de23b6c85d0ed91fbe42e88008f571fbc3d5478b8fde1e2a3c1c7ef0f05204e41a88128f1320d43c44781906a1e022bac8550ae9204642a88528f83217c3e047fb90be20423f6c7ed0ff5203e3f68844900b1fb440f47f38fda203a3f5c7ed10091f9641687ea8fc720b43f147bd905a1ef23d2c82d0f491e76416879c8f3f218c3f9473b90c21cea3a9c8610fc91d46430879e8d4f215c35340738ea601ca3a5c75100e51d263a580728e7b1d24039401d8e7a00723eec7dd0fde21fc3a048698cda17348af482390ee21a44118560a3771bdc8dd43738df60dca1bdc6fb06f50dd637d837486f31bec1bc470d8dea1c322afc6f90abd157637c855c8ac31be42b045d98b9617622edc5cb0bb5201e3308806a403015490051f38ba247ca8d2c05723491d1602a8744a1ab016c86a448d80b212328a8c25122a1454e02c9152817b040405e50cd8dfa43328a5c05b229521461398850a357015c8d5520d8cf6213a8a3c703228d44e61289138a23b011488e5121808a4482905c099222d08c602c823084670164119423580b208d211cc059047110a602d8428885b016c216442780b6109a212c05b084910ae02d842a8e5f1bfc397423780b208da109c0470425434e02c90d28adf1c042b746138e02184a060c043018102fe02180be83f7174c0fd43ed8ba20fb209bc045026d04ce02281328263011409840dd80aa0372070c05501c118062e78600829f015c0a7415180ae05420aac05702a9054e02b815281bf015406f40d980aa036206dc05501b5030e02180c2826b011409a414d80ae053209cc045027117fe2e785fe8bfb173c2fe45fb8b9e17ea2fcc5cf0bf1084602382108433011c10c4215808e085210bc047042d101e0248406880b0124202440b8092102a204c04908111036024840ca1d31bd4874471b8dfa1c6a8fec6f523f9461602c9184a2670124899473b8e760072051c0a30c9948262b2819487d710a42e883eb0d8d481e323827f04fa1b1c902c4bb097a00e2901d021207e0d3c7a152018146036a8ffc65b04020a328fec6f90dee30a28fdc05b0a5147e62e98647042a0ad28fbc4b109e947d66ea8ef9033a3f4a8f9c44708960fb26f5cf09033a37aa757cdf3091e3aba433cfcf091e38a23e9c025004e064a374c6f50fa5178e2e686790dd2178a39fc73f10cd178e10f85e2a2171bd488551f182c6453a884c6f5221147be36586590e131bd43844ff5a00a3ca41a78ff48f5321543d451ed88b64342385c6f50e15437e13690dea2b712bc2ae510b8e121c868ad8720901721544054ef59dfa37640ce8fd69ba33bd47e6819d1ba11f4e88587d2a3d70c5436348398df609b41d983728f4f20e442f87a6a3d345643ec51e7847a33b28dec073237a02da41dc8551075479633a85e08e9b21743a68072a2f301cc8bc8202a3c720e442f886aa3c305c404851df8a1a14540e751dd83ba467429d477590c21dd28edc48f23a313f448c519ba3361de28e4c8170ed7218c3b551bd8eae1d2a8dac79103bd46ce3de882d0ecd46be0848140a34b05cc0a647c590be1f1242dc85f10b61a9a40cc85d103146863c6875f90c21d7a8cec819233721743c851878be61f623abc8630ead45e63cb874aa2ef14f43a7c0730e9e206a8abc81910ba20323ccc85d0f31065e0bf8090832b065c01681948e0f434436686210e0d435625c83eb084913e6122820289e313c435784f890e70fac1f184ee90b30c4c188846290571f743f7882a905f1bec1db8722904320bc410435b8dd60d6a40ac85f1029184e259861290871fbc3ee473185e60b7234cc2f305c117ce42a88428b931bec1db917887071bec18283b506e50bbe34c8b1a85930b2433185c885932d141648a710cce1722164c2ef168e0b2458d838310ca21d41c7826b0be61a64390c8730fa61bdc390869f06e517ce17791a5168d0bbe8cb82ef163617cc59b873110b228845868305076a1bec1c1837511df43fc43248598c9e18ec31b86330b3a2c341c1886d10ca215443a884310a61f4c398863f0c5218b41368abb167e1cbc36f86ed1682457c302821b0d1e0b9c16e47318722266231fc6fb21a9) (q (ReplayFast.packedGroup 6 0x1d043148372a7a3046c26153cf8de217e29e6c25d04314f2e89a8829279321bc38653c78c060b9c34753c585660ae417d80bea78711842328406a78310041f641b7878606da9dfc6b906814ef6329870ca777163c29353b786164eda9dcc46108fd4ede878834102ee04ca9dac65322da1b2c57e53b3a19e1d029d8c2bb056e083413a8038a75f0e4438653ad8d9e0e2c38452078e06481a9d5c6cd22d9051e019802d028e4c429d4c31d04054e9e0a88117822e045436353a584ee4e8e11793a18d060b729cfc191255a03629ced3950e794e6e2639399821204a2244c6330c82120a240c4890c7212029bac47d08ea19323fcc17502651e763ce87f885b30b649ba539782e209541b653958eea1d4409f822103560af406c5393807603c439e53918bd2109a9c7c5ed0a2610a29c6c0ed0076013c08487490ed64e229c5c63b0c9612129c4c19d024d4e1e227861883ff07fc1fc53858fd61dfa9c1c4c707c20fd29c0c085017d2376029804f1edd234e340872e919b237446983b711994dfe30c937d811615529bdc13f002e088290ac46124294de635486b709e54dde319864109094dd633392caa6e705f42aa53718eea21329b7c113234920fe329883ea6db10dc3a6536b8c72192c15953698cca4d9e36c871aa6cb098c96d536382ca042427e8142a6c3134427086c6a6bf046404c837d03314d76187836ca6b704643635359806a10929abc109024d4d560f98214867b0974019810f067a08529a9c25104614cde271813280df10e499b8fcc80d701bc035807104061e743b8875d26a3049400880b0a5cf01bc0358013002e4b9a9a7c51502a14d362f686168a9f13ec2a7534b821a04ca973c0b125ce049a9a4c099017d4d1e045861aa68b02940c95343844a1d443ca5341869e07b41124761812a033c05987570ec14cfe1f18408a67b0254068533b89be04ca99cc0850aa94cde2178433087e3f3c7e883e3084a14347ea533589c21022999c09701f2036a998c741265f439c1b9532d84b2085241fc83f22d94cae12d8212a38701248e15329a2d601cc3bd87eb0286006420a5327897214aa992c6d10da62cba991c6db096e13d2990c0f501d6388a82fc43f0872417a98fc779027d26462638990a63b00f4020803f1d7d4c6e6988ce70bbe34f298cc79d0e954c5e25784ab18094c567d590678b5e419a989cb470daa303a988d2050a55204e3678812908b1b848c6916510894c3e35c86c50a55437e22290dea61b07b4101530b853e084a984cc97063e336a983c7110dae102423f530587324c0e32f870ca60305e409c52ff811207a297ec7430e194bee3a1870a899714d409184ab09954be607f80c2a5ef05bc0a952f581f6037a979c76b0eed4bc604c8192a5df027c0c952ed8cfa1d02191c7c106454bae124916aa4471b3491152e98a6a16c2973c75b0edd11be22b846ea5cb197438652e38c4e1582970c26925494b7e36d86c6a5bb048c0d452db889e186a96cc2010da6176296bc3c30e454b561c58852a5a70e848e352d18d9a1c2a967c3b904da0dea966c26f05c14b2e137864ca59312b42ae52078616481c8a352c786fa1b1a3e5c7b90f960d9a962c6f10d8d4b0e3158560a583025c01c52bf8d0a1cba95ec65f22d949063679240a57719ec3eb52b98cbe0e6414652b78c86499a86cc6cf21b21c9295ac16d02994ace8b285e2a563180c2fd52af85ce4a92956c27924cd4aae1cb92a98d9e1c2a953c26b071e0e0a952c0cb0cfe0b2a3efc7df0eda0492951c6a710c94a863508574a31346240ec529f8e9a1d8a94ec08f0116155a8ccc13d0dd612ac8cc529b8c960ada94cc30506e94a5e0b98152a52b095411b5293810e022c0f45291843e40b2947c17b03d2021c1b6528d8112101a945d15d0abd4a2636d8342a50f1004277528586160d0a941d1ab1eed4a067ba81ad1d0d49fe155864ca4fb05bc0a6527b810a155a2a8c3990aa1215e1de8856a4f312cc2bb818f0bc949de18586c68e7f1cfc2d85275905221f43d752738cb21b2c8b640e181420382938c27324cd49be13e827f096d49b604d9110a4d708341594707895a1c1a8b1c46122c549a63c081a6a4cf0e7c8a3525fa1b21584310862724bd49963a1871e8e0f1b3438390d90ac221dc932518fa31e1402932c6270e3d498e0178314a4c320a42ae525f8e3e497643b91d722d9496e25984eea4b31d0c38452578d0617e292ac1f30421204e0918397099a1c24409886ea4a719a4326525187c61092927c70911de0dd2926c6810dda111c22785f8a4971a0437686010bf2095c30d52498cb245fa923c4b109dd035613d80d505c1491620384eea487095c1185241872e1c2291fc6cd242548f61fa87ed00e548ee25984030aee13ba91cc4550e1d48de089923582e20532919c2630c3148c64378708a45f0b841718277046913fe27f8815104948b63de874aa45709e48e25229813e0382913c10f026148968ae8708a447197c3844707a2e2475c38352218286487e3ba873ca43b027c3a2521b813e036a90cc1130321485e17b82f5012148562bb84b30add208641085b0a42719748b65211a2ba1c2a8f2c26d23c9483e8ae916ca3cb0e4438491bd91de0dda8d7c50d0aa945ce22b8560a2c715cc2b7470f8dea09b41c8870ea2bf160c204515b8496453a89ac45b0ac1) (ReplayFast.packedGroup 6 0xfdaa60c5d10cca1ab41d6871b0fa244cc3228483011a0224a6051338896457a3e8c5d10cca1ab41d6871b0fa2457c04789472266173c2e9823529960f6c65b515fa2be101aa65c665075a1ab438d89470fa244cc32386c30ba6532c15c94cf04b2534e1a18214a99f13a4a6a83db29a5532e36183ad0cca1ab438d89470fa244cc2e8829f29720d04a6683db299d44ce32386c30ba6174435682b7056611e4a5c91330686233604782148fa319941d686470e661f441ed82b701fe2334a39d3e5269123363618647075a471433282b30b9e18444a386ad0ba6532c1a18215069208ec4668cf928e6173c30894a329af173c308831b1a36344c690c4c7292133e66858d1506363242466d4b70b9e18444668d0b1a7a32446738cf91a42110407b816300a20d2ca1d48cda96e173c30888cd28e733bc3468d10919b191c31e82dd0b9e18440b58b411a5e34046928ced08760afc466834b28e5532e3328647075a0adc07f86ad0e3605d4a60547381ee50ea3e8c5cf075a18444a385d3197a331ca4587d1292251cc64094cb29aa08d4a6954d582da042c09947d1875a251c2e786650d5a18446638cbd196e3304a458047049e10ec020816b0d82174c26293e509ea535c18b820f025e04b41b387d1100a14e427d94d5196a0bcc119815129a5535632382e7056e52d4a6a54d7a86a0d24a6954d5862e04b41b38d030f9a025c632804d01d245aaa69ccb30b9e18446638cb719320d3ca68cb7d0c0a2dfaa67c5cf0c22331c5a0c5cf16815336a668c8b0632320aa66c31b063a333aa45ccb9196e1b0c3568cb106820c64a4554cb8116083c09c54c98b5e34524a3c947298f173c30854c58492090c6645319a632081aa61c041007e33428bcc1ed22f1530608693490b0604ca4a3c3d9128d52f6a5e8748a97f1d343a4875926a31dac9a854bd8ed604aaa5dccb91896320465e81a308da270a4a3c665075a191c4a383d7056552e62748479081526469848990a96f00f40208c8c928f0f5c4a354a58a9a52944f454a7a94231540ce8c8aa943067ca534947a90e0cd418b825b128e0eb42e785d3050208d438294ad293f3374a5094a300a2527ca36819f0d1a33c2a4fc161007a03d469b949f08661f8c3a554b5804a01d405f49478cca0eb4323894707ae0acca59c335290d52c62d78d3c928f173c2e985d1084e023c11a86650c8e0eb41eb82b70d5a1c6c04c8946a943338467694a1190952be028804d18d1251e2e785d1084e02243608447085a020c02d86b5017e340c2c0857b0e66251c089852a928f33742e785d1084e111c21785a7035652b4a5294a301ea251c01e816128b152b6663868d196952ae04b80dca95344bc11a54a78342311aa52d4990b5e3454a508d3c99bb3374680823f19d93376126824319b9527ea4f8d1a928f01444a38cec9113111c44454a3992e1a3464354a1833e51b2a4fc19f07395276662949b8b5e34eaa4cc5af192131fe64784fd18fd525e3468cfaa92b173c60b549382ea04e2a48c5cf181730243028c0aa2cf043409b4b41a2ce2d02a47c81b0a7952368908077288d522e2ea8b3ea86b05b4a1a54898ebe0332a43c5d3289d1efe87f87bea90b00b405f54838baa32f2a40c15b028151fe029804f194551f62e785d3046951ee66194798b5e34e2a3bc62f0ac151d62e9825d042951ce65e84c719814e0604c9380a8e312bc2ae546f8ba2136c20448898b9e17442868428910b22144448090a88f0114a23546d8b9e51ae4f7860513e551a60bb813893ab173c4ea49d780e61fb41fd49d593ae18144ea54678b9e265c3028994a8cb21dca31d0e506e9518603b9120a8bf31740ce8c92a8bb330c62e819d282a324a4a3c5cf128a18144a3545b846a0b72a2cc74d2855515e91682f0a8ab0d2416e54538ea21cf2a28c189030a340aa27c25b042951360b082432719512e65b8cb1063a3202a24cd351a7613f46555447821a511604c8d02a887173ca20c08d01161852a1fc4df260150f622d855ea8631124a18474f8e9e14daa1dc74b0f9e447aa1cc6330c760b82a1bc43507c2131c20c85391002206a18ac1f706294d3e0b9934ea86b042c098543382e614542238552a863095c474542f8baa2562a16c00f00c2019429b83f90fee206a292c5f70469147628e85250d8d50ae3c881dca853095411a5427821605b40a8542583de0842a11c1012221507ea0f82c328430b14810541fa83e0afc72a81cd20a5507e81881cd1c91507610a834904ba17eaa0dc31104fa4712a0cc601248617e256cc4a1093a2b62011c5770045505e33382b88047008c18586c50d6249e420084f7282b05e489054139b9a404c1439052a82338cc79081b31fa946c6325827d236215baa07c6e50e815036230856ea817096c10c54098de2481aa03c033042950162e786f125bd500e27a847909e54b7e25892dea4bf1b8c257925ea803496438f53ff895e4fe2318c5cd0c614ff60d98e26a7f745742b047b1881e1ec29fcd16d22ba44d29fbc45b0ca64a2c8b653f58b321cba9f9c37d26c14fc609e8f20a7df05c40a953ed810a05329f5c4b90a4d4fa610693b6a36b1d348da53e7a4ba48329f2c58321994f8e2bc90cca7c321948678848a7bf04f47ad53dd8b1e458a9edc75901614f6607782f101624f5e3ab87b6a7ab0c3c0878346a7a7)))) (q (q (ReplayFast.packedGroup 6 0x36c72a953b2aae5202aaec6af0d5233c467983271ff608f4124902128624152aadc17f088e154caacc50d20a5555e8cd81dcaaab01c41f08415092e0fd20ffc07100da4e6c26381feaaa753e4825555182fe113caa7d5270aa9553623c80beaa9705fc2278552aa9303fc05f554781f6036aaa2c0ff2221550e06d8e54aa830f647d0553f88d611b4a9ec0bf1b5954ee0d6953982263d0aa9bc4c5098e1014825553587c61114202553387b240faa98c433082954be236905109b6412a8f3c7cf0ef920060ac880123cd54b60de8152aa57025407280ceaa53111c21255278b72414aa92c78f03bd548e0e69332aa4306ac0d693331ca9547e0898150aa3b025c07c80beaa37097488d551982160542a8bc241047a40fc19a8ffaaa2b026442f5513821a4bca9b6c05326d9544601080270121543e00f8025012154360878132864f0cdc19386c6aa17072ca7e53518eae4d422a7c04f02b21cf43ef8775098a153c0a1550987ca101aa83c50d0849541623c84db0809540e02983e1247954061938214a9ff046c2598198813b0ccc88e409b8136027432654fd8a224a5aa7dc03d03be1e3c3c8876b0e9a002c093481d8a7a20741b354f9889a1022a12c2c5019909461289424a9ef1e440ec54f5891e033aa79c08b02a51f7e01e87dea9e300f40b2843f0fbd53be1f085df082d4cde0869336a9db025423680b4a9d703e488854e9896214c29b4c04301fe024216bc3af26d10b4e16982d70c991fc621780890fe24e0c23580bea9cf072c0a954e589fa0502a71c287016923a6045808d11d144ce1209132a9c3113430d519da33a14daa6fc5b703d153763a594db8f9e0d82a6cc089010e102401b8214a9af00fc0af804f08864baa99dc247069a0d82979c179267520069798126800f20048b58007082951660799458a9a7028416980dca4a3111492854cf85aa08cc01780dca99b010421d916aa9971b6410a54c589fa32baa61c09f1a055116a5a9444a947191ca5154bba99a3334682831f1911529686787aea9470ae4a3982b693ab1b0435683ef098e13d44ea549f89be5352a45cc8102ca33029b8c15923cf042409f513386960d82897c5cf29220fcc5e7c605179d33e622084391a5d251ea6291e719b5239e00b820290bb0c7c98647e182d2058464847dfa2d61dbc093439d81f2025c06c4207875a191c332839d040e0ae412c82b6840f199432383ad073a44bc045808700f21744356871b0fc2457ca638207128e4c6435a86c10b9e0a0438280992692511c68185810b06044c2ab87df04b2528c213852d293e529467c819f29ae34123efc08b00f2191c98c912705650e7633286ad075a1c6c4a386470d860e74012802700ea1f7c9a4857b0fa11f7e03b8027004a199435683ad0e36191c36185d3057208541a181330af21f468e28198873b174433286ad075a1c6c3f0915f298e081c4a3864726321b0c2e9828110ba1f7c04280fd02020ae410a8317068604340998d0309be024c1ce94c102ce311468d8d1508861f423efc665075a251c42e85d10d5a1c6c3f0915f298e081c0e8864726320a04382809102ae44cc14f80992692511c68185810b06041c08981810a9a13ec47394bb2916110468887df192d239e14f94c30d861ab41a0944711ce3414a66937091cf511c0cf88e70882325a9b8cd1b1916344c64f824f087a2cec02780f50e7a07549b8513382ae19941d689470ba21ab438d87e122be531c103864726321b0c2e785d305020ae410a8317068604340b681791a06024c04f839d2982311468d8d1318aa34546378c9f0886093c02080ed009a06b439e916b0ebe1f340668363057a0d3c1198ce0988b06846308c5718b63114221824f2265530668281a118a54c66023804305711f86a638207128e199435683ad0e36191c36185d305021c1403d808301120234047842f10ba4c64a5d82b9042a0c5c1a1810d1a06024c1cec39d28da346a1cec705073a1f843ad946d18c203b405854bb8d861ab4140829f0132511c1a08d03020e522c47387df1a22333418f94668fbf0584a6687df0739522e36186ad0682346c68294cd28cd4c6642e82812916346c682824f02ce1f4414f80992692511c6678d0308f252dca6681131a26327c2ea80f5009e4c623e8c167049e191c2e982b9294e315410a810d007603b418b8d03013e1f42a45c85d0c8e174c0d0819f11ce0ae4a508c6118a60854086824f02ce0c5c0998d0309d2027c62b8c452267010402680e72299239e36186ad05020a7c9a494470682320c23c94b7192e32246468247063217540b380f511ce4c6242ec6470d86174c35682b70566511ca6947d198de01348a642078b9e081c42e918b128e199435683ad0fa21c6c2df885d0d86081c3ce834328e60f6c2e89133197a522c66354738ba64cb242ec6650d5a0eb438d87d10b7e081c3ce86c3128e0d0c32385d3056e0acc10a8087011651cc2ab479d82f2137c2ab42078ba2199435683ad0e361f4489989470c8e1b0c2e98089011a023c103879d056e0acc05f8215005a4cec1a1479d811e023404485d307b61e7498594bb09be4d2a3cec64726920ae2103c7d1088e113c217808f0ba2199435683ad0e3644cc4a386450c8e1b0c2e9846b090653041a1821505660f6c65e8cbf289632c41f08cc7050221742ea82070f3a) (q (ReplayFast.packedGroup 6 0x4da407f911102f6217c140903f04de0c74094876f0f364c34ab1433daa720cde227904f02ca11348258449209a0f842178089020e00b427e833d0ffa1dd4a9894e5091e0cda063c0c72a714a2628b9550a26f00cc0298051209a555c81045258aa6144482941ff8a2a1092063ccf119e607fc8268525209610e40ff904d018e1fc62248773806a541c82940c7818e413a09dc08506d9031e6798cf103fe4134292904b08923b3c0ac804f027600f403881070066085418b830f27361da43b787750ea245ac0718773226e17742f89021240604fc11381ab018e55923b9c033042a112401a8cf119e6185c2f68327097a10922fbc02d004e008401993228a4b11240168027004200cc01a94f9096e085418786db269a1b1a0ffcecf02b2013c01e8071020e00b40138021006600d43f881ff209e105c825844d29f2101c26284b7042a0c5c36d812928061dbc6d680f122d5105e0ac803d00660f8420b80c989fa013c0388107005a1da43b787fd0eea45ac20a94e501c6032419bc1ab2a8507fe3f885f71d9e0564027803d00e200cc6788cf3089e07fc82583e125121cf43fe82150a4a0c3c19b91370bba1dcc20c5289804e0084071809102fe40fc430c34d20911fc621a8431209e07fc82545f7806608541878ecf0bee413c0ff904b07c2113c0ac810719e233cc2928337226e17743f8877389f61dca3f8c143270a106219bc30f089e00b401380210066552c19b8617240a4b12292c30f089e33cc36d83430a4a55420ffc44f006600d4a7c8215061e07fc43045f782b2041c019803526c61ddc3b585f7209653e42628215062e04a22fbd3630eee1dac0ac84178bee4e6a19ec159009e01c4016844d20964e4c3f88dac80e300cc11d81131e8601c481f8247049e3fec82a84170892113c226904d209e412c19e8ecf286e17de18b8214867b01c481f824f20aa091c7fd8241204208ec0198cf119e60cf220bc071207e093c82a82471ff60904810823b006633c46798417067b555419e44178bee105a8cec17d26d117de01a8071207e093c82a85f729f2412c76782412042044c7a18317061e0d0c89b86a90d5e1b642f8904d286e413c3b9853120a216fcab04773aa4e15322fbc071082e0c3c9444417806601c481f82471ff608ec10a411185324dd405f4071882e41541248ffb006608ec10a823b0066105c82a8243204208d41248ffb004e00840168111096e1314038806d020e33c46798317061e1b6c0968327280a446476785f7025241343b4876f0ee61fdc402919d209e05fca9385550112112c82583e107ea11aca97953ca33b1dd40898f4300e201b408384fd29ca14dc0d585ad0b52414a20bc027004200cc0168111096e08ec6788cf3233a3b3c20b904d0892555c810823d1ff608549a68326a33b04b4ab6441782263d0c11d8417062e1ffc82784fd0476044426281131e8601c403680690ffe413c1b6817b233a3e8220bc11d022213140898f4300e201b411d8107005a33c467981290ed21dcc3ba8805082e412c0ff904f09fa539429b81ab0b5a414c9ae836d010a05ec06d8fa12a7639529aec44d004e0084019802d096e0c3c36d84f30d8e159430b86f10b4507fe2268cf302fe07fcaa84525a80a185a20bc11102263d0c11d8cf3286e413c0bf9551089e07fe3ff861726ba5012088c1111d9e105c0ff83170a4a41340898f43006a53e4825943726ca413a088c41703fe0c3c11d803319e233cc08883392a2e1b1c81095558bde08d2a1bc4fd00e201b49cd84c70ed21dbc3b987fd0fee2014aaa8536882f07fc18b8525209a044c7a1823b006600d482a955b0492090c7fd9021066a08d411891531d9e17743788213082e413cabd8667286e55e2abdc1131e86149482681ff062e00ccaad905504923fec11d8243204208c48a983351d9e08d42ee86f10426105c827826f056e55dc7d0952102263d0c0368107006a33c467994e50eee41443b59375273655e6205904aaaef4b34ab8c1bf2665105e137807100da01a40bf85530a9a112c2d6904b07c255c415b84172abe3e840f29523a6664b3220bc78d0ffa105c24790532a463952ab8c5ad050201b403482ad1b5a55c47d09575833a55ce0ef93510f1d55c62e09050a86f01b427e9436aadf11e48285567805a44420ffc23b006607fc82a82492ad107feab38525209a08ec3ff81ff209d55b60bb836caad706aca9d954283ff044c7a1823b006600d46788cf3042a3fec11e9021046a17742f7810f1d9e07fcaa947ff82fe0db20ffc3e100e213f420c87ff0ed61e7c0ff55678a4a08ec01986a92ab655761b6808d0c35556e11d90550486408411a91530bf1555e2f882348a4b555c2928ecf2ab65502292c23b006633c46798177021e0db4a8b85252041556eaab955b209e08ec0168027004200cc6788cf32aba4814ab39021046a17c437890550d8e09241879569842a3feaab3d55b209e557427d81131e8601c40368069006a090c82a94f92096131c8cec5af233a557aaaec1131e8601b4034823b0b5e557c3c7876b26b20234222836d20960c5c9cd5557aab608ecaae836d011a02140bd8fa12aae4d62ab1c2312041555e35786a9022614acaab9562aacb486c72a5563a0a21c44ab0c5650b0d557e0ef81dd033a54846d6555789f6044c7a1806d00d2041c01685ad0b2e) (ReplayFast.packedGroup 6 0x1f7c6d68e550eb254dc04a846b016504467a1804f00364154063904f088602ac767803d00e200cc088904d09fa04847d083372096089407180ff01f64db439e8dad1caa1d8c3fe848f267a106c15e85df2ac50cde063904f09fa006c82a844301563b3c26383e1082e3fec2ea83f90f3e205c29c422580364154063904f01563b3c0168225066e36b4aa69050866f006c82a80c7209e05ec81f804f088602ac038810727261dd44308142844b013c221803d00e200b4828954d1b5a03c49c9916b0eea206c42681ab03d216b429d4121a0aa413c221802d033a04846d6905108a20224aa641119e8600b40888089088a412ca9f9053044a0aee07a82231f410896063904f1d9e131c027801b20aa110c055803d00e200cc8b587490ede1e7c9cd83fb062e1754ab4422381e203ac6d68e55038e4cca088cf43009e006c82a80c7209e110c0558ecf26b213ec0908fa10222414a090c03d00e200d40ce8dad20a203d415d85af0e9d04469ac84fb1e86013c00d9055018e413c22180ab1d9e00f40388107004e008408881410efa1dec3bf87cf22d62014071809102f640fc29c812306cd044682881ab1e860464904922b209206cc97a8e54818f031c82684470ee503268b5879303b5031e06381ab00364154767803d015601c40648fa101ea4db43b1803320a6073472a9049091e034c15e8231283d031e02980710036415421b80ab1d9e00f40648fa101ea45ac3b7936d0eb2041c01a8121011a02140bf903f0222412c11187df044a13140634223833a088a112c0c91f4203d40558ecf020e00cc01a8125062e0c747fd8211050202dc111cdad2a0a4142088cecf007a014c00d9055086e01c405580f50e921e7c016811082433b3c01e80530036415421b8071015603247d080f50e921e7c01681212a22112c825811187c254fc1fb805300e2006c82a843701563b3c01e80f522d61dbc39e87fd020e00b40198cf119e617547fd821504260c5c092819d1b5a414499981111caa123c8a994ef20410486038801b20aa02ac767803d01923e8407a936d0f22022409085ad0226557c7a14121aa72414c76780ab01923e8400d9055086e03d4029803d00e21cf43ba936d0f2204640648fa101ea02ac767803d00e2041c019955f20a248249158231024204fc0ea854e824340841a89048819302ac00d905500e2009c010817d0882044c7a1804f0192413482985bb038204849b480911b5a038c07d93931caa1d7c2478095019e06cc824412182fa4bfa064d053088e05f428685bb0aa9031e235840481573b3c0b1903f02c2550200dcecf004e032400d816102ca3e8419e904e8037032405580c71ff63b3c08380270042006c827844f067a3e8409080912a9e038c07c84fb1caa54ec111884d2a71088e3bb87750ed61e3409381db098a16b42ab4121820e05cc0bf8f43207e0c7409287710f9e149200dc0c9226e02ac7678071020e008401a8121024e1da43b787510fee0cdc3f8846b2ade412c21d94cd27060fd4826801b0892446ca188617204217741118225057a4c8c7d080e729563952991c16f02f6480a3f8cecf015644dc06480350242521419bc071020e038ca784121898a131c8259051089a11e420240c99d9e02ac89b8dad0242032419b904f02ca1fc430d5289884a41323f8c071020e10bc07887de866f44dc0388107004e008401a844f266a412c0898f4302b20cdc048954f01c61f7c218955920990cde0ac807102fa1fc47d0904d08624e32064cecf19e233cc064815902ca058c7a1904f207e4a2408b40c99b5a03c46d681210156041c767913700e200d43ef842f019211ac991843b066d4c8e76780ab1b5a0484064846b226e041c03887df085e00d482784392096101426d9050866f101c82540c9a26e041c03887df085e049c3b7875b006a33c467980b3002a044c08d81191e861b1c064904f271e0cda292d33b2091032608380710fbe10bc093803d006a032482685ed084d04867678035098a048482784c72aa5048626280ab018e3fec7679051089e04847a181730a4946763e7836682430564227803d020e17047d080ed233a049418e903f02fe04828cec04f00e21dbc8b587f1066f10cc82641218aae16cc82940ab9d9e02ac262812120a2044c7a18337233a413c2e0c5c102fa155a8cec337098a00d4263840920950cf6227919c82430484262803d00e2041c01a8fa1033a36b4828811301ea3d0c02783372a420aec8279505209610e48b587930ef6520427d854d0b5a557a15dc4c72a6e11e482540ab9d9e0cf40898f4301563e840ce8dad20a20aec82780f5087e0564027803d00e245ac3c985af2abd0aee7d0952102b2013c01e8071020e00b401a950520961fc48268431057602fc04280e322d6549c3bd855509f6520215dc43108d603d4a8140ab9d9e0cf40898f4302b2031c7fd803d00e233c4679811b02324c8c6d690510156544407182bb209e17042ab855509ba54bc26d86c72096144c21c950320990aee0718159009e00f40388107087e45ac3b78129063a54ca055cecf018e0cf40898f43264636b40ac804f1ff600f40388107006605f40bd904f207e0c74094876f0f3602ac101930d0036408406495572099032621a80c8815701c4055843f22d50ac6158863b05754c8e0ac8ffb00e2041c01680270066))) (q (ReplayFast.packedGroup 6 0x55be1f28468aadb3d7cab5c1ad1cd94a967dd92a51ead11ee0bb934a88e711cc23d864c9ee3104c7b84d71833e06846b85569813602faab2d3dd03254f169e280990571558e08080c2aabf18cc320847eaab7112c2045169806245a2aacc0730fe6129aaabc6f121b504d60bc8134aaab016c2118038846709541195553907a1582aa8d21b05b5553e0448426aa97029c04c8484aa870adca8e82daaa830adca8e92ccaa7f015c02a81ce8e8b0b743a282e4aa7b1204242804908c5208e42784af104554ee185953b021a43c49958342aa770c2c9db82130116096c0998342a77f1aa49df526b84e249aa9e3c68305ba4f1c2fd553984f2451aa9bc10b029d54ce9f7815302da0d0aa97c6e516d1549e32c86cb0bb154862338038aa2f12fc232856e841b08340fd43838e1223bc1c1550784e60acaa82c6cb1819540e131861aaa03112421241b98cfa032c0dc8740a7bb12e49ee54fb8cce505c99682b6a9eb00bc0198192a9e302bc1c98d9aa9df026406054ed872a09a417490e923fe1eae3d58870a75b0d249445259a4b21d0296ad3ad11de4b52a75c6050bc51dde1818776a9cb0584a7d481d82d620724eac53313a9001e02780068bcb1b142f250d78dee435a92ec65324b9536e12394daa9c710c4a8151b184fe46c2983c663260d0fae02d83eaa70b1b949c254e1810a4d2a9a6c44326994cee0ad933a828f01fc0a3538d82b64e3295ac10b25694e1e1319386a6ff113c9bf51f98c6a47e29c1c30527054636340918ca673110c99c532382c64c8a1fdc57b07f5537e07794e2a9a703aca7a54cf81d653b2a55c1c129bd217611e885ca88b010ca2253a981fa533a9c4c16127111d860728760a737057c9cd5369848e4ea29adc6ed26d1412e0b9935a874b0e9482545f7825a17daa51c25b2a014cde0bc9336a9130974a70530d847a4c32a37c63529454e4622493908c6319dc318533d81ca4cf2985c25926154c8607b9320909b0564426481f8df6207a401c045100550dea4487b4a83f025ca7553e582ea4d2a99fc445267d4e4e07c94aaa71f112ca3748d38dda234a8a8c66327c907be0f79150a29711148a55139808e44e29c2c3b70fba17229c1c26b076e0dca8c6c6ed2831435e2e690d723194a960d68e64a4bb4974a075203861e480a8aac19d1db9202e8aa92a48c3b157c87d8740892718743119330859f032c33f83c50e8221ec8ac880b059e18bc24953698b3e234a9b2c44f0aad065e12f8196a6c70964108535d84c2186a9adc51702a10ce60bb8139067254329acc43f01ee1cf2276c4d909da1b1a994c6f10bfd001e994800700061dec0a147ef806605423aac0fd01ba534c0514415891e03ac3ac87550fde1d7c20a801501a14d5e0e6921aa6a71134206534d849e05ac3a6533982d614f299ac0410fea1d3400783f4a5cf04042a7406ba5ce01aa991c31d02554bfe9258610a51318cc32182b2a4ef00ac20347bb8f761e4a920c0a7014a1932901c30d007147260f79352a26f063401c50fd8e0649da85fd24106024a8a82ac4f109de1b6c890504d8ebe1dd40678011027d0b8e044933885b70b8c32182da859719cc16543fb88c2198c1fd86af0e35412e8a386d90c761c6a81fc26f05e650e415b502190fe47027a1c87721ca4a62679c68504f20f6c17048619d0e13f4740478b87a60d0a0dbc1b70f1621fc3eb4417882e11fa3cfc5d1081106e63cf81b8902f05bc88a480181f6486a3fbc4b90b3215ba3f8d2d7036e1e7e3c4887c8eff1aa435c83428efb00c401a81908eef0e241ba477381fe153e04c91108a7309b442a45259d0e123c85f44178cce444424043fb838215ba1fbc59b21f90f360848800853305649ab41ff806a07fa00dc01b2a7101c61408216803701c400d808f09f6022c14c954f209d0aee08d935a853301c427d801b011e00d427e92888243025407280b280e301c40ac812080e301c4090c10d1d9d031e14c864c80e304847d080c702423e84027801b0116021c038884d03560aea038c7770ef61dac01e8071044645ac825801b020e00d4220905504ba098c7fd903f063a53e426281288577414ca6f90508243013c00d808700e200b401a815b023604640868ecf007a03d4090916b0ef655ac426422583da0882111c041087245aa00dc10d0035049e2238090824310bc220843320aa41346788cf3087210fc825904f266a4e3c36341118b8a07a2063c22320a5006e089801a8157014c8da401b80364154063904f088602ac7678071020e3d0c02781110242412c26387df0576414a090c1111e86006c82a80c7209e02ac767812702423e84221804f007a01c407a8224866f45ac40d853a844b16bc8da4127806a13ec27e904d088a1092090c1210222006c82a80c7209e02ac767904d088a110c0838035024e13142044127824e472429c412182223d0c027801b20aa031c827844301563b3c038802d024208949b1877520a255349c98dac844b08946d68f43066e3b3c00d90550156031c8278f43009e0444090802d0066454c11895772221089600d905502223d0c063904f01563b3c078804f0242110c01e8071020e00b49b6873d0fbe1d643ba84c5109a41440d582252a850cde810920306a20f32112c0950166414c23585b70aca1612090c443007a01c408380350112038c07f80fb26da) (q (ReplayFast.packedGroup 6 0x12ccb59c59322c55ac6b23920ca7c70eb49f156af8e8648fa9bdc4bd033145e626d848885a300bc019819883eb094c0fa82d104611e8611e91788ef31de43d0937aad5b025406656ab85464b9ab54c6c70576159c0cc56a78896012402a80fd032d5a961d39298ad4715c42e396a182ea4482b4fc02d010a04c2b4ec10109015a6e2579134ad33549cb4bd1e324e55a563de82f0a2934524095569382121f7a594c6c3165157fe36695fea21f1c048875577833a55da20ac4330829008e0158022828f01dc0a3564b8dc6592a962c701258919d63708674a5971bf496555058da2541296cc65b25b1528e0f994a2a73b01449ce4c4582ce311285fc6cf217d5a361b4968cad23021c30d52998cca4332374c6e92531571eaf080fd039d37ae6f58fee94330ed450c51058dda571a3c3c1d5103e1e1c882568f8896154ab46c25d067d5a2e2c89162ad1307d411c56878af65a16331967ead070ed41bd5681819638ca93dc08924f559fe1d59366acfb23bc41c567b860a0ed41ba567987662afab3bd1ed13a559d637f86ef0d8e14c48a28173022e053241cc305107159ce13683728c27184c31c90ccace30f8c2035477a1ca45c4a3b4a8f8caa2a3a9ebd3d705e158be2cd962eacdf16b439c566d8f760762b35c3b72c3904be36d84ef09e6100c0975669833e3a6ab33c0990071599627984f70a92101aad9c65d2b65384e065813d1c2543e620384f68c3b0c1487c861cacc73f4c0d08dd4976b12742508bb4acc30e344ca565f889613da30ec37b0c5218bc30e412f825e0242b2ec3ef09ed4b8e421887f0fb620a425792e30e81596e378914aacb312c429f85290a561aa43789657a29613d2b2ac6a10ac158ae135962aac9719ec3a05649860a0edc24987092c92592ab29c389157959463be84268277021c09d429385260a84326564f8cfa14e2970c2e925c15936378852aab2f1bc425c9597084616fc293562f89721c0437892c52c5e149ab13c0852c4d198613482e90cc146f61c891bd2bfd592e2499258ac93219431490ff0b914b162e792c4a79f1a0c9e7564790ee475c9395645822a05521c1c38f0705590e17c93548d331a1434c5641839a4bbab1fc6470c861c0c8ca86ef05764d12b1ec08505f94ede1858347021a4edaabfc3d72afd58ee2e592a324e558e60bd81e8ac6f032c73456358092010c2434323864621aab19c5570a5958c633295408c4b12b418286fb0c4958be186842322014b1625c92c4ac5b11842bd95e70d5e15ba9c1c38d270555061799540ac5719bc9c2562984d64e12b13c14903c25782b12c03303212e4e24c8b92ac47095c16d562190ca433c3a353c7822e05528c3c277278d1f763ee837a8bc7207c8c385e2ac3f0e44b0395feac3b19bc92e561b87aa0b72ad3c5992b4d51dea3b837a8c4b20bcaf288790c4a216a961c86b10ca216c8e592c2abf309ac1c795f911de0dcab0cc4610af60fdaabcc4552af1585e41a884fa1f6213ab0ac66f109d584e9208198abcb1be438f88792bca21daac2c38d04d6195cac247a78ca20ba496c87a723fd552604c9548a1d7085c87555e78cc6579a3dfc30304d608041bc87bf06494cc61dd867d04da4cc2b08d241032151961de94650e81583e174868eac1b4fd432087f6ab63116cad8560ba3360512b04c643056d5486a8b95210add581e43290cf21fe4f4ab02c67b0e3d548e1799523056d19d633a85e6ac070c0cb00c26d06f150ee125943aabff0e4438555fd88c21fdaafdc215056157e61c79222abef457496455f58ca215d29d4c253275157ce1dc92d4abe3094c17e4b298d5a44e41a0483d907a47b2591cb29164557be0f986c69653126459455ed8dde1b1a1c1c26b070557ae19586c6abd3011c0228346aa6f1a149fac6ef27e905b60b69536a1af19d486b473b9f463d140d68e5686131ae4397430786120c1c39d87950405579e2bd871aabcb216c8b892c2abc719bc3299258a7674ecc43255e1839e577e04f80dc816b025407280b4abbb112c2ab55db8d5e14c2aecc52b0a5212ec21355d78dfe1a148ea55d58dfe1a1488755d3a41e47b2ae8c37f0c994656377859f2329573e7388f63035a3f4aae6d2412b35572eaaa9418ab9320849645347a6ca113c9a355c78d0217e2965c665040e4b2aae2c6ef0d0a570a1b8c3710ae9570e2cf872eab831bbc2934ef780ea00e26e9cdd31fa2067477b55bf88c21212adec09b018156ee2218336ab0b56141bc55b9a4061b1aadbc6cd0dea12aca4055b58d1a42ca9e3c22f278d56ce22a8574a473197433f9238ab6319fc2ba55af80b2016c30055ad8c960ad2ad5c2210f461deaad4c21f1059569e37793eaab4b033c8d0d1a103b552062e69480ab47043c09b51eb806a00dc8f555a189721b1aacfc62f06f13f0604c81989dd73f040ce8eeaab3b00b4099559b85760662accc08d268d565e3be85932a2d56568b38ee2aa8309bcaa1954103de0acaa40c6e710b54ac68ac8811058e1a3c10d92b0a43f487ca40420d861a0832ac9c6810dda17eaac8c44b08090836138820cab1f18e432582b8ab1b09dc11781faab17011c02182b0ab13234c3085587806a066aac2c6a30ae9560e3c081a8ab033eac72e81ad1e9919860578661051d55fe19f957d84b2084aabdceef1b9606747e355798cc215d2abbc1a31f8d) (ReplayFast.packedGroup 6 0x1a9c884552f813e073aa04c283061657a4a04433985060d0419c8346aa4f44e49a1c601176f5b342fd48ef91de0de23b6c4a1176d018671781b31e3900763b6801d00c20492986c1ed26864c329fbc0510f414eee352855ca77319ccb0752e98cb2574a2ebc6592d2e175a967c86b247d4926325847e900306fc400522587ae0cfa775c3c31585371e7758dc6a3cb0eec50b51c1878249628c8c3c123210a4614880ef051943ee8f690fb2c09443e22b882292df0f141e0896ea1e71abc35493ba986f42bc0d88e8890d320bc4d6483d8e8647023d8c3b906ed1ba6933826721e51b6e1c889e88db32b341db8ad28d3f04049a445f99306464c4d645d98b3a4afa264d22523d90c1e1c883b70dd10a0e18386db050619bc264952f0db630dc36c8c0d2c8e1d02280c39124b21a7c92744c9860e1b6c1418b6907820edc8878aee89170edc5bc445d8c0a2942167d19316e10a0e183871d0db21ce436c845d05063094183866f186e591c22e83070e3e1b945b94283860e19bc61b86510d9220f414182cf0932122ca0086e516ba4f745b8448b907a126416784c907220e642459271151a4f7454e44c993c24f744e1448b97424f745c642cf907a5ac461b4283860e20f461b86d909322f449ee8c19241a21ec2f982832dda30f2141c307107a1b6461b849917a24f7460c920d10fa1e2443c881510f6204441d84ab0dc61abc2b996b314a6118433786510dee172c36486a909920fbc3d8840f0bf2140416786030bb21a3c245847f0aea199c1418aac8bf317e452947b1860e483443c88150dc61b644348a5289930c1c906887d0f1221e440a87fb10f620ec25586e3186e194436c86c90d5213242eb86030f620b3a434c5050bf304f45c142cf8dc617e42ff868304362c0416783c5019613f40dd483d8cde20f443b91d7186e1b649398bf8907b1c7c3728b648c4b1b9431247b18f622e0a419c6e30e0d0dc61b8882688bb0c1c61b86d90db611741838c371066196441e917f060e1b24b358b64907b20cc61b8659060e45fc5ca92ad24e62ba443290cf23262d92419c3070dee30dc2e586d917f21944338845b10662eb49338267107920ce36c91ed105221f44178b8288bb30349248bd8870719bc8e0430787061174183873517e10b2e17482ca860f0c1c1c18c372a4e5b9422e86db0d921aa45ec927310ca472c4198b95255a49c49338ae9152618ec321867305d21cbc41f86030c0a4b245fa8be9220a159499f93b8906730dc36d8bd924e621948e5883325922fa2419cc370db62f64364927310de20cc4e781d525d22f842cc953727ea234c3358868860f0e0c1838a3a87075b9422e83070706479452186af2d16127452451e5860e0e0c36d8a3f2db2549a40fca0524e228ba1c1c383186e549cb72845d0db61b24357881f173a4794b45961ea3cb1964ae98ba2903f1174b72952723ca207c0658c370cb20c1c35786a9073e49c4933922904ce190c39a872f093a2a94afb8c1f259e15941cc8e6aa59f5a2c4f451e58706117424e92ad0e6a2e92887d2ad1739207e39a849d15f10e0e61b95270cb21b241c195d30706207ca9396e508ba1abc24e96eb221e0ed418296e30d5e1ab4b4595d52bf22a92887cb792d162dca1c1c81f186e549c32c96e508ba1b6c36486ad15de2da434291e51806443c1c18a98a3cb1b249fb481f986e549c32c86f52dca11742e586db0d5e09b440f849d16d2301c182968b180656c43ec92ce903f549c61b865907721b248f289ad103e210c43893aaaddb181431856eb95f25a2c57b552788ba1b64a9356e997a25b9e24c8bf8adcb1174b70c70f2dc15b8e39a8c1eadc31cd4b6fcbcb09322fc2387c4a1093a2ee222ecc370db6303c36c8c4308ba1c3c613445d88ba5b7661996bd893a2fea22ec45d175e1164183857327ba2fec60d8a55255a2c0c9148b8523565af222ec6d9188611741838a550d9230dc36c8c430ca21c2443290ff2db759ec5c255f78dea172cad8886d24e50c1e36c83071886549e39a8bf9093a30c2183c6db060e549c39a95f72daf2f6424e8c06abef1cd4b6b8c372bee49cab6ccc37095a196436493f8adaf307cb6ac49d17d1549e1838c270db6303c61b870fa4e621948e591ed17f511761c889f6860f0c1c36c86af0e72164c8b1845997a612645fd43078d52167446992bf0e5e1cd4321866b24ce30dc939886521fe21b4408883b0cb2172c18b86c92c6e21a424e8c2d15f225244a689e90c0a09b438783912a4e1a3c1bc845d08b20914174830690d349cc43290ff10da20442f9865915d2273c5fa91e504da0e4430283790d1e1a7c15f8868ac6f2e54b0fc49d174930de5be963717520c1461b86c92daa30e437283b72c3e27bab6ac73518565b4e24e8bf2ac6f30dc956839f15fa5b4c610818b149a0efcb6a8bf3245258dab6ad27115520e644f756d38db6302461b86c924e22aa4afb92bcac931b94b2456d187825872b67c6c922dd5b36224825d0c355b2e32993aa90eb21d48ae923e8e4319f413683bb07221c84aff56c980a6014433a56c7a4ce190c39752d18e864b42b62c5110a9930de36c8c36ad870f0c5a956c18ce219cc57656bf8c0a30da90cc09f24315af609e80cb1c315aee04f8190a41f197434e8691241e45ca1e4c34d07915ae62ce9214ad6f12cc2b8856ead6b))))) (q (q (q (ReplayFast.packedGroup 6 0xac2603c05700b614c25f8c5712d6e14fc6038bf109e1304e17982b4980f14fcb514bf18a7e4f7425c9509011a111489090f309e512fe681870105061b1c25f84b327d200e20dcc3c503712f2e0ce80952b49049e02d8126974b0534b194b798c9618ecb1a4b3b81f62be609d83dc954b2a941e183c114292a9656683c514511f061d195e70d624712369cdd703463bea192c6650e350c868478dd503463be2148c1231e0d0a3643b90e510f21f0443d87a91076196c1358303070e1b4c10092d90b920a341908291064a176c21e824d23e1292639b83568cf3174c11c8cea858f19e416349e98cfa403243fc3972801216e39a83568db706746e246a7895e4b8ca3b837b10ee18a43a046778cca4f8a245c1231e090d5e2548c31036a1ccc61941b5836a2e9424584a918621b6c60f81b5174a19dc61996df0af61a9caf3838506ae21dc872837706ea09ac1818aa505ae2cea353c677186627a40da8ba505062cec181838906ea210c43f83568cef460c254c4a9154a197c4f481b5174a0e44386867715f206d45d289e9072243aa33bc4a9154a197c0da8ba504d635e44f483910db6307c37d885b0b3a1764ae288d30dbe304c5bc8c2d0b9a568438486a710da12ac5f88c070cee4854abc8bca90b729242548aa50cbe06d45d289e907221c3443290ff254e2de20e9c6e703a512a66bc89e9036a2e941c886530e1a21b443285f321fe49e457c84a923d22922254c6db183e1cc410d85d90dda30b4ae28c130dbe216c2548bf0a4f327a40da8ba50722194c875870ca2170e4488587b0a1d7219487f90eaa4630a0c380864508ce56e22e5c5cb2be9460e3998c3090b719c45f846a38b9619648c191ee8d372194386461f8d421a4c34d86a30c3d1b6e36d882910b547a6b3d8b788f6309b43d851958b9e185a885c84310e21c32806d10b201a1a5c997500d8e821a448854d7998662de43378653036a2e941db86e50e8221dc8eb89e9036a4ebc5d246db836a2e946bc8c310db64032875c83916f140366bc8c310ca64f226bcc733186606d45d2848b0e6630cc43e835698571b949e9494f871e197c13587db10de1c2434b8378929b18042fd83e92a0125263d4886d0e190b1e1d98839043e47a4163473184de1cc2392c283239208c412a83408def0974109450384260d020dac9490a06307c4f486f7154a0e8ca0d81b522a25a1c603916721d62cea0dad41b129a2de44f481b50dee2a944a78bcb29de02bc6e2839316764ab4a048af9185a08e4392494992921ce24a6cb790a06307c0c58a49036a304c8d5813d1eca15947b149499292253459d873318622be42818c1f031629240da86f7154a2fc4970852f21d125362818c1f13d21bdc552873318620e640c58a49036a499c1cf864327ea2de48d593df182525269568503183e54dc609868504f227a40c58a49036a1bdc5528b3b07262de48d5813d1eb60f4417082dd283e09446098503183e062c52481b50dee2a945bc91ab027a35e47a282871e551ba67348fbf035a3d6a281c5031866156437b8aa50e6630c4374839f2bee2cea374c73318621bdc55289e9073206d44a7894b2836423c2c389490dd20c2c956926716f22be49379119185a08e4948494985061ba2392c21f1b511ba6615941b036a1bdc5528b3b042e0e54100900c8a0706d41ab887722e21c942af92c91862115c6038bcb074645421abc72316f1074e33b84a8836b06d459d92ad15f2074cb0f8a4883a706d459d92ad15f219cc37b8aa524ce190cad88c310cbe062c4f48c1f16f20e641e08c33232a304c5f886f508b65a6c37488290d2648c20dad5f9149206d461983c316f106d65f896972bf229245bc83bf15f21a140da82e5013e1d120dad5f9149256c46188b79077e2be437b8aa5043606d435c92bf21d221948e581d30b32216c60f41d38dee2a9435c90e910d6205443685f310764afc3388a491826168c375813d095230b40e9840f220a180c96c8c2a83a7253c4a585050a0612ac2998c0724f212645e541b5abf22924ad88c312d2e2de41df8af9238a27a437b821b0d0a2de4180867114922a944a6894907a243a4170886d10d62194062921b0be61f1440a91cb0f0a0224071885b183e54dc60986eb027a06d41ab81d306be12a461696b1081e492ab58c5050a06126c2559176ad2f57e4524827915f2587e1df8b78ac1f11941f655f9abf2062c60f55f9ab6230c437b8aa52bef43a443291cb10b556c63998c332b622be41e08b78ab630e8ca0d86f7154a54e459d89e9072656c45e594ef015e2cec5528c2b042e08046cd55b193d22cec37b8aa522a2301c8b390eba1d630aa37bc6f718551cc634287308def0e8437b485bab62157a37bd6df10b630cc5bc86e513d249c459d86f722a230c41cb86590da61c2443290cf2c0a2fc242dc9e924e22cec37b915118620e5c5bc8667129e252c96986c310b21eccaeb868115f2123461686110c0a087c81946f793d249c459d8703129e252c6038123238e1ac417f86b90d862164ad18b790f661bdc61987330d0230c46168611072e181477946f78cd649c459d86d30b961bdc37295f7183e12b442d882523da2fc2afbc6e524e22cec36995e7031630c45248659072e0f0c92c55b188b62fc2ad0c6cb185549d693a855ea2131c04ad048ef91de1c22353c3050dea) (ReplayFast.packedGroup 6 0x7048908c73080e1214aa596ed24e20642639c1c10b7a46fa528c10d119213a469f48c98f3e02340994887837a07a2002cd2b110e00123cdc6b50d82015c02d852c8c2f01549604227a9ae523a002c005197a1e6c2e787390c2234bc113946c800b001464685cf02ea185c0e08d2c8c2f07a48df92930206185cb828cf4844f089c695479b9a5a1e6c2cc85cf0ba210b46938005191a16740b68ca11a3a232465e81af14a229042098a3a919334b43cd8005191a16740ba83db03d233d49f197048f470d34566479b8f3634a42e783570c2216bc3d18d2e8f372324399879a98af567488848c98b9e1844697946d0e7234ac11387a3997a0f6c3468cf48f3700146468d2b09be161a3c5c7a30f99089e1038005191a089cb768c56844f068438c8d1282871ab41e9871a817b0d34a1d401780aa5bd2002cd2d18e602f4002878b0f36315c65e8d2b033e344c0a18cf501e62324683822702c615946718d292a1632840848017025213146684ce398e602f4002878b197a34ac0cf8d13023a1b04356853309ea334638c858698e734ac443c5b51a591e2e3c585c31a551e2e0a18751028633d44648d071a3a1e6c62b8227023a1b0c3568ce329820afc1a5878b15651e6e05e8005033a32f40d18d028ea318f432385cf0ba651f494981bf06c70b8411c4143817a00140a18c57033a50920a1c3db017a001465e819f2d56344a05ec8c91a0e0474125824719ea104466840059192341c0b18005194204240a18c57044e04943b780170f3602f2113c8c91a0e174c18b831d0636334468982a9042d050e0028ca1021223246838163023a03c400b8125062e0c74a3a8cd0802f042402788c91a0e058c01e85cf0ba21da43b7877522d610bc67c84331a4e10a427d8143069e5bc467140059192341c0b1811d007a015c3a888870f9a1dbcb81822718e601343a487972e0e334418e8125020e005c101966718ae0a1c67a800506c5599e2e985d10086599ab83d703007a1d444648d0702c6089c639804d0e921d5c443876f00ae04742e985d1008e104467a9707062e049408380110072026462b80b105021bdcb82570791920474a3ac41119ea51d4b82c68d1a5d089e02b822719a2011c9714227910e1dbc1138cf52e061d4402b88c91a0e058c01e831d024a002c00b92e30e92010c3cb8c57050e080a113c0571192341c0b1811d0822334418e8125020e089c971570381ee03d4a128cf4910f1e6c44380bd81ee03ac05e8cf518e6338cb80c253253f0b548c24887807a1d444648d0702c645ac0288ce31192341c94f834919a20c74443529f823a1b0c2e786ad07aa0d123a8c42f087e10cc3a88d28a33b46743b84d0387a6344a113c07f0392053205ec5d301ee03ac0788cf518e6315c05e930b044e344c668828110b923261eb8cf50b9e1a343088d2e844301441218748800b3234b7b8ce30d86173c356835d000a104410f8cd1068a0c744cb4005800a059ca1240058442328400294248443015c11080450216340cb809703256a232494f8c7301ce50961ed8cbca53f025c0e18c5701da32f2464d2b50356015c022810b1a06024c12096f51a3a086c028863d0c8e31cc172942511924a7ab81c5cf085e462c67c422186ba10441109701869634723a8d5a51a4d104636186ad053a0d0ca394221991a058c1208cd103da0c7411087510f8e0d82113c09728450016002834f04820d9205ec097017900161a7824100a21ad436186bb0b9e1ab43e387cd0eea1d44b808227000a005c0a184fb01ea45ac217841107d6349ab80c241069e0882b7fc2e52dee0b82a12c5cf0ba60334a1282bd0472338ab36c0f32cda0bc2b7ecd1119b60c6468d56fb80aa01641724b298c7a191c36186ad16520d04b5982dcadf334441a58cecadef173c2e9825304695bd602285d30ba2027c0868038ade7021490d56f18b9e174c12b8234addf2ec45a48b1f072226725d8d6ef072e0e245d856ef93f20e2c4de54c18c7a191c16e4d059a0a32dc0cf94c1288e3222b76d44700ea153ab72d6e5197d5bae220843f1a795b9665985df198d5b8e2e785d328515b7e2e785d1084d520ea418cc6adb3060c0c38d02ad9b05a48da5679acf22c7a130c26123295ace2e9957cad6331342368cd0ad47191431a85d122be12142035697996a0a1465c56358b9e098c86d5633a806101ab0fcc5508da344aafccc4b196a0a1c6584ef78ba6174403e8ef6abef113c8ca55f584a64612af4ccfb19ae0a1c62e55b9848e092c66555b187de13d2ad2c5cf0ba2145421455a199921754671557989c64f4aa8dc57d080d520ea418cb0aa13532465c54c3863a3352a4bc19f192e544c6a054778752084a5fbc66d0ce22fdaa06c0f901214fa612b9184a7c7173c9efc089010e185241fc66d0d9620fa9e9c44b0f3d0a762e9829d2af94f26a4b8d40a65f00449c452e38226530a953c31b063a40423d3c2690f4d4a464fb8b470246303a903c2832bd2481a93cc0ed02c206740ec51f18b2e14a28b2c65322fd19d642491650ce947a67c48fab050e36428d1c59703ca5782442c395073222128c1c4b123450c8e1918708a1e706540c884b3005e5482875ce89091e43026eac4b9281935e637784b9180d33ae03d80770aa930ce34086ed2b5d30c6a8b9100985b011ca8d41ff888e07fc9a74c1fa392)) (q (ReplayFast.packedGroup 6 0x51e40b485bb0a6e206c40c879111022a6c62e8d33007606840298d1722d602741278d0c953703d40ef4881800a174431a8645090a101c2268d408b77070c00285d10c6a089c3228485080e1114226842f011e023420584c519a235042dd824f1a1a173c2e994b3046a251a40ecc4d2966314a2ddc4fb153651e42e98881007616eca59821518a60c5c40e4a9baa3251fa440c16901ea51e48bb4227838603d4a638d4128da089ca6381c31926067c68b96ab2791089e5ee94c70386005c9a588c9288e131402d879b296a11ac1138c7d038e349c48c422780b6232456596eb28f2089c3f988050a7a31dc698848f094d089e02d80590096232456596eb28f2089c66e807315362202113c8c91596174c985822697bb0014a6396eb038651e402486c10ba61744356808d011601dc04281570f3e101c09784c509e650d410a8d41044f34e466b8227194d2ca621f84a722ae14da3ddc7bb05e12b2e0b4815b19492a6e3468c6b091e33da3d2c05300a233923d0cce31a651dc60b485d782ce342a2ddc03f00763132281c23b230a251a0f6c03d007e320a0e3cd3d298a34da0e1c00503da071c0e183d317ba03ec0df83db07b2191432386352666037c06d8485056e2ca4016813119a1070e0f681c7038600141e985c307b20f6c35686470d8618d42e985d10b7613a4a5c879f29260adc04785028b771b0c35683430bae52ec5a085bb192d175e2e98215037e4a4a2ddcd1b1a02191c31a82b319b6507c1428c61034625d20e3c1c303da16ec00281c718c631f436186ad07a60f64637834318da0c6c5a041c799ea31e20e1c5bb000a070c0e385d129f213a463c41c7800a16ec0e181c7089a0984635963518da1744a7c86030c7a1b0432386ad09e6457c63882e127d231a415f834b159e175c56541c7a71e31e20e1c005089a09842e8840703da18f432286470c6a015407d81c3271e05f424291c3037e025c12b82dd01b1070e00281ed0f42113413085d129f2180c35a86c10ba61ab463984f32d46170c3d286f715364a4c0e181c70a5634a43b84a9b800a11348ca4771a892317c3b88cff050e33623d2c44d0f4231cc13086470c6a0f4c15b47a181f6015422682610ba2101ca7c86450c8e18d40ba84e923861214a0f825d07a60aca3b8ca9b0bae2a7a0f6c5bb000a31940f6844d04c258d400285bb18ca1e940f6844d232a32dc65a824b01ee32040b1803d0ba253e4262844d080e015402486450c6a174c12b825d196632c4a2580510f4233049c78485012e00e408381290ede1dc48b594db225a0d3cad28c988f43014465a80f7190200f4299843f18e634bc3d047a58ba207b494694f883db52b468985d103da03c462594b9198507b669a8cb12e0232cc0f680fd1a2655e46608cc70882092401f80550092174c2e887a51896025c01c8107021632640af91da8f4b32cc0288cc7088232c4124803f0ba24b043a587a507ae32dc94f80a91966331c12486450c6a1214274933f29aa5b949a08c98a58355e4660816b02be32dc64c825f227a4b0420194d4a583174494fc40b251b13a46614d13998e11046408d13189603c4a56928d02c6059465b96a719814a3669a8cb12e0232cc0f68cc7049200fc0249701196603f402a85d30ba2027c97180391932041c8edd39d06a232ea3caccbb19625c0465981ed020e025c07c8c810c8e1b0c3568c9906a25aac9ca8cb9068e47143b48795063e2174092838d160d344e689951c9a6b34d4a568017082134d666385d304b6521ca598213062e0cc46408d351982059466191db08f254728edc03d19720a0422086470c6a312c15b80f103464d44110929f196534d602a80490c8a18d42e8844b271e05fc203940d090934be2e982810dee57e2696c3a1245534a607d86b50d82173c86f852b038605bc0f44d1d888a546c99f4b31948230545798c1916622e8432895f28b7716ec68e8d29000934ae11f828905824f62694c5cf22961844a368d27891e34da68ec5bb139d344e23c8cc29a0f0564b494d03849e1d3267ac4e927c9338e69c84fd194d133625584cc99a31b042e886ad0816101c22584f297bb012436085d1011a022c03b808502fa1e7c5ee8406997b43bc4264bdd825e1b04356840309e605d4a8881308b7716ec65e8d3f000a173c8a58bdd17bf123c69a4bdd800a4e3c2e7914b0d821ad42938cbf28922f745ef8605000a4e3c36086b50b9e452c2938bdd0ba2350c226915f17c6175e36585d6997f05bca964cbd8b763312646c5d1013211e4946954c9193015c08996668c2b05f40f445bb9192001430a85bb102f1114b6f45bb838216f48df879f102e070435a86c10ba21ab464684070b7614b427985650b6e168a2ddc6450c6a4e3c2dd817d090a328607f81e8991b1b043568089011a112ca5584f28c2b001430a938f198518566608c8d000a1ad436085cf229632fc24786152cce044c2968c9909fa2f82639c6c10ba21ab4226963329f118562e78005229632fc66088c91902312c0d18cb919861594639843f190205940758ca1190200f42e7918b0c2a48cc12b825d196632c4a2595f927ed32862478cc70b9e2fd43028bf298e7294420185b519a129462da87190b112326002810d119213a45288c7319853236660805700b61e6c64c91db197d31ce08688c909d2191431a85d102ea) (q (ReplayFast.packedGroup 6 0x1cbc39c419781ee03ac6354069813a03d403380690ba603ac07b8c65196a065c00b930b0f29065e02185d30ba2185a04ec0f1013904960ba81e8813b03dc62880f507b6312a038d5ab027d00663ab876b265e02ca002c071298e001400c938f279101c60028019271e089c69981c3000a00649c7812518ba03b4225957919a209846a0809d02c200f4038846b086e065c63c81210eb21d5c9b68221049e33a4b718d0c832f001400c938f089604941308d4118ba02749e984c50386012402a970125c633a4a268ca6824b5aac08085d32616001403880190896012404e8125032e016c02c804b00ae070c07a800500324e3c699800500324f4c262938f0866335c6538ce9047a341a092c1c3013a058400280192af2174c98581ed00e24f4c262938f297604ac3b7812519ae343469f8247111234cc0298171886645aa05bc12b0ed6549204ec005003255e49c78c9280e3001400c938f2af2070ca2f96ab1926001400c938f0386067c68b4019a98e01c400c809d1a7a090cb718ce6813b006403880b7013902ae2e98cdd2616251a04ec019013a090c0558071038616bc03680690476174cb718c85189e251ca438213062e0a04aba409d815600640368069047601c40e185d32962325c04e948704260c5c19882811a36067c0b8957318c105c60388019016f02742e9930b2dc63372055c01900e252cc04ed6e3128d00660388005013a1dc405582271a6200640e18005013a03d469e85d10fc2324401e936d0f2202dc262840b08f214f462d40b78156001404e829d0156070cb7587e1192203d40388227038e00f43a4876b1a7a34c49b68791003206749c6938903b6329408381ab246900660558005013a5bac0e185cf2936160462d801921be4cfc29084c509d232949c69498803301c41ae8581099202ac62d81c3000a03d4b7581c71a6200642358171016e1e7a0b8c005013a070c26284e90fc252643a4819d0eae02cc00887de816f0014b7580ab0b02316c038835d0992071c698801908d6070c07a85d3011a023c201934b0fc252643a4819d0eae02dc140821319aa0a2c1e794c88033070c002809d293603d42e8840b080e1314274808d0fc252643a48073033a4e343ab87eb0fbe3294008801929ce02cc27d84972a6102ae0e185af00e2001404e96eb044e071c05581c302d20d742e8817108d6102c20384c509d20234092858109921d3c27d868918fe539c64a4689838e05a4262835d09921d3c04684fb28da067462c84fd1892539c62f4581813a32340024171838603d404e80052dd601c4055822702e216043448771191d1a26344877189d211ea344c48f0d1a318c64a8c870c1f03f49ab4581813a0014b7580710156089c0e381c302d2174401e874d0f2214f42c08479081613148bb45818d1a0f5c628453d838606740ef4171838e070c0b4835d000a17440b884c5081611e407a9559099300f401f803b103a311a0e3d6e30f4905c60e18169024a129c40688190a79049607a81c2815700142e7914b0386001404e80f5296205a4b7585d11a6e014c0558c6100761a243a4874d0eae1e440ed81ab024a1e7c205808908d602cc090809301b631f2092c1c302d2001404e94b10156318434480f52dd634dc029803b0e9a1e440ed81ab0e921dac03884c509d21d3c64b84fb038e4e240b88107029d02ae69b80530386001404e80f5296205a4b7585d1297211e464b840b007a13142644071800a0274b7581c30ba21dc40558071024a34f463094b101ea52e423c8c970816101c01e84c5088a34dc02984c98e9e23240e34125800a0274055807103861dc4b7585d1024a131427484c91a16314c64485af01ea11e401e8407088a3424029874f09fa232464e44c9824a183c055807103861dc4b758581013a001414e81c30b5e13140e180f50991183e2e788168b03173c4ac860512bd132604e800500e6201499c829d991a316a092c005013a02ac03881c30ee25bac2e8840b267e11ac23c8c5918b6014c2d780f506ae16042b9829d29aa311c01e81252942132214ecc5900a6316c35a86c10a5a312427e893b066d02ae32386350b9e174c11d80ab049a093c124824319de333466f8213053a52a2055c23b0b9e174c6888241046a33b2038c071038603b43b88005013a5bac30786890156131427494e5192d02ae0e180ed0076001499f80ab1a6d1a260e18005033a220464b460f80e2070c3b88005013a5bac431860f11023242307c1c301da00ec00285d106ae04940d08d1d0c1e1314274917700a6323a307c3570ba2102c23585810ae61324029947f29aa323a264c5cf00e645dc3f9880f094e1a24264860f184630f4a8295d289935afc30286cd09923082092c1250385218e03881c301da00ec3b896eb033a049644b91b480e3070c3b880052dd6173ca4d94b1153652645ee8d0b049e01c469890df267e1484262938d194901c612781c3033a03b401d80050ba6014c9b687490eb21dac09284c5271204ac9918011062e335403880b0824b00ec3a4876b0ba617443cf840b011e11ac059886300220a04092821329852f762d781c29537001404e888189d21e7c046934a9037093c8bb481792b618144aa45bb849a09141258cdb29663442113c8170009027669c81c301ea00142e88635044e19142428407088a10bc20584c519a2) (ReplayFast.packedGroup 6 0x111c89484810b8e199c3b9492d803e09f489b492382264fb406f4917857e08fc3bc434585060d1248ac433087e377a488d1bf0aa908860bc822104c1243e12282bf0449242623694de920b00ec072873c920702642b2819291ff1c0c185940491fb1b3460148fb8d9e476247cd0a7091e39c247ac439088242e2479c03d00763572478c17909a609821b2c36511d7479c0a248e385860b0481a48df9cba393c15f8e7091b70bcc96682db03de4a2246cc01f0d7e21648ea48d5806200d40cc48d18cce09d405c82b49197027c0cc8191039a4852463c03f25d5230e141830f068d22fe04c9565269122ee2508b928fb71f6c421882910e21584310870c916709e416e41f18cca0ac415b81f1042922c600f805723c122be1a69370913f010423684392479225631986430571223e6a5819d1bed214e71182c51f1d12a66fb8ec5058a3b421d7cf7f1f4a17547d7407d9cc241741629024803f248c00f873500fa258c24e84a8858f192c24141db8ca657ca0e9c1b103663c4a0a1c31d1efd020613682c680fb1ccc00fc01f12d101260ed9077063e3b9a023c21f03a501160a18e7880873b446d7819d1f45007e024801f075e23ac1d68665263209cc482804307122252021c8c30092007c1d68665263209cc48283bb12ae194432182672b160b9c1d788eb0cfa14f442986df0dc21f64958895c803f22fc46182e9075e23ac45f895700fa007c04082fd008e0804021895f1ff5010e02380431b2e011475c83d3112a06747bf481786363b0a1d7c049102e0ebc461867d117e23fc4828c472c51222e3338482809301244b14885863e0c746dd4875850643c229ec303266113262b48198875f011402383af244a562a0edc31903b501fe1c5857e809301fc024888b003e1324468966b11951326442807f899221d400f88170a7a01fc4638395111d01fe2648875102e14f444f84c910ea205c03f853d8092194c337801f115e22cc45d88b10dca0f04366853d24b1227e024889f24462194867919311be53b447e489f91c653b4496488f8092007c44788d91176238c367889e911f007c366870b10ca433c44788db113f1c2c43290cf10da1ea48c9826905d2237c8ff88fc911f007c48b88ae90eb010c02382730742505a264c0490992230c44783c1078a23e4479889f031621d447d488f91fe0124b0e888b8d9a24c2264c049003e221446a88d911a248fc43290cf099122160248885120623c436696d0910b194c1dd857f07220124447866f0d9a497444547058d9a58722bfc3bb1109132641788ca8093012438291a68093010c02484c9090223d448a44c98992242447a86530cde15f48b0890e899323d4264857d09ba15fc48844c985061b2447a8043008e132449e870b070a24544758b7921d2505c45f493d90ca433c4f448f591ea5b3c3378909127a443c4a0494b87321c3249ec94b127923d643290cf11ea25042b884c913d324f4906892291eb23d443290cf003e464c46d48f5a30223d248bd1931165230e00f88da910b09b44f44883871e403240bc045008e0a0c1cf90f0900f19bc1e1925c8f773ad42d78f068ee319bc3474617a1d2478c86e4083809e341a03fc07f00fa020404188848a7b0e5c44144378cde00863299400803f007c40b861712621b3401088bf0a7a1eec1c289050e162194867882f11fd008600f865f11fe00841cc88948043185c372801f102e24c436694010cf6248a00fc01f004210dc45f4021803e201c0218047122e230c13786671825007e4b1880712ae205c49889150da2007c475820100420e8c44a890502461dc2010c01f11d6205c010895f87262252010c931008a011c4af8ebc803f008400f92ad2d0e0662403c61712c62a6c4ab83f3086e22fc47f8807255a0eac48283b717ba311e1c6889497bb0124846480791d6201c44a4a9b902e24c24afc12311292566170915305b5252e0228049096214fc27a4909808a0124259857109ed237625985710b2615ba40ec66f221d205e40b84991245205e40b80430092207448a457f808a012427885710afe243c48b865922fe2422440c04f2441218e1009698902f205c48a8617094206d240bc6170e3a205c39c481d8afa120240bc0430092160c240480f840253c23f9c28920011efe25793ca8e8b08d43a247bb874214f23d2cf81063e3ec23cfc6c509ed1e5635486b709ed10de1d684368ee30e4c3df46178c2e25a23aac1671dc11a2637793268c2f1cd44a5849d12451606212924a8a7b0bccac544c9808a012429f84f0886f09bc33293188407016402a864b0c820b9202fc0fd2be1003646e80511e7e50c4006405d8742064200ec7bb03b9003e2229670801b080c7bd400b80ba003c006800b0012017c18f81a3003a4f6a101c2030d1a3d3a152c68d1ef5080e0288f3f009a386c6558cad11ba10dc0288f3f009a386c16a825301fa0bf410183d71ead080e1538d7d054a3d7c0268e1b0502002402f806304061e643ac80b103420f6c790420380a23cfc46e800d195a32ac21b8281054a0a847af8f2f0632080a21bc2d5275217d43aa440b85820bc2198d153259a08c214ec0eb0445098698082832a19089e8cd81d88443134c27286c683db0a5493641db863a3bca0cbc5992429050e24790b6813b18d40a14069813a0f6c034409d80d20274ab881968387)))) (q (q (ReplayFast.packedGroup 6 0x25c41da89aca40f0c2c4dc52058332583c01c43298652447227fc4af09fe5a6a901c4630f65236636188d8910709ac4414c2ba1fe433c18283b718551a8e22d86710d45478e33791e2a3ff0a0caf551f98d064b2a8f1c26b071e4e128f0d2b32325476e08692f0a3b31ac436284eea3ab05940b4816b1d4d470e26b8586a36f027c05282e0a36300f4a5f4001809e413406780010e79469e23c9348a3431dcc0868175224249c44aa4b57811658f241ac6eb13611b5633796168da31b4436a899490570de4415883494bb2d5c52e519b83ee08d24d9c9a1138e0edc4d9518f876626c28c2c303060a2c428afc08d02623af25b7c6e50dc21b8c5b74a5d94ba2a2a8abc2e9010144de0f08180a25f03f4048512daa5e0662894c3010dca5792873d0e70705449e02c825701213f760f982169b430aec36392630331362e0d181a11d692f9e1898192964f504c3f9c7f3050a0a2c6db47f38fe63682407cbb317ce2c9c4078a908db71b6c6c58fbf03463aaa36dc6db033e3f72572c49915c9448e1e089829b9b3734778819d1f9126d64f389b5076e26a2879c04f02120d3491050f195520e1cb304d9d85162e2e2ea8aa8931f12744c74b079d722c1a5c4c089011e0bf245dc8bb171612745c44c2f850e37225bbcb77076e30ba559c63b0c665bea50dcd9d15660f1450d4d9d87820f0c5054a5d94ba0f0453b4b57a1e243ca56bc041007e00ec6ce4ac194562d5c1e28a24941f2b5c50783c3158128661db8a1894570eec1d983b914550d4e37283529f9b3f5c2ea8fcca2373ecc7c2831d1d55443ea8795110331429685290b30baa405a880cb5706022c7a87ecab5078a2872879ca810766298a878c3bb076e296a870c6cf0716592286fc3890a791b6e36d8ee8a1ab0c3410941f983f2193285fc4b918fd34c62328d30a173452cae050b78d8e13bc1f78004a14f3d0c417433986720a0c045825b2a1a0d0a846c60525b141760868192a0270d5c806c4a117a5400613990f69b4b36940d08f909ff73bc418e90129fbb3aac0d08d689ac33a8c0d08d609dbb3ba476e834b1d8d3dbe39987372db93afe39b8ebe9da3199413983a322a24f1237cc6f92aa53b16332871b0d624b4a75fc4a106ad3af6b2f84f298134c9459f86d518111e6629f835686670ccca1a451f87ce102227cc2850a3d004e07487b90f6a1e643af84f90026033275cd679076e0f0455a451f81d2091416182f10a3e50da63cc25f04b60ac248bc91729ed31be9308e4e8ef31a4434e8c7880e30e7c6374011847e1de43b180cd0022004c03841c58a2207140b64145835e0d340a24e6181ca46846344e5d84b20d02727c87d070537de28685a086f70c141bd4ddf88ae4fec90949498cba0e644a490e09b5f117c1f6495b807600fc020803d1d82357c23c8ebe92ab02640c847d7827a463c3eb48bf82020bf209ac10f0269212604288be8cb319644aa48378d9a20dc3fd92ce906f010401e84cc8f630e443d8465992b61cdc4b086591b5e20dc86787351092259a6d7c03f00821b2c2ed490f807e0144a29890e9b2f04340e681909af308dc11c808f006e109a00fc01f25c534d600f96d8897f007c25f4d31803e48c2093c01f024d34be00f90f29863007c618412f803e04ba694c01f2b95349e00f962e9a3b007c8804d13803e5482685c01f2aa9341e00f920299ef007c89b4cf5803e46c2673c01f28a1339600f93b099c7007c9374cd5803e4c42668c01f240932ce00f9216995b007c8fc4ca5803e449a42cc01f10b1179600f85e488c7007c23144b7803e12da64ec01f2245324600f911a8073007c01c4091803e0242646c7030e020652643cdb508da4182642c15d12791b6636c83c107762d4a234c0a708d1320e360965d000931fe37f95ec98f348442ae4c7783aa3fba639c6c10d6e1af435793c6907b20f43854b3b81fa2cea638c3d12afd05c60298170922f0d4448b491182fa2442205c0e908150066076801884c305e41304c6f8616481a351c6f50d451a9e37186a697e3163c5f84c6d807e4fda5bcc6d125d127563658b78925b275400248f1814a24b2443c6bd11e10a76026829c82df05bc443494d8c82253233cc5cf0cf108f611e930c80bf0b5402f400b8516002a112c23d04491a262cc868898d719bcb604c6981ca5ab2631c2832509316614190fc86830a0c1a0434785060d1a1a1c28306851b7614186dc801b013c0064c53837e4bd2627c5991af131261379522988f1becac24c1384de550a601c2832a752f7637a90be9727163cacb4b798dea58ea54dc6f9258527a6141953293ab04744ea49698dea56ca4b1c283276d254e1e291b6927b0104a714759a25e001234cc28327a902ce1378698802b11b499a87590166002400a889e82e303d40b8492987320e544ce44cb8daa132a48fc6f12b5d2146428892b093a254a428c357093a214247bc23f245a102a446c6a90d5e14b2428c357005601ec451891f11ee24a442884071216228c03b807503d22234a5a81d51b2211b47ee4851927a01d40138025005601ec23086632b7e11fc20491512d56482c0c88851222123deb2392d711ed24f62d3893c92bf123c7b7495d836206bc70d493d927a015402b88a312af3a247bb81b3215d250602d80551c66123c7f2493d80b601548754931a2c611849ee925121aa) (q (ReplayFast.packedGroup 6 0x49ba7acc15b02ce3d043468f589bbb37746d853b78b9e1844a56533180a2013c788532381e64c8a96cc0f7264549e6998868d25b13bfe30486070e990a7607a88f5276d0a667498d4703b21e3c3c9876b0256048414e8efe80331dac00c82991afd400e93c904720060c7476d403f807a00fc01d8d5ea7ef06bc77d52d99f1a3ef47d78eb7063a4b629f6c61122824cc42528fe6a7d300c4ac353e385e6571a9ced2bf245e1bbc9ce4cf180321e3a64fd56b193d332ea4195f91551314600282b118a233c46808d9d199542c682c868d21614f6e3468fd6a663450479c93311b094a369468faca5d305fc8d7c25b06d930d671a8c351e453be69748eda9cc7111c8d7445d88ba293261ac1b31fad23d621988f48c173d9c74546078c16181c61a4e399c72398a3efc7df1d3606bc77c53b79d2646240ec8121276e1e3a9ecc6ad19054f567b58f790baa3cb2814c34d06a240a27c8c34d06a23e423cfc6b10f3d4f2e26784dd11a605fc37f836d011e155437794e923d6109a924c63b24914f1e98c8356a76f1dac09553b1884a44128f5c5d123d54ea65c48b570aa94e2626293210c224e229cec08f0aa94b3e07c8097259d4e56789938d8d1a3c8a14ec29d1c0d04ae14c812aa7134e2479c4083809e020a9c4cfdf22823cc27a2c04101ea3d126c6c04f1b1948be4698685245d1e967f387a4a57b0d2c78847a5a57a3a92095c7a502554d4637788d326a13a4e0b08e92a6e3056cb0581d8a6a3452c298528da51a3d3a9a0c24504963e027f3c68d1fcd4ce612682450496406c8054ddd8d1a3772937d01b1f993f9e93784331fcd4cc607892bca65f3f7410b90638ba61b1a80dc349203d401e21c844120c53f36123824f20053d1621c91b49e733a943468eb69e6349bc34692bc9d9b3b343468ee69e533e7c3468fbc85bf091c18e82de93af00fc2ea843d13ad2416482875f26793c9e8408249200d363602980511e71020e028804d1c1500567ef926f0eb635746c680830029398e8048249211138e6123824f2035005600a8f1a9c13091c1278f8c9b8751cc12c95ef04292f2e0278e08918f3f347c247a59cc63c9c18f8f5086bf1e9418d831d1f0504860908ee704923aea090c247049e3b0a031c0630946110424d835f063a370c7ac81211ccd0d7e6d18e431e6204860d68bca80c73ca4031835f02423d641248f2682430a643b781211cce231c71c4121835a04846df435f848e093c1af8f311e8a390a794c0831e520c747aa4f2981063cb2731c31b063a3ca2707ce63035e383a992c04d1c313d160d683cc9caf3d1470681af1cad4a7e250849d121541a62d7906891cf239c2965261810644bc704c04d1c11497644a872ea25f00f4a5e4e61849e4a7a3aad1d50ea9129625283569bff1c3c1ab4d5d82c605840ac8f148c1b498492e46098c1a182461a4ad180aa44ba3b0c7611bf237fc5688e068ec3398424e84a10ec12b46127843d00291d6e7ef8ea71d1e357475b8ead02ba1d6a50cca1915a149de1078369067d1da627b8ebd24ee02423adc24f002904863b4876f0ebe1d6ca95849902414c8e07a80f11b0903b60768e2301ca36126a3c0f51a8d4c66250849d1469351e07880eb1a8d082e1058344a57b3ebc789844101054a360d68e5e9d27059c0ad8e9295cf177c573526380aa03e4048514998fe498a74bc1612292076205bc161016d37c674b928d1be13d160e981ad1e8903b607680e71a9549e67d78edb24f236e257dcafb05d22a9a8cec30d061e341c68583ec95cb027c8db82db04ae454a56ec16125790b7e0b1919c814709ec05182de8f971f2c1784ad995b22b9456e4c338c3230cc0485311a3360f541a3530d98fe18f43974f0382e23c0a765c5af218d245e75b8e9f1d963bf407b8916a5d7181455552e981e63a7c7618eff1e06056c122893c9c2b013470a4b8b850e2e2a96ccd9501de4b62971c0e901de351a96ccf8d1e463654122828700d6020a967d2bf01b93dee0d68f7aa58706b474e52c1835a35f295ec16502b23c7248bc1af122d3a660ad81691d313a5e0d681b11d2d38760d78e1c9ecf06b40d88f66a567174c3618213068949e60b0914924f136366b98d8d087a020a94fc443229946768ce812aa51b06bc6fe5285857e0b0c6fa41558a420552937ceb701063c8a28ac4470a2a05cc2aa52638dfa1ce22d2c6ff0e021692821c6350c8a120a815c051009a3882812d025208609148045025848e092c7ff501fa04a407c126823f2055407e812901f0486411a812c241049e092c81252618486093c7c8525d9f3a09047de4c738a3631ca473c1cb0a4d1f1e1298230827f091c1a6933b0f8e1f243ba879711ce04fa8f3c159069a22bc8f38360a08b47b45494eeba08a1a3484547d78dc61f5a508ceeb144e0f045084eeb878a3baa918c6870c9948b64b880af140948862568c6ea4231bc42965135954a0e0a37dc0af08dd004616080108d430d5c25089c28cff100401c45758cbe09a437a845b0cfe1a842ba882710da44d434a92bc8d431a8434993f886e30c2c1b889b88bb3052489b4371a4421ccc4fa86b92422488491695c50bb21bec4e789e513c219c432984af08b64ffc9e591350d260dc2916c9ad0766260a912c9a3093a26aa911d1510e7148864d683b713ed485e1d49540a4270ed44d85211a40e) (ReplayFast.packedGroup 6 0x136ca1b84cf09ba137c395872d0e664a6c1eb94c30cce535c938833f08225262a6bc6670e561bfc6e194c9ab1e120a94dc09b0b7e4df4399872b286e133c26e86ff253632b415886c729463aec18783dd26e601ec8f994c30cce33929bec08f26f9530e2df94bea86f0f441d49436991f00146478c8902ce24f2a1bd4c30136531426d85bf242a0e8417183d30cce120c32593fb280e50da6f7c19d1bdd36de0ce8db6a72b3ce47ef89171e524e54027810922d61dbc3bd8129115e446aa62c09b0b7e37faa61c09b0e32136c26784dd0b7e1bfc39594c3011e0ea41e88ebb27f6222ca5f54c38e56026c26d86ff2986199c24183d1099e137432286c70c96199c2df82b523fe07cc9be8214a987026c2df8719297f15942c45473a8e61172a5ec221065a50ea16fd4b505bd52e66bd819d1d3526de4c989eb071626daa5ac9f513720e2c4cc549b9fe21a347d548e391c6237aa12d147042945363a687b905e243e615f82c31c41427e2e289109bc306746f04bef817202ec20b4bc9869a453a3cfc1672299134e129919a88e718d432382b8841b12cca8b921521f1026e10685b9013605e423985a3224204342b6927112aa5132239c20d0b72026c2ce8179224204349388199014e0264a26409b841a16e404d81c11221026e239820d0b72026c17183dd02fe1554047844b207a134c2d184b31d7a0a0c1b644d38f3e4b4c2ce808f0132509475b81991d7a4dac0198283042911ce10685b901360f5c1ed872d0e560bcc17c8e6308e649349259593084a00dc1184473a7b21bfc23985a30ada134c3cac295054e1932269c40b281a1a82239d50b28a24f6473182e30dfe134c22584e126c2155403b8795052a11cc9a4479588161a84333848510b25262269c1ab05e64434262903d053e528498e8d8d1ada489414e949a841b026c3ca84d302f2138c84f873505c61554926820d17924e4c04b8eb70e620f549b5420d82f21554047924d00f602cc11b9121021a08349388d13033202645e4c4811bfd2ed65da8bef176a12645e4529b8c6a191c15b509f8f2a05e4a8c83db0e6a0b8c2aa807b05e6571c06f9121021a427a895c0250321427e0e792711a5d1e56895809b0f2a05fc0be83dc8f2b1cd42aa844b0f2a44ac171809b213e1fbc397512b91a60f6c39a82e327b2026c9bf912b089613842aa817325361bfc04c82952692485423987290d0a0aecaf08192a537102c93fd46b219544ae3ca903d213f026475b86410e5d40f620584810d413ade20b80be9d271a3400d4d6d9fe2427c0cf8f0a995b18e494d47ef8c665822205c7ef08163aca3f7d57b0342067c6b6440baaee3642087cfcb1d6e068c6ca409b8dfe1fbc2dc872b05c6026c27284e302f2155404783a9026200b408786350c8a11fc05f83d11959026e93f82af05361fbc2dc8e6301364934895409ba7b21fbc39686ff24fe0a6c2dc82e3055e026c05f84730552514473182a326ae4b3432684610b460704a858281079e0e840cc80330472245c47a94a10815245e74989168817407c041931d26421d2c3de8e8b20da102c81e54a186ae5b4c24e860517e9526e7eb8f911e45526637f82bb2482584c2ce8190a91f1cac37f947582e64e9a93fc7ef0b721cac39683d124fd5146223842aa4ff0e84a2881950ada513214bc29724fd51ce0ea8356a8a34f6437f859d11aa514414b82ab0c9a584c234811928a74d842405451a7f65136a068dfea87705e4913540791a61a14b0d47ef8e6a0b8c1e983a10fde0a6c37f8099269248540ca8199021a044c9ec95e10d0a4afc23987948fdf0ea4a0a873507420f441e983a905c650ec3f78ebd280e155435c811900ee05cc95f95e11a5d1fbe17186b7096653fc95f872f032a029431995e10fde0ad2a03c73507520f4c1e883a128764f6437f8ebd09ee1b1c2aa87290116513431c93fb2786501cb09544d8ade503446a8406a8770b8c35486af257e1cbc31986430c820ad42b794378fde57840ca40bd82ba02f2a12c09929fd504e9b0847ea2571bfcac99105225644eaa06c667090935560ce8d54967f1b2c3678b3ea80b547c0e740a38b9e021c12b80db01be1a0c0514bf78cde2fda813ce632b113d467a89104814300bc050945a8edb12743b64ff58d1a427a7a8c50d11a53b7624e8b6496f72dec24e8b6685bf3fd476e82df055b3d448388351204d031e15680c695732adc24e8ab8a7f718e4ad6532380361a3472549fd93fa0e2c5035063807a05848c4500b807212dc1f64ea782c23a9a766c357093a2fe45498ae9165653b45f94ea782ce3b323f7c1730aaa023c3f782149d43014c0268e5a86bf0d7c7508ea706323aa27ded273167d3d660b9951e82873a940a18f9e902f205c8054e4b80924052547c6530cae2a3a306d6bf187912960298051009a392a00ac60d094a00526b5c03d008200ec6b54ebb842a4d548314e1581c64d5c6a34d5d80a63852591c24b048a3aea48bcd5d1d1e057475343cd9f3e3e8c7898e231d4a0d340d983cc8947467c59140b7a20a0b8c2aa808b26ae018c8cd901e80c749e48828f592646466c6c6891700c602dc251912e9cc7113c30d92ff0116398a798cf7d1e613dee7bd8e8c9e634b647ef8f311e713ed630893fa9f0308ec11b901e9b0f3ed47d88fbd1f0236746c353fba6721824823926fa672))) (q (ReplayFast.packedGroup 6 0x5b8400c84e309be120200cd6e10032493481186ed0b9e005424084cf0aee316492588d52a51006639a94512dc211ac0d58015062e131404d82e326fa4dfc05b84810912410c26780191b864c441ec817f07ae4b6405088c302a20764a358f311d2e3be20ecd4a1021d028637f832704261cac019815103b1006600a82e32dc202dc82184810aee4dfca2888f51ad6026c9be846b035613141e983cf07a24b6414e83450d72466c050901f00324e5448b8d8d2312528477c819d1bb90a761cf82d1042502de04d80152dc20b8c9be83ef09b6112c002938b0aaa4dcc0bf81731b860f4405b80a12bc21ae4a038344816f112c9b9809b002a5b849bf937d0aaa05fc6e183d102e60fbc00284d109b651440d58283098a1bfc3958c8323fe0a64a3580b720050a66095949b0d1a09de785819d1bd90766af0953905ba09dca9f952f240904ae76b8faa81430a0c37f872f28ea205a00ad41501365b8439a8911002a04ac05081d90e6a08069be87fe83b348540ca91cd27520f72050d6e10256485400a89110e6a4df404d83cf07a2234ca7a937f04224a5c46982e3014225c4a35921b1ef50286469945105c64df423584c503b212247da94a104023dec06f80a101b5080601f92d9272a37bc77c41d989b637aa095c01512221cd417187332dc2026c37f872b0b4615dc9ec84811cc6542c9ab844b26c21554811817f0256102c4b8946b186a3d9c6f8898f1cde0c6c707412b86fa0ec200acf590029006624084dd2086523a00ac0190356244439a82e326fa1cccb7084c5013604ac90a88d3102e5784a97937f28a247340cc8219006600fc11a8d8d03b2489410084db27960a7400a4201a7160b741eb82de83b3234c087860d06ae194cb6986050d96305c61193ff17e904ae00c81ab12221cd49be96e1098a026c395859d0402182426e84cf09b61ffc731937d0dfe0b8c82186c724aa0f749d4812b07ea4d5c14c412b857a245c37f871d28d6493492595932a52017c8f58d4706de1d6c0ec878d0f1e1d4c3b583cb02561d846b4475b9a8e245c7ef875b1b0e0d7c12792608c13026cb708735122206ac00c872b0b3a08049be846b098a1204701844b24a2245c81192ff043251ac1fa898f01ea01240ec8da319e23b0a1fac35f131d0806171937d08d6131437f871d08161b6c26e84cf09b64d5c70a8d6b20861b1c92a8e63021e5284926924b0aaa54a40ab817f07be23541ee836f27520af41e587e70fd21d4c3fa87650f1a18240ee844104020fd41278f268403110424e83f50e7a22dc0698e3d11c2080448e46099fbe2f2c6818d86821f35c408740199eb224441e786090e6a0f4404d8733076206acb70903d122e4b649be846b098a4dfca28821928d64fb401f81d90f1e1e4c00c81211e0518267ac809b0e6a4df4b708ecd11a64dfc10c803f28a21ccc1d8836f12220b8c1e892d9079e06ac23584c50e3a578448b82bd0c12136c7da94a11bba4e540ce8ef89bbb377449e8de28c13245c96c91f507961f9c86586091dfe4db40278f6ca07b4934811848109ba133c1be9118a04749449254ecd8e56026c39983b12dc21bfc76684dd099e136c82192c69d9b4f649f9848092231cd4399809b12220f6c0e0891102fa3b340df939c9ff34a343468f7b9ef630d2701c17f0aaa112c81e4d559aaa380a76bcdb5033a3b5a749c6350c8a11fa243c6350c8a121a6e1cdc3068519fe231867f2015320e6419452931f263c4c94dc3a1aa0cfa6aec1a11b69349632396fe9a3f0b148114d099a0e0d0a669c7350a9900461a7801081371cd404d4ca382f24d2a445c04f1ab9205e34295e08aa70c341a24503811202142a9409b813615320e3d26f26723fe412490468137131404d85bf09be137426784db11160b8c9be8d1f01324d2433388170b9e191c464937f00d233e428183d902fe0f5c9db81270566071ca438317262202ac6518c971a360584a4b912e9947173ca504817813616fc171888b269215dc23a86670132347c26e881707b205fc65187290e5a334a651c09909ba137c2df86ff224a031c65181990e56230c08993ca902f026c2df82e311164d242bb84750cce026468f84db099e137437f88170c861ca4340872d1a121b1ca28819903260fb4a0d8dc320164a241ed953e902f026c2df82e311164d242c1857708ea199c04c8d1f26fa137426f86ff26ea44940638ca3052a066419f86ed25b6205a281d4b70d6a191c36186ff06863aec42f94bb07b60bccafa8b412726140ca578c97198e3444692816101ea5be4a6e4dc3a6fa0a7c75d83dd1a0e01ec9b94817902e51ac749860d072e45ea40bd17b0092205c9914d1f813616fc9be82e309ba137c267888b09b6131415182a905360abc98e92db07a60ea41e783a101324d2423584750aee4d7c0cc911902263ed448b8d090c7a1ad467c93b70e5e22246474d098dfe0aec394864c99a71bfc15d8ca303261a14a8f95e099474494ae64c8f80d251fc002916b127a323c3e68d1f19a63424651831d2675222e04d84db09be50dc94d888b07ae53146e183430d724976244872e9b87222c04d85bf26fa50dca37929b298a485433384db24ba133c26e94c90cce1bfc6e182150e5200ccb094d719ae2373c0ce8ef2a4bb09cc96991470d724d5492e488b813616fc26d9437195a222c6ff529b8136) (q (ReplayFast.packedGroup 6 0x3f7c37f86ef079e3d444b884e50dfe131414c873b26660264a7a9169032a13840c987d5084e0e8422e8113018211ac71c809a9f9b00647e686ff0dde098493d83d312e20a640ca83a10a9d3f7e00c8fcd8e720e8c0ca4e1d9c3a1a340e9483d8cde20f27dad56d1f91377694a8ddc9a07060c681475582c21d527d1d1852201132605384c8828b056c0a24f798cae4ee26cbc09f1b2d24c62b989309e6305649cc47f981fe1fe2669c11919a5349631e8d249dff092c7e64eeb875249da74cc1611d31248e0e48922910f1adc443401f80aa007a706c673256123de02888f68a030ef4280489f81e2227a191c6cf064534a63788d289a4f0a0c693473b96ee0a620e9c73b03a638340d78e22915f0ef44574e7f878a0ef45074c37986e3fba70ec60b18692dde36382bb19a526ae77e819491c730d47b38e1c915f439c1ba4019879e00623d2c13b0a9d1db60e7953f022600e22f8cf9f02c63a92289c053009a39fa246c09701f2498c9c9941f222e0b64132444f8e720fde37795c285bf41ac34690ca854b1aa4aed40d3858603a406991b305e1089e2f88d78803300640e681bf0392027c1528541044e1bfc37792bf11a61cbcb0692cf29d2037431e9377084e4f7c46a837d04423bfa113c2a50a82150c00c81cd176a1ce41d183ad07564484106854322424f6439c86fd098a027c0e481bf039a066415d86f10a261844a0f81ab122e4b6414c90b10f4a089c45742a58032027c0e682a50dde4afc93d80dc854b2ed400c81c9037e328c0e6805524f61ce437e83a3075a507c152818509720fdc6ea8d132bc2192c32082dd045e18443b686a0854b027c0e481bf039a0664152844f26ca022ca2186190de20aea152d41f25b206ac29984fb05320b7c1528eeb1cc60d349b8401987a6006216fc2a51dd6398c1a689ab134a57244d44019803205e48908ca305060cb425881790a2e2ddc2cf930c8033006416f85410b3658345da820c85bf00642cd8dd524f64d242cd8dd5039e05249b28efe80330b7c9ec8517091a1ac45da859f0e5e409c0e7801902261a8414c809929de0e840cc448d85be4f6428b84b109ee12349af914926c1123616f93d90962145c7bc8f310e724afc469872f18fe12344718fa18fd22b62798cefd1e613de62588efd0b3e1ce4798c6fd07563682793c5311e1b111c2134f03a036071a16fc2df0a2f143c28b81ce85bf0b7c38986dc85bf0b7c02b81490226142c77c855726ca0664225809909023bfa16fd27b039e167c39c86fd0e2e0e8c1d6854f05be3c069a38eff85321a8216fc2df26ee573277ec703258d3be6381837d1a6a1b1a6b9cd73050e3c3a76bc0b505d231a2767c34d06963cf26d4c2c11b51287635a86b3143a4442766c05b007212dc1f184f69d874d047bf82471f3d3b067898f9f1d4a3e8c74bc14323cd3a2e30d8611010e095c9d080dc9bc31b646f08baf07662e126f0c6d9160522be7758e03115e0a925d5cde11e011f561549117010e084a03fc60d0faa18141648c3f15fe01fc5d547d5859230e45d4807f15f91dc63d787d50ee1398eada905a9bdb1a346f64e578c6618ec16e4e3d9fe61a347d64e1581ea03dc7d642a5854a3d3a701ced90d1a3c326f7d0530d1a42826f1c16702b63d52009c01305e1360614282891b0137768e48239061a0d026ecc10d282a0c2c0cc4bcf84b22f3a6e1d2e7081536d67778ee306323b025dac7130e712dde39c83ab22411db68fa827711762ed4302876d16ed1e968a087a4879b45049908fe7079936b634682768ca3194432b8aa899fb33f467d8220979f370c10c4bcd979e2f326d5c10d0331026e04d80eb1d151fe6a4287f89b4748540cc4d2fa25634ba6b1d06d1ac636d26ccc44f2315363690a84dd2b352e9e5d38389167936161628abc84ef09dc7f84d71a5d62aa24ffc9ff071a28b26b4c19d1b3124760ce8daa9027194c40940ed923a03b26b1d0511ffe36748304d5d833a35623efce390fbd352e7a280049a3f03c407b80eb1a95340e0c38cf1862200e2669c09906fa0642642c4e32d1d320e23085a2943b199c14d864c931f288c4fd838f1439247607992e29223199c15b48e3a2f24dda470c66704e20ad246fc241206522de83e909306363bf23fac49913a1139627294bc8fd3238c46f8d1f20b11d960d781b11c21133e3b284dd099e136c82186c68ecb4f64a29476198b250ea3adcf1f036638c2394d3db0d1a3bf40ce8dd88c1341446ae8faa87eb18241fa8d6303423b3a304cfa11b0a068c75244d1aa2e45a2008c15d00210fd60ce819f1b590b1e31d82c685bf4f4c749429d890200c420441d985c250e41634015802a334a04dd0bd1ef2422464290c280c739bc2479094802b1cd400a40198dfe18cc32087292825005600a809b05c6153a00ac29d002a0064b7081d909b612242df937d09be018c90a809b0e5e1ae416f8346853b005400c96e100c648541cf819483b31cd4b70829d03b21ae435b801505063af400c8063242a026c9be855502fe0d1416fd4f504250a76271848083b35b8403193770e5d018eb708019213e005414184c501361bfc2dc872b0e5a168c171937d0aee12049c58e632a164d5c271844b24a2320c8118555061a466c0bf821305ca4ea414c901f24f225c4a3580631cad02de017962481430f548cd83448033) (ReplayFast.packedGroup 6 0x31ec67f8cab002219e280bc04d1209400e73690751ebe414c00890309fff0d3c81b401181d2004206ad15301a93ff643780a924d1184e2bc8612845308a416d4ff18ca64bf2373c7010c721904230956889ff1b9c20984fe9a5702546954fef9d322b747584fe78d5a1b04ad8800491d3112447491269f9b00141f790429f8f51e46604f899f723acc18e8f889e5f1ab436186c1216d366e12d82109acf16bc1af48859ace22146cd4e1784de51524fec04f009a385a4c7c9fd131d3b2e226912695830efc5604061943201826d5c2bf047e515a518c053009a38b24fec9fd070e0e545184a6fa58638122edc5db06ad27ae25b9287007125e64f58a6f12f134be6c992c11aad31e67398f65035a3f52617c2f324560f74a5182b0974f02646d54b19821a34ba537c9eb072e0e645374a5184721fa23adca510eb6573a4dbc9b7174e26dc1c88397163114461c88510979f0f5c1a04b3d872215fa553c3dd18f20db24bcc993072a25e24f5caa713d60e4c59e45db8bb636c2149c293179d0b5e3f2876680034134000873d0ec6000c98f41f185ae07c2145c28b201e30bc8274e8586e20d0a6c0cd811d0939061eb90868bb7176c2d04d818b5e38c24ddce411e5e06b47c5497d9376266c1c3897c8bb73f3439c85db07ae37fc7ef854f16de3b2a2edc5db0e723f3433b82d708f60f5c6d8840b0ada026409d8eb71d961134a8145db8bb606340c7818b1f8d176e7f387391f9a36c41eb8dfd0bb659fc2d481cd287237824cec3c3077a267a2edd3151b6215b46ea940b133a25cc328887b107625ec6c0828529de579c331847f0d9226e41f785db21e13f9e39c8fcd064a0b5c35883d71b624b4c2b689b91bfa16a40e689f71fce4b2c9d682da9fcf0eec4c14f099fde067c7844fcd8e723f341ee92e71bfe3f7e33195be933b26f44bf838713393f3639c83250d620f746fe92d305e637827e3d41b007216a4a8b4973ac2a27824b7c98312de25ca765cecb1d4d3c0637186e5134d3b66b31908e9daf27e4494897e972f0e245cb4bb197622c7c1c88b489d971a3498a4b6f81125a42545cb6f0e3d2a065048a81076a2a2a6c0c28b1b02419c8f44d818b5e3602753cecb1fe10a2e7538db305163ff2753c289050a367a50cc1af0362385a1a8cf7706a240ea507ca19141d39860b58e6095df2bbc29a8af292e725cc1df89b09d1b0ef41e18b5494cb0e645324e1d871e25ea4c5c38f072a262a6fed0ab0b5e3f4a56acdfd14620f1456a4dfd877a47924c2c9852ca62b52427c66f109e15826ead0970b5e3f1a6d8cdb11fdd36de13880389b6316bc8624da98d9650026c6cefb20f60c7480b4b099c6606cc790453d961214f4561420b86d2082a284c283097214226aac54f1bd5139627284892b99082e186820a9a9f36dc76c4d49a9723c7a69bcd551c6109361268245047e3fda669ccd3057e0b0c6a44cd39b52353a647d2851d920b046fe4b7784d623ba528ca51035e06b47384a519ec606c470c48ad886610e485a48a7a7ee3a72425c24d0496422a41ccea3057e3aaa218c005087a10c469b47fd908640823efcb9716ce593c575473ba2fa43b4385464990764372169d20105a5134e342827909a60b92288c6530afd14362a085432a1d136e3208633090a122426d8586889f194c425405d9fde3ddc0d68e8880330f4402e86ad0b9e00649c786110e32001402086b50c7a1b0436186bb079e0f4c67c94ad2a263a9c288844f0e724fd43978a51032a161c286846b073e4b4c2628f03265e323a288c6b50c7a14440e1460ba1de31a2284d19d2589139631b86490905017602e80190e32409c39c44e1833a36c2246cd77033a3a4220cc78d0f1e1d7c3ab8ed686eb1ff420c405d9bfe006438c8739079e0f4c37f86ef1ea20dd4285851102e6527c28a872f257e0f3424492cf00ba026427081ab0919138626e8efd1b1912367c080a9079a0e1493d85570b0e482c2a7808f085e062c98e8281075208dc252848d09c23a3485980d320dd138624e906f1fe63a9ca2c448d8c1a302ca3586530e1a219443790ff0f0206a40918b1b157620e4586405d8a2a1444285805d09ba59d202ed27b0226153c04c805c879b136caee437580321c6439c83750b3e166428383cc88d3475c9de8a52879b006438c87390dde161c26e89aa86eb006438c87391ea21bbc37f83d3079a4b3c0e78375088e1424213846909ba2dda1bad4e906ea14c2234c03124f644441d0877c879b006438c87390dde1cbc24484db26a20dd625c858685bf22b4b6488a681470bfc903837106e9026e08992f0803300642e786112791006604d84b900320f4cb068739176a1c5c1d683ab07461df40518541282a0b7c27b95bf080d0b7e3808cd329de450c6ea40a3a4f64c042a795bf1e01026e00c83d30136028c37f86ef05be1cec27290270532026499981930226387216fc0a3204e1cec051809b00320f4c16f8733079e3d4437f86ef09ca150c2588541098a1444286872d122e53d40ca89ab074231641be837f09c223d4a35821708d218e433484cf013212340c9932111160f3408387de88d345a43268469099e4ccc30593888e774d1c93d809b00320f4c16f96c524363872051c01907a6026c39c87170dfa169c16f861125b6028c61b409b8136409c7ef409b80320f4c7e685410962)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c25786611256116c2b0882910fa48342ff8399155d24ae4958399129b1b545fe492b8daa2a5a330ca8f0daa2fec3df85ff89322f5220fc5ff0cc2107c3d5c399154519865f58399152117fe635892b0bfe2a3c3718af70cc24834a00887b0d2625a45e14661951e2ecc548870d0f561982335c3570042062c335882490272ccc1c98a9e8cd70bfc409866b0daa25b424c894c92db2ff44948a969027062c40949318d060b82495cbed09322f1a335ca8f0cd61b545ea849917f919ae3df866b0d9e2caa409cbe909322f0a335c4af0f7e497c6ef8bba8bff2fac20fc49917890bfe0f2827324e20e8496988b105fe30bc17983dd2946545217fc1e524e20e8445892d30d62061ca0d81830316107c2da85b905fe19ac2ff91ce8cd7062c938866b1822306463588fb0ca645b453c886517ca30048e591ec8cd74b4c0c38183031649c43358d03128631ac409961712d9204e47d865324be4ffc495466ba4e20e8445892d30d86506c015845f2406105c33583ef13aa24c46148b39262e204c60249318dc61c7c33ac87723ae30949558b368bff51844f542ff8d8a1ae417f86b1030e506c0c180bf0816459c89091d922be022c92882310c3617fc33a882491630bec57c441fa5a61b1436186b10742506c0c1818b24e209cc0f2953f083e22c4901866b29f64e4c0e794271eb2500c608893114f3304446ed027183122c60c588259822306460d8be123022efa20fd2d303ca54fc36186b90742506c0c1818b24e209cc20f9167104a480ca7d8c6b0d0e4e4c05d9405039e023404588b122a60f7414f861b0bfe494446e89d5ac2e24c66078c4317f62de461c48dd984e2bdc5b98c2107824292412c58b11ba102a20fd2d303ca54fc68186c50d861ae435881870742506c0c1841f0afa4a1c33f87611d99107e969953f1a061ae417f83a12836062c93888dd1262107c33ad1fd18d619d4257894d08ae45cc4118825105221bc4ea948114e72d1c3678c4293ab2d0c9558c40929b2f4434dcbb922ca2f4a33acc6b0d36308c5b9867509322b8a33ac21f17d219d4613441f8742506420f941d05620be49ae82310bf524c63f7964311292376a8e9349010a501234dcbc5178e2c8456d8b5b0ca61b8c1cb906e8cf70e34b14461f91aa4f42147c65705d209a4147402186ae1cdc010453d8dca2dc2233c389071a29ca229c6e31741104e1c8861e80430d5c39a84131836104c60c841300422e8460b839127c24ef2209c4131886104c0108357175e0e445fd84530ca61efc6134453987e114c233886b181e56dc1828b8488cf57fc60744538d362fea209c45308262fe4906887722e25a6c612441386ae00842298bf9187a104c2c9849917a215cc49890c088cb1b2c610445386ae19ec1c884650a7a2d92010c3570042114c60d8c190ca6119c5cf917f1721119e1c888dd0e76119c5b648dd87222d84364c3b70dca1b22229cc1b18322e841c8845317fe1b34b248b7088a7194c1c8857f0cde164c46e9215030a114c3258bbf25ca21b443290ff1856311c5648a7b20fa0bcc9d14467876e1b94233402180420d5a375caf528011b26329866f0f5e496443b869728c5119e182839108cd1a9e438904c8c5b0e4432987af0afe124e43b91d727690086010862d0926310c5d681e5060a0edc5fc86a72c96309443b859321ca3f549c18aad075242440d0819f1bae3bec85794270ae612aea8e81ce8927124c5d7849307220c143758bfb0ca61efc613869b181e12ac4ea8c3889271bac249867b972a194c906887722e2475cb4d8ba30cf64eac5ce467b8b26485431fc4991719119e61584668c5b00843168c43175a0edc5fc8b452c960e247a1462d804219ec5d780210cf63e8c1c886eb17f62d1c32992ab0f7e219461390ff0d36303c821862d0c7d1a6e2c9921509322f4a33dc53d0cf6483443b91d725562c6a33dcb950a7b1bac249c305072230ac1db846789261a6a117cb4521be2c02010cb83004208bc5c28467169a483443b91d72d962d3a233c3910dc6194c33794010d9a2da2117cb8516a60e44329866f0afe585c11784659fe24832117cb6303ca164cb5b8571242a54fc31c846708ca30c45628b59242e341c53c90372b1900861178b8511f6008429e8aa10ca64f9a29ec8fb172a4bec906402187221b8c47d8b650cf60082117cb8516a608bc36a8b72845f0e440f285932d6e15c490a953f1862061458986e30d521b244a6822f0a7a19748304b1388ca12cc2b8915f2cca4f0ca0a925a95eb1b343658b9a95430e5c1c88b128f4f2bd459a8aa10f4e3072310c55d0c42157a477d26719c631622aec70910ca472c2af855d0c5e1a9447750898fb21a047064bdd8dd62f72843c4b5250d3b461d391511da2021c17c9349200141f62338465040600e2837c6cf238120ae41586292c2d41b61d692989e5f1ad479750679856219233ac4130ce941863379400a09b0e449de50438dea1b3425592a32bfd3f8e5d58fe28c3f187c91c503d8ffe0f7281bc26b03fa2522768d2d31da249c49aa47618e061d82819c6b9274d08b611693a08f97092c3e550278ca64582811c84310e24ef2810d6ab020245449a44ffb9ff641d280dd09d2a26343a7ffcdeb1b9b1c64687cdcd1b16364c0cf8d6e99ff41ec7ff8f6499a7323c0ce8cd2995748549a446799a1e) (ReplayFast.packedGroup 6 0x51c399935b2b8a161c0e4892115b22a5441194ef26920e844584a9592520b4411c87e907a22a5a490c28d023e1cd40ff8a790e66161c0e4814b0b3e1bbc0a3872f26b6571454a8a9b10462484a0d8239152e18441cb860d1ad92a6e55a8356952b18ccaa5819892430f441d087e90a9e021c11b4823881647d469b83d1104507fe146873503fe167c465d2151bfd07fe146811f0b3e5714b13873526b607fc465912100322482465c28d0b3e54fcae2962726b61bbc89089210816026496781cf23be052c0cc941b0cfe1376a7788b1269107fe14684b1023e167ca9f87330e6a4d6cae286ef0b1207fc1c283d11196052c54d83a11df2072426e95c11af22b6c05483570c222ad456492ab0c1a01f424e82e915292b2643688650f52472c1478ac9287a2a8a56dc28d0962167c08f87350e6607fc2c488cb02962a6ca9f86ef1df2139c92e4ac997f22fcca768a92956b12745744a9f8962595cae04a9b8b1212c4377859f0e5e18f437f81991b42026454d48cb89621bbc2cf872f0c7a54fc37f852b039e137415d8ef9119507fe39a87330b120a3425886ef0b3e1cbc321811f2a7e5714b13935b153e506c0c18187238a19fc89086b1229613d40ff91df1676578254fc7350e66162414684b10dde167c397863d0c864d6c08f95c50dfe2a7c1ee95c70296235416881991b42026426e95c129f62e242134a9f8e6a1ccc2c4828d09621bbc2cf872f0c7a190cae296270dfe0f5c1b6813b04b63684a8a8a9b89ce122254bd02f211e0b147354a919c4e3efc1628f9295133eec0ce8dc094f71c6c20586b10fa302643e841f98b9e490415d96a91a5213240fc4a79a6b65714377859f2bc2022493d95d894eb50d4a1f852a94db3edc770819d1b7929ae21f874e94cb01440268e46949312242c549d58dde14ac344937a828f04e409b9301028d208621f853a823f0a34ae286ef0b3e047c9ad87350e66589c0f183db07a6208455d8a49097206f44ea4a49851a57142c381bf0fd208e44b4d41b05a1208639a811f037a2082492caa11659208614684b10dde167c0e889250a56062c2998357166e2cac410943c823f06f408f4783a1361a3482741a79dda0c74807411f87a60f6c1ec81e3051a167cae296270e661cd4377872f0c864d6c0e881ab12d2062c0c1941b238a04c411c81bf0d621b142958c0726a214c422381271a0618442ab823b07be099410b84c509ee1fbc2c480a908d6047c0d383970636183445b8a491d3d069e0d3878310e24aac30690931ec229261a68b7a823f020c80183970c1a411c77390811cce00f408f843901d248f24b4c1e3051a167cae296270dde24a4492949312d2161c25c89d58d122616298896da53a049a4b4d073211e3d74777834d02462da2492c6ef0b3e1cbc320935b0dfe12c4a74852b088e109c8f584dd0fee2352490c4b1217213c2409c2730cca1fbc656864c8c5712cc2794559a84239520f6c10103da4dd224bcb5d092e2d92257cdb10e323f22148c08522410a36148828d091712745f04291949212ba146c683093a12bc3998b2b05221a0c14684af17f6122c4098b9489170e8c8a8870e85231a0c2d6828d0ab216842a686211656459c783812317b10a3659584af09160a44315858320da2fec4928921172a2a4cb0a828d17e518ae387868289172cac5f48683095e18ac2bd91670915203e7828fe9033a3792245c6210b5a15342458bd88c57156c34146218a6a2f62148c4af0746506c1488ed122a2085ca77818b101d0a4659591670d0616b42a6818b0b422f5c29a8290895f0bfc24e84ae899716bc7e444af965612bc2658be0895f0bfc24e84ae8997127417f44af97f225a425782ff255621948e583970d9e132c5f486211729132e955886b0ff6132c2ad96b917b1156e2508bb8895f062c95588652396194c5f484af0ab618ac5ee8b6492d359bc17f47fd87761ff4b3948138712204a4a6cbad155a2c045c19157187924ae2578a9a92530e5c1c48bac91bb0e44532422f845e2eb23bcc77921b1213e1cc9273155120ae4c2839707222ad2409c303105517fe2ff881288cf213c2338b1c909f0e4c1c483971511211e1e89058904b2094494839714e9208e161812a8f5712bc42746f981825a7c06146939dc63ee40ce8dbe8d070d5c39b82fe8cd736ec8aa8fb08a7b1b8c29e42ff86ae1cd417f45ff872e0e6453545cb8d261be22b0d30325ca2a3220fc68311b10bfe010835703ca0bfc20f818b0bfe499c9568267030619ac2e5856107321eac329917f155d1eae1cc8a928b97499c13392ad0f5615868fe8c6b1046306422d84af0ac2209c41485cb10fa585461d4823929a2f8a3d5d2ad23fa31ac32993bd10ca472c3d5845b2caa211a3d5d3bd10ca433c9568c6b17f6585446e466b8cd61eac612466ba4ce09f413f92ad073e30941418c6b17d2309c60886530dc6483457b887b28021ea4551894311fa0a3c2be89eb015216e480d45ff86ae00840c582ff0bfe19ac33a87bf08b619c44128823102520965a4839315611efe5968393152919d61cc83970ca629d48bf8a688cd700840c585ff0cd630645f0873b183519ae3358c432c2a21dc8b8969b17f119ae32993bd0f7e2194867961517f519861cc839714d917fe6088c2717d219d4906441f86ae008417f866b24ce4ab40c58267104a)) (q (ReplayFast.packedGroup 6 0xaa40e7952f01f2547454a819911aa469c23a86b30d6a2874083810d263a4e4448b9393084e3c0c15e82d9085e29c407b80f51d8129c65338051009e4cc400e8f3294cf1cf4a2b874d0eea1e440a081dd1e2524a6080892894bb14a402d86f1173d23360ec83dd11ba0a3400d81d9023e1ce42df852900b616141eb813b2a5e4d2454a88d505a211f43788a5d04de109c46682b294bb0a3400d81d9023e1ce42df8a5c91bb0a3400d81d9023e1ce42df852900b6161446e83d12a5e2a5446a82d10de2297413781f92296109c2c58489011e516a52ed52f0a52016c54a86f111aa553c8d148ed91da051a46ec01b03b2161445888dd12530bccaf048dd91621fbc1588e172bc11616146858502963f040ec83b10b0a50d400d8d0e8b0b047c39c85bf00360a34294805b0b0a153c46a8b9f01121bc42134585823e1ce42df801b0b0a006c0ec83b122ce343a2c2c585051917d601b8033084e023409845858a5223540fc446788ce24a446e41f991da1bc4b2c8427011a44820ecc1d9023e170c39c83d300360a340fc858508ea17d4a0d8183037e06f404c8773040e4b4c3d988db0d721b143438d0b0a6117d60de828d023e170c39c86fd03b2006c0f1854f0e220f4c0fc8585017206641ec83db097a06fc46d85f50356400c063917a8c4b47e406e44a3965e2d1c58d8b371812189458641f9a2a255220ecc11f0b861ce40ec81bd0e2a0f4c0f0801b051a07e42c28a5d058e120c8e288590d721b1460341f987a6047c2e18a6683b306f408f85c30e720f4c1ed81e100360a340ec90f714e216145d982c7079a14a20ecc1bd037e170c1ed81e100360a340fc84a30b0a076452ec3cd0fe74cfc29444a3823e006c2e183d90e7206fc0fc83db05b60944b5083d322a22a0c7fd84a283f3047c2e1873907a60f6c1ec81e1003607e45838a5d06ae1fcc9b28e628fe70b4410b96a122a21fca583c2d10b8607e40de81bf07a60f6c1ec801b035629c494e8231200529c608f8a678e721d468a88dfe8beb0b443a882390de236820fcc2d1037a06fc08f85c30e721c4438a86fd07a60f6c1ec801b051a06ac2948a6703f2400c52e8b3314e20e3458a8b1724422c7a0fcc2390de217d40fc4a67851a006c0de85292d42047c2e187390e220f4c2589151001e13d23f9ca5d1b1a1fcc2508a6683b312240ec4a839506128a52ecb0714b92ece87b933f058d2c1e1c68393160d2d0e5a18dee973f026454a4b9ba28a0fb432591c49723093c1218da50cd52de65bc8fb696f7388c3468e3496f3058c0b38eb0965b354c5968e2e96db10e422090ba96c32d84029804d1cf92d86292955896b747240f782cc96b321346bb819d1e252d0e701819f1c7929e653c8fc4952b0b4466a814b033118de6d085270c6e2a5259cc5af033e3c1a59ac04f009a3842596c19d1c012c8625785af213122164428ea902ca3f12564c051009a3922442c16902c23bb2305c3dd02761e0c2a7401b851a165c00d917a85df0bbc5a34507a57a3c5220ac11f0e71006e1468597003637fa0d3c6f10d0d006e1468597023e2c840e0828d0b2e047c39c86fd0e22454400d850f1bee141c94e81a7082a11d4973820705e61e546d0868728364b6c1189328882b0a342cb81c1039a047c39c86fd0e22454400d8507034e0f5c94e927b0a1e459c0e584fb03561b6c7e69143082a506c1c08215282e146417e82bd0c15105608f87390e221bf47e68da0834f4a7481e401b851a165c08f87390e22006c0d381ed8dfa0264973820705e607b434386f105760664a0d92d31a161b1447341a787ae0a342cb811f0e7245448b381c1082a506c0d3932d0a330d7c0cf81a11aca0c646af41a7834e0d5a20ac1c1051a165c08f873922a2459c36d81cd05a20d5c0d38b351505069e1eb866b265a069a00dc28d0b2e047c39c915122ce1c540e581cd03820f7400d941b0306061c09d851919a2118c01c87830a9e10523c1c88525a5105639c83dd08d613ec36d83f52002120c6cd83e307fa4844a81810f06ae10541c98d708a3301e403b836c80370b440e083dd051a165c08f873922a2459c38881cb039a2cb404c847908ea06641ab813b2222236c00d80c7871258da00dc28102324c8437e801b2a120aec28c86f10d0e08e4063931d0c220934445878311ea16bc7df8f171d5205645644b2d839a07041468597023e1ce48a891670db62cb45998b35a07e3782599c39307122a1a596c1c1051a165c08f873922a2459c1fa86db039a4c840e584fb03560d5c5968d891c4e3c5c7548095058632f40664415965a36247138f831f860254a6f82c308292cb62d78a7896431c6439c4a8387120e4c5414b1d893a2e52589d41f05e64e4a56dce691eb600448164ac9a8ae36ac542c2c31c912a0e542849d15052ad699f852c910b528ca83460b8cd60d7c442819d1d2a37ec30581449027081c40941a79ace069a54ad14b1f9a139253cceed033a3722490c5e90d0d07fe784909c823f047c39a917a823f0a34377859f0e5e1ccc39a935b023e57140ff8147124258340c5858d12522a6c54a801927d6452c6bc8ab5255629e40548488956b30345d68b83187a048c1d9821f1d912a5668780a914f24aac6068bad1706048c1d98ee894f3219443790ff0f02580c0d4812317392486146811f0e6a07fc53c859f0dde) (q (ReplayFast.packedGroup 6 0x7e45cd955711cd07e601c8d0b083a462a0fac25303ea08d48e28d0b2289069e0ec800907a207246a3828d003601bca9f941b030e334436d83d7023e1ce42df8755007e16b427d81ab03f2451447384a52456471c3788b892316043c30681a70cc244fc19b8a7883f3076400483d10392351c146814900de060ca0d801b2a7e061c01c86db07ae047c39c85bf0eaa00fc69a87030b5a13ec0d58d0b07c610741f48cb3194a462c343810f034e40ac89f81f9092a162c262860d0e9e198453c41f986be1c0c1c082c90c99069e3aa803f03ba1e440d38519033e06843308d611b0a35120d3ca790cd62b249a6400983b2006c146811f0e7216fc2d684fb03564b640d3943522ce447489088ed0a521314274808d0116055c3788ad70c323c0c0fc85f507be08d40049331227e01cc3a787ed1fb63e1c7f685d507f1002656b81dd0f22206400490070e9a14dc0278f4a801307743c7875715ae00220d3c06f030e076400d953f051a047c39c85bf034e0f3c09d941b0d66073c66a86b924560372330c6750cc11ace08f801b03b21ce42df806f034e0f3c146814906da098c1f2c10f04531a341fa41a7830e060ca9f8d35051a1c0c0d583dd06fe0e841be81a70a5208a41f1803903f60f94b2c858a8c6f110421f8ef50572051453643e588ee11c41f242298a521d5401f92d90b5a13ec1149431024245041558f391e52161434680431d2e3c4a2c2cef521e63c8a16cc8190e9a013c78e8e8f05b23c6a090c755007e4b640ee878d0f221dd411385850c022d640904585a5b21d342c2804f16b23a422c2c74d009e1a3415ccd7f033a3a7a114c5290eaa00fc96c84fb03f633546688d0b0d5213d42c5848905ba18447c0822926620aac39e87751e722d64426938c84531d5401f92d903ba1e343c787910eea1d5c114900716b21d340278e9084531d5401f80098012089ca2c400980a2013c0048f251aea242479b41a7851a05240e4810504520ae40d38ecb1c7911167118fa9009a0cda1f2c3e3088a44ec21341a783f6069c3b683e50c9a11dc31b42b99d861d5401f92d9051a161415c858b096213d435488e7286238f2303cb7b0d1a0b0c77a42b9839216b427d846b0afa0ae41558ec30eaa4b6451880448b0b0aac0e485ad09f607ec815876d00e60f7c40284950b16131429b8fdb113e363a24ac57d092908a60e48105051a05243aa803f25b216b427d81ab03ba1e442c282290b161314ab786371d96071c3aa92d90c0e1aca31bc1a724a508a60e48105029216b423b84710c9a069c76582291dfe0484300891c8453072408281491d961d5496c81ab03ba1e4401f8229111e013420cc6070e9908a60e4810502923b2c96c81ab007e54fc27d84190c6e10bc048822904561a1a303c441087e432220cc46b0eaa06ac0ee803f2a7e13ec3b68cd107c6239c3788239057a007431b89150c0e0a1c20c8e42834f54fc16d81fb0eda33441f181a711cd16162d6875525b206ac0ee879103920a3401f84fb0b0a162c26284b109ea1aa447386690d5650c40e386b3200e50c427d88cc8d672064359874c919b07743c88819044e5164359c537009a2cb2355c2db03f61db468583e9246116162d681ab039205242be849503f616146a78601848a2c8c1258d688b0b1d5496c81dd0f22041401f85850c02401c3a6804d111d18064749127085e3a843a645858eaa07743c78757007e161430046378eaa516402691dd165918060ee878f0eae089ca2c804d00121a3473d8e43121235622c2c8e9224e10bca2c8053009a002473b8e3f1212354224ac1c92a7e1db46688494878f0afc1a583c685b3131c29b406f851a0b640a58fc100dd0116022803d00823ab2022cb612ab229ac75784c70089132640c874d0a6e01440268e4c892b36bc15cc6dd0a390aae21f84391fb5089e21f8b6c80ff09bc9c9406f85b250d414681490296015c2c28281023e1ce42df85ad03b2006c27d81ab00fe0f3c1e892d90392066426481050eaa01bc15582652392089c616901f0572162c262800f1ad618046b590070929180650e902b11990ae6470914b0905099696681ef05b5089e8e486010d0e089c2c584b11fce149c3599612844f3f34b0986ab0d661af431b406f8eaa029408282d125b20a0414684fb035600fc15c88d1056a162ca1c84c504ca1bc44738421001e443c11d8a5d14e2089c037905f092b24a4028804d1c8901be96c8a1d20562a54494849500dd2a568158a6b1f2d29c65388de1008529c66f0872894bb1d545368a49009a29aa524cd4d1bf206747124265807e1d5408292d9051a13ec0d582390c22071c1328091085e24a4028804d2056391450eccd300391d563aa91d516f124a696c874d0e9e1e440ee8fea91c31bc42be8bb7267e1222300c6f12652149c30094890962292224ac051057e0d2c6d58ac5092a2b0a46ec20901212336535868d1fd9139611c8237005e021c06e42b98962162c46888e119a101fe16c828d0292015c2c2811f0e7216fc0ec946f03922354168903f154e0be4652823100fe1bc421088e70c024ca435784b10c6653e4272858a80ff0b642c2828d02920764a1a8aa705f2052c0cc80a5039240fc168811f042a0ae4327861100fe043a16cc5850502047c39c85bf0b5a076400d828d09f606ac294805b11ba297449488cd079e) (ReplayFast.packedGroup 6 0x7408f828d0e72408453d92db006a041c0c1814b1ada556c98e939323be222c22089170012047c14684fb035607b407c8e3901ea487a063c1d7045a0074004811f051a031c205943522ce448439c808d09624a648a886d716ae13bc203800f11aa14b435c922a85431b1425e87d0818f075c97382a7052a08b400e8009023e1ce438d86b1238a0d5c6ea8dfd018e0bba116c3d103af0074004804503ae102c08f87390ea2459a0ebc1d7282a075c022801d0012047c14687390e261c5c1d19167096213bc890810d11aa0b4404680772a7a101a0ebc04525b20074004811f051a08b45da945d0e720f3c37e83ad0746075c2588deb0a1e36820ebc12b0d26092c16891f5051a13ec0d5927b253a08446aa81cd039637dc69b89171a92075c5d5834d0866123c003422d823e007439c83ad079e0114004812b0d26092c0d5880f06ae36c42d781cd0396075c128807e82830c9410a814080cb0d34440404581320074004811f0e720114116806511aa0b4404b9299064a49ec94e955b1d6e532c9b5406587ba05fc032422d8012007408f8739008a0264146822d25321994192860b0d521abc16888e7267e0f74a27936b11623ada116c04515f2153a022c01d023e1ce437e8009051a4d7c1e783ad07461c4ca0f854f1f822e9c0228089010e08b493d824da7b2450a116c2d104220a340a58009035608b476181d6845b0024146811f003a1ce41ab93150dfa51e415d86f10c3207663468ea6803b007414685970012171c29f93011bd500761468009003a165c2e385450a8e4b9c0b8d53f1949007639b801c82834dac98340f9acd23d7203fce311f323c7c7dc80111f55007600e828d0b2e00242e385470a8a0f743d28065008a03e4931825b00fe5452032d1af00c9007614685970012171c2a385450a7e4c041e781411f8223541d8804502960a0414d82a901f25474931823b0b2e171c2a285ad0356468c15e822d084e245c0eb895b01ea077400e879302e241920ebcf1f1f123ee475991e71fa5050614685972a7e171c29f8d350742507c0e785170a161b7477e406fa63a144c812801b03ba1e44456874c8037059c0b09594801300240ec806f00361c640a08d0f286a0434896414180120764037801b028254fc38c828d2836061c6688dcd22ce448453a8ed10d7248ac5ab414180de00240ec801b028244747ff406f80121c4438c81d90036047c146806f03ae2c4c02241ed86be128a0ebd53f0202506c0c1809920424b9c9a491a7007233441798daf2b8e50cc0f6406f80121cdc38a871903b2006c146860b00de05040bf80452a3a454494e836c82830764004871907b9025e04c911129de454493d406f851a076400487190e2a182c39b801b09f606ac1ee8045283e03e404b951d050255348a884750c4a51a40e482d11f821844a148357020e089ca27895b0282075c70a806e83af075c0a2cadd1fde057c7474141849a41a47be406f80de2ce4590406fa66212bc8b587490ef61e5c0a281411d1e21747874045839e052c7e0400983b2006c08f828d0e7216fc037953f00120f1c0a58149008a0f44080941b0a9e02649698ca5007210748a24045854201121e3d53f039e54bca0f83a125a6506c35c8cd485430a841d092d329460f72150c54f010e0862022c7390b7e01941ee83a1283e073ca1a804480cb0f3c09d854f04e65452022d53f1a6a1c0c2d684fb03560f743aa83a1283e4c8404c935f06fe53bc2a7846b08f211d42be847d12b64dd403281a70dba071c28e81fb11ea1d343c881dd008907ee029804d1c7e39dca178e82834f17ac9ef4065829654fc0fd876d19a21aac1f6400980de076400d953f1a6a1c0c08f87390b7e0a34004806507a20964a0d821125a609cc17982a11a0645141f4842324610196004806f06de047c39c85bf0b5a076400d828d09f606ac96c83f907ba0e8412881a7286a23b4378916722421314274808d0116055c30c901f0cb20194998913f0e7a1d3c3a98fb71f2e3f441e38fa880cb407c0ee878d0f261dd40328380834f01bc00483f9023e1ce42df81d9034e0f7a1fcc3cf04b6506c10a43df851a16b496c84fb03560f743aa83a104a24f3480f800311e64cc489f873d0eea23cc96c8f391e522d64346858480071d540ee878d0eea000c31b838183ba1e441c0874c800700f401d80030282356a1c0c051009e477479d422396b23a920fcc14510720afc4268f18828b3c444268ea280cb0194111843f20fe3da40a290a2834f0024037828d03b205240d383dd28362a9c6cd41a780de0a3400481d9023e1ce42d685bf03922d6c96c801b2a7e34d438184fb03560f3c1d0837d0eaa069c25293cd203e0cdc47981f8866f407c252875525b207743c88419007a00ec6b741f59ad623d43a641a78eaa0414146814925b213ec616851d203e07d46b581a7205607e689f8073100a14ec7f541a783ea35ac0828c2d203e1d540d341f589ce1b720d3d2d9035607743c8828d09f61b7426284c9119a401a004c06f023e1ce400d828d00120f440c181a7286a23b409886b90116021491591c705f9069e037800907a2060ca0d83d703b2006ca9f811f0e7216fc14681870072069c2949137083a32ccae341a7851a006c08f87390b7e01bc00483d12836060c0ec818703ea54fc01c8cd107ae069c11d8b91021e)))) (q (q (ReplayFast.packedGroup 6 0x29541e083bb144910ee0048194886716bc1ab4423830e00e20a2c1450ab1108676984e11f490ae615c8f22840b0b0c15f8204803b00747d444159b723b6c0ce8fae882735840d18d8287f33bec0ce8fd487d3003c35c852c87bf0aec7e0426384c655721eac27324d90ab621f80648543061ca0d91c50d720a8214bc297055a3d6c1a7902c854b0f7c4b682a4875f127400d406582ba019214ad43905290d8655182e915ed0cde04c858b017e1c042b493df0bd208f218acb2516362d1455d841316550b6635786bd0d6e1b0425895a2855f06746f342ab849e237a0a3c14714e90926127824920090a5e156834d06963cd2146c40b223a0f72138c727211d01fe09c8137010a559a008c01100fd08ae8148ecf1ea908a61e783d90815088e258852907be14acb2d84ee840b334c71041fb9cb224f472d41f99796387c4eb8e2a83d73dfc4eb8fa480234c546c085af1ee640e40089082834f095419841718dca08b20a3c4b1028d05265448ee4828b0afc5424143a0e22b6c8244121a05a41241608e68823f3d1c49e8f4881a7132c84c40c79b4e3b1c0ce8f9280df1c0cae8406d9932320465b8cbb2896479a02fce9902890026004805f00060a34b0c8dfe80bf000c20a401d9daa06746d9401b95422e5c4924003851a00249ee8bf10b361c040f2818b0e6e000c88986390c8219148b3805f0b8e15142a3817100364fec095953f1862082430d8dac8037079414680090b364f7425580090e020a349ee81e50b36062c39b8003222618e4320864517e2459c02f81852a2e015c0a481c9186207ac00e8545269e56448258ca500364fec08288dc80370a3488986410e024f740f2818b0c7219145f8916700be0a040c285ad03561b9c26e808702760aa403686dd0c364424781831500364c74990806f03ba23d41f4406fa6423f644638419075d01b61409167035601bc00dc01b00da17c40638eaf1be6034c75540c782c63ee2037c28d22ce4c7499082810b3606ac03793211fb228c476187490f2e08147c5405f876256f4205401d80120a342cd800303ca171a001c009051a2fc48b3828d0012166c2d68bf127ba07942df801d0a5254d425580030e6e017c9f185ad03ca1cdc2df8003003a0a3400493dd17e2166c2949535023e12ac02f818b05621fbc36d8e171bc1017e6b5828d0012166c29484b90a561bc40c5811f09f606ac233888514f2371c21d812107ae176433581cf0db6378407e805f05ea3244087824f018e3c5c07a838082430f74114810f089248ca00ec1e5051a00249ee800309ba50d42cd8d0e8007002414685bf0e6e166c0c581e527ba2fc425c83d1079e0ec4140801d039e14ac29491672a3a1bc4a9a81e525b216b414684fb0356069c15e800307aa50c41138f03024235ac3aa82d90f720bc40218f1302863a948f38f9e80070af46b592d90eaa184480f822700064cc439e94570eea088a0d3cd6b03ca4b643aa85ad09f606ac8d184e527be3e04113800326621cf43ba822303f2515a00ed435051a1cdc004818b07620f3c1e885bf03ca4f745f885ad09f6007413782bd0eaa0a040d581c9264250e416d8931259a099414a93490112021c0d39153006e1014213931d044e07ec0e394570e9a50ac222401da86a002414681e50b3654fc673873703160ec414083cf07a216fc9ee8bf10b5a1c0408f84fb035615a40e4822b0d0e0a5c11e8271007e0aac157801d10ce446c59542af855e436c11b8336803b4c843aa82811d863f8400e82af811e103200ec23700390aaea1a803f03924c843aa828d050213ec0d58611038e089c0fd874d0f220774222860728ad09c60e48105264250d43aa828d029206aca9a8d79263a09c402182af047628741558e2911ee3e52157c04319221ca2138c1c9264250d43aa828d0292166c0d5827104760abc50e8d4e855f4c749908755055640ac20c874b02863e7c3e78eb906c109c698e810526421d542cd953f09f606ac0488c91085e10747c0801d1a3a07ac211423d85360abc326422b87a207940e49321001215a41e785bf286a1d5414681490b3654fc673873703160ec414093dd17e216b425c8701023e06ac2ee86f11726149c68e9535084207ac13883f9020a35ac048823b0456082421182ab205608f43a48eab1f0a3ecc3cb9368884735ac50e81dd20be0fa211ed3210eaa0aac20c81431f1e3dfc75c823c883340ac8a643f9a6421d5414084fb03560aa4157931d227619344908f03044e0fa40ee8445003a4f6a1f4c78f0f221e5c3a68051009a299471b93691be90076815914d0889002600e96a100110f1e3f4882a854314a402d8cd4801300740e082a10012007408f83c707a61ce414683e907f212c42a09151219a1b5c31d84f7080e003ca7486b9238a23521fcc3c7023e1ce400e83d300120a341f482a103c2155c22382a50e36198c6ff42a1803a07041468009078e047c39c918305420a341f487f285430f1c08f8739003a0f4c004828d1bfe198c24092490e361aa415043e9837a0072150c1bd054214aa1efc6a90d5e14aa1e3c1e500390d9678590c7098e42f2177c52900b61bc49d18cd4852b09bc13282b480030d34000422d8dc22dfa0f6d0591ce241e47b180112069075e1928738818f0d341b2401d845a002406394150816075c6e182f305f20a7c153829507ae) (q (ReplayFast.packedGroup 6 0x8045e58c351b0e3c8c71a8fd71c120002100c1a10b5e37a20f6cb3520ee373c7379015048e24120f5c0610012049403287390e5a15940679561297e1f4c0f5922b05ea0bdc35886c5023223640c9847709ea143400a41eb8e721cb4ab094bf00121594a7a87d3024a1c0c2d181eb238a1ac408c8859240619341498b8908ee4d748fb810f1ea251cc1ab835f235107aeb1f84e7058d033e03083dd223a0fd4131868d021d0196030806507b6200409280092526033c13c922b05b624c486940cf8012033c7b796a1154a0c82067c80100124a4c092941b2d421ce40d3821107b233cc19081eb12f208c406741eba0e641447778dcb1cd640449538287058629620d3d2d326aa0ac2067c7e9157212741cb8aea80df0e5c1cc89fa80cb0184092840b286a44848b3941500ee0a3403287332d4a454436b85db16ae491c16c83e924550196092806108160a34890808d00121ce4032935d243a102ca0a916722422d5c91591d907de0af4a0d871d00ee0434a1a836f1a8e134c88283e30072024c0678dfd093a01ba067c009034d01be3ad8d8107960b5c0674065824a018420587390e5a506c8908077021a480c6ff406187a604941d1800900de01848b3806509d6135c4d5872b0e7101960309121011601bc004810d0326590488e9435023a53d4092837f07460e1438183d10e721cb417092410462193c03281ed0fd2283450b8a0b1d9e0c041914065a86a1d6a030c00900de53d4092837d06fe0e8c1d083850e060dbc10094bf2ac211ac2628217007e0f441e787390e561cb438e92d9099e1d542d184fb096231fc27380612c8248a490d810702260af45b781c7044e019402183cb0fce1d3499a889d113622ac30b88a480cb089c0e392d9007e010c03282b90d1a12347894065835e0194794406180120b840308073830228ea030d56109ce00242d184fb0e3a53d4a5f8217098a11ac092836f00c2044c2908193012601cc0f58181893a0d5a039c6510c06184497f85dd085e01cc338849d0f4e50f44138829102221bc34793bd15f501ce3aa92d9007e01cc761860103aa2ca400e407388320754518874d00e61d8c3f5841b1c5a3e9c7e782c301a1018608284fb0eaa4b6401f84c5111a06041e48c91286208ec04183af093612743a780611ba50ebe04192d9078e0eba20cd55912a225144728863117907ae11381c70eaa4b6420c8421082a4cd440684a703aa388c02681ea8833010c34684191c6a181c80b8d94883306c46ae8e0680871ca402143c983a61a3477a82b9035e30d21d7ca49075e06c40d98f14878f020c3aa92d9007e074c1d78061087e4d64aac875303aa10646b982e907910ebe3aa803f1ba6374421f94cd2ab21dbc0ea8eab1e32446c7984201824a0e8c39c83d1079e1cb409582010012486c153cb6f1b5908060958693049604948fa873900120dfc69b82e1058612943aa8357093a0134407843f120a36440d885af142501be092837d07460e8438185650ad615b40c783d10e721cac2cc872d1dfa01bc100912122ce13b404284170cd1080609586dd0cd21204201925125fe36b20d3c75b1496287c5018617148d05067d9834f1f2904960d382a7087600248909167282a1df4904856b011a04948a884e0824b00240a082a7282a48241008125034e119c27b420180120a9c21d9167282a48240a08125034e19dc10084f6864b39d47b38fd6854f05041ed81410876069c1d7810100121df42b685650ad625549739349004e044c14f83d7064a166439682a70b9e52ec3088b411ad90c9639c8677064a1aa45f7955b09ca176a1d7c5650815069e1e8814180120504212847d223a069a1b6c08d011e0db2100c3af136d069e2128141087600242b280b7079e13242cc8733266604ec100854f0166069c1e384f79baa0d5a264c141079e00242128955022602dc21d8565027613742a787392666579c0d3944f04c61aa49448d6d0bf61d6c22e44258282002488e9209045109ee5d884f7105509369e383b915b108f62cc8014828310ec0a0859900121df42b68565016e08f494991bf1002109426487330e5a093413d8231231a18643f4882b0a310936400824d220a144c23385199fea4142289c009252602cca0682371f4113261e9823d87ba002421d85650ada050438084c90e661cb41d8823d0b9e18446a09473295913260a08733087615942b6944d0761093600491bf2526186a0f8d27b0c290506004824d237e4a4c21d877d0aca02dc0f887732a9213240a0873883e3002405b843b0aca1df412691bf252607c410884c90e723f7c203861b1ac62a0c7fa450f8d1a0d920f8c56525260f4c0f8873889ef0eec56a839721f913261e9824d88760024264856d0aca1ce4126840b0e2e47d4242901311760ef49e3424d8e7210ec2b2856d001216a4264870112aa0464126800901321ce43be83dd075a1c5c2a780c108fe022420444e5aab62ad2126c6d7049a460a0c0c54303011326004843b282a459c2b29121011a15ac3be84c90e72138636b92448993132421d87390997198c2bd95be8993002425544af8fd2004450944ab821a2552252c019002904960818124894748b451b44958b0e3f9c9ba447d81fe58e2153c2a702021694ab48c830f2909ee05982e104f6551223cc7330b4d11d651c8a2d144e27fc9c24445942a) (ReplayFast.packedGroup 6 0x1744a8e858b19ce091c216944905c22cc220dd5a119d9106668c8415800a350c62f8d9d19b110263238635056a57a455442418482093c1218cde848334441208cec87eb137c36185d3287e0d0498596b3040e3f342c643e98b9e26544cb899b28ce20fa0b3c0050082059a1f1c98d0942264a1efc285051231320b3d18902c2059a1e5c6b50d821aec2e986ad28ee3aea0b3c16719110f1e07a91b4875f32c4a41969715510a1e239828700090d8e0028c55199e2e2c68d435f81ea32d40778c4a865b174c995432b81ea03dc65a4323999e31b467043219a2a346c4968c8a84930924adc82451999057e565815e85bb00141f786450d763cbcace8eb684c7098c2eb8cc085b3014c0268c7485af10e400242b98fc2522a149c00507de0434a898e9328890a361c88af522dd0a1e6588cb9189636746634125824a3302094c4c70251098e0b58169196d0926adc8cee848f174c2e8818f19ed08165ef8c7a83f752bc002804101ea07d63a78d3a82bf33040af8c9883db01440278c9a83d700140208b61000a01048bb84c71929049662d81a11a29047e2d685970041040e089895481db009c03b813281cf3e741628e34819b06549a291468107177c49c401187a6004200ec07b00f24652008c011039600041d58739079e004400e839f01ce020a008c3d100020e7c1d483ab003a18f432385cf0ba6033439c859f0b3a0d5c1e780ed039a0d8c0d5800507de073400885870b1217dc7e08fcc81db173c308800507de33e403486b50d86174c9be854d042608d495984df19ba330c6748de31a46329c67e8d0d19ae0d3c48740cd80020e7c1d58739019a039e2cc8194819b00041d58739003a0e7c31e8647094a033469282dd28fa021c90d40cd8b9e174c00082830472482435a86c10d861aec85b922906ae1fa45778fc6810705b41d486c30ba60d14a798212803b0f4c00e40338a46146c62c401d80020074196839f07560a0c04181250dfe16742cf80cd01ce1cac363861f0066136424040e7803a0434000839f010604942ce80e70dfe0eac39686692c25020e00e8001073e0cb41418195191a15ac0f6401d824a00740008083073e03362ce86ff00020a0c39583de8107049437f801d00020e7c14189550e560aea00ec3cf07a20494123872b0e5a00041d581030b3a161c262858908d6167c1ab86ff035607ac1cf80e705060c5c0e681cb11aa0b44a4c82bb01da0b8448b8477033235ac04982490106098c19582132a4e1bdc267823b085a089c0fa916b0ec61dbc02180cd023e108420a81fb003a534c9cd8e611dbd03360768205019a2dec2d78b2c84c70a0c1a286c504c5092611882490472023c9d84103848e07ac00081cd0396040c1e783d10d2634dc8fa812b05861cb417087a31a91098e25284f4848f00041cf9209048d09268e485532485091e000839f07560a0c0ca8c8d23ea0f4409587390e5a1cac2cc82bb2356064404f91b71a6e1d6c1618a1484030a0c81941f9849e09041238ff683db1b1c395812483d700041cf81250c8618ec00082830e5652620e3c4df0a99069e475911e824b0004081c3ab0e71039e1d48000812f18845f0407f896e13ca009c0e70586004a019c5632385000609280330d86191c8e28125074600cc00283ef0c7a191c00081250e0601fc39c8099291a53bc2a78ef71d260634252849480ff0e8409240618df2454403f40378726288a019c001024a1c0c004803301fe55243b983d5006e01844819375062643d201bc125000200cc3b983a12a92199c07f83d50012328403b80990e72471c08c88590e5a44c2019c00900661ccc0d38033024a0e8c000810329de45442a7808500ea022433180970e66002438d85db0d521abc01b8409267e00d45d24037806e11fa081c0330e66002408181a78aca169a081c033024a01861d18ec4806f15b42d3403380020494381800926661ce4396810329de4b9c2a782cd0112021c042813b222a0f741bf9375006612940304033846208dc01b803329ea01943fb858082070e848e384dd023201943d940cf94521b9452a40a7a94e312c65c81a319010196053856d032501863ad84ae800300043618647024a47141d1870300c2018e7e694be80c30f4ca2e8f2f22ce001ea2f8cc280030024032856508f2049403080650aca0004031800929ea52fc9478007020607a40678b5719e6169a067c27329f5018e0f58c52800f0024000929300ca1594a7a812500c21ce439681a7042246fca5f95610c36071c8b4870319e608c4ac985a3084e13ec258800708ee11c4273963f0c99001e00491bf2526186cb5081d1024a0b1c47a91c50d6213d4299950b0c2a038c003860d06ae16c441891d7109e4ef2003c007093a25e40314007800e1efc1cb839914d1001e7799077212a3d8414b8163000d000600480650aca11e4004812500c201942b280cf03da0f5c00041eda1c607aeb20831324550006092806100ca159400480cf2ac21314a5f846b29ea1f4c381836f0e721c74395872d03d650d40869121282a13ac27484d70326480c04681570d8e3f740498b5726ba0af40c082271a8e2b5c00081ed12f208045e58d871c1207e43a6876301a108066a381a10b5e27f46de8ddb1b3e093c4eb41ed966a09243a5874d0fca1d8c0688e111cd207e40d783ca8003089c6a381ed12f2))) (q (ReplayFast.packedGroup 6 0x159488740458016016c2da86c10d6a301c02b85bf003f512449f400b80160f6c031400b80a2081c0058063008a007c2e983d900c2084c89c8087252653040d5801702de19e2030c06100c6014402282070016531c0ee841880c7018c0058045003e1ad436081c70f3a111ca4f853080c70114a4e801f06ad002e00583db001601140318051040e01aca6380ab18a210541b1406b840e1dca028c045003e0142031c3d3001701ac03180a700161b0c036841102cd01b61eb800a80d7002c973801f008a081c028406387a2002e3238635298e018403182b7014e0d7c055810b18a20d8c1ef8aa902ee0f7c0028cdb192e31849848245001605848d883f100d5018e03083dd00c2011400f86b50c7a018c05582070385018e03086c3068e026411c4061803e011438c80518d6a18f40e1404580da0f6c0af8125298e01b400f800507de1b0c67c817500c6081cb5981df07ea0d041318061050e5bdc1208051008a51b4a5841df87ae01b20bac12500da007c361800100c6081c0f6406380c6057e00f806d024a057c1eb841082bf07d436185d30002029c9858346824b0f44036c06d02be081c00f94c70e3204940ee85d307b23f340ba8001042e0f8ca3696fc82eb01b40af82070e3204941ec81750d86174c1a08213010e52aa0eec17501fe4be48a88c56824b007c036815f298e1c64a89800507de173c09293b703be00046829447002e0c5c6228fcd03b90496a59810b03be511c219812483bf0014a368d011a7a52c42dd816911223d120bbc5cf1ae1057e0368063803e511c031410b8c8e18d4159800507de0eba036c06d003e042c10385cf0c2202ac0af410b8e3201b2055c6c30ba602ac10b406d803e01b408587390d86191c8e292090b3e00520afc6470d8618d41a382b3000251b46808d1b19b64c2414289748217007c03684a50e7101b60af801f0d86174c085820702ee0d0c000821700d905de0858207298e057c7f3801f000a1b0c196834700020c84a368d3d1322325a0afc71902173f9cab0801f8b7e007a028c00500a233b4a178cc881570cb41a14045800a01041e3401f8e6e170c16b86c3008a02ac0af85b5056a5354a1a857103be007c6a38d19021607b4a1a86c30ba605dc1a086f7049105de16b801f1a8e16b4002804107de52ccb7194af298e332c69d8cdd2d99042e00f94d5098a50d42d6812502ee0f5c0854177862e1b0c2e983410dee05da085d4d5098a50d408585ad000a0fbca5996e3019a0bfca6384fb199633740b481ea83db5acc5e741dfa86a0c5ca6a84c505ae16b42e784730c2252cc00f8d471a3209240bbc263000a01041f781251a0a31146328cc7009a206a0afc6b50d82173c2e885b50a560ad400b842d2892057c10289ca82bf16d42e885cf0d821ad429582b5008a02ac0ef842d2892057c03482d70b5a1b0c09294c702ee5acc1eb8d0506825bdc0fc9167098a07aa0bbc5d10b9e1b0435a852b085a00141f78451024a5124a3f85d302be01a402081771a0a07b410b83171cc2350a0f6c6c3048e0d042ff4177802e041416b800507de52cc0bb847b227a332c64e84c5047607ea0efc6c10d6a14ac0af806905ae16b400280410c8e18d42e785d30ba211cc30894b3295207b4120874d0f2210b4a248cc503be350cadd8124856b16d40558045298e0ad20fac3d703e90ad60538249a8da350a123cfcd000a0fbc2e781ddac3e2f3468d40aba88e232415c804505ae191c36186350b9e174c03480ab05ce184498592e7068e0a041eb94bb29520c8c5a0824707d102ae36086b5008a16d4295809900d20ae416b85ad000a010436194c701560d0c7818249069207b43a68cc5192a352c3c881dd0012067c9998c9e84931b0c1a186ad1e061ad432386bb0b9e217ca5d808916820fac68d8cc7192e51fc0cf8d4a81570114a6385b5013201a415c82d70b5a001402086c30b9e174c11c8347065a4b4ca1481ed01561d343c88249032a06ac0ee93b684930ae403481ed05ae001402080ab0e9a1e442d685732a3a4edc8da81dd192a067c7da42398c8e521c11c4247998e067c64b42398276217a0fac6c302cf0d1c036d4bb133101162d685cf0b6a0114036816729aa0ccca1a84c50ae20cec00b8d4704721844a1384fb03ea5bdc4a341f584c60b5c12381f5000a0134a178c6683eb0b5c002804103e9091e00280411a7a31f4026874e8473005c6a3833b0666098c16b85ad000a01041f786470c6a0ad412494c7073e332c0ca81ab03ba1e443a69335009a5ac4a178c7c83d7001402083ef0e9e014420d942c82cf01b42da82d70b5a001402086b50c7a1b0432385cf0ba61744034815f0a560f3ca6383d1002e0b842168f81047251fca248cc507023decadd931b292901b60228fcd0b6a1ad42e785d11fce162c673806d23564fac213808d222901b61e885ad079e531c036809f0c7a191c2e785d3243648a4043874480db1b0435a852b00d20ae416b8005008218f432385cf0ba61744170842d1f0208e4a3f8cc5289246d41e48380808b511c1e888c9079e091c23585730ba602643ea82490d860d1419585b505ae16b42e7861103d6507c1d0819503560114036946d02ce013c65741eb8d821ad429582b905ae173c2e8842d001a07aa123c3cf0ba602643ea86c3068a16d436086b50a563f9c31e86470b9e) (q (ReplayFast.packedGroup 6 0x23eca0041258a7a1c7409281671cfe19bc076862d15e9059e746820502cd049611c81dd070a0e84a7781250085085e1178a531482085c1238a0507324c0c43290cf01ab483451d40c38186558c04380d4848f0ea417988db26660f9210bc53d0cde085a120c53d0cde4ab410bc2170e3d08ee95683a109ba0182117c0ab045e08e61cf830b10ea0d0c12d92d32836084a117c53d042e2a943d7421790ee475c529820791f645ba102c10300871b6c1e8804281db194c07641dd9a1e1a7c5a1408383ba020a0fdc39914ed07b6337839115ea03b20eed5992695020e2c5808303ba07b40f8c0a3138507b60018d270c21028612b80a083bb162c0c585ad00421cd44fb8f010cde27d40ee93b3027d07764d980a38932273a041c73503ba07c4041858b014607b20f8c9f712e227d44e7899d027e1d0c8dd40a38b16020c0ee838503f627dc4b889f5027e219487f899d02be028c0f841fb8b160df40f841f98a4e14a437894412229077639a81dc83eb234cb2841dd8b16020c2c784b903ba07d4b469599222a14ac29485ed27be32420fac385073e0f443be81f1228a341ca18809f05b611640fa8bd109321f7a0fad3bd10ca433c89a41ed8972063c0c6941b0ad207b20efc86521fe077a0f8c6dd258a18420eec1dd08b1077eb6d8bae83bb162c041858f03be07720afc8fb22de201c43290cf02bd07b601c83ed0892342c919918b07b9077e2c580830b1e077c0858005076207b474680a702060cdc29441ed8cde23ec3298501100e2d4a0f5c63f1729077e2c783a129de077c52980a707862d9c24c8b5e83bf23ec085880702ef2d740bac49916c9057e8dd8b64821705dc51b408382161cd44fb8f010cde1c7c43b808323ae04fe8b786cd13b1042e2da873503ba042c1c283cf07a20e7c1d481eb000a53bc3be858b0506180c3808a8f02be05d404f8d072d520d1437985ef03fa4e8413381df1886158443290ff027e2a044a48bd2827f0ddc09f41df8cde14f405383c3077a1bac5aa4175ac46077a0afc15f02ea310a0afc15f014d07ae05b858b0c061c0452a866f14a628142b0886d10223de450a8ae5000a28143be82831a0e5aa41a286f30bde07f49d08267129211d20efc0052872077c16d8119014217acb0841df868a44e416d40d5aa3a030406182db005e0352085c10b03bb343c5b79348838f137468741c3945e0edc5144177893228ea085c3d10215059e63c9333014d042e0b381c70762042c62181c3014e05dc14a8b6f2435070e1c293130e1621bc3c080a9252206a2085c66f076246ac1c281c32a3a4d2414d928d27be24c40af810a838f059c8d58385074253bc0e19291038b229c75a41c38cde14f405383c30e3e21dc8eb93bd1705059e1c280cf14aa059c3a3417796060ee45d741758ac221b44088b031ef22aba092ca8f0cde0f140928af1157a2b84530816f824602bc6b74125878a04920b3c46910ed057e1de83c515a504fe5cc8499171d049647d94010dc62bca085c1250d16042a092c69111f608ba085c0ed024a1b8c0854125978212645f1410b862a2c0486f8bac81db45bc280886508a6529205eca39093228f2055ca2f14a628fc3908a14814f0fe46eb409da42626f2041c9c513b621dc8eb923f0fe901b633e87fc803f056c00f406bac8a27a2034c1ab1581018e182968280c30e84617404b8922483c3a34045a6ba3a2a020c30b097d007e0d7813e803b395c60940178e5a205a005c65f1105001e1d09540800b007400b800b298e350400383db0082002c67d801f27b20014a364041800e002c04e4005800a10f4003800b00821ad431e85cf0e7218341ec83d31a1a348c3978d17111207141cb8069194e51fc05e401f800e002c35a863d0a9a07c404e95c30e7100760058d390d763cbc00380050082531c6a080452926535418b8069194e013c73083d91a19005e005800507de007c749800b002e317400e800b0d763cbc9f28006803b002c69c86bb1e5e001464984c708da2ef200bc6bb00163cbc00387f90089001e0058cc3000e005c35d800b00c203b47978ceb09f6007402d843100ae01a402c804b001600140208ca719d234cc6a0815b04860f842ef83750e790186003807700f6005c00593d90aae018a003c00b000a0fbc00393d900c2511c2434061801601ac00393d90016531c002806108da0a4c62e4061801601846a04007801601ac00283ef01063a4c003800500da270a003c01724f6328c0034083801601ac00b929d2bee52446a0406d87e627ba035c00b002e51ec1ab40638f36007402d805900ae002c2e78d4119d234cc3d08082802f1cdc00b40618b9e2f3200bc017003f002c2dc8d3e800f002c9a48006802f002c35d8f2f198634e407a8045002e002c2e786111a821aec797800507de3a4c3ac85c700c601842d685d128da01ac2cb801f084d01ae00586b50d861aec2e786ad05fe0fac00fc01f0112023404783d105ba0f2c20440638d76002c79794d480c3002c35a86c10a5a1e8460a40178016173c3088d41000a010432285d12226005c23d9167085a0b6468683171cc101162e786110d76002c79780051a7235046908c92803f002c68b8cc30342476c62e400b8016011400f80611131007e02d80570d6a1b046038ceb003d0186022800b00ee01d403c807b0c8e1b0c00891c500a3) (ReplayFast.packedGroup 6 0x95e2c5856704de06ac8d58c0d18322e0c5a2813d02463a7206cc58b031e54d40d594d522ce11ec9a58317255a021406c934926a6095c9528d4711163dec4b08e6082af15c40ab4205800608142da8267050e0a4e0d5877d080a0224046844d2692486c68783d1222a0f22143c57103560652133c1ab09d2098e3be934b049f023420242058006093c2b885b504ce159c2b8953503560a1c131826f040e2194867961511f6201c3298b0b072e0812143c5670ae254d40d5828704c714a41319114851b0e7c631428787de09bc5e9820710d61fec24c8c1b11f62f6c94884cc84df0014a9a839f06164ab462c86f3068e4d4c8e492b70bf9099e9a58263811a1032127c58b09d216d41318bc3049e2194867849904ce4b5c5b1426789322fb2131c69b07de115c32e855f104e20a4404886f08de362c972424fa4e63082124c1b11ea5091e4c58977071625d211dd2e517a506a6a0d842282af055c61240d594a628fc96880d4823b2eb41c68aac80071cd40d489f50352047400181dd8ae216b417f8009184a2f446218b8308ae195437281dd175a0edc93a41dd91fe4ab49338c3d1602099c11d41a98e6a0774001857103522792121d17f139d06a60d481dd8e6a0774001811d0ae216b417f80090ca62f0c6138b7317d21154121821b9746086c1c8906684874ab493388ff15ee099c611823b8782435a0eec735023a194c0ee8bd322fe2ee20eec0090ca6077410d8865239608bc8b9869508b245fc1838b64845f2ebc113d17f1729086e9de927307222ea20eec4570ca64ab4933826718d6077434a85ca83bb115c32986f522de377c950886c8353270c02589f6834b04f48d58f20823b000c2b88735023a3094529815798862f4422b855f105221f496b8b82823b000c2b8811d1486000c08e87350ae2055c6134177872214041de93bd0d221a5cb03415796e6119440341478d621ae40a391f6823b1cd4227810f0d9630e2087d16f10ca472ca1e8bfa81fb16b417f40ab94de3ad2041d0e3000a03f416940038106000c39a89f68107000c05594d50b16020c2c9818b023a12e429589f50dbe043a08ec18b1e0227d4087c13f10ca433c3d780ad93720edc4d64083810602aca6a80030cde162c2da80ad0972459c29586df12e2043c3a0887723ae04fc4fa410f8e3a2674956896e815b25c412389f4800702aca6a811d0106089c2c585ad0b6a043c0bb81ab0316000c01084fb09721a2429585291a4e310c5e986df081e03b4436886f269617cc3c081570cb230fc5d7866d0bce17841c8821b048606a40d280ad070105de0878083015616d4a6a858b02ee12e48b386890a560c5c3788a55021a4d2c23d8085269208b432c92a51ef6351c12b896b1cc105de08781770e6a310a0bbc10f010602ac2da94d5044e1cd452a810d2696459c23d808502ae0c5c9a4822d254a3dec6a3824f12d608ea087c0ab0b6a53542c585ad021e062c00182ff1a4e12e429585290dbe103c0bb8b83187a2eb41db860d108905de0768865219e1ebc0ee8176821f020c05585b529aa089c2c5822f0972459c29583170de20924086934b08f602140ab9349045a19649528f7b1a8e1834127810f06ce201c3e686cd126645aa124ca53147e28a410b8705255a070a117c083015616d4a6a8227045e091c086934b22ce11ec0428157062e4d2411692a51ef6351c127824884af4a047f54249983225944b0914f0f3e1fc2123d4d5044e04349a5916708f602140ab8317269208b49528f7b1a8e093c006823b86ce1f348b5892f127620dc489422f94a6059c8b3422d813e4e7a0b3c167255a085e51f8a29154a1c120fdc0ed10ca433c0f6c1c30f5d059e0768865219e035606a8a40815702ac39a89f70156059c4fa813f10ca433c11c81eb90d226e20b3c0ab0e6a27dc2c580ab13ea23ec4d6961d076e201c4dc818b12e102ae05580c38e6a1162055c58b010616d42d680c30156062c0018d2702ce071ca77804302be2e0c1db8bac82bf057c0eec3b703d5057e0af839103f5057e9de8865219e19bc0af41c785e60ea477593110039059e0b394ef0db2010a0b3c3a903b903b614693bc815702ac076816703da53bc0e341ed816e0bcc0f681c780860f0c1de8b5282cf05bc0b3804282df1c7473f4167aa3a040c34f8ff881db02ac061858b0472063c0c680ed04762a3ca7780430786059c1038b0f16d629fc0b78b5e82cf010c1e1866f10da219440890cf038e057e116871e821f24048a740ed8472043ca7780ed02be081c1e183c5143628444378a5b158e0e5c09180af2b05043e1d081dc81db010c1e183c5159d02ae061871d0cde162c06780ab01da294c087856902ce1544502416787523bac17988db003a027c2849310821f294c38e820710da21bc2f98781021e263c0b3410f816e0af427d8227050209bc17981ed1ad60a5496c809f0322041c089805f05de0b7c22e8a67021e0f3c78141edaa3a4d2416d8087066103b605580ed14a5071e37891871a164f3a076c66f0e3a033c95680ec82cf288451f84a325b902ae055823914a61c7406781258cde03b6932820681870bfc29e8217024a030c0b380ed07860ef45a88b4f16965abcb0a40ed8ca619bc07681ed0d2e519457a40c3a55a08ec0e380c3151e0e141e88043078608145878b6b0246380a102c53d0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x166c0cc95391ede0c2c87a8c6b123e05c438f887722e2250ca1e8926815f226400880190659016603b807503d2070402c80af189e1ce2057c059113201dc03a81e900120a0c03c807b221e0e7c8a3963f0e710166196889900ee01d40f4800900f60eac2ab861300ee226403a81e90012009c03c807b221e0e949798238800f01dc03a81ab00b207a40578007035615943e94059800e16d402c80af80aa015c3ad40598b7a001e03a800700ee22640d581e900b6015c088852907ca075449b83451235001e1ef807507c60d144858025113202fc08881ab00b2009c02a805707c20fa470d8f3f1afa064416280af11ae22e4559800687d3044402d8055036621821a2c11100b6015402b8525068a13f474081b307c10f8e1ef805b00ae0444294890d093224621efc1ab004a009c0c9805b00ae044429480550ae60f7c875891887bf15cc1ef811182220f8c90a83e900ee01ec2ab43e383561f4a088c1ab00ee01ec08887d307d2155462783e287d316fc0d5805700aa044402e43e380ea009405f81ab004e214497983e2822301d403b811087cb016c02b8fe51e423fac4a091d087c7226402a80571a5e02ac0ce9410855f3fac1578f0687c3016c02b90a91eca13f485643df80b6015c15acf77218213f4862421b84062acc10d4069856a01a21e5c9350a6a24fa1e4d37909e2003c29343c7823233c40c84081810227ca1ddc2831a0e010a1dcc3912cfa4eba1d7c9e528e227821c0d0af20760afc83542bb8b6e0aea103d17b0e6e081c59b8b45089e474a1bec41f24550b2634a87da840f45ec16489990e6e2d14103886506fa474a164c2c9075e2d1c1c088651f7a2d142bc90cd13320024510873706ae00041e98c76875f0ebc4328fbd232d0ebe4cc83af06ae000490a919e875f474c1c0c99906fb002486787ad144105be0b7806886ef027c7da4117a4fa4bdc377811686eb4ad40a6830f06850d9e21f816b0e950d8e004898286bf0ac43f78e16868f044c0de927c868b257c70d433b8b5e421219cc26905d2383219bcc6f1c9e1a7435288290abe18bc31387dc86670edc372861c86630edc5ae424788ce091a001c5b70b66000a196c05723f50cae3cc8c0e864f0f0c40592ba86470a542e34321929e0de441493ba83db2c64315414380b2050c14b88ce828705141ec8142823b07b408e431587220e34462430788b61eaa17fcf01106a278a177d1211bd50b7e57e860515fd0b7624992d685b309d46db42d7a1f2214a123c24712f90b4e04380de857716cc14a425584aa554215cc2b9130e463c4de42b9a246267c1dd898080d3283c51580691465070e0e183bd2d8628ba15ac16f08890a6ea138342852b1cdc001421f96ca2fd410f8ae8806712c4ae04005800a00ca100c00504010a4e0029226850f00143b0426f800a23ba133c0052405098e00290be84c3001419c4135800a04d212bc00518fd093e0028886844300141104241800a0982117c0052b45086e00295d6842f0014aea4205800a31620fdc00505750776002950c838f00141934167800a4b7a08bc005022d04fe0028698824b00143264043800a1b1a001c003008604942b989e4824b1cd402189f50086000c2be812502be04fc092415f80de1c1a09fc6cd22de21948e59676824b2774329917f139103b689189ac81b34fe44d140438e6a010a06ac19d1aad010e001857300860354612404381aa010c06c887722e250f45fc40d997f22e0c372960481ab010c00185730afa035406c821b024a290a06cc0030afa15cc02180d501b203b4329917f045e20bc5b240d981b20496004839f24e225a460140ed90ee475c07640d98ca645fc51d40d58086000c2b9857d089e23f4227916f10ca433c96b8b728087310c0018573184e010c001404b87221572021c57d008645bc43291cb2592012a05ec3bf2b51012e021916f10ca472ca1e8bda80871b3460740038e6a000c02595350b16010c05e80d50b1e4fac36f89f52c4204fa06ac04313ea010c02580bd027e21948678972817b010c4fb404b8ae2010c4fa89f71386012c4f2406f8dca26b2021c7352dd201bc2c580030b6a16b405e804305fe1164a9a852929aa4fac36f80091a4e03b443290cf0f5e1b640e3815e808702f4001806f2a6a162c2da804301aa4fac36f81fb14a9035605e806f00862954517839101a902f6037858b031603642da800300de54d42c58529008602f452a80cf031a48d4146812481b3010c0378a550482085a05ed53529aa0364294816714a901be021857100de02f40ee8459040a086e10d8b72840b194c8bf820507224ef44328c2b16c90816329822e83f31b2c5d441ed87220e6454340bd94a602f41c88a2e817b081443290cf017a033c0f6406f808601bc0fc823ba4e200220fcd27103f2294c1cb8a20840b4b9451b41f994a6033c9de8865219e1d1c05e406f800615c402183ef040a00240fc803780de00dc503406f801201ba0fcc00903f2294c004865314861584436880900121cec50086fb1469081600184e90b6a08120fcca3914ae291411d8a090cba07e2102c39f29de343a0fcc0af108211ba0abc5ad0b2e0bfa06cc137027200d412740438b6a010c001820502ae06ac13182928087000c10285b502ae54d42c581ab0ace063406c82570a5207e40a680852692310c02183c31705) (q (ReplayFast.packedGroup 6 0x488a05cc9b9071e27d200cc9e5008e02e4b428185003209bc8909182830b2794023807f01725a1490a85a90dae12cc0c2915f04de04c42aa862a84df02142a784ca817301fc023826f070a195c4fa82750cde01bc05c89ee84eb27e44f889b1137a1b2c1828b7684df0e8c4fb818f070a27bc137801904ea0fbc4fa91ef073e21b4324820684df19bc780824393ea02e632d8da880ff011cafe8015008e57f403f820701721b5c121826f031e09d2121c24310da43a44fa424387de20ec2f990dd0486277a13ac46109664154042841684df02e436b80472bfa01fc10384b32d160d5c4dc824707622784135830306f21f6441d85f3048613c4b508dd484870fbc201925121ba492c4e6946b0c6227b205cc04700fe57f4259968b06ae0054315925b24764484b50925124965664a358ea680ff5ae402395fd23560a0c4b8801524b648ec92889e124964bfc4e789ad13e651ac09e8f70808f15dc4f28047017227da023c24306de01fc903857d0aee160c01392ad0796260c1d788270be627844d689f3008e273a03fc07f040e25ec8748865239650f44e742438b0627d44dc897b04d60e3c8838320817325ec2bb89e500fe197c121407f8b0627d202bc283210e199c141926b00ae09d4137812d00fd015e333926b05660adc10780b90176015c09744218146271220fc8251dad106e1db90a6875b0eb4b184037801200da08bc6ff022d04a60b28128850f1c0c409424f849e0a1a20cc2bb2ac1105615d94be88231f040da440f88be4f02206c1c92431080635f820080270914009440987421e0a1a7c99f13120e2c4d7422b84560d3a202c3c5077e2e121fcc6d32121095e70e89f4822b05340a984bd022a095a1fac73127250fce29f822287e305e4642434fa06a08ac7b1834f20f10fb69ea8aa881f703ec1164225869644cc3c5822487d70c3c1a0417f82fe15521f4c4e327c90f966f88eaa87c702142a743e198f24ccc6eb43df81523b621eac4b10a5614c42a0842687971bb413143c980de1d1a1e3d0e113450eee37f8283037a045a064c0c902d2056c80e41a9830606a2020c18f00810a568e590ff2b3e43420dac73707765b5c7b782950e6e06d214acf6f0cde0a5438f887722e24b24b6a4295878e0f247b783bb0dca2dcc7b786e10dca16b41d183cb16fe0f54331829487973dbc3728aa51c9e20a48f68b6487930f1c9568f6f154a48841e392ad1ede44d443c881510f617cc1d18c2114862dcc57b94eb2332308c0a18c10878f0eec1d1941b07960f247b7866f00121b441e3820687ab0d5c256866f040e3024894849687970eec1d1941b13ca00241e4d27118050f1e2568f6f225226b21ddc73707461d421d5c53f09624f742c7857104464ad41e443a5892658521bec18f022101ee05c807a868b07ec4aa433b86763eea0f5c73513ee1cdc0f5834513ea0df40c5815f82be27921bec971068a1cdc4fa86cd100e26b20f5c7370e6a27dc0f58345138627d403793dd0e0e27920f5c9f50e6a27dc1a2923f10ca433c0f54373822600e21a2c53f13b10cf695682f311b60cb6999835e864716d42e185bf05150c560c78023000d0bf6182837285b315346d84007800e0f1a162c00707750aee00382ba852b001c1be4071800e01c2145c0070645000e003800284df001c16c4267800e0a520d4c007035101fe003807e84c7001c1374239800e27aa10fc0070bb5086e0038d088407001c80541e9800e19fa0ecc00704cd075e00388f08083001c0204171800e34c20abc0071861050e0039408825f001c0974141800e347208fc0071a2504460038cf6817f001c19e4091800e33d203dc00719c901e60038cd080ef001c6524075800e216202dc0070bc90166003846280af001c25b4039800e00e202ac007012101460288f91028101462838f18805716bc856402987aa4e2a013c2830dfe1bbc13181670b0d009639988d30e6a2fe401280270ca62ba45b283b91729009e004839f24e2377410f8a93073240c2012c009257e571436f8bf517f21734956865316ca2f845ca8305275e410c4328bd9239651c44658be8800f0094003802b06ae0154014805700a2228a012c00700560d5c014805b004e009402a805921d61264450857303250166015835700aa00a402b805183ca073a015c49d124d00a605f8029023e044402c818b0b4100a644c81110022047c08880590b4201e403a807700f601440b8807900ea075c17e8899004a444405f800905060164088835700ee00a4015807b0286055cb4288c10aaa084c203828b24b60f2a0a1c00700aa015c0ec814307b9076602c811106ae01dc03d83d90aaa37520ebc075004a05c4888811106ae01dc03c807b04062acc0288485253d05c644c80bf00120ea408f8283022201dc03a807900f601440eb411f817e070408f415791320c5445a8399120d047e05f88990012167403b807500f201ec887839f113202fc004872b00ea01dc03c859d00f6443c02c802b004e08142618733043649c417e802522220c2c08891c5023e182402c835700ee01d403c807b0aaa30cc0ec411f8c9618ec08894bf09aa120a088c899017e02be0048157023e16d41d24059800e22a402c81e500b2165ca9f4059815e016402a8057017e167c0e740bf800e22a2057c0071152016405787391132002401380252a7e) (ReplayFast.packedGroup 6 0x62c0de41dd83864ab455241bf836a069c7b781bd8e6e0d5c25083311719069e08082072d0e06d47b7873703de0d5a091c101040e048cb4387371bfd048e0d5812282030c5c0048101024706d40ca41018e6e0c5c000800906ae048c1d1962d0c26459c98c8317000200241ab81d502020f6c9499549034e01a410c8b268203343c9a4810116de38f20d3c31700020d5c1ed8069034d048e39b831700020d5c39981bd03aa077409183852c5a0782091c3170002078c8b38b9d024606fa0f1c00106ae48540f0c4a11719077639b83570e6606f40ea831700020e2418188af03ba485480641dda2ce4a440dfceb507a63bc20dec317001228bc52a8389083628a20a0c0a3138103960a081e50e720f4c0728009028206f41fd9151139e27dc4ec806f21f627920dec0e5001207c20a0c1e50282039400486a08283039400495c5130606f40f281e103c607740a081be83bb0fdc32187330b3e0f4c0de81e507b6062c034877309b60a820a0c6ef07ee1ccc2cf88d32b8a06f40f283db006200bc1ea81410b0e4ddc9678a50837f1bbc2cf88d30dfe27540df88d503320f5415281fa837f1bbc2cf96b909722612072c3d907a606f40f281e103c6039437f859f11a61bbcb6381bf07aa2354b5c8dfe837f0a0c0ee83430d8a14c44b6852a81cb03940f28357037e12741ab96870ab506fe0f280e5037e0d5cb5e81ef893a2fa45ca833316c906fe0c581b4834f128454641a1869a05740d3419f84020a6a0bdc31b286a3bea0b4c41d00a905861b5836900a904de08688c304b60d0a08dc0ab033e068c6c941118c9609fc13e820281f7097c72e40f98a7e328a04ec99d01390386102877d058902fe074824b0586515a03ec08704a901d69539009063e41ca034c075003a03fc13995492a2a01f4045820f04125a840348ca10316471c20886b10d8a0384a01858680d30074aa4809904e607940349169000e4712034c06922c501f600e80ff04e654549389355238d01d600e80ff04e601d493892e92a2901d600e80ff04e6545400e80bf02fa0264aa49571283649c48e3824304ca2d6c362831300ea171401c8ca101c247cc00483cd26e6081c4c18daf1a1651ac03e88b7057e0b0c72840bf84ba02fa070c30b06220c4c07f82732a9255c4a8a8ca103b2236c0f787e906c502564e089c7060e26fa00ec273003a1ae48e2401d803a49c41034069831e04442b39516803b00741588317283608540459120803b0ac4139806918c60d24488801d00d2318c1398911005a0ac41a487ef268603840348c6300120ac43f78349268600b414380f905be02c404a87e881f301a463182b10fde0d249a18611005a0a1c05890ca81c351ac00e80e081cb079439c40e1930626b44fb91e113e502c6191873880d309cc15894a3238900b63f78309238d00aea0d80b68047055c896401380563f52007c18b00264874a0d8f630316004c9998d7b1eba02540078e9b034602c40118371040e366c18f8f2c8047062c8e2922b01c1003e0c7818d283600e4a8b8f630316004c9998d7b1eba003c78f81a107ba0ca423d911d2456098c395896e8027063c0c6818b195238647b1941b0072008c0348013005a471c9388f1f0eb61ac435c80f901ca0a4c127822f210e4e02011c18f031a506c01c818b1eba03ec0078f1f0eb625c40d08d7b25ce04049a491c724e2008c09b40fb83160f6c78f875b01f225c204ad27128360d7c16995fa80d33d747a6818b12e2063c1b78e190eb600b4034809481633d5407d8f5c80d3062c4b88f5d051235ec3b9941f0eb5004e7a68f5d00260a246bd94ef0a9e02143b98f1f050a3cb470c80f9073244849a5915122723cf4160830b24562c02009c18f03160dbc7a68e191eba025478f801302d205846f180ef1ee63a6c0d09337100635ec1f68b6f0a9d004e7ae8e191e9a0dbc0c780951e3e062c03480ef01f2200c88e8f2d062e3d8c3ad8012812b03a400795451d3635ec0d180951a5602c479e875d0fc60e6c18b831f04a23cb2034cf5d1eaa01a400780fb9d36318c01d406983163c7c03480ef8eb625c2034cf55031638647a680e91eba03e40d08d7b0a9e53bc04294e122420c5418b834122723cf416087ca805b3d740078e9b005a0f647aa803b8636081a016c00f1d3603bc70c8f4d1ec60b0c938877d007600b408d821b02f649c40ca954919425a2c46d806881df38647a68f6305863d746bd87ef03464b344c1403b9eba25540c88d7b0fde068c8db8982801f5a8408683db1e9a06fc07d83d31eba0f6c7a681bf1c3200ec0078f5480773d8c70c82c3048635ec1e98f5d051203bc125803b05e106fe1218d7b07a63d741448f6301de5a8418b81ab037e386427c82c3048a3cb2072c2811af603947a682b1058609164018c691eaa1d9c125969484875a849f2810d23421dccaa48099038249c46d1403b8f6e1d5c3de803b1c32090ca6783671ed60fa47b9400f87b63d3407488031e5a3d8c8d08245050a0b0c6bd80b505e211ac3da87b70ebe1d5c99e94cf091e3dac0078f6c816b03bc16193d70169090e0279324830b15ac102407f813e001a00cc97b00321cdc4f2801927ba5ad403f8185070a0bfc05c831512e248ac4b7898318d627dc38f887b22b24b844e7418593ca006403f89ef27ba0bfc4fb866f048500664f2807f0032))) (q (ReplayFast.packedGroup 6 0x13a46318c7107b204140b04157a8a210ac8df81a502ea055a163d215180505fe35c92d3022e0e3c37686ef0dbe062c395834b00120e7c933941b0352060c13f817f056e09140f484010856022493682c682ff1ae436f86ed071e045c969818b0e560d2c00492670c960e7c0d492ad1bba1bbc35b838107b205fc6d843818dde318ca13822a869706d4857839b245647144c1968920760e041a58e4087370e141cf820706021b3c385892b13c905fe8f9817e822f1cac184811705b3127401241178d720e3c377811724560f4c16c81a583aa069208bc2d9027a075408b83bf050d045e3548f65022e3f521c7c6ef0d724b4c54e838f07364c1443685f310761bb43778b71182e0e8c57992ad040e423460a43a3a9d630521cdc6ef13c10e3e37782de83c3078414543898b8a005407840938ae215f42d6868303ca024a144d41b04620e24848905b19fe375c1448a7c87130a341c48f5f1e9e3cfc7ab8289069629f21c4c1b31cbe39947368289069a29f2146cd7d0366355a066c195019a04341464255835609521bcc2b7280609121bbc59d0b36087a0abc0d306ad04062c981568163040405840b9820202e213dc10104f500de080803684af040412b434f82020d3a1b8c1010841009e0808026823b040408e42478202091a1b5c10114e50da6080841e86cf0404b7740fd820203f21b2c1011055006e080801a869304044a64345820252d219bc101136d0cce0808960866304044b2432982022e02190c10116e90c2608089f4860f040455642f182022fe216fc10118310b660808a5285ab04045d642d3820226ba166c10113a10ade0808586855b040461242a5820227e2151c101159d0a860808b66853f04045c3429b820230f2149c10117050a1e0808b00850b0404621427d82022c1213ac101156109be08083b084cb0404587425b82022d2212cc1010b1909260808668848b04042c4424382021b72110cf8d0b5e4062108c313007105961a2840a82331c040fd81910aca0dda083c10113f227c430b897e81c736649c383dc81a30d5c0808971035e16bc7ba8a191ee6482420a84190aca011cb20811925a5024e08085890b1614fc133407589a2027c003810d00720fcc90e92290b8e4e9411087350de5018639a8a9a80bf01d46da403f8a96152403b40058e122194867961525ae2dc2001c58f0b2e000c521800304860912001c101007e165c2c78005057a16f42dc800309f616b402f809b02264ad440781932c8247d46a3809304b606c40688eb30ec6059440c882080bf04042cb858f0b7a16e4001875b09f64ccc9ab96410c1e038c086812b00be47d42058d49101e0f3c0d7843f0d263acc479824b21e500fe080858f0b2e000c2de824929ea065400285b909f64ab43ad933326ae59043078061010e038c09d8107021a04ac1088693101e00fc8fa8d4904960ab2124c5210136044c95a8fe32c82123c12440058202163c2cb80030b7a48a412d82590b2a06541328521256a026c0028fe30816123c1c28ae315d62bb43bc8ab684cb04042cb80030b7a0976914875a84b71d6c124d2b5049109660808597000648a42de82550202000c2cb92290b7a163c3ad809b1045095695a875a8493026c69b42458202165c52942438b2a165c2278a3d08b6157c414886f24e6293a117d30314f9088e05189be84330d347ae420b81ca4a4a0f1c25926a9070eb0682d881b7167406d419d83c63c5471281b31f65033e2d6805503160082039c0cf00e505d61cc8391103d033e067873714a5033e06786cb1499033e0ba873514aa28a406792ad154a5872067c735019e25c43298a550cde21fc103417592e21cd452a8a2f07225924514417187b601a2085cf4f05763d3206bc323023d030e0ce81b1035e35f4a8e8e1a80ab015431c8323222501569ee80552a9205c42c784b906461714b268529044654d430893e501860f6c6438ded0a1e302c23690bc81872ef45e6836480ab4f74061822f064605c42c7821903d60fcc65185470a8a4f740ba80550316042c1e1805d266647d202ac32300aa2e741db841b04860e44606405586461cd439b80550e0a5b9a02acde10386073c004815701ae082c02a42438dca1ebc43b90e508361ddc1c29367040d08be19181710b1e08640f583f319464f745de8b5d045e2e341db87050e6e2f42117c18b146e0f0c6f5870529de2f441d381fe8433163c145417182e20c8c10c4171a7ba07c41919113068e163c0a584b9001205c4112d04b051508662c7834726de171a107c70b0e1a1a5434b86230fb60de20c4d0e30eb505160c482c4824305140904209804a273a101c7e904562b12100c685059907be82d8e5f03623eb20f1ce0f035a09220f0c3f1090107768d592b50226445442491f4837f00f40ac9456837b0a7c12c88be81e3040439c406780ce38540df80f11b26077415e82d51f363f540f0829f05463e2c7e481bd1f760c6411241e1837e03c4a0f8d9283bb03c46c99393037f03d40758e32837b0f5c70a41b5820216240238586834f0394010410182021cdc1ab8123893a273a080cf6f034e040409181b51d7e2f0c19b8b8c8247069c091873706ae4c640d38f6f0e6e0d5c0c581bd075a12845c68b5d2c9e2b7a0dec18b034e3dbc337873706ae12845c68b5d0cf62a32080c1bf0202081c7b781a703ba) (q (ReplayFast.packedGroup 6 0xb0c15f8e271f264e4c60f40b981021cd41ab81c105b10206004806f24e219cc07885ad0042378402a808101722ebc5c28c2704da0e441bd82c9237902e633985ad004201540408653167a089c5d14081850a0b5429c829280df01bc1ab8051010101be39a805112f60c1c3298a5f155e01bc08e857f150d01be0288aaf0b5a01bc54c897b14be02e4004868301260e7c0a18a7d155637748c840b980a2297c1838073089e0f141b08a932376032c43e878909322a349ee800522ea29f2037c051060e194c9d58865219e01bc039808106ae1cd455792d714f9020624e8a9280df0144183865312f6297c037836103162a1c1dc8a7c80df0c1c32993ab10ca472c8224051811e0144174898280a301bc047808100a20f5c058905901da27da037c08f010203ec1c2808f0102195c1cf89f7130626b4184806f040e19bc8374051817201cc0478081050203c42d681e5022e506c0c583dd16ae1f1c4c1830913ca054c43d887910ee456440a91d721d2081c4fb8269112e224c4d6865700de0f043b882cb105a56a4075821d13e611040a18005033e032402841538bf227da08bc08f010203ee4fb89ad0612478c4dc40b9810202c404080bd0356023c07d815302ae0f5c8718281070a06ac0ba82070172506c08b9363033a0c640b6417585022d5c1c281ab06ea1d6a0b6cf851e5606b471d4157810202f482c415381f6020405e81ab011e0a0432b83db07b2410407885c503ce27dc1848893112e1dcc82b80df00de0e5468f8e610ee1045e1c292b518c6081c1ca830881f7020405e8281108e06ac8248b5707b6438c0d591150dd102f60d58aa5080a2c0a047c081011e01cc08b840505d203ec040808f00e6045c20282e9006e054c05e826905d20e64149832705e1054e040808f00e6045c2028285073202c48474117811e01cc040810b96060a1c16e8acc811f020404782e9022d023e040810b011e045e5818287159a4ed43728865219e5814574410b801202041cf8de101f703c41918846811f0a04040808f01e20c8c07d8de1211d03ee004830b28361c948288a9717122d5c07d8ad0818b41241ef92e71b89023e004828107320474149828503160f048c99267055a21ec3219159011e56a414d86f10daa001201bc081006e02bc0784037810200dc00180f0806f01cc01b8081000a045c0628285170a0e641df813d23563d6a062c08100e6001408b8269006e0a0489a8aa510f61ea48ac82cb02160f6c5ab8153018a03c409bc3230eb5042e174800500e603c419185bd0c1202a4147839907260a4c103813d00d6042a01bc08105020044057800300e600141e8811705d200da08bcb03074a0a1a01bc2bb000616f401b816d02560f8ca7340bda0b60f4484840b9872a0e1c16a4081817a0dbc03082e90e6a0d5c32b8281022e1bb4040838d026e0d22040c36f135a02e404041178e6a0d5c09180bd00c21cd41ab8657071a045c09bc3b91db9045e05e836f00c209a4174865705020a4c1a483b321120bf205ec0610e6a0d5c24e826905d2195c4e782f1172a252c01a886d0f524ae40fe80c1017a002403940c1873e098c4b140bd86ae12744e780bd0002234a05ec657139e0bc45b28bf507321c3429780bc811f195c8ac83392b520a6a002c9e1000a1a0c0028009018216b408b953900220404047411795e60b7c06080050476062c54e8be10aea3042060c00509160082002ca4105be194c0608117183600143658c148183122c1ab82df072e0e6410380c11539045e245885a822300d4b634101806a4afa060c0c103ca29040e889e105be2f8439a8c1b02022bcc956885717410406520853d03710306060811717c10306191873513c216b434180c113c20ea4520806b0b5601740ff933303c103062d680c10752199c9358101148204441d485ad0182199c935810114820b7c02b8bff0d9a0a2c2c88c1b100e2dc208bc499177d04461d4806b0222140c2dc916300ba130411641118b724852060c35713c21cd460d82df0ca60bcc57986730d0629040bb92711741023e16f8c1b011e2e841c886c916e1023e00482df018221dc8eb808e8183306c16792ad15e5023e9398c14806f3eac7a681af20b100d639a8357006a26b409b8111006a023c53e803701820e7c004811681830e3c37680c107320ca419084ff054104de0888035011e062c08bca7d135a0a4c514839903aa1cfc1174111806a023c53e838f0a6a26b41498b69073208bc43291cb02222dcc24b872b24290446b4d8b6481831cac84c408f8d724b4a01bc6ef002900d60bf838f0dda1bbc35b86a9006a1cac8d584d1006e06341be80912836499c1e98db10386505475e820c806f53d401b942906a242ba01bc22b046a023c9be8429056900d6395803502fe0e3c377837f07a60f3c060868507a20b8401b82e3243500de8d58036818305fc01a86ef23560f4c1c786ed018201cc0d2811119fd03068d5823726fa00de0608072806b05fc35c92d3071e1bb4377922b238a46acb448035022e0f6c1ec92930ee6314c14b8289006e25c208bc073027a06947b28111877e260a060c01327e20694068403582fe1ae49698035238a09fca0d81d70072417409b8213118500d635c922b02fe48a48e2827f0dde506c9698117071e1bb401a9169058e030412c81750222055c350417587fe) (ReplayFast.packedGroup 6 0x4bc0118245056e06d40f484b508020bec96981d90d621a042449451002e509c1bc4023808e506c0c1813900b206a40188019006a05041f38401040a04cc1038023005247140f1814280471cd404294d907ae008a0a0d69d082d04e605c8018825f011c0d4801903161cd41ab83db0b3e57141fb84bb2c4e190409c8db123e601dc2ab812f0d4104e612282b7036a051403b4047808e07c205cc7350d41011e00c806f0b3e0f5cae2962707ee1cd402380b9004606f49bb40b987b60064037859f2b8a571c02394d513724d6c4f983f70c8218cc1eb962713061cd41ab82b7081a02e42ab936501da02b410381bd28d6392c2f1834e817326e41ed801301a60ecc742834e808f01bc1ed859f2b8a571c0a583f72c4e4d6cb5c80b9008e01dc2018fc1091102e6308927e80b70f6c6d84019817200fc02d81f1137225ec13580190612095c4e786a313dd016e078813900b504be0189423025d016e01f81a90062508c05c805b025f011c200848080b7016c05c81a9096a00c40c5812f13060bdc17a922b0d62376407880b10a961da2097c2bd007e041e028897a80b702e40c58183283600fc1eb83db00b60c8c0838b572afa04bc9df8262825f081c098805e820f0f6c01f818b00b60bfc19180b9035212d40188183283648aca9c86b1040e08e4277814106e20fbc86c810680b706d410f403f817203c401f80b105e6260c17d82f900b601bc4dc82b9061212c432992d5040e04bc0f8405b817203c401f80b105e60f5ca0d81a903164b4c93887c7006212d435886b9239e016ca1a88730a5a08ac4d889a7135220744d041458962107420740b987ae02c405c806f0306062c0ab814500de506c0a887c70456054a0abc0b900de04cc631820728360bcc9b1805e828b02e403781330289054e4d289a705a626a441989b0828b022c0378c63040e506c10a805e8267060c8b381332a7249c45ab40b981720d5c09cc1eb0b2e0f6c14540238046081c09c805e82870f5c02f413f9f6a4a9418d80aa80470f5c19f83eb06824efc4b186bf04820c34a6a83db027e12ac5d38377004504fe099808d0d7e090418694d507b604fc011837703320d5c14e870e827f04cc04283db045a0954039411da2ce370a08bc2530226072c35c81f70f8e466c0aa9256821f039403740e18efe0382085c3c3077e298a064c1c90191037659d80dc81f73dcc9048f7481ef06ac904875a81db12e4380936f0a2e05cc2ab91f3028902f61ed81c100d1023e74e81a31ebd00de0ae81591dc9003e4fb808f0006001405780ed01ee0c8c05e8865239651c4613800f155e00dc956800514aa27dc5c291ab027a1d6c999921b05223522007c00514aa0e845c2813d2356003a05ec28524e630e2047c0fb01da03dc19189f7011e00b455783a1047627dc52a80bd03ba017499990e30c1103ee07d8c2701da0a14956836b021d03ee4fb8323019e29545c28055000a04f494140ed93ee0c8c07b80ed14aa0a145d7839103be4ef2076c9f7050a2ebc1c880cf184e2e149de830510ca0a5407640f7864627dc2d685c501f60a145d7839112d6259c1ed83d907a6069c847905120e6425c52a80f702d610fc1da915a81f727dc2de8323050a0f6c1ec83d300d22abc1cc908f20e60d1c10c8b8481db16b434180af0656171a064c09f235902b6225848281034574107407b8d0601be4f0806380c2018c4fb40398cce49ac03d803880c70c2405686e30f5e21dc8eb927313dd018606389ce808300b40918041040e00b44d683090d9e260c1ab87352da227da020d27100dd00b60378061005a018c0208081019203c403983a101f6081c1808397255621ac43280b10f8a1e14076909c81f701bc9388062819302040308073005a010414286e501920d5c0ea81b905e10326031806f02160c5c020806100e600b41df8081050a1c8c43e878910f220543e286e506620ccc17682eb0ce60b9c06480fb000603b400286a5027a06dc28287d7037610d4160879f06b103ee1d0801d073a02c407d410b80820184039802d077e0204142872310fa1e2443c87c500de018c1d082e7040e0c0407880c901da00741ce832301f7077402e40ed877e000c002813d06b60b040dd40c9874216f4034408180c201cc0168041077e018c03782e707421cd49388357000201a48dc404180c600b4030807300de0b9c14983a100821cd493883570002081c0ea8069072e0322020c29300e602f45c2844f16e60204103818d16fa010436f964725d902061cb86cf01e2578c02a853c80c700b4030807300de02046f080ed00c60a4c2888b8480c709b4339806310aa210c353828481db01cc16a8baf16a61c8c382844f10ee2e745d191d72556081c1d480b906ae0eac2b8800500d6440a05cc5ad01e10206040873506ae01840168b1d0ca6442c039408185aa1cd40308073052600b41ab878705e100b6143806100e601bc17380810742042c39a927106ae0004103802d03aa4aac1cb8ffc810301cc566828715a60e44811967a80c301bc004808124e201845668ad3050e2c0c6f086e50c59020604080b901d70bc4063c735030102e6040806f047600241738735017203ac063835707222c72063c00907520b9c1ee812107ea0ac419a86db057e031a075c3a907ba1bfc94a91c90dda234c158813f0b3a3f02064c2e71f7e)))) (q (q (ReplayFast.packedGroup 6 0xc40048017001201bc02380490012043c015404980120c24024800913ed01261038047001226e418190e100da260c829800900c606ac08783dd1f9203cc9b88f5f272e072416d4047801226e4103806f0b3e166c02389d3078e0b32023c10f13720c0c0d58049054a0f741ae806d05a60edc372804706aa0d4cb158fbf2092056c11f966c809301244f3845b25164aa2024c73b21c226a2021c05500dd01060858a7c806b03c4003c735006a001c54d403580824ab40808043031e0124679803480932cec06d4035a55a010401a8043245654dcb2281010aca1cd400080ee8087040439a92ad000200d44b8803b008248ac18986b104f21a140da964119e60804172875b022a566408b404182021cd495680010d0a00d41e883d3094a0f3c1d08357040222cc1038251236e01040da80c92c8237f4068810d1f11010608082072a6e15940c680db1bfa02140a7813101a23e2201ac035020201040e6820080830f441eb80d2806b01041cf80348083001c1b14035a836001c01a870306c60304185927100b60984109401386220842003c04107a20f5c06980730e6a01041e883db07ae034c07682bd21c6001c0c6805f11a600d43978643238a078c02486b10c2244341ab8013049e4dbc021401383aa004c07383bf29a10126308820706ae03d4a3592b5234a0124110405f80820f44003873507ae034c15e90e301da0f6c000823d0aca25c41ab8dfd1b020efc06589a2800f01041e883d701a603b4a0d83db0e6a0af401a90e322d2044413992d303c6001c04c94fb112a0914397800112e2017c103411180820f441eb80d3057a438c076941b07b61cd45ab8b8925ce44849ae81110f8e0534ac980f50002343a088c04107a20f5c06982bd21c603b4a0d83db0e6a00d41898113238a190c3e3872f0bf6000407ac97128d6038a02fc25500bd03b601a8111030a0332071c8e30649034e00b800900b604cc6314041857a010406940e185ae06bc0d882bf1c15034e15e80e10356038c069922903a5034e0d58735057a0f4c1ec92f503564a4c15e941b0462048407680d301ea318c10340f5ad42016c9f240d3862e0c6cb5080d281db41047a081b31ca5038e07082bd068e038c0d5922903dd038e39680e103560d1c3818735006a31cca7e82052356044c2cc835700ca4d1498a8125048a199c00081b481c301cc39a80e10e6a0d5c004812281c30c2c0c582bd073e044402d941b0e4a0adc0e687e880fb097c03e40d3991e12a2023c3b7008d02f638081fa81770e8405e40b983160c52056c59903e90206004827a80f3571401983a906c501de22d83910102157a02dc03504c50166999875a808f1f0c3e290e510f21724314940e80670394019403b87420cf2019c59f004500be9ab809f058a2cea015c85b093a1bbc39786850e6a00bc0158356805f48a40148a3a8057034c46987350dde1cbc342802301c606ac01583d72b8e41d44918515221a2b24155802f01a6427407a951325ce3bc48508d0f0882418a017cfcb1f863e4c5488ae68057034c46980e31bdd00a67e48e6d03624242011c6ef0e5e190c31988d30e6a1bfc0118029005600cc8a5802f06ae451c8e281471b6100be37f86ef0e5e18cc321802b096214ac089809903223f04b5c8cab0d3e4f1445881c707b900ae25880470a860f7415981c7235d00a601180990dde4b3c39786850c82190c39a86ff00764a74014941b228e47143ff86b107ba04d4015962702e60162014c73500760d5c02d81c300461bbc017809911a600a40cd93e902263c9a014c735007649ec1ab805b0386008c5d3929d0dde00bc04c872f0d0a190437f96270aae47cc22582c52abe1ffc10382430052017a02dc03b0e6a008c37792cf005e1cbc342864111a60adc02d80772c4e073c2ab80ed06da002400b83dc80ef040c3be8f2680b71cd401182b70076544c94e86ef259e1cbc321818b228e06348d287ff00b301cc021c13f040d00ee39a80230dde0d5c017872f0c8614acae0811301a636c4a6a8259056e1eec05d80430316451c91b803b0675010e04c86ef0e5e1a1437f89552c4e00c41628eeb02d100c60048344805f1b1425e84b9238e3f02011c6ef0e5e234c39a87ef112a008c017804306ae00c425c8059056e36c202cc6ef0e5e1a143f780310d8a471c25c82fb2bbe142c0e781948063234c377872f0fde22540118031005e010c320863300b23c34298817300ee02b439a94d504b2102c05c40598e6a0d5c377872f11a6570402d914b09120962021c2f90dde1bfc02382150506059c1978a9e80471bbc39787ef05f20f5c44a86850c861cd437f802300f2010c258852b02260644a0d9424808701e446986ff0e6a1bbc39786850fde0f5c011889505f20d5c12181fb00b2010cae09355229649c40098489049a22ea03cc6ff0e6a1bbc39786850fde0f5c01182f9112a1904023824303f6016402181f300561bbc12186ff00864d540bc80e080b31b1425c91c70335011e2a1854100ed00ae03c82f905f601dc09391f306e614c2011c7ef112a0bec17c962700ee008c1ab86410c66090c01480ad26961224069833b07fa086c103831b0f7500a6af0802904b236c2014c50b23e60b1475d402389621504473841d058a002400b4019879e00ac119401787b6006439a80470316506c0d481830062) (q (ReplayFast.packedGroup 6 0x27c4ac80492526012c1468037011d0146956800b0012507c04d801fa55a002403980070092007a01fc00b26660a62018c1ab001600f495a8d0e805b00c4003801d805a0072018c007006200840784031a55a06ac00580010576063c018921d2666551c90d8085224200e6153812a8063002c95680010b7a0aec2c781ab007d007613e83bf053d002e030800b00de0074028400b801603c42cb80e50061002e028800b1372007600c92ad020d002e07881eb00a201540588073061227dc33783bd0016014c4c18283003a25ec0f884b109e6421c096801b05e600e2029c05113ee0ef41c1887b22b20c24337800b01e207ac02a80b10ca615fc1368385003a25ec4e781f1255e015a028c00d000e27dc184820700a24aa443290cf079101461848207072a003400c897a809f01f44ac404d800e0122025c073004600849774047a242370a019c10529de49c425540218042063c0c68323008e545c009402180aa00cc2d6800d00de008405b838900964f94019832307b20f4c1a186c5061e047a025c00d050615c40f6404780660c8c1e98091238900ce02a804700864ccc90d8089009600cc0f8404ba42a458c2b9851f090100ce0218323008e0a2c99980330e0237ac03a8ca2808f010c039832300ba00ce01991aa8087033c0c580428067033c0c5806e805b0f141e182a2800b001c0ca8007000a2fa4016849d00f500b600295c500a200b45514005800a571402880c7005a2a4a002c0eb000e0014329806f00664ffc03b81f880672e545f986cb009500b600d8032803b0c240af89d880330064938802d0002000c15d801d001201cc01d82fb07b6037c01fd1ab0eb500b600e927100320024039800700760f6c91480b1186d007601a801b24e20064004802d00d2007404c803f04ce134400992d2807f505419181fe805b49c400c8009000646ac01f82bb0b7a49c400c8009007600b201fd271001200ec9144019807e001c01d896f00e6006c01a927125a60c4c02382bb00ca006404f80990b7a50343ad82bb02aa23e411140198626064c06e80552356001c4b7898300e6081c02680b922ce16f400c83e506360c7c0ce94a302d9013605182231342384c5df4047a5a60c4c362801b283600fc01a804701ae064a023c03f000e00ec4b7801b21224b4c189807324e2081c04f8171008e31e40bd907a807f001c00d803524e209cc05d803f25a622c40c383dd009a0074a51885e809b001c00d803f01760f740c58597009a199c204404d814602545df402d80e600b4ac0404780e648d401ec01f18f100ae0d58a1b16220efc55f401b8752006a00fc95d1611006e1d0800c80331ba400bc76500a5003600c83d3003200ac02d801907b6007c1238017001a314cab8835e802f006400b80b7032a32fc08981030972047cafd83230415003600f802b0036007c123828100320f6cb5083d9002e01cc006803d20f63bec7398f6520b6092c07480cb093606fa01ec00d003e091c140802b00320f641ed96a1002e00dc7a78f571c363a740b1824b058603a401e849b28ad00de03981b3006e381472f8e6503460c6c084834d1d120a3488f8323194203fc8d387c902fa39e43b581291d0d007e00c801700e6200400f8023a1223d7c0d98e6c803f0d1c00cc01f002e00ac0398047009e091c0268735066e075400c82f321c60d94b40801a803300ac00b8073003e011c027804d0e6a0cdc0ea88d3048e008c1ee911d27de3eb402f8365003220e403181a307c1018e03982bf01c24ccc209405f809a005c015801f008e013c123832d0165013600b802b003e011c0278247032a017c1ee911d009a02c42b782710c721904624808080bf005c015801f008e013c1b3824700e60bcc871805e808f00ac0238063002e06542b2801f00e6019c6e1827105e605ba033c017032a1594039810d2d760952031c017032a159400f802b00e60f7488e822902064ccc07b405f8036254c1b24053a7fa3c5a027c07300525aec999810d1a1d01360ca8c8d0d5e1adc2b38164803f017c031801f0056029c02f8063003e09bc140802b002e01cc027804d03620354702404d87a207bc4798d931c663ad402683cf029101360268163049602fc24f80b4809f017c00b8073081a014c0ca802b003e018c13781c501e21294914804f042e030a027c2af00e60714790815900ce0f447d688f3079e01e40a48ff31096110c0274079ab1203c202fc05f00a7005c01581950efa09bc00f806300a616e4036c3231bd5014e140807304ce0a2c114869323ea203c1e8856d00061d5421f812b281a1a3413b95011fc6014c03694e70eb62dbc9ab406d811a0214203921b1ad602fc69b4063802e01cca1a9121021a5aec1e881d30d1a5664071401f802e09bc1549333020612ac054828100e60f3c0ce80f700e60f8405589bb063a2c240d8801f1c35017e000802a809f013c5e4405b8b7a0002024c5a7000616aa023c735000100ae184802b1372081c181801700e61b3c1c580470ca626e404e924e808f081c4dc801700e6076c4c1953700dd00ae0ca80178012081c03789b9002e0e14137802b008e166c2cb835700920c244dc86cf0ca610dc41e90e10d3a03644da4049893a274a023c00900de005c087820704de26e401580f1006307ac145402b870a0c0c03c9601108621c49de8308802f) (ReplayFast.packedGroup 5 0x9fc9148239006500760d5800f0016000c8d5832300260e7c011808503ce0072011c1ab001e002c00191ab002e0c8c06f875b0b7a003a00bc00f0b7a06ac19192ad001e002c00191ab0026005c042801da24201648fa4017801e008c00581ab06464ab41e880032356006c13c80130a9e47d4890808b26ae007449880168047003c1918013006e0b9c1ed82f305ee002c2a796630189003e0d58023001e00f49b7828a801f06ac9148023064606ac95693330026003c8fa800a8047002c01081ab00260f4c1ec80190ee60fe406696a0803b074c34680e2802f002c9ef86190a9e023489091f48027001c07880018002008c00e801318a6002c1ed80730042001c1e983d900d2005a011c0130516008c00e8073002600f4000922880474dbc00ec01d003f0e7c029401d802616b4a0d81a90306002c004868324e201c400e8c0300120a0c2d686830a7e024c43991f0803b07941124017819a005c8e293450226008c02083930055005e039801900420c4c1a3801d0076012a009c3230b7a000400580af000601cc8d5825c800300a402a8073255a001c381800107b60bcc1e8922b0d6200b4018803f0016063c2b28047023a004c6e18179210e09240418017003e0da201fc031255a00041e882f3005a0bdc1ed802900aa01cc0039357002e00ee330800a806300b400083db00aa01cc90e803c805b001c078800107a2015495a82f307b60c8c6e1800a803f0f0c53e8395040d00060008034801f5bcc89040018646000400d800f004200b402a805100ba000400d800f004200b402a80510016007c95a8dea801f00b4000800b070a00a402a92ad04f2001c00182bb167e1c2c43290cf0062063c01d893117ee2a2c007403ba43602240429121008a00fa018c00b00aa0132016c3d300030154039922b0626000401680210646064c04c809f00620d1c4ab402da83601549568279005a015413c941b252620044ac4001806e4ab4000800a806f506c02a92ad04f216f4016c3dd009e04ec90d402980b600d40168037255a0154005803b00060144191802901160bba014c035006e016c005800300aa00b48b48007255a01cc02b803b00920e4c01483d100a253d413c895900bb027c0c9810d00bd016e01a802d006e0154003805b013e0174696941f032604342d5805f80da002a02ec05b005a027c02a8be680b7001c02a8073005a00dc8d585ab0079013e02783dc80530154039922b00fe00a2016c055005a01ca01bc05500e600b401b405784b60f0c1324055a55a014e004800a809329f41e18274806f01cc13c834707b64ab4003800b29ea00ec1ec83d324560c4cb5087730326))) (q (ReplayFast.packedGroup 4 0x15141454017800a010c057801d002a026400b401d800a0c8c205801f000a010c19182d111aa102c057800907a247d41e7876d014a007416d893101420a6200ec0050e6a3782009c00503ce0014191801308160f4401c40138112021c042926301fe001404c8013015e010c00a801791aa0b443b64015800a0c8c00f800104e1004e04291150112021c93180ff000a001e09b8072800b03c40038004802303dc01e400d80420652003c0071bfe004437781972bfa12e42cc800d06ae009c24e8013077614c498784470b81004e2cc86ef000e57f40068283017a002c0cb8013094a328c012800d0506002c03996bb12aa4dbc08d8118802716643778007001a0a0c00593272b4e009408a808d01590046008856b00250046003800d00261674005801100d601cc38092090efa0054395802f0eb50056009859d000e0034005801100d61c041ab929307b6001c24e88010efa02dc904800d0e560f6439682c5236e08c41014013802a37fc003921500160d5c24e809717c2082403991ab03aa16c47f580fb106220041ed9293027a439491782a1169a1ec4566400f806a005c00783230356002c00191ab00260f6c0c440138356003c00580032356005c191801d0026037c2de875a8027506c005801303ce0f7413885b9223a043423d828324ce) (q (ReplayFast.packedGroup 2 0x3e41454001800a0004003c5bd03ca01cc007800c800300140048007004200040ca4007802600140049357000646ac00340018026001419180190002153c8fa4009802a001419180af01fa005c0e484fb00120c5c02181ab0026235400d8d49081647d411483d10d260684095401b813e507c00d821b02c2) (ReplayFast.packedGroup 1 0xb000a001c2d680030d0601cc8d58001001e00346cb80108007001400380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38115 : (runProg 6 (evenMask 217) (s38115,get4 s38115 0) p38115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h40 h46 h47 h56 h60 h64 h77 h78 h91 h95 h96 h103 h114 h124 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38115 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7509 u47 47),(R u1 Z4 1)⟩,⟨Z882,(R Z4910 u103 103),Z882,Z882⟩,⟨Z1743,Z5760,Z1743,Z1743⟩,⟨Z2665,Z6896,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z166 68),(R Z3930 u103 103),Z7710,(R u68 Z166 68)⟩,⟨Z1076,(R Z5101 u91 91),Z1076,Z1076⟩,⟨(R Z1972 u104 104),Z6110,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2843 117),(R Z7019 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4359 u60 60) u91 91) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R (R Z5310 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u47 47),Z6486,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7154 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z595,(R (R Z4769 u78 78) u91 91),Z595,Z595⟩,⟨(R u77 Z1490 77),(R Z5501 u91 91),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2388,Z6779,Z2388,Z2388⟩,⟨Z3456,Z7400,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3733,Z7568,(R u65 Z21 65)⟩,⟨Z938,(R (R Z4949 u60 60) u124 124),Z938,Z938⟩,⟨Z1799,(R (R (R Z5825 u60 60) u114 114) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6933,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4076,(R Z7766 u47 47),(R u65 Z213 65)⟩,⟨Z1115,Z5165,Z1115,Z1115⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6202,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u57 Z2926 57),Z7068,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z453,(R (R (R Z4541 u60 60) u103 103) u124 124),Z453,Z453⟩,⟨Z1310,Z5355,Z1310,Z1310⟩,⟨Z2233,(R Z6582 u95 95),Z2233,Z2233⟩,⟨(R Z3233 u64 64),(R Z7199 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z666,(R (R Z4801 u78 78) u91 91),Z666,Z666⟩,⟨(R u96 Z1528 96),(R (R Z5556 u60 60) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2448 u103 103),(R Z6803 u47 47),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3501,Z7424,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R Z7634 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5026 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5868,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2744 117),(R Z6956 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4180 u60 60) u124 124),(R (R Z7827 u46 46) u47 47),(R Z279 u78 78)⟩,⟨Z1135,(R Z5208 u91 91),Z1135,Z1135⟩,⟨(R u121 Z2128 121),Z6330,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),(R Z7091 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z515,(R (R Z4638 u60 60) u124 124),Z515,Z515⟩,⟨Z1336,(R (R Z5409 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2270,(R Z6694 u46 46),Z2270,Z2270⟩,⟨Z3333,Z7227,Z3333,Z3333⟩⟩,⟨⟨(R u77 Z735 77),(R Z4841 u78 78),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1571,Z5678,Z1571,Z1571⟩,⟨Z2493,(R Z6836 u47 47),Z2493,Z2493⟩,⟨Z3566,Z7445,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3866,(R Z7663 u46 46),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),Z5071,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),Z6022,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6980,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4271 u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R Z1179 u95 95),Z5256,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2176,Z6410,Z2176,Z2176⟩,⟨(R u57 Z3010 57),Z7123,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4721 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),(R (R Z5455 u91 91) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2320 u13 13) u46 46),Z6735,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3384,Z7255,Z3384,Z3384⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u1 Z1663 1),(R (R (R Z5722 u60 60) u103 103) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z6865 u46 46),Z2634,Z2634⟩,⟨Z3602,Z7469,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R Z7518 u46 46),(R u1 Z8 1)⟩,⟨Z891,Z4920,Z891,Z891⟩,⟨(R Z1762 u114 114),(R (R (R Z5776 u60 60) u114 114) u124 124),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2673 56),Z6902,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3988 u78 78),(R Z7728 u46 46),(R u68 Z170 68)⟩,⟨Z1090,Z5113,Z1090,Z1090⟩,⟨(R Z1976 u104 104),Z6126,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 (R u40 Z2871 40) 56),(R (R Z7031 u46 46) u47 47),(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4470 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z5315 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,Z6506,Z2217,Z2217⟩,⟨(R Z3180 u64 64),(R (R Z7167 u46 46) u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4784 u78 78) u91 91),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1506,(R Z5521 u103 103),Z1506,Z1506⟩,⟨(R Z2398 u78 78),Z6783,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3465,(R Z7407 u46 46),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7584 u46 46),(R u65 Z26 65)⟩,⟨Z944,(R (R (R Z4963 u60 60) u91 91) u124 124),Z944,Z944⟩,⟨Z1815,Z5837,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z6937 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,(R (R Z4112 u60 60) u124 124),(R (R Z7779 u47 47) u95 95),Z228⟩,⟨Z1119,(R (R (R Z5180 u60 60) u114 114) u124 124),Z1119,Z1119⟩,⟨Z2083,(R Z6220 u46 46),Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7072,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z464,(R Z4548 u103 103),Z464,Z464⟩,⟨Z1317,(R Z5366 u103 103),Z1317,Z1317⟩,⟨Z2237,Z6610,Z2237,Z2237⟩,⟨(R u128 Z3242 128),Z7205,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4805 u78 78) u91 91),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u96 Z1537 96),(R (R (R Z5574 u60 60) u114 114) u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2452 u103 103),(R Z6809 u95 95),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3531,Z7429,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R Z7643 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5039 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),Z5962,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6961,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z290,(R Z4193 u91 91),(R Z7846 u47 47),Z290⟩,⟨Z1152,(R Z5213 u91 91),Z1152,Z1152⟩,⟨(R Z2157 u46 46),Z6350,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,(R Z7098 u95 95),Z2946,Z2946⟩⟩,⟨⟨Z526,(R (R Z4661 u60 60) u124 124),Z526,Z526⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨Z2279,Z6718,Z2279,Z2279⟩,⟨Z3351,Z7231,Z3351,Z3351⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4849 u78 78) u103 103),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R Z1575 u32 32),(R Z5687 u114 114),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2507,Z6843,Z2507,Z2507⟩,⟨Z3582,(R Z7450 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,(R Z7679 u47 47),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z5077 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1919 u103 103),Z6050,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6992 u95 95),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4301 u60 60) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u56 Z1186 56),(R (R (R Z5265 u60 60) u103 103) u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2180,(R Z6434 u46 46),Z2180,Z2180⟩,⟨(R u57 Z3014 57),(R Z7128 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4726 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u77 Z2330 77),(R Z6739 u95 95),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3412,Z7267,Z3412,Z3412⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4886 u60 60) u78 78) u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1698 65),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6876,Z2645,Z2645⟩,⟨Z3610,(R Z7479 u46 46),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7527 u46 46),(R u1 Z12 1)⟩,⟨Z911,Z4925,Z911,Z911⟩,⟨Z1773,(R (R Z5793 u60 60) u124 124),Z1773,Z1773⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6907,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4023 u78 78),(R (R Z7738 u47 47) u95 95),(R u68 Z174 68)⟩,⟨Z1101,(R Z5140 u103 103),Z1101,Z1101⟩,⟨Z1990,Z6150,Z1990,Z1990⟩,⟨(R u57 Z2914 57),Z7041,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4490 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5326 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6526,Z2222,Z2222⟩,⟨(R u128 Z3196 128),Z7189,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4789 u78 78),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1510,(R Z5533 u103 103),Z1510,Z1510⟩,⟨Z2430,(R Z6789 u46 46),Z2430,Z2430⟩,⟨Z3471,Z7412,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7594 u47 47),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z4977,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R (R Z5850 u60 60) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R Z6942 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z4126,(R (R Z7792 u46 46) u95 95),Z249⟩,⟨Z1123,Z5192,Z1123,Z1123⟩,⟨(R u121 Z2112 121),Z6294,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2934 121),Z7077,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4578 u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1325,(R (R Z5387 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2241,Z6634,Z2241,Z2241⟩,⟨(R u128 Z3293 128),Z7213,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z713,(R (R Z4812 u78 78) u91 91),Z713,Z713⟩,⟨(R Z1551 u78 78),Z5586,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6821,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3539,Z7434,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R Z7648 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5048 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1865 u104 104),Z5982,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6969,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z304,Z4198,Z304,Z304⟩,⟨Z1156,(R Z5221 u91 91),Z1156,Z1156⟩,⟨Z2164,Z6370,Z2164,Z2164⟩,⟨(R u57 Z2954 57),(R Z7109 u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4667,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1358,(R Z5422 u91 91),Z1358,Z1358⟩,⟨(R Z2291 u124 124),Z6724,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩,⟨⟨Z758,(R (R Z4857 u78 78) u103 103),Z758,Z758⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5705 u60 60) u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6848 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3587,(R Z7456 u95 95),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3879,(R Z7688 u95 95),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R (R Z5085 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,(R Z6066 u95 95),Z1955,Z1955⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z7005 u46 46) u95 95),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4314 u91 91),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨(R Z1203 u32 32),Z5275,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2184,Z6454,Z2184,Z2184⟩,⟨(R u121 Z3039 121),(R Z7134 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4748 u60 60) u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1449,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1449,Z1449⟩,⟨Z2375,Z6746,Z2375,Z2375⟩,⟨Z3418,Z7276,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4893 u78 78) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R (R (R Z5735 u60 60) u103 103) u124 124),Z1726,Z1726⟩,⟨Z2649,Z6884,Z2649,Z2649⟩,⟨Z3632,(R Z7484 u46 46),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,Z7559,(R u1 Z16 1)⟩,⟨(R Z916 u114 114),Z4936,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1789,(R (R Z5814 u60 60) u124 124),Z1789,Z1789⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6913 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4040 u60 60) u78 78) u124 124),(R Z7760 u47 47),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1108,(R (R Z5154 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6174,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u57 Z2919 57),Z7048,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4520 u103 103),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1299,Z5333,Z1299,Z1299⟩,⟨Z2226,(R Z6558 u47 47),Z2226,Z2226⟩,⟨(R u128 Z3200 128),(R Z7193 u95 95),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R (R Z4796 u60 60) u78 78) u124 124),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1520,(R Z5541 u103 103),Z1520,Z1520⟩,⟨Z2439,Z6795,Z2439,Z2439⟩,⟨Z3491,(R Z7419 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R Z7623 u46 46),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z5001,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R (R (R Z5861 u60 60) u114 114) u124 124),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2740 117),Z6948,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,(R Z4148 u103 103),Z7801,Z264⟩,⟨Z1127,Z5201,Z1127,Z1127⟩,⟨(R u121 Z2121 121),Z6310,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2938 121),Z7083,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4604,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1330,Z5396,Z1330,Z1330⟩,⟨(R Z2266 u60 60),(R Z6674 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7220,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R (R (R Z4823 u60 60) u78 78) u124 124),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨Z1567,(R (R (R Z5660 u60 60) u103 103) u124 124),Z1567,Z1567⟩,⟨(R u128 Z2486 128),Z6827,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3547,(R Z7440 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R (R Z7656 u46 46) u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z5057,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1883 53),Z6002,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2758 53),Z6974,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z328,Z4214,Z328,Z328⟩,⟨Z1174,(R Z5247 u103 103),Z1174,Z1174⟩,⟨Z2171,(R Z6390 u47 47),Z2171,Z2171⟩,⟨(R u121 Z2979 121),(R Z7115 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4683 u60 60) u114 114) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1366,(R (R Z5443 u91 91) u103 103),Z1366,Z1366⟩,⟨Z2295,Z6729,Z2295,Z2295⟩,⟨Z3375,Z7246,Z3375,Z3375⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4865 u60 60) u78 78) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5714 u60 60) u103 103) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2582,(R Z6854 u95 95),Z2582,Z2582⟩,⟨Z3594,Z7461,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R (R Z7701 u46 46) u95 95),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R (R Z5091 u91 91) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,(R Z6086 u46 46),Z1968,Z1968⟩,⟨(R u53 Z2819 53),(R Z7013 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4330 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R (R Z5295 u60 60) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2188,Z6474,Z2188,Z2188⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7141 u46 46) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4761 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1472 u13 13),(R (R (R Z5491 u60 60) u91 91) u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2380,(R Z6755 u95 95),Z2380,Z2380⟩,⟨Z3425,(R Z7288 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R Z4903 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,(R (R (R Z5750 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨Z2660,Z6890,Z2660,Z2660⟩,⟨Z3639,Z7501,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7510,(R u1 Z5 1)⟩,⟨Z885,Z4914,Z885,Z885⟩,⟨Z1749,(R (R Z5765 u60 60) u124 124),Z1749,Z1749⟩,⟨Z2666,(R Z6897 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z167 68),(R Z3978 u78 78),(R Z7723 u46 46),(R u68 Z167 68)⟩,⟨Z1077,(R Z5104 u103 103),Z1077,Z1077⟩,⟨(R Z1973 u104 104),Z6114,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2845 117),Z7020,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4382,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R (R Z5311 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2214 u47 47),Z6487,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7156,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u77 Z637 77),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1495 u95 95),(R (R (R Z5506 u60 60) u91 91) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2391,Z6780,Z2391,Z2391⟩,⟨Z3458,Z7401,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7574 u46 46),(R u65 Z23 65)⟩,⟨Z940,Z4950,Z940,Z940⟩,⟨Z1805,(R (R Z5829 u60 60) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6934,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4080 u103 103),(R Z7771 u95 95),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z5169 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6206,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u57 Z2927 57),Z7069,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z459,(R (R (R Z4542 u60 60) u103 103) u124 124),Z459,Z459⟩,⟨Z1311,Z5356,Z1311,Z1311⟩,⟨Z2234,(R (R Z6586 u46 46) u95 95),Z2234,Z2234⟩,⟨(R (R Z3234 u47 47) u64 64),Z7200,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z669,(R (R (R Z4802 u78 78) u91 91) u103 103),Z669,Z669⟩,⟨(R u96 Z1530 96),(R (R Z5563 u60 60) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2449 u103 103),Z6804,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3503,(R Z7425 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,(R Z7639 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5033 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R (R Z5872 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6957,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4182,(R Z7828 u46 46),(R Z280 u78 78)⟩,⟨Z1137,(R Z5210 u91 91),Z1137,Z1137⟩,⟨Z2131,(R Z6334 u46 46),Z2131,Z2131⟩,⟨(R u121 Z2943 121),Z7093,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,(R (R Z4640 u60 60) u124 124),Z517,Z517⟩,⟨Z1337,Z5411,Z1337,Z1337⟩,⟨Z2272,(R Z6702 u47 47),Z2272,Z2272⟩,⟨Z3335,Z7228,Z3335,Z3335⟩⟩,⟨⟨Z736,(R (R (R Z4846 u60 60) u78 78) u124 124),Z736,Z736⟩,⟨Z1572,(R (R Z5684 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u128 Z2496 128),Z6837,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3574,Z7446,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3868,Z7665,(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),Z5072,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z6030,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R Z6983 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z4274,Z334,Z334⟩,⟨(R Z1180 u95 95),(R Z5260 u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2177,Z6418,Z2177,Z2177⟩,⟨(R u57 Z3011 57),(R Z7124 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4722 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u60 60),(R (R Z5456 u91 91) u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2322,Z6736,Z2322,Z2322⟩,⟨Z3385,(R (R Z7261 u46 46) u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u96 Z792 96),(R Z4875 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u65 Z1689 65),(R Z5723 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6867,Z2635,Z2635⟩,⟨Z3603,(R Z7470 u46 46),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z7520,(R u1 Z9 1)⟩,⟨Z892,Z4921,Z892,Z892⟩,⟨(R Z1763 u114 114),(R (R Z5780 u60 60) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2678 56),Z6904,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3990 u78 78) u91 91),(R Z7730 u47 47),(R u68 Z171 68)⟩,⟨Z1093,Z5114,Z1093,Z1093⟩,⟨(R u40 Z1978 40),Z6130,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u56 (R u40 Z2875 40) 56),(R Z7032 u46 46),(R u56 (R u40 Z2875 40) 56),(R u56 (R u40 Z2875 40) 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4472 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z5318 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6514,Z2219,Z2219⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7168 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z641 77),(R Z4785 u78 78),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1507,Z5525,Z1507,Z1507⟩,⟨(R Z2399 u78 78),(R Z6784 u95 95),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3467,(R Z7408 u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7586,(R u65 Z27 65)⟩,⟨Z947,(R Z4965 u91 91),Z947,Z947⟩,⟨(R Z1816 u103 103),(R (R (R Z5840 u60 60) u114 114) u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2731 53),Z6938,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z242,Z4115,(R (R Z7787 u46 46) u95 95),Z242⟩,⟨Z1120,(R (R Z5184 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u57 Z2086 57),(R Z6222 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),(R Z7073 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z466,(R Z4552 u103 103),Z466,Z466⟩,⟨Z1319,(R (R (R Z5370 u60 60) u103 103) u124 124),Z1319,Z1319⟩,⟨Z2238,(R Z6614 u46 46),Z2238,Z2238⟩,⟨(R u128 Z3243 128),(R Z7206 u95 95),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z705,(R (R Z4806 u78 78) u91 91),Z705,Z705⟩,⟨(R u96 Z1539 96),(R (R Z5578 u60 60) u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2453 u103 103),Z6818,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3534,(R Z7430 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3806,Z7644,Z88⟩,⟨(R u4 Z987 4),Z5040,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5970,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6964,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z301,(R Z4194 u91 91),(R (R Z7849 u46 46) u47 47),Z301⟩,⟨Z1153,(R (R Z5216 u91 91) u114 114),Z1153,Z1153⟩,⟨(R Z2159 u46 46),Z6354,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2951 57),Z7105,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z532,(R (R Z4662 u60 60) u124 124),Z532,Z532⟩,⟨Z1346,(R Z5419 u91 91),Z1346,Z1346⟩,⟨Z2281,Z6719,Z2281,Z2281⟩,⟨Z3352,Z7233,Z3352,Z3352⟩⟩,⟨⟨(R u77 Z744 77),(R (R Z4850 u78 78) u103 103),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R Z1577 u32 32),(R (R Z5690 u60 60) u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6844 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3583,Z7451,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R (R Z7682 u46 46) u47 47),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z5079,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨Z2806,(R Z6997 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R (R Z4302 u60 60) u124 124),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u56 Z1189 56),(R Z5266 u103 103),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2181,(R Z6438 u47 47),Z2181,Z2181⟩,⟨(R u57 Z3015 57),Z7129,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4727 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),(R Z5471 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u77 Z2334 77),Z6740,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3413,(R Z7268 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z811,(R Z4887 u78 78),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5730 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R (R Z6878 u46 46) u47 47),Z2646,Z2646⟩,⟨Z3611,(R Z7480 u47 47),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R Z7528 u47 47),(R u1 Z13 1)⟩,⟨(R Z913 u114 114),Z4930,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1782,(R (R Z5799 u60 60) u124 124),Z1782,Z1782⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6908 u95 95),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z175,(R (R (R Z4037 u60 60) u78 78) u124 124),(R Z7739 u95 95),Z175⟩,⟨Z1103,(R (R (R Z5145 u60 60) u103 103) u124 124),Z1103,Z1103⟩,⟨(R Z2003 u47 47),(R Z6154 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2916 57),Z7042,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4501 u60 60) u124 124),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1280 121),(R Z5329 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z6538,Z2223,Z2223⟩,⟨(R u128 Z3197 128),Z7190,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z4792 u78 78),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1517,(R Z5535 u103 103),Z1517,Z1517⟩,⟨Z2431,(R Z6790 u47 47),Z2431,Z2431⟩,⟨Z3472,Z7413,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7595,(R u65 Z31 65)⟩,⟨Z966,Z4978,Z966,Z966⟩,⟨(R u40 (R u4 Z1825 4) 40),(R (R Z5851 u60 60) u124 124),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2737 117),(R Z6943 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,(R Z4130 u91 91),(R (R Z7794 u47 47) u95 95),Z250⟩,⟨Z1124,(R Z5193 u91 91),Z1124,Z1124⟩,⟨(R u121 Z2115 121),Z6298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2935 121),(R Z7078 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4579 u60 60) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1326,Z5388,Z1326,Z1326⟩,⟨Z2242,(R Z6638 u46 46),Z2242,Z2242⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7215,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z722,(R Z4814 u78 78),Z722,Z722⟩,⟨Z1564,(R Z5655 u103 103),Z1564,Z1564⟩,⟨Z2481,Z6824,Z2481,Z2481⟩,⟨Z3540,(R Z7435 u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R Z7649 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5054 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6971,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z306,Z4199,Z306,Z306⟩,⟨Z1158,(R (R Z5232 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2166,Z6374,Z2166,Z2166⟩,⟨(R u57 Z2955 57),Z7110,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4672,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1363,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1363,Z1363⟩,⟨(R Z2292 u124 124),Z6726,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3359,(R Z7239 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z759,(R (R Z4858 u78 78) u103 103),Z759,Z759⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5706 u60 60) u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6851 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,(R (R Z7457 u46 46) u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R Z7693 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z5086,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u56 (R u53 Z2810 53) 56),(R (R Z7006 u47 47) u95 95),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4322 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),(R (R Z5282 u60 60) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2185,Z6456,Z2185,Z2185⟩,⟨(R (R Z3050 u91 91) u124 124),Z7135,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4750 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,(R (R (R Z5485 u60 60) u91 91) u124 124),Z1469,Z1469⟩,⟨Z2376,Z6749,Z2376,Z2376⟩,⟨Z3420,(R Z7283 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R (R (R (R Z5740 u60 60) u103 103) u114 114) u124 124),Z1729,Z1729⟩,⟨Z2657,Z6886,Z2657,Z2657⟩,⟨Z3633,(R Z7486 u47 47),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R Z7562 u46 46),(R u1 Z17 1)⟩,⟨Z917,(R Z4937 u91 91),Z917,Z917⟩,⟨Z1790,(R (R Z5815 u60 60) u124 124),Z1790,Z1790⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z6914 u47 47),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z4051,Z7761,(R u65 Z207 65)⟩,⟨Z1110,(R Z5159 u114 114),Z1110,Z1110⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6182,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u57 Z2920 57),(R Z7049 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4528 u103 103),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1300,(R (R Z5337 u60 60) u124 124),Z1300,Z1300⟩,⟨Z2228,Z6562,Z2228,Z2228⟩,⟨Z3209,Z7194,Z3209,Z3209⟩⟩,⟨⟨(R u77 Z651 77),(R Z4797 u78 78),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R Z1521 u32 32),(R Z5545 u114 114),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2440,Z6796,Z2440,Z2440⟩,⟨Z3493,(R Z7420 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R (R Z7627 u46 46) u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R (R Z5009 u60 60) u103 103) u124 124),Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z5862 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z6950 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,Z4150,Z7810,Z270⟩,⟨Z1128,(R (R Z5205 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u121 Z2123 121),(R Z6314 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),Z7084,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,(R (R Z4609 u60 60) u124 124),Z493,Z493⟩,⟨Z1331,(R (R Z5400 u60 60) u124 124),Z1331,Z1331⟩,⟨(R Z2267 u60 60),(R Z6678 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3317,Z7222,Z3317,Z3317⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R Z4824 u78 78),(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨Z1568,(R Z5662 u103 103),Z1568,Z1568⟩,⟨Z2487,Z6829,Z2487,Z2487⟩,⟨Z3548,(R Z7441 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R (R Z7657 u47 47) u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5058 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z6010,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z6975,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4242 u60 60) u124 124),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1176 u95 95),Z5250,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2173,Z6394,Z2173,Z2173⟩,⟨(R u121 Z2982 121),Z7116,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4697 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,(R Z5446 u91 91),Z1367,Z1367⟩,⟨(R (R Z2316 u46 46) u47 47),Z6731,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3376,(R Z7248 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z780,(R Z4866 u78 78),Z780,Z780⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5716 u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2585,Z6858,Z2585,Z2585⟩,⟨Z3595,Z7463,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R (R Z7702 u47 47) u95 95),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z5093 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,(R Z6090 u47 47),Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z7014,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4338 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),Z5296,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2189,(R Z6478 u46 46),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7142 u47 47) u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1473 u13 13),(R Z5492 u91 91),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2382,(R Z6760 u46 46),Z2382,Z2382⟩,⟨Z3427,(R Z7290 u47 47),Z3427,Z3427⟩⟩,⟨⟨Z859,Z4905,Z859,Z859⟩,⟨Z1738,(R (R (R Z5751 u60 60) u103 103) u124 124),Z1738,Z1738⟩,⟨Z2661,Z6891,Z2661,Z2661⟩,⟨Z3641,Z7502,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7512,(R u1 Z6 1)⟩,⟨Z887,(R (R Z4918 u60 60) u124 124),Z887,Z887⟩,⟨Z1760,Z5767,Z1760,Z1760⟩,⟨(R u56 Z2667 56),(R Z6898 u47 47),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u68 Z168 68),(R Z3986 u78 78),(R Z7724 u47 47),(R u68 Z168 68)⟩,⟨Z1087,Z5108,Z1087,Z1087⟩,⟨(R Z1974 u104 104),Z6118,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2847 117),(R Z7027 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4410 u60 60) u124 124),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1248 57),Z5312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2215 u47 47),Z6494,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3158,(R Z7163 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z638 77),(R Z4782 u78 78),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1500,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1500,Z1500⟩,⟨(R Z2396 u78 78),Z6781,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3460,(R Z7402 u95 95),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,Z7576,(R u65 Z24 65)⟩,⟨Z941,(R Z4952 u91 91),Z941,Z941⟩,⟨(R Z1813 u103 103),(R (R Z5835 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2726 53),Z6935,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4099 u114 114),(R (R Z7773 u47 47) u95 95),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1117,(R (R Z5175 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u56 (R u40 Z2050 40) 56),Z6214,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u57 Z2928 57),Z7070,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z461,(R (R (R Z4543 u60 60) u103 103) u124 124),Z461,Z461⟩,⟨Z1313,(R (R Z5360 u60 60) u124 124),Z1313,Z1313⟩,⟨Z2235,(R Z6594 u95 95),Z2235,Z2235⟩,⟨(R (R Z3235 u47 47) u64 64),Z7202,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4803 u78 78) u91 91),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1533,(R (R Z5569 u60 60) u124 124),Z1533,Z1533⟩,⟨Z2450,Z6807,Z2450,Z2450⟩,⟨Z3505,Z7426,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3800,(R Z7640 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z5035,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5954,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z6959,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,Z4184,(R (R Z7843 u46 46) u47 47),Z281⟩,⟨Z1146,(R (R Z5211 u91 91) u103 103),Z1146,Z1146⟩,⟨Z2136,(R Z6338 u47 47),Z2136,Z2136⟩,⟨(R u121 Z2944 121),Z7095,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z518,(R Z4651 u114 114),Z518,Z518⟩,⟨Z1338,(R (R Z5415 u60 60) u124 124),Z1338,Z1338⟩,⟨Z2273,Z6713,Z2273,Z2273⟩,⟨Z3337,(R Z7229 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z738,(R Z4847 u78 78),Z738,Z738⟩,⟨Z1573,Z5685,Z1573,Z1573⟩,⟨(R u128 Z2499 128),(R Z6839 u95 95),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3575,Z7448,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3873,(R Z7669 u46 46),(R u4 Z147 4)⟩,⟨Z1018,Z5074,Z1018,Z1018⟩,⟨(R u117 Z1914 117),Z6042,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),(R Z6989 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4287,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1181 u95 95),(R Z5261 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2178,Z6422,Z2178,Z2178⟩,⟨(R u57 Z3012 57),(R Z7125 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4723 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u77 Z2325 77),Z6737,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3386,(R (R Z7262 u47 47) u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1692 65),(R Z5724 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2636,(R Z6874 u46 46),Z2636,Z2636⟩,⟨Z3606,(R Z7471 u47 47),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R Z7522 u95 95),(R u1 Z10 1)⟩,⟨Z895,(R Z4922 u91 91),Z895,Z895⟩,⟨(R Z1764 u114 114),(R (R Z5786 u60 60) u124 124),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2679 56),Z6905,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4008 u78 78) u103 103),(R Z7733 u95 95),(R u68 Z172 68)⟩,⟨Z1098,(R (R Z5135 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u40 Z1981 40),Z6138,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u56 (R u40 Z2878 40) 56),(R Z7034 u47 47),(R u56 (R u40 Z2878 40) 56),(R u56 (R u40 Z2878 40) 56)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4480,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1270 121),(R (R (R Z5324 u60 60) u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z6518 u46 46),Z2220,Z2220⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7170 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z644 77),(R Z4787 u78 78),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1508,(R (R Z5529 u60 60) u124 124),Z1508,Z1508⟩,⟨(R Z2400 u78 78),Z6785,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3469,Z7409,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7588 u95 95),(R u65 Z28 65)⟩,⟨Z950,Z4967,Z950,Z950⟩,⟨(R Z1817 u103 103),(R (R Z5844 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2732 53),Z6939,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,Z4119,(R (R Z7788 u47 47) u95 95),Z243⟩,⟨Z1121,(R (R Z5190 u60 60) u124 124),Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R Z6224 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),Z7074,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z476,(R Z4566 u114 114),Z476,Z476⟩,⟨Z1320,(R Z5371 u103 103),Z1320,Z1320⟩,⟨Z2239,(R Z6618 u47 47),Z2239,Z2239⟩,⟨(R u128 Z3245 128),(R Z7211 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z710,(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),Z710,Z710⟩,⟨(R u96 Z1541 96),(R (R Z5584 u60 60) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2454,Z6819,Z2454,Z2454⟩,⟨Z3536,(R Z7431 u47 47),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,Z7645,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5044 u60 60) u114 114) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5974,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z6966,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z302,(R Z4195 u91 91),Z302,Z302⟩,⟨Z1154,(R (R (R Z5219 u60 60) u91 91) u124 124),Z1154,Z1154⟩,⟨(R Z2161 u46 46),Z6358,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2952 57),Z7107,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4663 u60 60) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1347,(R (R Z5420 u91 91) u103 103),Z1347,Z1347⟩,⟨(R Z2289 u124 124),Z6720,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3353,(R Z7234 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u77 Z746 77),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u96 Z1644 96),(R (R (R Z5695 u60 60) u114 114) u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6845 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3585,(R Z7453 u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3877,(R Z7683 u46 46),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z5080,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u40 Z1937 40),Z6058,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6998 u47 47),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4303 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u56 Z1192 56),(R Z5267 u103 103),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2182,Z6442,Z2182,Z2182⟩,⟨(R u121 Z3036 121),Z7132,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4732,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5473 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u77 Z2336 77),(R Z6744 u46 46),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3415,(R Z7274 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4889 u78 78) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5731 u103 103),Z1706,Z1706⟩,⟨Z2647,(R Z6879 u46 46),Z2647,Z2647⟩,⟨Z3613,Z7481,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7529,(R u1 Z14 1)⟩,⟨(R Z914 u114 114),(R (R Z4934 u60 60) u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1787,(R (R (R Z5804 u60 60) u114 114) u124 124),Z1787,Z1787⟩,⟨(R (R Z2715 u114 114) u120 120),Z6910,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4038 u60 60) u78 78) u124 124),Z7752,(R u1 Z176 1)⟩,⟨Z1105,(R Z5146 u103 103),Z1105,Z1105⟩,⟨(R u40 Z2031 40),(R Z6158 u47 47),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u57 Z2917 57),Z7043,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4502 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),Z5330,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,Z6550,Z2224,Z2224⟩,⟨(R u128 Z3198 128),Z7191,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4793 u78 78) u114 114),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1518,(R (R (R Z5539 u60 60) u103 103) u124 124),Z1518,Z1518⟩,⟨Z2433,Z6791,Z2433,Z2433⟩,⟨Z3488,(R Z7414 u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7601 u46 46) u95 95),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z4991 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),(R (R (R Z5854 u60 60) u114 114) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6944,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z4136,(R Z7799 u46 46),Z251⟩,⟨Z1125,Z5194,Z1125,Z1125⟩,⟨(R u121 Z2117 121),Z6302,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2936 121),(R Z7079 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z490,(R (R Z4580 u60 60) u124 124),Z490,Z490⟩,⟨Z1328,Z5390,Z1328,Z1328⟩,⟨Z2243,(R Z6642 u47 47),Z2243,Z2243⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7217,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R Z727 u13 13) u47 47),(R Z4818 u78 78),(R (R Z727 u13 13) u47 47),(R (R Z727 u13 13) u47 47)⟩,⟨Z1565,(R (R Z5657 u103 103) u114 114),Z1565,Z1565⟩,⟨(R u128 Z2483 128),(R Z6825 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3545,Z7436,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,Z7650,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5055 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z5990,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6972,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z310,Z4206,Z310,Z310⟩,⟨Z1161,Z5233,Z1161,Z1161⟩,⟨Z2167,Z6382,Z2167,Z2167⟩,⟨(R u57 Z2956 57),Z7113,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4681 u60 60) u114 114) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1364,(R Z5429 u91 91),Z1364,Z1364⟩,⟨(R Z2293 u124 124),(R Z6727 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3372,(R Z7244 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z762,(R (R Z4862 u78 78) u114 114),Z762,Z762⟩,⟨(R u96 Z1649 96),Z5707,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,(R (R Z6852 u46 46) u95 95),Z2576,Z2576⟩,⟨Z3591,(R (R Z7458 u47 47) u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R Z7694 u47 47),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),Z5087,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z7007 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R (R Z4326 u91 91) u103 103),(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨(R u96 Z1213 96),Z5285,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2186,Z6462,Z2186,Z2186⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7137 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4752 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1470 u13 13),(R Z5486 u91 91),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2377,Z6751,Z2377,Z2377⟩,⟨Z3422,(R Z7284 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R (R (R Z5744 u60 60) u103 103) u124 124),Z1734,Z1734⟩,⟨Z2658,Z6888,Z2658,Z2658⟩,⟨Z3635,Z7491,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3730,(R Z7564 u47 47),(R u1 Z18 1)⟩,⟨Z922,Z4938,Z922,Z922⟩,⟨Z1793,(R Z5817 u114 114),Z1793,Z1793⟩,⟨(R u53 Z2721 53),Z6915,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4059,(R (R Z7763 u46 46) u47 47),(R u65 Z208 65)⟩,⟨Z1113,(R (R Z5162 u60 60) u124 124),Z1113,Z1113⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6190,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u57 Z2921 57),(R Z7050 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,(R (R Z4531 u103 103) u114 114),Z440,Z440⟩,⟨Z1302,Z5338,Z1302,Z1302⟩,⟨Z2230,(R Z6570 u95 95),Z2230,Z2230⟩,⟨Z3211,Z7197,Z3211,Z3211⟩⟩,⟨⟨Z663,(R Z4798 u78 78),Z663,Z663⟩,⟨(R Z1526 u32 32),(R (R Z5548 u60 60) u124 124),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2443,Z6798,Z2443,Z2443⟩,⟨Z3495,Z7421,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,(R Z7628 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z5011 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R (R Z5866 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z6951,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4163,(R Z7813 u46 46),(R Z275 u78 78)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6318,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),Z7085,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,(R (R Z4610 u60 60) u124 124),Z512,Z512⟩,⟨Z1334,Z5401,Z1334,Z1334⟩,⟨(R Z2268 u60 60),Z6682,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3321,(R Z7223 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u77 Z732 77),(R Z4825 u78 78),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1569,(R (R Z5669 u60 60) u124 124),Z1569,Z1569⟩,⟨(R u128 Z2490 128),Z6834,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3550,Z7442,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3854,(R Z7658 u95 95),(R u4 Z143 4)⟩,⟨(R u68 Z1012 68),Z5059,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1887 53),(R Z6014 u46 46),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2761 53),(R Z6978 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4251,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1177 u95 95),Z5251,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2174,Z6402,Z2174,Z2174⟩,⟨(R (R Z2998 u114 114) u124 124),Z7118,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4698 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1394,Z1394⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6733,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3378,(R Z7253 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R Z783 u32 32),(R Z4867 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5719 u103 103) u114 114),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2613,Z6861,Z2613,Z2613⟩,⟨Z3596,(R Z7464 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R Z7703 u95 95),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5099 u60 60) u91 91) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z6094,Z1970,Z1970⟩,⟨(R u53 Z2821 53),Z7017,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4346 u91 91) u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1231 u120 120),(R (R (R Z5300 u60 60) u114 114) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2198,(R Z6480 u46 46),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7143 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4766 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u77 Z1479 77),(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2385,(R Z6761 u47 47),Z2385,Z2385⟩,⟨Z3428,Z7398,Z3428,Z3428⟩⟩,⟨⟨Z864,Z4907,Z864,Z864⟩,⟨Z1739,(R Z5752 u103 103),Z1739,Z1739⟩,⟨Z2662,(R Z6892 u95 95),Z2662,Z2662⟩,⟨Z3642,Z7507,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,Z7514,(R u1 Z7 1)⟩,⟨Z890,Z4919,Z890,Z890⟩,⟨(R Z1761 u114 114),(R (R Z5771 u60 60) u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2672 56),Z6899,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3987 u78 78),(R (R Z7727 u46 46) u47 47),(R u68 Z169 68)⟩,⟨Z1088,(R (R Z5112 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1975,Z6122,Z1975,Z1975⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7028 u47 47),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z387,Z4416,Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5313 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2216,Z6502,Z2216,Z2216⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7164 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z639 77),(R Z4783 u78 78),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1505,(R Z5508 u91 91),Z1505,Z1505⟩,⟨(R Z2397 u78 78),Z6782,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3462,Z7406,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7578,(R u65 Z25 65)⟩,⟨Z942,(R Z4954 u91 91),Z942,Z942⟩,⟨(R Z1814 u103 103),(R (R Z5836 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2728 53),Z6936,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4103,(R (R Z7778 u46 46) u95 95),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1118,Z5176,Z1118,Z1118⟩,⟨(R u40 Z2052 40),(R Z6218 u46 46),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2929 57),Z7071,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z462,(R (R (R Z4544 u60 60) u103 103) u124 124),Z462,Z462⟩,⟨Z1316,(R Z5365 u103 103),Z1316,Z1316⟩,⟨Z2236,Z6602,Z2236,Z2236⟩,⟨(R Z3237 u47 47),Z7204,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4804 u78 78) u91 91),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1535,Z5570,Z1535,Z1535⟩,⟨(R Z2451 u103 103),Z6808,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3530,Z7427,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,Z7641,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z5036 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),Z5958,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z6960,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z289,Z4190,(R Z7844 u46 46),Z289⟩,⟨Z1151,(R Z5212 u91 91),Z1151,Z1151⟩,⟨Z2151,Z6342,Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z7097,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z523,Z4655,Z523,Z523⟩,⟨Z1339,(R (R Z5416 u60 60) u124 124),Z1339,Z1339⟩,⟨Z2275,Z6716,Z2275,Z2275⟩,⟨Z3341,Z7230,Z3341,Z3341⟩⟩,⟨⟨Z740,(R Z4848 u78 78),Z740,Z740⟩,⟨(R Z1574 u32 32),Z5686,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2502 u104 104),Z6840,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3581,(R Z7449 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3874,(R Z7678 u46 46),(R u4 Z152 4)⟩,⟨Z1023,Z5076,Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z6046,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z6990,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4291 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,(R Z5263 u103 103),Z1182,Z1182⟩,⟨Z2179,Z6430,Z2179,Z2179⟩,⟨(R u57 Z3013 57),Z7126,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4725 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5462 u91 91) u103 103),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u77 Z2328 77),Z6738,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3388,(R Z7263 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u96 Z804 96),(R Z4882 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1694 65),(R (R Z5726 u103 103) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R Z6875 u47 47),Z2639,Z2639⟩,⟨Z3609,Z7472,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,Z7526,(R u1 Z11 1)⟩,⟨Z901,Z4923,Z901,Z901⟩,⟨Z1765,(R (R Z5787 u60 60) u124 124),Z1765,Z1765⟩,⟨(R Z2690 u60 60),Z6906,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4010 u78 78),(R (R Z7737 u46 46) u95 95),(R u68 Z173 68)⟩,⟨Z1100,Z5136,Z1100,Z1100⟩,⟨(R u40 Z1984 40),Z6142,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R u56 Z2881 56) u64 64),Z7038,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4482,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5325 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R Z6522 u47 47),Z2221,Z2221⟩,⟨(R Z3183 u46 46),Z7188,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4788 u78 78) u103 103),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1509,Z5531,Z1509,Z1509⟩,⟨Z2428,Z6788,Z2428,Z2428⟩,⟨Z3470,Z7411,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7593 u46 46),(R u65 Z29 65)⟩,⟨Z956,(R (R Z4976 u60 60) u124 124),Z956,Z956⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6941,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z4122,(R (R (R Z7791 u46 46) u47 47) u95 95),Z248⟩,⟨Z1122,(R (R Z5191 u60 60) u124 124),Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z6226,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7075,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z482,(R (R Z4577 u60 60) u124 124),Z482,Z482⟩,⟨Z1322,(R (R Z5379 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2240,Z6622,Z2240,Z2240⟩,⟨(R Z3263 u95 95),(R Z7212 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z711,(R (R Z4811 u78 78) u91 91),Z711,Z711⟩,⟨Z1544,(R (R Z5585 u60 60) u124 124),Z1544,Z1544⟩,⟨(R u40 Z2472 40),(R Z6820 u95 95),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3538,Z7432,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,Z7647,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z5046 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5978,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z6967 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z303,(R Z4196 u91 91),Z303,Z303⟩,⟨Z1155,(R Z5220 u91 91),Z1155,Z1155⟩,⟨Z2163,Z6362,Z2163,Z2163⟩,⟨(R u57 Z2953 57),Z7108,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z541,(R (R Z4664 u60 60) u124 124),Z541,Z541⟩,⟨Z1349,(R Z5421 u91 91),Z1349,Z1349⟩,⟨Z2290,(R Z6722 u95 95),Z2290,Z2290⟩,⟨Z3355,(R Z7235 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R Z756 u95 95),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5699 u60 60) u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6846,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,(R Z7454 u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3878,(R Z7685 u47 47),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),Z5081,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),Z6062,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6999,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4304 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u56 Z1195 56),(R (R Z5274 u60 60) u124 124),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2183,Z6450,Z2183,Z2183⟩,⟨(R u121 Z3037 121),(R Z7133 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4736 u78 78) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R Z5476 u91 91),Z1447,Z1447⟩,⟨Z2342,(R Z6745 u47 47),Z2342,Z2342⟩,⟨Z3417,(R Z7275 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R (R Z5732 u103 103) u114 114),Z1712,Z1712⟩,⟨Z2648,(R Z6881 u47 47),Z2648,Z2648⟩,⟨Z3620,(R (R Z7483 u46 46) u47 47),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R (R Z7536 u47 47) u95 95),(R u1 Z15 1)⟩,⟨(R Z915 u114 114),Z4935,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1788,(R (R Z5808 u60 60) u124 124),Z1788,Z1788⟩,⟨(R (R Z2716 u114 114) u124 124),Z6912,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4039 u60 60) u78 78) u124 124),(R Z7759 u46 46),(R u65 Z202 65)⟩,⟨Z1107,(R Z5147 u103 103),Z1107,Z1107⟩,⟨(R u40 Z2032 40),Z6162,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u57 Z2918 57),(R Z7044 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5332,Z1288,Z1288⟩,⟨Z2225,(R Z6554 u46 46),Z2225,Z2225⟩,⟨(R u128 Z3199 128),Z7192,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z4794 u78 78),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1519,(R Z5540 u103 103),Z1519,Z1519⟩,⟨Z2434,Z6794,Z2434,Z2434⟩,⟨Z3489,Z7418,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R (R Z7602 u47 47) u95 95),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R (R Z4999 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),(R (R (R Z5860 u60 60) u114 114) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6946,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,(R Z4147 u103 103),(R Z7800 u47 47),Z254⟩,⟨Z1126,(R Z5197 u103 103),Z1126,Z1126⟩,⟨(R u121 Z2119 121),Z6306,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2937 121),Z7080,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4596,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1329,(R (R Z5394 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2264,Z6646,Z2264,Z2264⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7219,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z4819 u78 78),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨Z1566,(R Z5658 u103 103),Z1566,Z1566⟩,⟨Z2484,(R Z6826 u47 47),Z2484,Z2484⟩,⟨Z3546,Z7439,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R Z7655 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z5056,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z5998,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6973 u95 95),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z315,(R Z4212 u103 103),Z315,Z315⟩,⟨Z1165,Z5234,Z1165,Z1165⟩,⟨Z2169,(R Z6386 u46 46),Z2169,Z2169⟩,⟨(R u121 Z2978 121),(R Z7114 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z546,(R (R (R Z4682 u60 60) u114 114) u124 124),Z546,Z546⟩,⟨Z1365,(R Z5430 u91 91),Z1365,Z1365⟩,⟨(R Z2294 u124 124),(R Z6728 u47 47),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3373,(R Z7245 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z771,(R Z4863 u78 78),Z771,Z771⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5709 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2581,(R (R Z6853 u47 47) u95 95),Z2581,Z2581⟩,⟨Z3593,(R Z7459 u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,Z7695,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z5088 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1967,Z6082,Z1967,Z1967⟩,⟨(R u53 Z2818 53),Z7009,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R (R Z4328 u91 91) u103 103),(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u96 Z1216 96),(R (R Z5289 u60 60) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2187,Z6466,Z2187,Z2187⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7140 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4754 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1471 u13 13),(R Z5489 u91 91),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2379,Z6752,Z2379,Z2379⟩,⟨Z3424,(R (R Z7287 u46 46) u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5746 u103 103),Z1735,Z1735⟩,⟨Z2659,Z6889,Z2659,Z2659⟩,⟨Z3637,Z7499,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,Z7567,(R u65 Z20 65)⟩,⟨Z935,Z4945,Z935,Z935⟩,⟨Z1794,(R (R Z5820 u60 60) u124 124),Z1794,Z1794⟩,⟨(R u53 Z2722 53),Z6932,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4062 u91 91),(R Z7764 u46 46),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1114,Z5163,Z1114,Z1114⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6194,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u57 Z2922 57),Z7051,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z452,(R (R Z4532 u103 103) u114 114),Z452,Z452⟩,⟨Z1305,Z5339,Z1305,Z1305⟩,⟨Z2232,(R Z6574 u95 95),Z2232,Z2232⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7198 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z664,(R (R Z4799 u78 78) u91 91),Z664,Z664⟩,⟨(R u96 Z1527 96),Z5551,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2446,Z6801,Z2446,Z2446⟩,⟨Z3498,Z7423,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,Z7633,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5018 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R (R Z5867 u60 60) u124 124),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2743 117),Z6952,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4178 u60 60) u124 124),(R Z7824 u47 47),(R Z276 u78 78)⟩,⟨Z1134,Z5207,Z1134,Z1134⟩,⟨(R u121 Z2126 121),Z6322,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),Z7087,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z514,(R (R Z4612 u60 60) u124 124),Z514,Z514⟩,⟨Z1335,(R (R (R Z5405 u60 60) u114 114) u124 124),Z1335,Z1335⟩,⟨Z2269,(R (R Z6690 u46 46) u47 47),Z2269,Z2269⟩,⟨Z3331,(R Z7224 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4838 u78 78) u103 103),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1570,(R (R Z5677 u60 60) u124 124),Z1570,Z1570⟩,⟨(R u128 Z2492 128),(R Z6835 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3563,(R Z7444 u95 95),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3861,Z7662,(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R (R Z5070 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R Z6018 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),(R Z6979 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4254 u91 91),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1178,(R (R Z5255 u60 60) u124 124),Z1178,Z1178⟩,⟨Z2175,Z6406,Z2175,Z2175⟩,⟨Z2999,Z7121,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4699 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,(R Z5452 u91 91),Z1396,Z1396⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z6734,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3382,(R Z7254 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4870 u78 78) u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1659,(R Z5720 u103 103),Z1659,Z1659⟩,⟨Z2623,Z6864,Z2623,Z2623⟩,⟨Z3601,Z7466,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,Z7707,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5100 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1971 u104 104),Z6102,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2822 53),(R Z7018 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,(R (R Z5304 u60 60) u124 124),Z1235,Z1235⟩,⟨(R Z2210 u47 47),(R Z6482 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7150,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4767 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u77 Z1481 77),(R (R (R Z5500 u60 60) u91 91) u124 124),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2386,Z6762,Z2386,Z2386⟩,⟨Z3430,Z7399,Z3430,Z3430⟩⟩,⟨⟨Z879,Z4909,Z879,Z879⟩,⟨Z1740,(R (R Z5758 u60 60) u124 124),Z1740,Z1740⟩,⟨Z2663,Z6893,Z2663,Z2663⟩,⟨Z3644,(R Z7508 u46 46),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38115 ok38115)
