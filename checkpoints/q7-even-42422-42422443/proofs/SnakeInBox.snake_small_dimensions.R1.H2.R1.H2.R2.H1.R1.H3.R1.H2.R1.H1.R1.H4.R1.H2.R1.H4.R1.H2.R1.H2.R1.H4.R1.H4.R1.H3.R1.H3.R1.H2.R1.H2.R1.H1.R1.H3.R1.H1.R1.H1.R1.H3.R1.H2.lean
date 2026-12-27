import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s26969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 12416589993) (lf 139652339056726) (lf 12416589993) (lf 12416589993)) (node (lf 14698537163) (lf 1022408384810631188) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 1153035864822644772) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 15301910628) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288702993) (lf 8043618184630142189620) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322190992) (lf 1022420480646676518) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1728691)) (node (node (lf 12013723795) (lf 113258758275150) (lf 12013723795) (lf 12013723795)) (node (lf 8120639513) (lf 1008918473160163404) (lf 8120639513) (lf 8120639513)) (node (lf 2072795) (lf 140752723771472) (lf 2072795) (lf 2072795)) (lf 3260675)) (node (node (lf 1319053) (lf 138550008840236) (lf 1319053) (lf 1319053)) (node (lf 14161584323) (lf 1026943867859796064) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 6789122476433113088020) (lf 57731139018789) (lf 57731139018789)) (lf 3424565))) (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 15301804132) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 1022408384944848918) (lf 14027432139) (lf 14027432139)) (node (lf 8389500973) (lf 1153030368069730352) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 810742499852582956) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 8486511179185817124916) (lf 1532083) (lf 1532083)) (node (lf 186922681647172) (lf 140749300326448) (lf 186922681647172) (lf 186922681647172)) (lf 2023655)) (node (node (lf 118207768879251) (lf 1035945571099918422) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150619963546) (lf 112158240014412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195735) (lf 6493974566855176880140) (lf 123710025195735) (lf 123710025195735)) (lf 3326221)) (node (node (lf 2886000675) (lf 113262180548666) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 1135032458745348196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 972874286601994262) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 103915728511141) (lf 7896017206044386557996) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945543) (lf 1044959918455324698) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911055) (lf 972881985733640252) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1026919680013271092) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 8265069188806141919290) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 1022424880169648188) (lf 122609976631495) (lf 122609976631495)) (lf 208915598884972)) (node (node (lf 12416393365) (lf 1135030260460388448) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 117655261069396) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556818464) (lf 1044953870201847820) (lf 193520556818464) (lf 193520556818464)) (lf 3277079)) (node (node (lf 6641602578041397330052) (lf 125358016593996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 1022405085738827788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1153030366593335322) (lf 66527500738633) (lf 66527500738633)) (lf 3490125))) (node (node (node (lf 598057) (lf 12080701492) (lf 598057) (lf 598057)) (node (lf 12819243175) (lf 94566053740588) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434573) (lf 140754333990944) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 1044953873959944260) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 981896878013235276) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 981886980865081402) (lf 12819308711) (lf 12819308711)) (node (lf 119311374549144) (lf 140752723623998) (lf 119311374549144) (lf 119311374549144)) (lf 115457101795695841518534718)) (node (node (lf 14698373275) (lf 139646433361925) (lf 14698373275) (lf 14698373275)) (node (lf 4228358193) (lf 8486511197877514797142) (lf 4228358193) (lf 4228358193)) (node (lf 17248821409) (lf 972880883134988302) (lf 17248821409) (lf 17248821409)) (lf 3227941)) (node (node (lf 3288670247) (lf 14362001492) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1022405085873045518) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 7674701306558673305632) (lf 892971) (lf 892971)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 14630649946) (lf 3959791659) (lf 3959791659)) (node (lf 8043708269824413548682) (lf 1022420479438716948) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056363) (lf 1153024869840420902) (lf 2056363) (lf 2056363))) (node (node (lf 5033271307) (lf 1089648) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914660876304) (lf 7600977391653600460852) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 1022439172344627238) (lf 5839167571) (lf 5839167571)) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 1144027564110495822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 981896877006602316) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553499271372) (lf 17181638755) (lf 138553499271372) (lf 138553499271372)) (lf 3383707)) (node (node (lf 1548437) (lf 113261777895476) (lf 1548437) (lf 1548437)) (node (lf 8338874188302428700867) (lf 1035951067114553440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1153022669609173012) (lf 134705812644005) (lf 134705812644005)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 15436021862) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513101) (lf 1022424877619511318) (lf 15906513101) (lf 15906513101)) (node (lf 15906676909) (lf 1153043562209460272) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797121270128132100) (lf 981879285827190828) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550824083) (lf 8486529193584326639668) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 846777891659677752) (lf 52232641470535) (lf 52232641470535)) (lf 206716307161144)) (node (node (lf 1253401) (lf 1144031961552699399) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 8412679181188222074958) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862871) (lf 1153011673955860492) (lf 140202833862871) (lf 140202833862871)) (lf 3260687)) (node (node (lf 12013838499) (lf 123157785346106) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1135033558256975974) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 8560172038198548529174) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260741))) (node (node (node (lf 1171591) (lf 3473789) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 810742498980167724) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439695047) (lf 1022413883174158368) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958095) (lf 972891881338437692) (lf 1958095) (lf 1958095))) (node (node (lf 5435957263) (lf 1135006071070359604) (lf 5435957263) (lf 5435957263)) (node (lf 134702859493557) (lf 963872580610719802) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116066455) (lf 118759873077308) (lf 135804116066455) (lf 135804116066455)) (lf 1711436586065690684)) (node (node (lf 14564139161) (lf 125353251962980) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 1035951066443415636) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 1153002877996924942) (lf 15101321425) (lf 15101321425)) (lf 3195163)) (node (node (lf 8412526040113757855876) (lf 138552156323916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 1022418279878557708) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 1153043560733065242) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260753))) (node (node (node (lf 1384583) (lf 12483354682) (lf 1384583) (lf 1384583)) (node (lf 16040468623) (lf 8412679162496524402732) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192721) (lf 846766896543399972) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007267) (lf 999917877820375110) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 112159112429644) (lf 14027202705) (lf 14027202705)) (node (lf 12819161239) (lf 1008908578629353530) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 124809066872900) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099733975230)) (node (node (lf 12684894363) (lf 1144052852877934716) (lf 12684894363) (lf 12684894363)) (node (lf 4228259873) (lf 1026938370838528086) (lf 4228259873) (lf 4228259873)) (node (lf 141302345375905) (lf 1153030365788028942) (lf 141302345375905) (lf 141302345375905)) (lf 3211559)) (node (node (lf 3825541157) (lf 15435874388) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 846754801915494414) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909355) (lf 8191291205416773091360) (lf 909355) (lf 909355)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 125359358771296) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1022431474555158548) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 6936804530807277813808) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033385995) (lf 16912449541) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 963869282075836468) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1022418282294476848) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 10182836929063844724740) (lf 8926396500) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576115739) (lf 9298167931624653324364) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 140754334498910) (lf 69825498701915) (lf 69825498701915)) (lf 3260681)) (node (node (lf 6509830169) (lf 123157382692916) (lf 6509830169) (lf 6509830169)) (node (lf 55531042054213) (lf 1135030259722092640) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 1153035863748902932) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3506491))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 16912449648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 140752723296278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 1153024871048380472) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 94566926450732) (lf 13758734477) (lf 13758734477)) (node (lf 33538930286629) (lf 1035926878395613236) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419007622332438) (lf 124809066774584) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1040507)) (node (node (lf 2214797333) (lf 119855693824090) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 9298167932724164952142) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612367) (lf 7305739392490930634764) (lf 140202699612367) (lf 140202699612367)) (lf 3195157)) (node (node (lf 55528894341157) (lf 12483231802) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 138546787582064) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 8191291199919214952470) (lf 62129454243941) (lf 62129454243941)) (lf 3227975))) (node (node (node (lf 139271) (lf 3383707) (lf 139271) (lf 139271)) (node (lf 6936768500368374268044) (lf 8043618180232095678508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 1022421579755667488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 140751985410108) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 1026922978548154426) (lf 3288604689) (lf 3288604689)) (node (lf 134702859460757) (lf 8043744288718243676218) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 1044938474623098940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513900345131196)) (node (node (lf 1270046982567772170) (lf 1135032459349426276) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1135011022429913260) (lf 1144039658134208596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345490649) (lf 7674566188674247294990) (lf 141302345490649) (lf 141302345490649)) (lf 3211553)) (node (node (lf 1324114368224616454) (lf 119860592590926) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 7047028805) (lf 1022424876948422668) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542568) (lf 1153018272367902752) (lf 128108541542568) (lf 128108541542568)) (lf 3424597))) (node (node (node (lf 1384581) (lf 13825531982) (lf 1384581) (lf 1384581)) (node (lf 855780697633505422) (lf 9371927868729675431980) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 101553901350691461164236816) (lf 1022425978070679588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023651) (lf 999917878491463760) (lf 2023651) (lf 2023651))) (node (node (lf 3422724115) (lf 1135019265344110668) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675349635222) (lf 1026922977675739194) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696388194831515674) (lf 1022431477910601798) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249059068)) (node (node (lf 1269909) (lf 113261241024556) (lf 1269909) (lf 1269909)) (node (lf 3825606689) (lf 8486529214475047567450) (lf 3825606689) (lf 3825606689)) (node (lf 843875) (lf 999917874062278670) (lf 843875) (lf 843875)) (lf 3244331)) (node (node (lf 7046897705) (lf 17046683732) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1022425976594284558) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1153043561135718432) (lf 614443) (lf 614443)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 1532075) (lf 138553498501216) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386380) (lf 140752723279892) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501029) (lf 972880885416689712) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 17046741118) (lf 13624270987) (lf 13624270987)) (node (lf 1482931) (lf 8412697181293080428596) (lf 1482931) (lf 1482931)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (lf 17114783975)) (node (node (lf 810731505810817156) (lf 139647037456468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 1026932873280389196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938767) (lf 1152999579327774732) (lf 52232909938767) (lf 52232909938767)) (lf 3195149)) (node (node (lf 123156108083344) (lf 12080578612) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907571876035) (lf 1035953266674679908) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427989127239) (lf 1153049057888632852) (lf 65427989127239) (lf 65427989127239)) (lf 3350935))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 103915728511147) (lf 139654889193596) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 846761398985261082) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 1044953873154637880) (lf 8523735143) (lf 8523735143))) (node (node (lf 1216014781417381894) (lf 918833288956182580) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11363464596172608782372) (lf 8265060181606887161914) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122610110881991) (lf 140754334187576) (lf 122610110881991) (lf 122610110881991)) (lf 2089211)) (node (node (lf 10805780631) (lf 119855828107354) (lf 10805780631) (lf 10805780631)) (node (lf 8389107757) (lf 1035941172046774350) (lf 8389107757) (lf 8389107757)) (node (lf 1144037465621479630) (lf 1153024868095590412) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326229)) (node (node (lf 99517413499043) (lf 13690896460) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 1022395190134030348) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 1153009475872096282) (lf 62129454243913) (lf 62129454243913)) (lf 3375437))) (node (node (node (lf 335889) (lf 3506559) (lf 335889) (lf 335889)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 124809066577952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974931) (lf 1044953873557291070) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 9371909862027747311674) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 140754334220348) (lf 123709622509721) (lf 123709622509721)) (lf 14093884496544902529118)) (node (node (lf 12550627475) (lf 1135033558861054054) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 139646433362004) (lf 17114325179) (lf 17114325179)) (node (lf 17248821465) (lf 1153012773601722382) (lf 17248821465) (lf 17248821465)) (lf 3359011)) (node (node (lf 15503515811) (lf 13825343566) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 1022439170599796748) (lf 14564270279) (lf 14564270279)) (node (lf 128108407095464) (lf 1153022670414479392) (lf 128108407095464) (lf 128108407095464)) (lf 3408215))) (node (node (node (lf 1646737) (lf 14362402902) (lf 1646737) (lf 1646737)) (node (lf 1071961176731336846) (lf 9371954890327439704108) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085573265) (lf 1044959919126413348) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056403) (lf 1153049061915164752) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 1008919575289135182) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 1144016568390123578) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956382669815962) (lf 140752723689542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249042656)) (node (node (lf 10805747853) (lf 125355869110316) (lf 10805747853) (lf 10805747853)) (node (lf 1597507) (lf 1035947769116541018) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 5903633724897170210836) (lf 1892579) (lf 1892579)) (lf 3522861)) (node (node (lf 15637749927) (lf 126458199326806) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 140754333843470) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 1153022670682914852) (lf 2056429) (lf 2056429)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 15637815465) (lf 123159932829786) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 1022413882368851988) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 1044953871812460580) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 15301927012) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 8264979113515059462196) (lf 7583703085) (lf 7583703085)) (node (lf 1008921229322158224) (lf 1022421580158320678) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 113258758340686) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 112158239785036) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843405) (lf 140754334384208) (lf 1843405) (lf 1843405)) (lf 3416479)) (node (node (lf 1548449) (lf 139649520484396) (lf 1548449) (lf 1548449)) (node (lf 13624729795) (lf 1026943868396666976) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422340206660) (lf 1153009475469443092) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3473717))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 138553766936676) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1022413882503069718) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 8560226095687728234544) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652990688889487364) (lf 837764097616855084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466531) (lf 1008905280094470196) (lf 1466531) (lf 1466531)) (node (lf 186922681647124) (lf 140752723509296) (lf 186922681647124) (lf 186922681647124)) (lf 2023639)) (node (node (lf 14429659287) (lf 117656804786262) (lf 14429659287) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 1144026463994773580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195727) (lf 6789122472035066576908) (lf 123710025195727) (lf 123710025195727)) (lf 3162383)) (node (node (lf 3422904355) (lf 12482936890) (lf 3422904355) (lf 3422904355)) (node (lf 1026932878448541828) (lf 1144039658134306916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563297027211302) (lf 1153018271696814102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178821))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 8043591158634331406380) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 140754333941786) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958119) (lf 1153025970828460092) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 927843785336537146) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 891816086956720188) (lf 122609976631447) (lf 122609976631447)) (lf 1711436586065690684)) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 14563877013) (lf 14563877013)) (node (lf 12685107373) (lf 117655797940308) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457250336) (lf 140751985016844) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293463)) (node (node (lf 8412490009117514285188) (lf 126457528238156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1022407284762116108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 1153035864151556122) (lf 66527500738601) (lf 66527500738601)) (lf 3457359))) (node (node (node (lf 79791760605869320014184452) (lf 12482723845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879637135) (lf 1144008871808499756) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192783) (lf 1022408385884373028) (lf 62128917192783) (lf 62128917192783)) (node (lf 13651140118577370775602) (lf 8191291226307494019142) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 12819308695) (lf 981886981401952314) (lf 12819308695) (lf 12819308695)) (node (lf 1008925627905540248) (lf 140754334236734) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304358756543)) (node (node (lf 981886983751221386) (lf 139646433361927) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228358177) (lf 1008923972329013334) (lf 4228358177) (lf 4228358177)) (node (lf 141302345441489) (lf 1153024868229808142) (lf 141302345441489) (lf 141302345441489)) (lf 3260709)) (node (node (lf 3825541159) (lf 14630469716) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1022407284896333838) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 1153029267484344352) (lf 909411) (lf 909411)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3178857) (lf 286731) (lf 286731)) (node (lf 3959775267) (lf 14630715482) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 1022421578950361108) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 1153030367398641702) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 1106032) (lf 1812062219) (lf 1812062219)) (node (lf 11879686313) (lf 8265060178308352278580) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 1044959919260631078) (lf 6107603027) (lf 6107603027)) (lf 2023543)) (node (node (lf 1220629) (lf 123154228576340) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9371927886321861476428) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 17181728984) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 1548429) (lf 12080283700) (lf 1548429) (lf 1548429)) (node (lf 1613893) (lf 1035951067651424352) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1153024868632461332) (lf 128108474179749) (lf 128108474179749)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 138553901154406) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432077) (lf 1022425977131155478) (lf 14027432077) (lf 14027432077)) (node (lf 16980484301) (lf 1153049059767681072) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797121270329483268) (lf 1026915281966759980) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482805) (lf 1026919678603984948) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1022420481854636088) (lf 52232641372183) (lf 52232641372183)) (lf 1693419988264484920)) (node (node (lf 1677910037) (lf 1144031962157006934) (lf 1677910037) (lf 1677910037)) (node (lf 4094124077) (lf 8412724217184495861838) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862863) (lf 7674638245168773726220) (lf 140202833862863) (lf 140202833862863)) (lf 3293455)) (node (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1144040757645934694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 972886381230080022) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293509))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 9297969755648862617644) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 1022418281220735008) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129454063665) (lf 8560226102284798001212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 918836587491065914) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 1026922976333430842) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 124809066807356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050869)) (node (node (lf 1269787) (lf 125353386180708) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 123153356161108) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248821471) (lf 8191029986742780477454) (lf 17248821471) (lf 17248821471)) (lf 3244315)) (node (node (lf 1368103) (lf 139651667968076) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 846753702403866636) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 1153049058291286042) (lf 128108608659657) (lf 128108608659657)) (lf 3342673))) (node (node (node (lf 1646727) (lf 13691297868) (lf 1646727) (lf 1646727)) (node (lf 11476983951) (lf 963864886311043116) (lf 11476983951) (lf 11476983951)) (node (lf 101553310987325458780586000) (lf 1022420480512458788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 1044953874094161990) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 112159112495180) (lf 1204243) (lf 1204243)) (node (lf 855785096216887446) (lf 9298167921729048674362) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696389844703002698) (lf 1022439174357893188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 9408965512754617893054)) (node (node (lf 1319067) (lf 98967589650476) (lf 1319067) (lf 1319067)) (node (lf 4094107697) (lf 9371972927815693402198) (lf 4094107697) (lf 4094107697)) (node (lf 9445746397715736690848) (lf 8191291195521168441358) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227943)) (node (node (lf 7046766629) (lf 917588) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1022420479036063758) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 8560226086891635212320) (lf 811083) (lf 811083)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 126458870415456) (lf 12550774955) (lf 12550774955)) (node (lf 59928551661581) (lf 124809066479636) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389533805) (lf 972878686393401392) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 16912523388) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1008905279020630068) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 846773493613166640) (lf 14698602707) (lf 14698602707)) (lf 8523800679)) (node (node (lf 10182981044251920580612) (lf 8926462036) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 9371954907919625748556) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690001999) (lf 140753059471464) (lf 53332690001999) (lf 53332690001999)) (lf 3293449)) (node (node (lf 6509830161) (lf 125356405981236) (lf 6509830161) (lf 6509830161)) (node (lf 55531042086981) (lf 1144037459111116896) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 1044953870738718740) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522875))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651596) (lf 17046683760) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 140754333909014) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 7674701319752812838968) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 1135001673023848492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286613) (lf 98964100481076) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 1044959920468590648) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1007707)) (node (node (lf 3825410069) (lf 119855828041818) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 1026933972792016974) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579599) (lf 8560117989505461846028) (lf 140202699579599) (lf 140202699579599)) (lf 3227925)) (node (node (lf 88253503491431971867082756) (lf 138550948364346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 1144052852273938544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1153035863883120662) (lf 66527500755045) (lf 66527500755045)) (lf 3260743))) (node (node (node (lf 204807) (lf 3408255) (lf 204807) (lf 204807)) (node (lf 8707709976289488486564) (lf 8264979109117012951084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 1022424878290599968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488242360368) (lf 1153043563014766652) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436088337) (lf 102263507779642) (lf 5436088337) (lf 5436088337)) (node (lf 6936804533563976614036) (lf 8265105217603160948794) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1044959920737026108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087)) (node (node (lf 1270064574753816586) (lf 1135032458745249799) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1564735) (lf 126451354222676) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 8191075022739054264334) (lf 123710025179297) (lf 123710025179297)) (lf 3244321)) (node (node (lf 1324114368157466630) (lf 123159127523406) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7047094345) (lf 1022425976460066828) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 6936804522011184791584) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473749))) (node (node (node (lf 1646725) (lf 1089620) (lf 1646725) (lf 1646725)) (node (lf 1071961176731369638) (lf 8412724198492798189612) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858317001) (lf 1022431475628900388) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 140751985573968) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 1144026464598868044) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287171734) (lf 9298185936127558189114) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825607806998102042) (lf 124809066889286) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304291885280)) (node (node (lf 12684845197) (lf 11543412780) (lf 12684845197) (lf 12684845197)) (node (lf 1441185969646010416) (lf 1026940569861783642) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 811075) (lf 140751985033230) (lf 811075) (lf 811075)) (lf 3375405)) (node (node (lf 11342766245) (lf 119861129461846) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 1022431474152505358) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 1153049058693939232) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 1400971) (lf 139653010145376) (lf 1400971) (lf 1400971)) (node (lf 12249124496039062568972) (lf 140754333892628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 1153024870511509552) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 17046683655) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 981883682330198068) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1022431476434206768) (lf 14698569875) (lf 14698569875)) (lf 17114783959)) (node (node (lf 1237015) (lf 1008923973335646294) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 1035940071998275660) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451415) (lf 5903624713299868942348) (lf 69825364451415) (lf 69825364451415)) (lf 3244301)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 9298194966416557129828) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427989127207) (lf 1153006177068728342) (lf 65427989127207) (lf 65427989127207)) (lf 3375425))) (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 6862999537914772619308) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 1022420479841370138) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 140751985377336) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892722831) (lf 98964972666932) (lf 13892722831) (lf 13892722831)) (node (lf 11363464596172608782356) (lf 918836586081779770) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804653084887) (lf 855787289937690684) (lf 135804653084887) (lf 135804653084887)) (lf 2056411)) (node (node (lf 12416393367) (lf 1135026961791287386) (lf 12416393367) (lf 12416393367)) (node (lf 11658900734477227950124) (lf 9371981930616901648462) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1843297) (lf 972886380558991372) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 125905692565667) (lf 117661435084876) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 1022398488668962828) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 1153018271965249562) (lf 66527500754985) (lf 66527500754985)) (lf 3391821))) (node (node (node (lf 598033) (lf 3539327) (lf 598033) (lf 598033)) (node (lf 8707709976289488437388) (lf 8412634126500250615852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 1022439171941974048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 972886384317087812) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 927853682484691020) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 8265123232001670463546) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 1022424880303865918) (lf 123159866687688) (lf 123159866687688)) (lf 14093884496544902529086)) (node (node (lf 14698111123) (lf 1135033558995271782) (lf 14698111123) (lf 14698111123)) (node (lf 17114325179) (lf 139646433427540) (lf 17114325179) (lf 17114325179)) (node (lf 15101272225) (lf 1153018271159943182) (lf 15101272225) (lf 15101272225)) (lf 3424547)) (node (node (lf 1892519) (lf 13825409102) (lf 1892519) (lf 1892519)) (node (lf 15638012103) (lf 1044959917515800588) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 7674692299359418548256) (lf 909421) (lf 909421)) (lf 3424599))) (node (node (node (lf 1384601) (lf 14630821978) (lf 1384601) (lf 1384601)) (node (lf 1071961176328683662) (lf 1144008871808729132) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1008921229322191048) (lf 140752723410980) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 140752388292702) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 1035941172919189582) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 1144016568390189114) (lf 3825639449) (lf 3825639449)) (node (lf 15101288653) (lf 124809066971216) (lf 15101288653) (lf 15101288653)) (lf 3162371)) (node (node (lf 12684894357) (lf 126455380754476) (lf 12684894357) (lf 12684894357)) (node (lf 4765294659) (lf 1144034160576168026) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 6789077440436839301140) (lf 1859779) (lf 1859779)) (lf 3309873)) (node (node (lf 11879653541) (lf 14362214486) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 1022399588717477908) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 972880884611383332) (lf 1941707) (lf 1941707)) (lf 3375461))))) (node (node (node (node (node (lf 90119) (lf 3359079) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 125358956118106) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 1022418280415428628) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 1153018272770555942) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 15436128358) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 8412553066105004310580) (lf 7583703081) (lf 7583703081)) (node (lf 1008921229187940496) (lf 1022424878693253158) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980549861)) (node (node (lf 12013756563) (lf 1135020364855738446) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 8412679180088710447180) (lf 12416622761) (lf 12416622761)) (node (lf 2072801) (lf 124809469689950) (lf 2072801) (lf 2072801)) (lf 3514795)) (node (node (lf 12684796045) (lf 102266661453876) (lf 12684796045) (lf 12684796045)) (node (lf 14161600707) (lf 9298185957018279116896) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422340206628) (lf 972874286467776532) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3178809))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 139653278580836) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432133) (lf 846759199962005526) (lf 14027432133) (lf 14027432133)) (node (lf 16980484325) (lf 1153035865627951152) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 927836090298646572) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466515) (lf 9298167918430513791028) (lf 1466515) (lf 1466515)) (node (lf 1531270608053633044) (lf 140749300523056) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 206716307161192)) (node (node (lf 14429642899) (lf 117656804851798) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1008919572671791182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862875) (lf 7674566187574735667212) (lf 140202833862875) (lf 140202833862875)) (lf 3211535)) (node (node (lf 87650737709102135901454371) (lf 117660227125306) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1026932878649892996) (lf 1135032458745413732) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608413863) (lf 1153022669743390742) (lf 128108608413863) (lf 128108608413863)) (lf 3195205))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 8264952087519248678956) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945487) (lf 1022407286104293408) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 1153029269363392572) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 98964972896308) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447589) (lf 927843785873408058) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 936852083230507068) (lf 118211661586583) (lf 118211661586583)) (lf 208915598884924)) (node (node (lf 12416458905) (lf 1035953265466703879) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021037) (lf 1135026961187029076) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556703776) (lf 1153043559793541132) (lf 193520556703776) (lf 193520556703776)) (lf 3326231)) (node (node (lf 8412526037914533249156) (lf 13691125836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 1022408384273760268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1044953871141371930) (lf 66528037642281) (lf 66528037642281)) (lf 3178833))) (node (node (node (lf 1187975) (lf 12483338298) (lf 1187975) (lf 1187975)) (node (lf 12819243151) (lf 8043744281021662281772) (lf 12819243151) (lf 12819243151)) (node (lf 62128917192781) (lf 1022413883442593828) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 8560226107782356140102) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 1035940073407561804) (lf 11879587985) (lf 11879587985)) (node (lf 12416508055) (lf 8412724206189379584058) (lf 12416508055) (lf 12416508055)) (node (lf 123159866572952) (lf 1022425980218163268) (lf 123159866572952) (lf 123159866572952)) (lf 9445881521099734106334)) (node (node (lf 10805797013) (lf 138547391594616) (lf 10805797013) (lf 10805797013)) (node (lf 4228325425) (lf 9371954913417183887446) (lf 4228325425) (lf 4228325425)) (node (lf 123709622460577) (lf 1153029266276384782) (lf 123709622460577) (lf 123709622460577)) (lf 3309861)) (node (node (lf 7046766631) (lf 15033172052) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 1022408384407977998) (lf 15638077641) (lf 15638077641)) (node (lf 1007727) (lf 8191246169420499304480) (lf 1007727) (lf 1007727)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 10994520700901422022666) (lf 138553095848026) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921869) (lf 1022424877485293588) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023323630321834) (lf 8191291208715307974694) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885804043) (lf 1089656) (lf 2885804043) (lf 2885804043)) (node (lf 11879686289) (lf 8412634130898297126964) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 140752723427366) (lf 5704933443) (lf 5704933443)) (lf 8523817079)) (node (node (lf 46732801122323) (lf 125351037140997) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638710399003) (lf 8412724216084984234060) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 1044959923018727518) (lf 53332690034775) (lf 53332690034775)) (lf 3211529)) (node (node (lf 846764701211852940) (lf 117659824472116) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 46734412128323) (lf 9371981940512506298464) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074085041039229124) (lf 972886381095862292) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 139653412798566) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 124809066496022) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 7674692312553558081592) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988683) (lf 1035922481221517356) (lf 11610988683) (lf 11610988683)) (node (lf 33538661834773) (lf 1026919679140855860) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672326) (lf 1022421581366280248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 206716307046456)) (node (node (lf 2214797335) (lf 1026940570734198874) (lf 2214797335) (lf 2214797335)) (node (lf 8389107771) (lf 1008919573745631310) (lf 8389107771) (lf 8389107771)) (node (lf 122610245099727) (lf 1153018271025725452) (lf 122610245099727) (lf 122610245099727)) (lf 3326223)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1135033558257041510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 8191246163922941165590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342661))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 9371756731943835041836) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439662223) (lf 846764697520144416) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992464) (lf 1153035866433257532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 102263507550266) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 102262635135034) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 999902478013808700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050861)) (node (node (lf 50031738707987) (lf 125353252028516) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091061) (lf 1035953265466703956) (lf 16980091061) (lf 16980091061)) (node (lf 15101321377) (lf 1153003977508569102) (lf 15101321377) (lf 15101321377)) (lf 3277083)) (node (node (lf 1324080283297005574) (lf 13825114190) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 7047028807) (lf 1022420478901846028) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 1153011675298037792) (lf 128108608659625) (lf 128108608659625)) (lf 3375445))) (node (node (node (lf 1187973) (lf 13691314252) (lf 1187973) (lf 1187973)) (node (lf 12819193999) (lf 8412697176895033917484) (lf 12819193999) (lf 12819193999)) (node (lf 101553901283135817486237712) (lf 1022421580024102948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 140751985492038) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 112159246712908) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270054) (lf 9371954898024021098554) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765696389844703002650) (lf 1044959921273897028) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 141304359002337)) (node (node (lf 10403094669) (lf 102266124582956) (lf 10403094669) (lf 10403094669)) (node (lf 4094107681) (lf 117655798153302) (lf 4094107681) (lf 4094107681)) (node (lf 1859683) (lf 8560226076996030562318) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 3825606697) (lf 983124) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1022421578547707918) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 1153035864554209312) (lf 811051) (lf 811051)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 15033303136) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 1022439171136667668) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 1153022671488221232) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 16912449543) (lf 10403029131) (lf 10403029131)) (node (lf 3959840803) (lf 1144013269855010868) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 1022420481317765168) (lf 14430134467) (lf 14430134467)) (lf 8523800663)) (node (node (lf 12147925139) (lf 9060679764) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 8486529206778466173004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 5903597691702104670220) (lf 69825498701911) (lf 69825498701911)) (lf 3326217)) (node (node (lf 1297089471455625232) (lf 126455917625396) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926090784102505085681668) (lf 9372081019704308629600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 140751985082388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244349))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 90673421238057828838834188) (lf 16912449656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784583) (lf 1022405086678351898) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 1153029269094957112) (lf 8523751535) (lf 8523751535))) (node (node (lf 1215980696489771014) (lf 1135001673158066220) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 31339638464533) (lf 1144013269855240244) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 140749837197368) (lf 122610110882003) (lf 122610110882003)) (lf 1007675)) (node (node (lf 3825475609) (lf 119854821228549) (lf 3825475609) (lf 3825475609)) (node (lf 4094074925) (lf 9371972923417646891086) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926708973774) (lf 1153022669072302092) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277077)) (node (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 138001326563388) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 1044953870872936470) (lf 57731273498665) (lf 57731273498665)) (lf 3293511))) (node (node (node (lf 204805) (lf 3441023) (lf 204805) (lf 204805)) (node (lf 8707655931444491223180) (lf 837764096744439852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 1022425977802244128) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312604388730732592) (lf 1153049060572987452) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 102263507845178) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 8412679170193105797178) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 140750105632828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826975096895)) (node (node (lf 1270064576834265106) (lf 126452763590758) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8523341883) (lf 126451891093588) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490641) (lf 1153009475066789902) (lf 141302345490641) (lf 141302345490641)) (lf 3277089)) (node (node (lf 1368227) (lf 125358150811726) (lf 1368227) (lf 1368227)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 7231952427191074488352) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490133))) (node (node (node (lf 1253521) (lf 1106004) (lf 1253521) (lf 1253521)) (node (lf 1071953479747289230) (lf 1008900882047959084) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573325) (lf 124809066610724) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 8560289163674697580624) (lf 2023603) (lf 2023603))) (node (node (lf 3422740499) (lf 963883579015348302) (lf 3422740499) (lf 3422740499)) (node (lf 1107989973884518550) (lf 9371972912422530613306) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14967070931) (lf 1022439174492110918) (lf 14967070931) (lf 14967070931)) (lf 141304291885280)) (node (node (lf 1269901) (lf 117659287601196) (lf 1269901) (lf 1269901)) (node (lf 1441185969646010400) (lf 9371972930014716657754) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 811043) (lf 1153043559927758862) (lf 811043) (lf 811043)) (lf 3440941)) (node (node (lf 11879653543) (lf 123159664394326) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 124809066430478) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 1153018272636338212) (lf 1958125) (lf 1958125)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 126459138850916) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 1022401787874983958) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693613) (lf 1153025970023153712) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 17046757502) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 9371927873127721943092) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 124809066709040) (lf 981902380672499858) (lf 981902380672499858)) (lf 2089207)) (node (node (lf 1252013892092182534) (lf 1026938371710943318) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916399648923) (lf 1035940072535146572) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451407) (lf 1153002877862707212) (lf 69825364451407) (lf 69825364451407)) (lf 3260685)) (node (node (lf 2617548835) (lf 139650057355316) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 9371981942711529554020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 6789122477532624715798) (lf 57731273252903) (lf 57731273252903)) (lf 3408193))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 103915460059301) (lf 7527082324569524437036) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 1022424877887946778) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 1153043562746331192) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892706443) (lf 981883683739484212) (lf 13892706443) (lf 13892706443)) (node (lf 11363464594523139899412) (lf 9371864826031473524794) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122610110881943) (lf 1022421581634715708) (lf 122610110881943) (lf 122610110881943)) (lf 2056379)) (node (node (lf 14563877015) (lf 1135026961925505114) (lf 14563877015) (lf 14563877015)) (node (lf 103916399665325) (lf 113257751642190) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332689952801) (lf 1153030365653811212) (lf 53332689952801) (lf 53332689952801)) (lf 3211543)) (node (node (lf 125906229469349) (lf 119860458373196) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 1022399588180606988) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 972880883940294682) (lf 66528037642341) (lf 66528037642341)) (lf 3440973))) (node (node (node (lf 335897) (lf 11543814188) (lf 335897) (lf 335897)) (node (lf 12819243179) (lf 8486421102795223040044) (lf 12819243179) (lf 12819243179)) (node (lf 1712209) (lf 1044959918857977888) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 8560181070686570725444) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 112159246417996) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 8412697184591615311930) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905540248) (lf 1022431477373730878) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 14093884496544902398014)) (node (node (lf 12550627467) (lf 1144040757645852679) (lf 12550627467) (lf 12550627467)) (node (lf 2089151) (lf 8412697199984778100822) (lf 2089151) (lf 2089151)) (node (lf 17248821457) (lf 6936804512115580141582) (lf 17248821457) (lf 17248821457)) (lf 3178789)) (node (node (lf 1384489) (lf 138552290541646) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 140752723214348) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 972880884342947872) (lf 893027) (lf 893027)) (lf 3473751))) (node (node (node (lf 1646745) (lf 14630838362) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 1144008871808794668) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 1022418281623388198) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 1153049062854688862) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1035941173053407310) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 8412643151291691417676) (lf 8120639541) (lf 8120639541)) (node (lf 1843419) (lf 1044959922079203408) (lf 1843419) (lf 1843419)) (lf 3195139)) (node (node (lf 1319061) (lf 11543642156) (lf 1319061) (lf 1319061)) (node (lf 13356277955) (lf 1144034160576233562) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1153003977911222292) (lf 1859747) (lf 1859747)) (lf 3375413)) (node (node (lf 12416524453) (lf 14362280022) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1022405086275698708) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 1153024869706203172) (lf 1941675) (lf 1941675)) (lf 3391845))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 846758100450377748) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 1153022670817132582) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 15436144742) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 9297996781644673400884) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1022425978204897318) (lf 1728595) (lf 1728595)) (lf 16980549813)) (node (node (lf 14161240211) (lf 1144027563506122759) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 8412697194487219961932) (lf 12416622745) (lf 12416622745)) (node (lf 2072781) (lf 127558584303720) (lf 2072781) (lf 2072781)) (lf 3547567)) (node (node (lf 1220749) (lf 112162266251316) (lf 1220749) (lf 1220749)) (node (lf 14161633475) (lf 9371972933313251541088) (lf 14161633475) (lf 14161633475)) (node (lf 13134568224772871192612) (lf 1153018271562596372) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3326265))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 15435956326) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1022420479572934678) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 140751985311792) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 94566926155820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 9371954894725486215220) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 140754334122032) (lf 1761367) (lf 1761367)) (lf 1693419988264484920)) (node (node (lf 963853893275631750) (lf 1135024762768031830) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 113257751412814) (lf 1548349) (lf 1548349)) (node (lf 123710025162959) (lf 1153009474932572172) (lf 123710025162959) (lf 123710025162959)) (lf 3244303)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1144039658134372452) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1153024868766679062) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227973))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 130304812916909) (lf 8486313016404165951532) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 1022408385615937568) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089199) (lf 1153030368875036732) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 98964972961844) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 9371873833230728282170) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 1022431477239513148) (lf 122609976533143) (lf 122609976533143)) (lf 1711436586065690684)) (node (node (lf 14563942553) (lf 1035953267681312868) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 1144034160575987796) (lf 16980091067) (lf 16980091067)) (node (lf 15101321433) (lf 1153049057351761932) (lf 15101321433) (lf 15101321433)) (lf 3162395)) (node (node (lf 8412526040113556504708) (lf 13691191372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1022413881831981068) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 140751985131546) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244369))) (node (node (node (lf 1253511) (lf 12482723847) (lf 1253511) (lf 1253511)) (node (lf 16040583345) (lf 8265105209906579554348) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192777) (lf 1022418281489170468) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056437) (lf 1153035867104346182) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 1035940073541779532) (lf 14027071633) (lf 14027071633)) (node (lf 16577405079) (lf 8486511182484352008250) (lf 16577405079) (lf 16577405079)) (node (lf 1794139) (lf 1022431477776384068) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302)) (node (node (lf 10805797005) (lf 138547525812344) (lf 10805797005) (lf 10805797005)) (node (lf 4228325409) (lf 8486529212276024311894) (lf 4228325409) (lf 4228325409)) (node (lf 141302345441441) (lf 972886380693209102) (lf 141302345441441) (lf 141302345441441)) (lf 3162407)) (node (node (lf 3288670245) (lf 15301640276) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1022413881966198798) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 1153030366995988512) (lf 909387) (lf 909387)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 1417387) (lf 139652607492186) (lf 1417387) (lf 1417387)) (node (lf 59928820162629) (lf 1022425976996937748) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1153035864956862502) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 1106040) (lf 2885902347) (lf 2885902347)) (node (lf 97318323159184) (lf 8265069185507607035956) (lf 97318323159184) (lf 97318323159184)) (node (lf 5704933395) (lf 140754334040102) (lf 5704933395) (lf 5704933395)) (lf 8121147495)) (node (node (lf 46732801155093) (lf 125353251864660) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487963) (lf 1008918474234003532) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690034767) (lf 140752723886174) (lf 53332690034767) (lf 53332690034767)) (lf 3227913)) (node (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 123153356292192) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 1153030366190682132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473723))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 90671650296583557193433100) (lf 983152) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758931085) (lf 1044959918186889238) (lf 13758931085) (lf 13758931085)) (node (lf 15906480301) (lf 972880885953560632) (lf 15906480301) (lf 15906480301))) (node (node (lf 11611021453) (lf 94566926385196) (lf 11611021453) (lf 11611021453)) (node (lf 29140480991253) (lf 1035926877858742324) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 1022424879901212728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1024123)) (node (node (lf 3825410071) (lf 1035947770123173978) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 1008919574282502222) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 6936804511016068513804) (lf 140202699612375) (lf 140202699612375)) (lf 3178773)) (node (node (lf 55528357437477) (lf 12483166266) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 1144040757646000230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1153030366324899862) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 837764094328520748) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491791) (lf 1022420480244023328) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992432) (lf 1044953873423073340) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 981886982274367546) (lf 5435957261) (lf 5435957261)) (node (lf 134702859460773) (lf 1144016568389894202) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 1022439173821022268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249050813)) (node (node (lf 50031738707979) (lf 125353386246244) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091053) (lf 125352379449428) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179345) (lf 1153006176531857422) (lf 123710025179345) (lf 123710025179345)) (lf 3178785)) (node (node (lf 10847144904496058220550) (lf 117661569302606) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416069) (lf 1022421578413490188) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 7674638256163890004000) (lf 128108541542600) (lf 128108541542600)) (lf 3391829))) (node (node (node (lf 1253509) (lf 13825515598) (lf 1253509) (lf 1253509)) (node (lf 12819161231) (lf 981879284820557868) (lf 12819161231) (lf 12819161231)) (node (lf 101553901350691461298454544) (lf 1022424878559035428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056439) (lf 1153043563685855302) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 1135019265209892940) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287270038) (lf 1026922977138868282) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12765696389844702937114) (lf 140752723673156) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 141304291885280)) (node (node (lf 12684845205) (lf 112161729380396) (lf 12684845205) (lf 12684845205)) (node (lf 4094042145) (lf 1008926170815397978) (lf 4094042145) (lf 4094042145)) (node (lf 827491) (lf 1153035863346249742) (lf 827491) (lf 827491)) (lf 3326247)) (node (node (lf 7046832169) (lf 16912449620) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 1022424877082640398) (lf 6107537483) (lf 6107537483)) (node (lf 1007659) (lf 140751985180704) (lf 1007659) (lf 1007659)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 15033368672) (lf 1400995) (lf 1400995)) (node (lf 12248998395249496195084) (lf 1044959918052671508) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194605) (lf 7674692308155511570480) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403045515) (lf 16912539772) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 8265105214304626065460) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 1022421580829409328) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 12147957909) (lf 138547525812308) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665754) (lf 1026932872743518284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701903) (lf 7674485122781442850828) (lf 69825498701903) (lf 69825498701903)) (lf 3178765)) (node (node (lf 15100813457) (lf 12080513076) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 1035953266137808996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1153043560330412052) (lf 1892455) (lf 1892455)) (lf 3309885))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 17046683768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523106831) (lf 1022418280818081818) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 1153035866164822072) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 837768495663366196) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538661720085) (lf 7600977394952135344186) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 140752723574840) (lf 119311441748119) (lf 119311441748119)) (lf 2072827)) (node (node (lf 10268893333) (lf 119855693889626) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 1035941171509903438) (lf 8389107765) (lf 8389107765)) (node (lf 1144037465621479638) (lf 972880883000770572) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293461)) (node (node (lf 88255274414891845003001860) (lf 113263388508236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 127558583541864) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 1153049058022850582) (lf 66528037642343) (lf 66528037642343)) (lf 3342663))) (node (node (node (lf 204817) (lf 3473791) (lf 204817) (lf 204817)) (node (lf 8707709976289488486540) (lf 9297996777246626889772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 1022431475360464928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974947) (lf 1153035866567475262) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 102263642062906) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 963872582355566650) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 140752723607612) (lf 123709622509769) (lf 123709622509769)) (lf 69826438225983)) (node (node (lf 1270064576834265098) (lf 126452897874022) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1564859) (lf 8053981268) (lf 1564859) (lf 1564859)) (node (lf 15101272273) (lf 1153011674090078222) (lf 15101272273) (lf 15101272273)) (lf 3326241)) (node (node (lf 15503515811) (lf 126457662455886) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 124809066414092) (lf 14027399367) (lf 14027399367)) (node (lf 128108541313192) (lf 7674674284960909033504) (lf 128108541313192) (lf 128108541313192)) (lf 3359063))) (node (node (node (lf 1384593) (lf 14362386518) (lf 1384593) (lf 1384593)) (node (lf 1071961176731369614) (lf 9298167914032467279916) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573321) (lf 1022439172210409508) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056419) (lf 1153043564356943952) (lf 2056419) (lf 2056419))) (node (node (lf 3422773267) (lf 1008919575154917454) (lf 3422773267) (lf 3422773267)) (node (lf 1515577) (lf 9371981919621785370682) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 1044959921408114758) (lf 14967070875) (lf 14967070875)) (lf 17249059040)) (node (node (lf 1548443) (lf 119858310889516) (lf 1548443) (lf 1548443)) (node (lf 1441185969645944864) (lf 1035947768579670106) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876195) (lf 1153049057485979662) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 12416524455) (lf 125358687682646) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 1044959917650018318) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 6936804524210208047140) (lf 1941731) (lf 1941731)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 15301738596) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 1022405086409916438) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 1153029268558086192) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 810742494416699397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 8412724202890844700724) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1044959919931719728) (lf 46734814781461) (lf 46734814781461)) (lf 16577781975)) (node (node (lf 10256777027746147745798) (lf 1035945570965700694) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029098) (lf 9371981929517390020684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418639) (lf 1153003977374351372) (lf 69825364418639) (lf 69825364418639)) (lf 3293453)) (node (node (lf 2885984291) (lf 112162668904506) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 125352379547748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1153009475603660822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 810742496564248620) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 124809066528794) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 7674701321951836094524) (lf 17114718439) (lf 17114718439))) (node (node (lf 927820697673220230) (lf 1026919677798285317) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916265447603) (lf 8043708259921224646714) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 882808887701962812) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 10805780629) (lf 1144034161180262490) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 1008923970718318676) (lf 12685107381) (lf 12685107381)) (node (lf 193520556818512) (lf 1153035863212032012) (lf 193520556818512) (lf 193520556818512)) (lf 3227927)) (node (node (lf 125906229502117) (lf 123158993305676) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 1022401787203895308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 1153024869035114522) (lf 62129454227529) (lf 62129454227529)) (lf 3457357))) (node (node (node (lf 598041) (lf 12080685108) (lf 598041) (lf 598041)) (node (lf 11879669903) (lf 963864884029325356) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412365) (lf 140752723378208) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 1153035866970128452) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 963882479369502796) (lf 10805715085) (lf 10805715085)) (node (lf 12416606359) (lf 8486484160886587736122) (lf 12416606359) (lf 12416606359)) (node (lf 123159866687640) (lf 1044959920871243838) (lf 123159866687640) (lf 123159866687640)) (lf 14093884496544365527102)) (node (node (lf 14698111115) (lf 138547391594608) (lf 14698111115) (lf 14698111115)) (node (lf 4228358201) (lf 8412724221582542372950) (lf 4228358201) (lf 4228358201)) (node (lf 15101206689) (lf 1153022669206519822) (lf 15101206689) (lf 15101206689)) (lf 3195173)) (node (node (lf 2751782949) (lf 139651802185806) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 140754333827084) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 1153024869437767712) (lf 893003) (lf 893003)) (lf 3490135))) (node (node (node (lf 1646761) (lf 15033475168) (lf 1646761) (lf 1646761)) (node (lf 3288703017) (lf 837768492375031860) (lf 3288703017) (lf 3288703017)) (node (lf 941365585509941392) (lf 846767996055027750) (lf 941365585509941392) (lf 941365585509941392)) (lf 1859763)) (node (node (lf 10403111059) (lf 113258624057422) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 927853681478058060) (lf 8120639529) (lf 8120639529)) (node (lf 1794253) (lf 140751447810128) (lf 1794253) (lf 1794253)) (lf 3227907)) (node (node (lf 12684894349) (lf 11543707692) (lf 12684894349) (lf 12684894349)) (node (lf 13624713411) (lf 8486529217773582450784) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1153006176934510612) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 15637749925) (lf 138552827412566) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1022407285298987028) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 972886382169604132) (lf 1958115) (lf 1958115)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p26969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e42d545a98af216a22d3c5790b4d070601d81c0839300ec0e441c5807607120e3c03b038d0e7e01e839e873b00f41ce43a3807a0e8a1d0c03d07410e9601e83a4863f1af418f43218d7a0c82191c6bd064516462bb85908b2b15dc2ca46d18d6e1b427cbc0491f2d3e3e01d8f8e9a5308ac1138d288df71bec0094fa58aa613721c2c3c30af60e143414fa38d0604247cf421f8c0e087c10e86831f43125424b802c9f3f181c302809f1ddd3e766ef8e3106e2386a7cdc3870812009424e4f998c7216827cbc0dd087e026604c80be9f2b18740d882309f2728642888a0c9f23013c266443d87da117c21e4f8f80d200840e24f3d8096013417a4f218d5e3c82427c6c70ff5210e79e88428f131abc42747098e121e227c6c6190d871abc3614f8b8f061dde40f87769f1337f46c582b51c613e1e1f88e828d8b1abc36242398472183276ac4910a3613b2427c6c31daa213a3e1c81f0f853e1628d86d89e433c843c44f838d5e3c0c3614f8185260ae27bfc2b91003200440f87829efb1ffc41b87749ef7077c6454f6f9ede018a7bcc0631ede02aa7bbcea70f351f863f088510fde14fa7bac81f100102e602080b88e1f20bc38780628eaf1f2c0ca87990ead3d6e7ad80629ebb018c7ae81b29ee71ffc41b88469ee304ec040473b907a1cea412c845104a198a388c71100c51f760ca87dd0e7d1cc641f87309edf3da4386471981da047a0aac1550e313db6024804d04e9209e41b88270cc51dfe422877e9ed71d3c391c83d0e451f7641787528b3f1a5c25687dd0b3d3da641f87189ecf051c07280809ecb039c0404f638e3220fc39e4f61871612827afc063036a3d763af870c8e231c4408988150e693d6e387882f0f8d1d8641787609eb303740404f578292020226fc4df1d053d5617a82ed01fe04ec0934f5385520a9c1fc4efd8d72191c77e4f518d721a6431f86e69d473a8c3f046df8d66144436f4f4f81ca0662794cf290dcd1f6e41b87da9e9b03a404047938f421e4a404c81f10111b7e1aa86de909f213c3c486db8d621b6c32d83149e971fc42a04f499d4e21027a3c64f04fa09ca7a2c4910a1a13aa7a1c0e9090a3d0603f828e9e7f1af4368866d063d3cf642287f09e771a4c31c86d89e73076c13a4f3781b602fa79ac3a90b3d3cce2e88f3184020c22797c4c705e93cb61f080808e8f20f43a34ed19da2018a795c491095d1c2638487729e5319d418f48138c6a1b622f9c8130be53c9e34d86e49e4b1abc34a86dc8e071c0c4214f2388c21942772c6b30c3e3b92790c70910821b0a78fc2190c193c7635e821906b6191c375867506493c6e35e821906b6191c18f86750dd53c6631780b104ad3c5e42887e09e2b1ac436f4f13877a3a02788c63d0dbd3c3e1bb8f0d908621143ce47f78d5e213c42987090e0621043f18f0c8e0b1c143fb4f0d89de137e2ef86c089b7136c03e84de9e171f8438488170ca13c2635182f489a71dcc11944cd89a619cc2664f0788060ffc0164f058d621b04781cedf1e031ac434986390db5168e2b885a29dff15e432083bd0d3e16b277ec35b0dcd3bee1ae86e6901f1c2440785f28fd31c143f44ef98c3e3bde28e86b10d82210438487e1109e3a6a1fec8450fc50fe61fe83f900593bd636c848189021f8a779c2830c9d3bc640388549ddf15ec2be802c9ddb1a5428f86d89dd721243dfc81f0f7d3ba6421884510313b9e36388169dcb213c38488410d813b8e35886da9dc30a0c3284edf9daa213a403c837100d204640885f28fbb202440f87dc9dbb17cc3f3881f10253b6e05882588db31ac436c4ed982920c22405c7af10153b5e3f08ed590a22102769c0f902313b4640a87109d9f0a94341810305dd0b7601d81f3034e0712169c2d30cda0b720abc73102ab20fc3a840fd82ae00240aa40fb81fa03ec3414ecd85360c7a765c6a3024d3b2614c82ee9d031a847404ec7896a12ec3414ec5807205040404ec3834e070c0e0868905ad11262248383077d3b0635e82130c193afe0a483e703ed3af632083f70c193ae61078eb8849f00dc127842d016507de02681f701010fee107862f07f6183275dc3d70882120a75cc64304e93ade02783db01013ad66f9864b1bd93ace122828e82d305940b482da8ebf20fc3af4001801600040d9861d036d3ac60a281988f5f20f43d74eaf8d6e189434286d09d5b0f9404046c99d5a1b2442087090f12208c18a85ed0cc53ab62ee85e10cc60c5441388370f193aae24484ac9d53192422d4ea790a21e22752ce990a7d3a8e42887ee89031c0c429447b88f601e42404ea188be0fb420c4499893213e2748c56f0c3a3a4274fc7e109160e4c38487cd094116362bb858c9d3b1cfc41787269d371ac431e83f10db21964275479f90b60ddc383c7070f3d3a6636387ee9d271aec249852d080213e2746c6b11d311e2e3588e930e122104746878b0e06214c74cc6df0bb61b0a74bc8531d2b21143c54e938d621e2442783170cb61b72748c1b10b0d3a3e22f853e9d1b0c642f086c29d170f842eb4e898d621f843f187090e06210442986c10bb61b623e2c723107a1f12408c84510213a1e3488e8585fa1aa2741c6b3091613aa363c851109d126e31083390d8d126624c849b00593a062bc864303b616b273fc69d0dd5174603a807b051d173e2e7807f0ba1) (q (ReplayFast.packedGroup 6 0x423612181c2a117305c15b8c7894d318643108a68a1130ce41968337147512ce1d384b2a0e3084c838866d064541de1509076a10f122425150858222420e398873c85771e0415d508185420bba81fc219207d41fe0f58ed0a0fb0d6c10c8efd0cea0c92822c61b208941ee38e8734a0f30a4c1948316a0ef0d5c83ac2190649106e1f7841aa0e71a3436e482386b6208a838c62d068a1b42837c2a106ae40d2836c1db05e941ae07f8126a0d319642f384eaa06b086481a506784260d0c18f506590b2212c78a85db0d81418e31686d0a0c31a3481e505f835a161282ec6410d3e0ef42d3505b8362161282cc6870da1205634e86471029415e3478826a0ab083c12b5053841e09da828c6890d05413e107860ca09b032c055504b83620ae2824c48b09d9411e323835b0dd541161c98586a08706fc16d5041867e0a6c7ad503f867e3b327e1c6891f8540f63608edf0db9087e10f8322a07711d41fb90078c82401a81cc6890b1940de2f584eaa06b0c940bb831ea067024c01650318c3e3efa817c1bf0b1d11b61e9846ca05b1f8c354502b8e2a2102814c07f00f61392813c489095d409630582569047191c10c8822a047051c2728079033140862f186d8a03f01d42424fd386863f4a126c24d0c1940760df86290b29406e03a84e4a0333de476b8834a02f177c36043198656082418c501585ee1aa2809c6950dba3a642a050118d8a210c2a04f5b84320c8a236cf5b08d9403e3468e88a01b1864360500b84263b32804c48b1ff9401e1de8450a00340042a0500587020e72801c6990c7e1b92744ce8909d6177c2f386c11dbe1b627fecfbb1d1213ac4298ffc8f8f1e843e350018fe21fbc38186c70d82176c36c4fff8d8e13ac7fec5e70db13fee2d783a70b4d3fe63f484ec9fef3b7c3614ff58c86169a7f9c37d077d3fc67bc845f1e52212a7f7c6c31fdb3d2418b4feb8c3612247f1c393094210543df87d29f971a447e58e83074e1f947f185a69bcf37b46f384371aa93fa61fe84ea872b0e543cc8062905320a47f3c6a51fcb1f5c4184fe38fc63f862d786a49fbf0bdc16a4fb18c4a3ec27eec39310a13f6e381883289c705242714fd9829213927ebc2050ba53f562d986a69fa7084c1914f4b9f763d2a7e8cfbb10661aa27e7c70d1f9b1db40e64fcb89223a0c25687db0fc93f260f2870e9f8f086418f4fc58b6620fe30d883e90a3214441a4fc3837e0b527e0c85307fa20d27dfced70d853ef631086c29f770ff438184de9f730e4c7dbc48909413ed637e87249f67047c39d87009f631a142c64faf812e02fa7d6c47507ee11427d5c3ef10093c9e3238f269d473a8c2a04fa98b063e9e2508f998faa200a7bcc61f0d813d5676b86c09e8b19147934f358972138a794c7050a7d3bee2488edb87de13aa76ac6450a561b92761c1fb03913ace10185d29d370fc42754851894221163e887e4907f0e4c2c1483d8c8a1b92229c60108a520de2d986a4906b0fbc741482f805e3de2364c6af0d91167e2b8859e905b3cf47aa44df8d5e137a24cc6bb093120ae01d8ec290531a5c79a48238d723ca240fc51d1d3520762b88f98902b1ae477d471980861c62406c6b11da920163598f4489371abc24d47ff8c5e3b6a3fec0e11d650c6635a83188b0715bc2c14111806204420dac033036906de01981b6836700cc0d94397806a0e5a1cac0350729029e01780a6815300bc05440a3805e028a052c02f014902ae01780aa823f010c08f411d8086047205ac041016902de02080b6839f01140e741cd808a07320e9c04503a5074602281d0822700c408943ad808e0eb21d7c047075d0eae02383aa8767011c1d943b1808e0ec236ec6b10db916862b885a08f7721143dd47cf908a1f3a3fcc8450ff91c5642887148e27214438947d790a220123e4c8510fad004e40a80128f5320543d44763902a1d8a38ec8150e391ca640a87288f6720543e447b1902a1eca37fc82f0dfd1e9e41787a68ed720bc3b5473f905e1cfa399c82f0e651e8641787b08ef31e843bc47df8ff21f7a3eac7f90fa91f063fc87c08be7207c2f947ed903e20720d2c83703491f8e41b88348f0320dc3c047d1906e1f423d6c8370ffd1e663cc87ac8f971e6440647b78f321f2a3d2c7990f6d1e5e3f687968ef71fb43bd476d8fda1db23b2c7ed0ec91bf641f86fc8ee320fc3d24749907e1d2237dc83d0df51d9e41e87668cc720b4331475b9056198a3acc8290cc51c564118662841b1dc410641a58eb60692389c7590349018e38a80628e1b1c4c031470b8e1a018a380c70b00c5004e38080128dff1bfc00946fd8dfa004a279c853108a1f8c2794f118d623c4218ac6b506290c5e35a831686371ad418d46c18d5e1b02370c6b10dc113be35984ee89e71acc27944eb8d6613aa276c6b309d913c635984f08b0b15bc2c245878ade161a04cc04901313cde0248f369e4f1ae47934ecb80963b2a769c0391da53bb631e8eec9d9b1af47664449809e1122127c0e3049d0f0e02783c2878b013c1e243c1809e0f021dfc04f077d1ba635c86e88dcf1ae437346e58d721b92375c6b90dd539fe35c8e7e838700ec0e143258d7a0c9227cc6bb09f106ae2be81aa871315ec1c445ad8af216b2093c04b024d02fe02480be816700dc0594119807204622c7c5770b1d164e2bb85928b57) (ReplayFast.packedGroup 6 0x3024334867f05b63dec1b68c049ef719f433f82010612019c09d81091ddd325e8d78ced079e33f2613d1b31ef631e260ec2b7211d2cde2bb862d0cd20d3c283857b0746141430391b90bfe19f433f857904ae094c0ba80ad030e46f459b918f03fe0b5c2ea806b1dde04241718272980704c46094b37a376309c6018129025a04c46098bfb09ca136c8b783e3097a2cda601cc1d06de300a60ecc1d00fe01ec0fe84e51961307633f85770afa19a40e282ab05ae325c8df80ef01da30728dfc1110e5e1cec1b7811d1845325e1b7836305c6325a8dec607237219f433f85770cd2013416e8eef05ae0b940844c27982a334c64a8cab1876302466081ef01a245fc09880ef07a20aac08887351da201140218c8105ca309a8ddc67f0aee15f433482f705ae071403f807b09ca0db466551b9807600dc12c51b7819646d604380a2a15b15dc2be90ac9567050c2724ab195662ac25ffd1b518120ac45ff51b585660ad463551b383d6079463151b1806a00cc63751af87a60f446734f5d833a3d728d6c0cb01a62f5286cc73121b146ae21783a2982b00c401a8c0c966f17fc3028451166e30528d4c2cb22fd469e3258288a3130f648c44d0598b233ec29e8d04981f05241ec84e4966f15e460b8c11180630043258c0f086a167459b51a580ee01d418451a380fa01fc18451a1809603fc777519f8aee15e45ab8b4f969e16c45aa4ab38b622aca8cec0c31da105560658087014605540ca519b8aee15e410285d500fa0c228bfc5770afa45fa5c4d19b16fe16f45c4519b8b6616dc5c051999d4e1df28cbc443078146562c08c52a32704b408f4c2b808e010c61551918dc61bda546c2fd1519463e2bb857d03fe07127d4c61b07263ea28c6c445216d462e2bb857b074146262bc857b09720f0a8c3cc79182e0ad4659518598ce160465750ef81c643ba8c1c0e308f9460628f89d2a2ff07f40e2517d98be32dc1b88ca2a2f703a4241517982be056c01651778c6a1a34771502f8d1240ba8b8c04322e235328bac6290b1945ce1be83a0a2e3011c6b48d7322df04f425f916d87b21382264c40108ad131626284c90d0545ae6ad83711abd45a63a8873102213b4e09b8ed2a13b069c0e042a78922427210ec2a7043a0c7a8b3c59503fe16328b2c627073616528b1c62f04b145861c988029ffb122c28e8ffc839307f40e4515f827a139282cc34120b140c641886a89d131a542488e889df740c477d515d9fee1b628adc3670d51456609c8126a2af3b5c27851558d823b5c74d515389363ba477951518d82453e7ed86a4a29b14bc375514ba26e1932414c6370ae216dc41447d78fae21028a4c8490fda19328a3c3bd0d3e132a7c2c6951f0945162de86a49d7b15e475e5115a22a16128a1c5b10c663bca8a0d1150d4944fe14f80fb05b544f677185e9062944ee77991398d4e44de3f1881aa26b0a0c1184f8185fa3e02899c2a1063d3bce30b8ef2862717b41898824a26317cc3ac512fa1223b8a896d005073a0df4265512b9eea1f9a401c583082a1f0440151298c6a0d548595127871610527bbcf7706e5449635c869d22470a6434151218f82208288fc28306e544761048314a23716bc13e864e9fbf215c42a8f750fc6161435381ad1fbd440e13e9102a213442442b47f98ff22062850d0a110a944662de8585222a1a9a88bc5bd0b0544563fc8832a0bf3dd482f5113828e44460738198a21f1b1c771510d853e045416b510b8b62160a884c7ed0c9d441e08d8ec8a20b0cc43615103835a094a817c629205d3b9e773864ca2030ad40d941018206040434150ff87ee19247af472d8f4a1cb287ec64304e543e687c8700a1af04f486b475781a61d5c23550fb8b3a073a87cc73b023943de16581188ef71a242ca44598f4a1d12229c45308b116fe31f86ea85131c343bd82888b7307940228033033a16e40e787670eba1c042df81b4a1eb1e6439050f389b637ba878c0e9090943be2158484a1db047400781cca1d714ec26d50e981ca439e2e881989ebf18bc827479b8f360dd273ec64b1cf916e601985b90b623d7a872c18704b1438e714853d1c4943861e6870ea1bf184c19b86c285e71a8432181db0b510bae179867505d543762ab84e4a1b7192422b50a381ae428a082c1050d0506a60d481c4a1b3044400480a2a1af12fc09350d585ce0b7c34150d38b160e82868c4250739433e0778112a19b1cf43988112a197002405250c981da044c397873b0e31431e0e790c58ece1d7239bc7650e6d430e0ce81cea177021485d50c19ed21c92841c1112106047a85fc3bd0bad42ee05b90bb0e4942f60798153023e1cfc3a550bb9ed2029285cc0870146054c3a38716a16f024c06b80be8db71b1c75386da8f3b1e743cd8e950d8e1b6a85ac67f0ce20bc2859c6b5216217cc3c788570db542c632b865f215f3b8c74b8314a15b07ec0e250ab83fa070a854c0e51d61429e096909301e61c9c39f811e9e5b00f479650a58b160e92543c6bd21121af435b90a514972a1c1958a4aa14b1af435b8a57866a0ca452b50a3812602ca850c7e30d4d403e28d900e968b12442448b44a13f294c19c8aeaa13b1a4428684aca137176c77150998e2a20c284bc65b06294256079811ca127022c05b4b93972616cc5c34b47892212245a350918fc62152847c19d0365))) (q (q (ReplayFast.packedGroup 6 0x1d540ca51db81ba476a8f1c43f216d47862ce81d0a3bf12f426d50eba1d606527d2c3d9028e12e47d251dd88160e727b7c087019e3dbc8e351db888602fa8ecc55b04b7051c272425184a217f412d51d788b20eba8eace9d023945a68b4819487430f841d05175838245d40e251d387be13828e8c14907ce13828e7c0850169414614c9050a39b0df41ea839ca397109c23e51c987be13728e3c0cf082202928e2c0870149470e34d85331d5947061e583aa8fbb04b43ee811ea19b081404044138256433420951bf810a030c05b41018202049a8dec3d9077d46ee25583aaa36707fc75b489d913a226404050e1808e43828d7c017003e02028d0c015003a020286ccf6921b101d603a919f80f213921cac42f07390b36023837b07290b0e08c82c3059a1a0a8c2c6410b51429621390a4a19f04c486750d3897a111a868c3e3027a12f426e50c9887202da84ec3e121a5422e0f9909c9ef710dc05b471180621c427a2c37b0b3a0eb2053c0850822029a223c13d20d510fe21f84470c193c2e1f1856309093ab632286ea997b192422846db86aa082436d4cb38a663d12656c3810745324628481771d5d097e12f82690c1908de07782b5022108be11785e1046d31f609e84bd024d30ee09680f30fba047261bc4c30206049a61ac44b013130560ef819d036d304610281fd0b1d302e09590c882af06540ab8112981303a47564c0187ba43425ffc08b01692fee343868503892fce5c1836719790bbe13082ee97db2fb464a837119552fb61b6836f19212e0e1b6836319592e0604b8eee969b422c6694b37930a0d544ce471f97fe319c65582b71809020e0628bf2807f1b1c36e40118c5a0d3c30385770af608842838505074600fc008808318a61c7c0c38b368e3f00fc1a78083002218b428285070e3e15dc2bd83a318a6181c1108175166f095c5e0894f18ae43c41f18c58955716dc5a6494f8822033c055471f81060d3c0c680ad007e18b42828607237219f433f8c590e3e0424777894b80d6019c272471f89b6012c0928eee810718b4334834f0a0a181c33f818102fa096412b90ad01ca3ac416b4011807e18b41a785050a0e181c8dc85770af2088438d87170e661c8c38f894b04b2095c2e790ad002205ac04140118556252c2bb857b074619fc2bc866918a62f0461a8c5d02e20f445fe82d7129e009404b8be101862aac0088c590822052427283e318ad2aae094812b183e31640938c0f097a315405c843b18b5253e4a781110256468460f494f81d603b4777804b183d252e0ba818118691c7e38d8733007e18b41a786bf129606040568187189e2ff4077871f18961e5e159813302211c7e0a5860723721c7c8bf8f7b04a51c7e5fe80ef189e1c7c3cb871b0e660884155833b02220c340958c5105c6307a4a5c94b029600fc316834f0a0a181c12b8bc1010742a4041494b829618b41a785050c0e028412c8257215a020c16590a903191716095841381da0472041c62d0c0e0d3c12b8259215a15e42bb86690b9e19fc01f85070af60e8c8dc82d7221a05f46258c4f18a631741af8c510aee15e41328b1b1f3e251c4a785b7129500fe2bb862d0cd20d3c283857b07461414280860723721b442bc8221166e173c5558259215a020c0b882cb022a104c6698c3b19822f34655803507a2032c8db813503e21c6c3878045007e32041318f9e882718b41a786071556096459b90ad0cd21b4428385010a0a020c16585770af60e8c209836d195d104e1b18221069e2cdc2bc85770c5a19a436885cf0c0e2aac12c90ad0a0e1404282808302e20b2c20985b48b771c6c0c8870e8b6b0db46594413806a15dc2bc8b1b07a20db45e48c37195a032c0438261014631f438d804503ca1c3c0c88b8116fe16dc5c14083855615e42bb85cf031e15ec1d1867f0cd208840c68c1505ae052c60486f71e16020c5e883d106c62f3c13085b5018a09945dc40838dee15dc2bd83a3182a020c606841306c6302a209c3d101960b8c1308bfb1802010c09681e5105e104460890f107c6304a041c0cb029609f42bb857b074615e409880830e363da43998111000e03b41b185c516360f4420985bb0e15171666d82e31851020e09880cb029609f42bb857b074602ac0518083000a002404281110e6a0d8c5f685c5172f09945f745c58aee15e458d83d108263b442ddc5bb0b8a2e5a5f6c6710bfe1bac5f68cdb08223cdc2228cdc9e1719c42ff8bdb19da305c0658f0b0156028c208808519fa2fdc23d844504ca1baa785c1310e361ccc08880ed06c630bc1718cde8b6b2eec5e28131008a0794768873502220d8c0768bcf05c62ef2008c0ab0e361ccc3d38111000e004441783970b8616d458e4c098af215dc2e78cd318122f342bb857b0746330413e85791636104c7858b150822331c66583e321e13c2e2bb857b0746330458d85b7162e10446658cc702922e7e1f184e488272c6c2bb8579233e2e645b98b19173e127c31983ef09e210442098f0a96431fb43f34b1b8af22c6c8cf839316422d4e2d88b1c963716f42d98b1b07262d4a555c5790aee18b4334834f166e173c283857b0746181c8dc867f02ea02b40c3824305b646bc7bd8aab17fe0db46698cc1155a16046354aad8aee15e45544aab8aee15e46558cb318ce461415b8aa995522ab42db8aaaa35f) (ReplayFast.packedGroup 6 0x4ab62858e7ea5570a8c0d5520d88c2483220dc4a508364aa608580a103194a9e08584a28eb712843ea875aa133426493c41f383e60b4a952c4930d0515462a892a38a0a1bc2950c2a500593e06104832904623e2c7c05137a26e3bca805c63720154a7e2f8831aa53b1924200860ca22f0e4c88b529b86523e0294cc1db05d944ee347913aa4af0bcc92b8e80a52f0e2c08584a4a52b1a443524e8b8b1e165410191cd1d023a2a949c07d251f01ec2ec52558c2e06c42de91190b0a196c7bf52498c2216f432651318726445c7cc84a4a01711843264f778c6e16f4308839308c2445c3fcc7f90c993c661078f1897630a6480e902f07023f0c60886a11d152d161958f7724710a760e582f705d9084614e82108b5318fc34c85a88aa31bb45d8924920160d444d98a31146a266c4c0928d0d6a0a4c30b82091cfe154429585290a4a27744ff8a0d0c6e2d1434883f1199244c2805c6ed041e191c73f835d0a5614a492a900a873b0f7c1ce525583b644e4013926aa4931bb492a42118422492222bc3f708ad49561ae869d053239fc295852924aa402a73fc64706ba39fa206c40d0ca10e0680e902f20a20e049475291a03a40bc947c3e107394a364d9832b1301410e3449042a5170384059527782da09625d8cbb124ed0dfe1bf8408a5130a84833500b946228d44ff89dd105228aa791c33d20152ec65d8854b02ee3c6a78ec6371e452ec62a58f1c88af11d422b4ba986b60c825d0cbb1174216cc5d44bad8b7a2eb283ac35b20e94a1e2459286a233184488c528787de13c2942c085014643048df528386fe0e8a940c6110b7a122c1c983ef0b0644ac278510b86ae442a893d1270b1949fe1418982a4d3496c934839ca4fb0dfc1ce527b946e0bf44ce52798d221aa293bc505147149d602783bb005949662db9258a4e704f409350fd83b643f2836c6a120d949c62db8b9ca4df122c278526d81d20a3a2e6c5cd03f6163a24ec387093949ae1398f3704f5459e8b385d70b1949a692d807f07c207042c74fe58d1e18cc2db85a11fca1a9a933c61704654996359848b1049498e2c78e8b0b2944de89b86a4a4c309ec92fc0db051d49760d68592a4b716548b381c09fd33e14248851b1fd2214a92ccef3101e205a82fc5bd0c2244248bb827d10ae417c1295257840a0f6c2ec525583b644e417a82ed0056494e09d8126a4a3076c35082f305da16bc17b86a6a237190c139911b0b51493e10c8ecca49b03e409341d58a523c9a0d5c21703aa06aa925c6190b0949260dc81aaa48f0a6c7e95245a2121a341b592438b7a42868509176a483468c91fc2050bb1442631a861122ee16f4884523d865206c491c91991f011c26194861124761c2491c523b8362082489a4f478c860bcc0ed85af1e8d48ce42085e9246544e674082f307b60efa79fd1390c9d213631682131e7d1de63bc884c9fef3fdc771523985260cbc88e523780261d340a94aab8b7a2aaa10fc6bd043d42961f190a4859b0f2416642c382820b0a0abc13102ad42fe1ed90bea02714548094385809e0e128b2c34922c91b6e19586daa14f03cc85347dd81e61f728f5c68d22b917be07991ea862717bc18950b18bc642c2428c50d1e9520ae245885083e707cc415442787ba109a7b2c04b1ec908de09982369ef703247bd50c9819243227a2c3d11e8941462bb9050814f03240534c1d83be30725f9c2f717e542ee06190baa1f7079487d510183d244027eac68f1fa906962ba81a48e2715d4389522b81c248aa90cc1ff243143462a790d0872b0f7c1ca508f83be423a88bc611222d43de0a090f6a0e30d14838508d83f6423240ec69310391c6609587188ffb08043fe5171808245c28b9c3d522e548d61ef918a8b7f1a642df501d8d1240727f9c3d51fe548461ac9132853f0a7c90843f987f23d4c0ac8322a4673a9c18a51658d1206fc3ff9165042a0844016829f022a0b6a918c4810dc142be2ed85e1215d48be35085aca45b0f9c2724f2f9d02076c7974f5784023d5a2d5c6430b5548ae0fd8243051d48a61f2922784061762912c3e309c1488e32490b6a073070481c81c2a44307942c0921f833a06d287ac06100b202ac87a8396801b0eac00680b6a43b03742228faea437192422a52198b1607123e2c0c3010a10e429e90c90f8a11aa301c6030c16116a90bc0230739109e01e80e3084e0204011839ea3f3038c8fc4c098406302204dc09d0136183290ac40b2399484e21391cca4230a74016520f897214d2600c37d18013d9609c8f649d833f4c760815d82ba0564777520d87da1052905cee90ca148261eb83c0a3ab28044ef8519141d09e684980f323a909c613c860304e1481e2b88633101d2bde7408af68643086419052059eea161a885c2a11f8d39c6308910a90531a5c4144e698c26441204fc215013d35c66b88e71086e39a2901c1530e8e1cba209c0ed082548061e7837b086a46ea8ffc4c7024d47f61ce91cd06fe11428fdcf69238947e621380b2a30b1c3c39380b4820f0efc8c283c2820b041c08251f7810a030c0524fcd9f9a1d0a8fac37b238147ce21a91c0a3e306740e651ef806a0f3c76850a78116031409690a7217a143c3ee51ed87b202027bdc08b1ef547ae01780d3025a010c87c51e987ae110c1df43b187621e9403151e787ba109c1ce51e59da2)) (q (ReplayFast.packedGroup 6 0x2642983c16120ed46068c089f4a60b18d43098ff6a21f443c42050b1a5fa26a2816c61d0b0d1e361aa868d05fa0a4c194902d0cc71e3485845ed8bda198c41387932163215489e45ed8bda42c2977d23914f144c62839131142a4bbc982906f13514c1697f8a1925fa184c9818a1aa5df2854977913125fa286c50c868d0c6a184c1968ff6a6071a34980c6351fed4bfe196832915494bf61aa8a1aa5f7286c501851d13a54be631083391fed4bbe97189a887c30f848c552af87be139294dc66b09a94a3e0c18cd8a5030cb41958a76a2771be440a51399cfe14c489c43fb8d72191c1fd513189fe441a892c6450a6a1ba2883c6d3210b06f440a4f3d8d3a142c37189f509121a4479e501b93223a1c4fa4fc789b639027cccad31d0e2a0a79ec7e30fb649e417b9107095d3b0624d86c10c3e29621fcc29b067e08ca0dcc3490536084c76087ff03720fe2785c3dd07493b1e360900d0c3e2c32751cab915ca3a2c1c992ee9d172bac8068ae49c9f1ae4323904f068a3d4c1194e498a1e3a8c3ca4d6181da04ac8424d378682406a5d8c6330b6e44ea0dec5510df2141c0de4a5d88c6143c3f087948eff051c0cc458f85fa449219dd22d07ce4a3a119c35b1f8d06f62a88233138a0cec4df89bd0df23c2c3428625037a163c4198f990b5e16dc17989c28b1f122c3e7877f09420e2c2ca81ad2536261a0dec69d0c4a1a1490885770d720d3414c8bb120a2045c73f835d1e7a06f44b7832b05063b1c7278e191d16080c147922b1812036c69b8e491ac2163623190ba837b16bc2db82f30b1a163c52e9005037a0cac141807907be0a3c70c41178532045c18382d68b4f18fc2d34f0b89161be435c86471cfe142c4e085bd1e164a0427583eb209e261c17e9130a09f18b4008904ea5031f943f18f998d5a0bf44c34f0b8d0e0d3414c85bd0c223c2c35682f705aa3e6416b4f0b907220cc7ba87cf0b0a128c0d6810b05b508ce2a882331e1544de3678e489e173c2c5044f6187be0e92785c6f9091639fc28588351fba1f943e884a30216287c34286251ec20bdc17e9281132d08ce30a8f0b0466119497c91370506449c73f850b0a7e1fd43f6865524b316bc1798a06a26f4be44bb42338aa208cc50151278c6616dc347913684673c2c2a883ef0916185419d86b50df2449c73f850b106a20ac3f387e507161ddc3f687d10946042c957832b0506082492c9135046606b420886550b5e0bcc5bf8685256318942ca52af94e61a143128f6105ee0bf45229281869a0a6416b52598ae218cc92c4f0b8aa21be43168011069e3c2c23292f924aa4a0434292b10c2a1ae43fa87bf0fda191c107860d07d6105420c838b0142163412b85af04fa1952940c46525021fd495852818c2a1ae43df87ed0c8e083c30683eb0832028412b827d0ca2195431985af05e62dc292ad1170b7a449c7ba865910721a92785c5511406154437c834f0c5a1ae4785868517621be4342899105fa3d849574ec79d8e136a19dd255133e495419d89ae95bf117c28792a886774a0419d92550c2a119497d8a5105062b7c410870525612b7e32886550c6616bc1798adea5f74a0497cc465255a4aa63f08834a50326a492ac6f9249f0d1c8855211807a00ec2ca4f99821606b42518f990b0944c64b789c1130e449619a9254a0370d6c9274f0b8916449c508433ba422267c34e86f9067648444d4834f0d723c2c1c0901b05fa261280dd01b08ca26ba80dd01b15b53c2e37c9211069e00444d78f0b05ee0bf49408add15021a1c14c912505ae121c0859130a5032614245868705320b5c085913113553c2e37c833b242226a41a7801108ca2b6c80d8687224a121c7858add224f0e4c7d391169e170d3c4d484651e16406e8d291a325e612147244f0b869e4a042328615224e26ac2a285bd031e1ab41f7848b107220cc3df87cf08324aa42514adb9c5e38b478583e320351ef60748f0a86771be431686bf0d72484434e8adb0d0a0e0419d899e8f2b143c7c3433b844226a44d784650f7a1f447b082fd06020db4540833b0a8a122c3ca87f109461ccc1fe811101de4a1a97bc5af20b94abe3f292ae95b7267c4d78adb08ca449c958d2ad0a7d449e3fa8f75222e26aa56dcadb15d22b9488b92b10ff51ef623286150f7a1fcc40d854506de194432a85e70b5e449a7b0c7d10fc61ab435485af0cb23d842c652f584a2061c1694fdd89163f72979d1a31fb14a0634e814b0d720e044d7899f134e4a044d552118df20d3c1099210a5e306ec0d552ef908e1f4425052ed8ae218ec1f885f2a5d7049424b8108a0af15c482b52d5a52a4a5e96a84a08ef706fc3bd929720854ba609d8f308aa3154435f92e7a57a1bc2972c6050d054b8e19f910aa5c317b432f8314a5bf09f412a52dd8a323e1a88dc1d722354b6e3138430a5b316041cb52d787a61c3a96ac5af07161632235c3d308d54b4e09984a288370e4c20d52d189fa282a967c39309414b360d68230a5974a54964c5af05e54b1e026804f0b594b1639e874902a14b0e30f83ef08314b060b09246a57f18cc2db868f0b41447e1ac8f229e1b126c786911ea57b152c73f52bb8c52164295cc6130d813dae7b58194a56f189c2c65085a10a047295ac0ef022145a6077813122d14ace2db868f0d4d4ac678b92afa55a20d288fc339223d) (ReplayFast.packedGroup 6 0x173c6894ae79efa3e52572c48925a92b4e149820903620c6c8cc82bc9583209c3f284ea908b128c42284ea957316f43468aa790aa1f8c3524aa59d4e1fea551c687069a1b42550c29d25652a5e34e91250dcd2a3e14985ec9517426c36044078d8e3a9c89e415f82be101c27c4a838b66207253ccfe120b9168e31c85a294ef146c4fa4a5987fa1c0c80b926e94a73d547c34a13899e303c26a48f78b7a2dfa427c69109121f6c3f184ad1ff64a52414c3331f791e2e30885f289eb0fc47e542cf81b202fa0f9c1f31515056e0ad82cf109e0a84202c1611fa50b3e20282cf1f8e2baa167d131080a2ae447b82cf1ef23f6c7cc4405880a23dc26d84f50f161e346848b648f17056c008862d059e213c5538a970d1a122435d820f253a2a3c28f8eed10aa1f6c25683a707523a0455044f5880a13d447b82cf21324bfc1aa878d0f15101647b913b02b60044316884f0d76083c323929d209e101489c89f51426285441489d291ef0b3c47b8a8305fa44c455c884f02b61aec107909f14a63de4575862d00224a745608a590dee2ba47578f7715c9296647b884f02b644c455c909f059e2a0c17e8a531ef20d3c5754a5395da1a3442388410fc61b1c35385af05e62b9c8588f009323031c5ff48f7909e0b3c47b850125fd23de88b90b11f8e23da151c2a3254123de88b84f5059e1e2c3c68a1a8f172a945538aa30c3e4c0a27ac2cf22622c4c3c68a8a87331b3c71642cf909e14040ad884f25820b3a168c3550f150b3e27a815b109e1aec89888f713220e6416782d115d62e541aa8a5287330d2414c83811f86407481792910d420c141cc85d6932313d4858884f0d761a8c249905111ee28444c8832d172a294e9228b9093232ba49228aec91ef056c1a484f50de62d7c0ad834909ea213c35d84930d46414489888f70de628441c98e45074a0f7c72848f796262c345888ab90d1a18641aa8ff70c6a2c3a27ac84f0a0244ea168d131065a2b4c2448ea2859f2b941968b8483e72a8c2308a8e83571b6c3b9415b85a207cc0ad834d068e26420adc1f3109e0b3c0f98177143206ac83a81f3067e42c4155815b09b61bcc42791311d82211c42087d10d8e0b448399181080213e424381830316371c2518def25f2350a168d075143506ae50c90750a1607cc19f90b122623b0442086c70355056e0f9884f02b60b3e9838350835741cc50d415b8d46213c249907503e61aec19f829920a213d48a68605080210142038683059e0b440ad81aa85a307cc42786bb05321a8c24984f5229a181434182cf05a2101c202840120a20cfc83a901b035744c48588a191d8e23dc4208a790d8e06aa47bd0b1093621043638a1b03571a34771863d11ee23e40d5802c89eb213c24986bb0d4641440f9833f20ea142c29690b103e60c9c89884f514b229dc53c861f20c113d689884f509363a2c5888b95166208243118a5289eb44c442388410fa21b1c753907315da2c4c5c3820909ea4b3a83ac84f223a05840f9834720e94be60659168a0eb0d6c83a86470cea1be437352ef8a5e1be4793528187ba114288ec84f03e644742808350a29b05dc27c46e98df21ba288ec1f3069a44ea88bc84f213f14bc73f501b824a042277ac4930a5e13e20f9d10b03e52cb60b08e9296570ef475441f39f8e07ca53ac03b00720b6a529c63d07da42ca0f9c1f3213e1b4c3798a7516be44c455c8aeb1ef221043638a530c461a3477a9177165929d60f9909f109e44c41aa878d20361a3484f8b2b14b229dc53a861f26012cae4df86231655406e36986f316bd2cae34686bb09261a8c59686350506442497c8b2b20a22a92596cb9125f23e0c31e8a271e262cb2595cb8525f23e0c31e8b7f1e262caa0f9c1f31f8f14044274f3d8a623ab25c6cea724712d8634d914c89eb198418a41f3a62207cc50c8f79108e1f8c27a8b8d16c12e4e9798e30971b213c73f852f203513d627a8b61a5fa2bb25afc4db1ca113d642788151cfe14bc79e41f3a622427c42792811ef2210475381f309ea2d7c1ae92ef15d92d7e84f884f1c861bcc7e38e7e89eb445c55341f3a622213c84f92811ef2210475388470fc607cc93c84f50d4e196c5af835d15da447453c4b5f8df2390a27ac6bb0b5e0bcc27a835d16ca2e3424986a320a22e4a27ac6bb1c861bcc34e8e7f0a5e13d45b090511faa2d7a0f9c2992622213c84f92811ef2210475388470fa221243bb861f05ee07cc1ae8aed14f21bcc10483150cc24b3c5c3868905ae05f47ce827d262907ce14c8e430de61a7473f82ed1d9214bc0f9924d826e4932940cb95222f39fc1ae8fc78a5e3f1a427d281109e0d1c885884e9f833f0436e50858682442a77ac6d3216129ce77a8834909f213c4d4477b8c521dea427d08513224c4c842928126221e341aa9319262e3abc42786d10d0e291454f820f20be2a8a427c62d14ea29cc8bb884f222d4c668428a0326220fbc104832b0c4644a450a5317a10a1b4c37b5315a59a0b52842d08514354c4e1a69280a62344c44df530f8fd220d2940d1310a11427e940909ea61b14747c3530b8c7a3b8a81bc82707fa40da2f6c6b10bd93b8630b8ee09a130a4c35a82fd0d22122493c8833104a1bdc684403f807e20c2984c51b2011426637984db16ca2a9c57684890d220bf435a82931a1242624c8c9a90f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c36f8511142d1b7e36f8a6d160629a40dc861916963a245a1900d1dee210459386c71e763c4c5aa46df94da2c0c53481b90c322c1c52990090d261b7c5978b631e262e2a36fca6914da18d47dd885320121a4c36f8b05936214945144b038d0e28d40dc8b03201a2c1448e89c6960b2ca45828a2f037240345c288490fda19a433390ff1452450c4bf4b2994da2c0c4fe8b078d2a4c22581ca6d16060d4c1aa903f15992c0e5368b0516ae18d40dc86190a062c0c1f78f051fd22d547898b42960b29b40dc8687146a186477b89da95ab18d478a4a6d946e1a1c2d088149087118c4214a698d0e28d24eaceeb241924b627e8b8e923b211c3e8848b259d21462d890368e73122c28791548837122c20d45bf8a6214a20dcc689037228822d0c5510df10c3e42387e310922024347866d0cca168414e86a683731a244f38b4f03720c3c36085db0d8a0c9c344868d22164be2187c1b90d1a211c3f186a50b5e0bcc1874529880213e2292c35722160b2494c440582963b5a0dcc30f25fe10140ad81b90aa2400a26fc3db03fe17620dcc4df25fe10140ad85250a52142c332830f0c7e4b1c5a786890b7e2d7456e892d109e211c7bc849b0d822c1c536860f037116fe26f840502b64bfc29585290a161994187863f258e2d3c344848b09ea2b5448e8b2922aa183c30f8a6903722c1227ac6651f96213c2ef88470d81137e202815b25fe14ac29285290a160c3c31f8b4f0d12199426f89d509ea27da26fc66516ba213c423832d0d89101697f8689080a137c2df8531140916fe26f8405169e1a24502850b13aa3fc427f89c089bf39fc97f4405861e4bfc31f8b4f0d123d2c2df840510a239243358665208d10162028b4f0d121ce418792ff1e9616fc31f8b4f0d120aac335866510823c5c3ca84df0a1a411e4fb89d5077a2e5417485ac9e972d3c155850b1e96411c26fc8411e2e137a823c689169e101439cd2fd0d8910165a7840510821b04307849b1ef2199418792ff0c7e4b1c3448881138206e44bc4405a5fe1994202850b208d101678b8b4f25fe1a2420287391e9615043f887030936447c5364739969e1a241558a0509bf122c7dd84df209220d427587f1108e0fcc29f87d10942128c1e780ef02621ce41cb4405969e199418792ff0c7e1a24980884f108e1012980c68913ee14bc96a44059ef2126c2024ed7a50e3b5c7bc52998cda199494c52fd865a26aa202c66d0809296e1b5864e880b101427f8a5aa5ab19b4335833f02c20c8c30584f8a57f3f6c7bc45dd8e6a1ea41cb430f861e4afc0ad85dd16e3154440a45dda5fe0c3e187835706a61a2450e8f0110a626ac3818b4f065a1b145a7430fa57e056c96a830f0d1240fc4d5430f8d120c3c2ee8b4f10a61c0c41486d30d121a1c5b88a6d06921bc41968e4296e313fc5a788530e063de434489c08bbb3c0427e8b70861f1a345a786890bba4bf418788531e02287297ecb4f0d1228744d58f051e4618844bc52d5a07e1a241aa89aaa57f4afc96a92fd25ff1a2451252fd969e1a3c344863925c64be64d592d986aa3f9e1968ee31dbe1b1240ec68f1fce207296ac68914394afe29d86872275454634786130b6e45423ebc613257e1f5c36052318c7a147436c480d8a3648c44064b4f8d0e1a245114aab95562d3a960c5bd13d94a8634389eea53b16dc2d88ba495732ae45865297906a44ac82250018d1a4002948c3d907853d5630f86591eaa3b6a93acee520ca1b743f486591d1d492607f809702c5466621b8db2a19b0f94866514b85fa1a9a8a0c5150d2a204a89ec4630c26210e29f88430d8144e634686d8a26314448044f5d83be3d72876c73f0ed643b2892c0e1051d447624584a0a23715440ad401380261d340a847f58fea14fa77dc5191df5445e1f785f295d315dc574510f87a24b62858d09f22713a262888e888b471a4c2d1504f8d6e413a82dc61d20b521361a2884c9eff187482d81b11efd426e1948a9488fb0f8c23e45a78d32169a84cc047008612c2572c7d10fc62b92829d0532019420e3129210a0eb16cc8a08fc4a0a716cc8a745218a42124c20091470aae401a80bc6330b6e405a7f6cfed0fc940ee31b84630c9940de319864c9fdb189434287d10fc63fb2815c38b0b5e3ec280dca2b0b6e28c280bd14b0d493fee22e856a8e731e6439c81109fdb4a5c3524fc7825603b48414f1d8c2a3c727e1c63708c649227ccc32d1fda1b125cac69f17293e565518f858da63df628286f6873f0df41cf4f778a2e2772790c4630ca13c4623286150ca12a2e41988310e061b1c5454eed8d6a082430b85f295fb118c2328afc951311945444ec78a2e3c425b2c6b716c93b0632490529d47182c13a4e8f8a223b6a745c4fd02b5342628b8e8e972b0ef426a46e18c7a14743704b91841e09d23adc56f07261d6a5c3c6350c7a27625c2c527207529664d0905d13590c3e3818a59061e1b125bfd0af1fed177624585dc85a7042c1694b658c92413a08ccedf2019007e00f8118961f3c8418a45dd961e17742f1910f0d812d7e93a85ac8233019c08c4b318ade40ac8064389876e0e2215dc2bb108d134627284d0962704f49164217842e446a588c209066620a47a48314961f1abc412882710a6211c5454b0d8d1a204a576c6351f092bae35986d910aa40dc4294ae98af2) (ReplayFast.packedGroup 6 0x16742eb8e74965b1a6c2498a78963f19141fb845a96273cec4d648378d1e20da587c63d22712b1e31f8699258d2a9e033806b09c1296e30986350d1a2a9c52d835f06c23cfa52dcaa70c2618d434691772142296c42b4aa78c262d743614a6d807646ca1dfc02b077d257634790748fd726bc3f5895d09fa29b253cc04b009e135247fc90111fe00b2536ca33142a145c59689d892bb1fac51984fd125327ec28a8a14920f3ed405b47eb935e0d6c4d7890702c21faa483c907125213f450a49298a2627ea483c9d90a163ab4200867314d9226e1b783691c85213e02791ec903b282c2888a368fd73bd43008b608f270d5491c478b87ee436a3c4c51713b51d961eb83c28e1b0a4c58744f98d764b9427c41d983b248ba377c48b104d1b262b7878a883b197432b865f0d91105e20e85df082d1b7e2bc85770ba90cce104833306aa1e22344c6130d851a1e3f488590fd61e4c5a5463187be457a2e1c1ff0385170604a802c8a571aec952452586560c52239c6610cb20cb4234c35508b342bc5bf92330d850ec608c803b00720b62187c6cf1c31067e2568f2b075a116408e411982321a1c2d0819e85a701147ae419f902a067a164c3910b82160a14ec52b1cfd088e17b8fd4833f04640cf89f083730f6c1e0419f82321a1c51c81b9201a046451986df109e196c32c881d053a06e430c830f10923dd42c18391249600cc42387e3252a1f4408c86890d0e19940cf86310c6e24a438686ef02b60b4c3568907064e0b242e18525145a088c1de905d0b5a07e42ec847307ce39cc73684690761149631b85e90372186408c8b3b0a4a4a645638353161d1c3631b81190446277c5c28a2c84470464500419f8dbe21243f6830f037218644ae903b02b6193c32680d51eea492c0f3884f0cb20a742c183910066211c3f188410fa21abc08c856f055624a444d870d0eca067c40783f109f6283a0cfc1e70446067c0d9495d8dbe213c32c881d061e211c3f192950fa221243f68f7503720aac494890714f124a696986ac920f04644ae89291e26241a53cc6190c9e193406a924b03ce160c1c8803323de1c3439a87651de606cc251800f0221213e187914f0dbd207636f88470fc60c3c40e429d83720c3c42387e309ea046436f829d163e207634786a485a718643608849108e3dd43e887e324961a9435681ad0cb20bdc16984a28a43062c21844f596ae20fa187c6df037216f408c8a32853b0a7408c89ca853b26e45b1829d0372186436f8e7f0c7e142c52984f5136e14cc4dd429d8cca06e436f8b63201a211c4de8e7f0c7e142c297884f1375046614e81190a161a1c553830f25aa26ca187caa70dbe0a7418781190d1a06e43438355103a14844ee8f770c7a056c77184fb10ae27247ba8b128a430d54290881d954e1a1c40e8a2a8a430464285866b053a1a1c55386df061e14844ff851514f2056c27d89c896274b2441f4aa783721b7c5b6868d201a211c3f190530d4a16bc1798a2694f30c3c0dc848925923ea2290d05d228e14845898b94903b1b7c0dc85b3154d0a760dc86df103a403442086c716da0a747808a270dbe20740dc8e4916da046428d89fb03721b7c724881d0d1a40345b688470fc6046428e8a7913b10a7636f868d103a06e480688470fc619b41a9925103721b7c40e900d108e0d4c14e8b6d144d207636f81191c92146c28e81b90d0e19b433289dd13fe3c4c51585b3154e0d4c1aa89b322160b2417681cb10392a9e3468aa69c931a1c50681b90dbe2db4504481d8372207436f4b8f865a0d547c14b8b865a0d547fb481d8b6620725b6c6190b7a40345aec6350d1a212442388410fda1f8c363864f0d4e0d948bb4b579ee63de2553caa71e012d3e05d84529507278c28d89e0861f1a1c4f786df0d1a06e430c830f065a0d545a78ff6861f0c3c5418b4f8c6a27aa187c6df023206e41a986d713462db488585b3064e0c3c7c64a838372186436f868d1fee49144f54a5b8fda296a2e1c5c303d2492a403cf171ffd1206240923082332d7436f8119169e056c27e8806876f0edc22848078dbe1a340dc8619207a201c5a786df0d1a40241a98a071e760a7442a4807900e2d3c36f868d20122d5c29289a6900f1b7c08c8e8b169d0a763f188070dbe06e4336866515060a747ea4b638d0e27225a7c6df0d1a06e49508b63065a3e3442086c7169d2d8e4d1868713de06e480688410d8e3cec5b6411996ba06e408c8b630fc61b7c34686dd0d1a456c8004b6d8a4a27a25b1c1b9108e40325aecb570d0e26cc5b188551e762d725b1c6df0d0e2d5c4d9868d03721f8c35285b316bb14945154b578dbe1a340dc868716ae215442987e30e062d7435285af0b660bcc5154b5d865a3e325abc6df0d1a2d3e1aa86dc96970d545814b3d9d061fa48324b2f8a3a276a581cf150dba17a484b4a6d82c213e2534cb95162641724eac07900fa0662496c48b0726129236fc9ed0dbe282c27f8a2f14d206e430c89d50d8221247ba8a6d1606145449689db037227f44e38f13107e2c162d88a2893ab13f450b492d94da2c0c28b8a69125a06e44ea84ff138d2c0e3438a35037240345368a2f0c6a21043638f1514da3cec1aa8b0493ab18441c989d51ef11b7e53681b9160629a430c86df16ae2e3c58391311dee2db43498b3d16533c4c51346df94da)) (q (ReplayFast.packedGroup 6 0x45569178bef230a2f4404283c50172321485780450372339c7b480310262455463791f703be1c3c3a98727016e117c0ca5185a45e2fbc05c8c85215e01140dc80310aee15f48468c6f03be49140b98c3d011605fc6298131230949162be8577211a31bc1e2873119820adc0ba8181187a314c8afc0ef22bd48be05c8c85215e48cc0dc922f18a604c463781df1d6548ce0248201078a3da42bb857d007645fc0e1908d055608845e890d9236a04ac61e8b81185148be1e2875f01723214637818117a242d60c18cc1045a3072857cce7019e034c5e8818118a502e60dc8ce7017203540648c9904c62fba0dcc3c7215d02e605c82e5185204ac2b180311da21d042e240b98aee15f485a87410e5248bc64c826317de473c05c8bd1086610dc8468ce518de06e40f58ceca45f0b8466d857703ce31bc16e82c506c233021e2c73d216a0f12906cc290af215ec1e390af208e33b41e68ce5078647be2538718a15f15dc2bc90aea3db1c948f0c0c3239d42be7eb8c969e4715dc2bc864b0b9e33b21e2cc850ed219c42ff85770afa42bc17183c50dd633bc7788ced03ca07340ce8c6f03fa070c00886f0878b1da42bb8579078a01740988c5319d23e9467291e119da0f9c7eb43c585c6336c3b480310aee15f490691ed19da423c7e781cd033a31bc01d917f03fa070c1628f2319820f145f780c7018648ba1e2c04b0af215ec5c08c3d061a26b42ce8ce5089a131c1e251eda3de04ec02580450ed247b410285770afa00ec0408e89078e339c38580cf01aa48be5e8908d193148360f28ef119d947be2bb857900f248340f291eea41b030403c80450aee15e4385908f23df3f5c67651eda3e231ba857c73d215d46c625385790af612ac674929119c942d617290af8b8a30a27e7c04503ca1c2a2b1c045008632141728c28827f33bc09f8129026a314c67485671e9d04fe09f856303c601142bb857d1d66319c846822117a200bc38587011ed21d9c0e6800b01453ace0228c6f236206747e7456383c615dc2bc83c719de3acc85a8c2900be016c1e38ced192e42bc1e680e90ac63394241843308862fbc05c90ed0e4d439e1ec8ce8a16b15dc2bc83c7211e3acc676508f878e42bc1e68b9798c633923c2c67f0cd23cac16b90ac82f70f1c81e8c96827f078c09f8c6f033a47b464c817b0ece07320bdc75d027e31bc0bd8bef018603245e88ce70f0a2e5c62980c119de15a487347858442091484782b1198105ee5cb8c530eba42d43c2813f18de015c0f1826519b60d7c1818cc1056a05ec60650b5827e31bc17e90b5211e30a41408c9923de314c5cbc367018a2e5c66d51ef82723d3c0c08bd1019e339c2b285691a1504fe09f8c9923db0344066836b18a62f448d9c17f198104fe17b867f0aee15f43348f2b211a42b46608bd105ae0db40678c5319de339c09f85691e9d42d617b81cb023642d28cac18117a1457e0988110a2ab319c11080a2a29f0dc464c5143845a423a7e5c1e303992f9e06280d117cd2fce30385f71f952e0e5c18bf3195544e62d985b1145d3ba63278ee90d1144c60c38f9ea1b7436c62a511f9a0e0f4c67d50db988e167462e4cf999f2344a857c3d119d131c6672858118e133e6646859d19f142862b184e4a12f080493650759a2633bc2c08c7aa0cb33c462e4ef597463bd455a4f738c0e19fc7b94aa5a0b62a9491c505987ce48b403d86dea0a70f9c81e5047840a3a2281ec2030dbd319e2bb857d18cd40c61b78cc0a01f3da48265003979a33042088cc69fff15dc2bd850307453fde13282f49fd32f04624822918893f2e05682589f6b01dc03d819898c715e42bd84bf07850c966318581190905760ae83249eef0f748c54f7382ba0c8a678d19518892ebe15a8c74975733c4672841117a52e9e5d58baf0aa22e9a15cc29306620ae25d7c6f70aee15e42e78baf17551636232858c9ebb31ec651822917b93d6663d8cb7056a30620dcc5790af606e25d3cae90af22e9a5d7c5791a262e9e5d385bd0b622eba5d3c5770af249c45d342ef8ce219fc1774f4b8ce219fc132826305d92fb65f68c4f18960dac6244f2b8aee15f41208c6783f6070a5d9ccd7196e0db462f4bab98ce2ad45d98af90aee2e8c2bc8bab0bee28bc2d98f591efa416277ac1b114f5319e5d98af918ce3cac1558577174615f40088a7b038e0cd40d8834718d5319e7788ef4976715dc2bc8bb30b9e3bd25d9cf4b1766319c79542ef85de42d2633c2ab0aee2e8c2be801114f6071c0d88c6705fa28ba7a5cab51e963bc477a834d1e553bd62bb8ba30af23bd45d54f2b8aa21bd25d9cbb30aee2e8c2bc8bab1e563d742bb8ba30af22eac51785b31eb200441a68f329ebb15dc5d1857917563d2c2e78a2f0b6615dc5d186070bee3d748bf8ab518f206c453d818b04a93d761a68f598de22ba27a5cbb30aee2e8c2bc8bab1e5728bc2d985cf19a52ece195832d14f600445d94b8181fe2e0277aca2f0b66344a778c5770af2173a775c0751d170f8c2414e8987ca1b7a741c5b7145939be1f18f589cdb184c77b4e639e763bc42d14e4982b6285a706c8ab129a449c4a1490b82b6242a5cac68d0a22201c81842bb85761b0a5c2c32d0d852dfe248900e96c7187c2db91491ef12d86332866b14f12d766b7843b1ccd2d5e73b8e6f086e35d259dce631c1a) (ReplayFast.packedGroup 6 0x30340034c298af615dc8d54c0da46a31625ffc2051d892fbe00392351a152ac62bc8ab115592f464ea918a972f154c3bf49918692070a401c4330a2e4bea395c76d0e551d9609c81988dbf15dc2bd83a28b8315dc8b945639d3a1c621e2c13920d50f0602580ff0ac50a2686080a2800f001c674855919dd001e0038ce8812b032c3ee400f80d201ac36f4007800e003c25e8094837306e450b4007800e303492680959852001c606817102fa30f404a8c52838b01248194095825a03cc0038c0d0312061c6608bd1012a46dc38d873f023906e62bb8579171106ce07c8eee82e703e463e400f801e33a209fc5790af61d92007c00f000e303405cc143173d003e6758ce7017204fc62980d3001e30f40b98c2923621f720b9c13f18a6001c6068173031233041b78363078232620b9c007181a03e401c804b001e44c209fc00702fa303205ccce719d6001c606853d02fa314a04ac221045a08ac6378c671931003e00381711819001e0038095195e042c0f681e919321e146374007817202546578133000e30a4076813f17a205cc08890af001d05ce04a8caf0aee15f415582b5056631bc660824b038d04fe0038c2901da010c05c8ce7012a32bc099810b006215dc2be80cf001e044415582b518de1e148c781c7193233b464b81c4801f03b40218ce7012a32bc09980310af215ec39787350e763b441e383cb19ca0f0c253811e800f02e46738095195e04cc018804b051206e439a813f000e2fbc020870b0ebe0f1463782b5046e044461e80eb001e06cc2b18bd1045a05ca2b1c57d0af600dc2e043c58172339c09f8289012a32bc099800717de06e439a810b0cfe19a41e282ab05ae0444077817718790f1604a810b0f0a32640208caf026600c42bb857d231e071c67681c58442469a003c0b919ce04fc0dc87350512012c04a8caf026600c42bb857d078a32640038c6f00762e0461e80ef02220aac15982dd231e071c6608c8519da08841258fcf17a23da40e2400783721cd41e28c990172339c09f828900960254657813300620ad411b8111187a001c0078b810e1600dc3af8bd1045206ca1e2c0951e9504fe04a8caf01aa032464c8bef027e0f120dcc0b9215e06e21e2c263190906e605c8ce705120254657813300623b440238ce521ce00c405c8ce70512025465781331da2011c0dc4289878e0f2c0dccb9719d102e604a8caf0266042c33f8669051230f407780b905560b6408887850e5e326439181b913222fba0dcc095021619fc33480b905b21e1464c82d7195e15dc2be80dd06e2314c677856903320d2403d81c28173025465780b918a6453c05c8c53012a32bc1e281b917dd0f161b383c184ca336a0dcc0b918a60a2461e80ef012a32bc09981b902221cbc391817f818a2ffa05cc09501ce05fc1778139017206620bfc3c518de0a2461e80ef012a32bc09981b902221cd438e8c9902fe2f4411481c482ff326404a8caf02fe0f021e2c289187a03bc04a8caf026606e408887350e3a042c2bb857d0f0a071c64c8221038a2f4412583c186d633020e2c087019a028a0dcc289187a025465781b90266042c01886710cfa19fc33b85770af215f42bd8669056a0acc6378cc100761e140e2918f1f1e071c16e824b193201fc6768221190a2f440668045236a1c6c38790e1211e33948cb8fa285130a240b58c5285130254657836706e2336c64c8261027e32120dcc5770af207740f88ced07ca174a0b3c61b1005025604a816718a606e464c8177206105ce0bb8cc082d30214051416782d606e205cc56919dd02560dc83c50e6215dc2be80b917a200dc04a908d02e631bc66082b702ce314c098811101d603b4777804b185102e605c83c51ed2158c0b48bef010a0a2405141698ac60f0405c904719da06e41e28731246631bc0f5816918a604c408880ed1852423c1318eb3190905a633f8669028a05a47984563878202e407481b9078a1cc4338867d00ae032c061811118a62fbc07580ed028a487404b8c291e9e02fc09385650886132a1e0c2ab1e62052467442898442425a0dcc28918a60f147b48c3d03722f441e08c99028a02e467485651e9d0f0606690ab23690a2661e81b917a202e41e28f69236e08848559097193106e661e80ef0ac602e41e287310512314c0988111055645fc63783c1037207ac8238cec878302e42bc857b078e016c8238ced211e0f349068ce50e820f0439484330886424c5f742898512326479191b301de0f14398811105560adc8bf8c6e9e47051405c80e3006e0f143af812b19d230a41f181f71eca32140fe8c6f02fe33041138c1c851302e401b80ef078a1cc41008289022204ac6748c2907c63d92144c57d0aee423463782b7236506e661e80ef078a1cc4629813102220aac8bf8c6f056e33040dc87fd193106e66298131187a00c4068870f0e4e46140188c53026203443878753006e02e4085867d0cfe15f42bd8049012600b4084813b032a14ec5cf8ce8817300c405c8c85008a42bc85a8c9903c24554629813119ce3c8c0dc870f0e4e0a241b78221215633045e886050bee14840b990a3187a46165ff8beea2ab42d464c83c5215e3da48ca90ab236a05ac61e50ab8aee15f41108229215631ba85ac3c50ebe02e464290af1ed248bc5f7918517a202148aa8c530146088463390b518dd))) (q (q (ReplayFast.packedGroup 6 0x15c0c08c1e80b71a3454586a680af01440c3805102ea048402880370002015c0608007071619f433f85770afa042402d808317fa2f8407680c9018e315c62483e3211a2ac40d98c4520ca311c0c58c4f056e044439b8c14824301440c0800118b1020e0c0805080b700dc2be857b0389014602880cd01063274177808300b600040608eb118b1020e02880cf0106000462b8147019a326c02d8f4e8107030402d877f07c6016c02880cd018600040608be11892020c2228482810704840008ab104c6436c62e8c550092307c1f180c1000e0e2c338867d0aee15e462d84d509562d9c48f8cf11eae07ec3c281431cdd016e028805b0aae033c0008c570ace340202dc00100b6157c2ae8c5e80b701440678cfa80a301440008bc117ae159c5ee405180a22f4c02d8bd923122f5a02dc05117a600045e080c10ce219f4285805b0efe133a02dc6710cfe19dc2bc8669070a0f645eb4051977a001c338867d074e0dec0288bbb01da020c28584ab09aa04fc19283ab177210ec02d43ab8956001c1bd80c11f5e10cc02d43258956142c003837b0ce219f433f866909f2016c4fa850f13e504fe2558bbb01da001c1bd80011782016c21a8bd50aca2f5a041c00117822f6409f854d0002020c5e0413f828e2f5a041c0c103310146000817d1781000600080cb00a246b40628bb90782098c5e28ab117b604845e9859d010601240608bd707c604fa191d1d70e3101460658001078246b45588bdb018a2ee41318bc502422f4c2ce808300922e040284083800e15dc2bc803b0106250a028c00101960f040628bb904c62f148d68ab117b604845e9859d0c0e19fc2bc8bbf00a22f3419189ad061a09945e740838b022f0a028c00101960f040628bb904c62f148d68ab117b604845e9859d000e3cac5e185810aee15e450e400181a600041e080830316331c132836319b90006062800117ea0314000805117e2001c1e08ab117ee15f42bb908d17c6160401b80c10af20f8c19281b317ca16744a3813e864b0f8c1928007018a00040288bf106f60f045588bf70afa15dc8468be3006e0304025813d010207d45f2859d00b21eac887840b08fd01660ce80590eda073a192c0c5000201441e0857d0aee42345f180370bfe181422d832521a203140008bf4864b10cc0628bf1064a0f8c5fa4325818a0f045588bf717ea031400383c100b203040d98be51e8a16743da876d218506ce026813f9eae0bba02dc05700b617ba028c6710cfa04fc1eb8051088206cc267855721dd06ce062800107ae318c5fa412188860142000c17501260f040008f3680a315e42bd920880031d0c024803701263bbc07583c104c62ac42be8577211a014402b805b00b2001c01a86710bfe15b4219844508862ebc0908cf7185e322c6208c79176e0dec0d98265033a305c3758cdf174e1b5436b832502221cbc39a87af0e8e1bec3b183ab0122023c00084a90a3617cc07e83110eb10c9660b857d0aee423463c82b7230e1ff466941218afa0f042bb908d1562024c02480371dde10cc2228443175e19fc33486710cfa13e41318059000e0e2c2ff85bb04ca1bac5d38121064a31c47a2859d0f6a1db40e8412188861114024803701263bbc338867d0aee281428d851113ee2844265812108ea39bc14590a28b7719f433f85ba975f0f0413180070aee15e46448c7719ea34342c0859d14392ac61f2903c8bdf17bc08f47b786f60eaa3a1c093009200dc777867d0cfe046c084874301d6015c08e4743878209940c282630afa15dc84680590e861db43db836318da47c464147b7990247c463546df9f9a04722f7c7410f620eaa1e0c0d101a619f433f8be7187a326c0248093006e3bbc1e0811b02ea16ee0c381088783308c1e0867f0cd219c433e918d09f2327421585572146004428444718196433c83d91c487c30f2c76843a3879a3b42003c007246a001c1f080070aee15f41d181dd1a0e11c40e180110b7614ec2e0c6f91a1516ee7ff81b888e3341c0f58c7487472ac40038f77223e2f4401e85770af633ec68380d30b7617048d591a923160e8c5eb817100f201fc2058c3f0bde4714616872103661edc0c48bf308e2192c1478c9c8b83170467985bb17a2001c7bb8cfb01a6341c6018c130062438461445bb800e15dc8b98ab105ee2ebc5e48bd717a2001c7bb8cfb01a6447c60686df0816462c6378c3f0b764712637c0071eee447c5d78bd715620bdc5e48c0d0dbe102c5e88cfb01a615dc2be807f02e2300c3858f69015608840e18c75045a05dc6654c2ba3f61c2a614c753032a2f425e4c031006600bc5e48bba981b30341728c2a975f30a4003471181de1c42558c007156215dc2bd83a3085e2f5a558cbd11562001c7bb911f0aee341c6378c1319622ebc8b98cf2975f07c45e880cb005e001c02390e10e3600bc38587310aee15f42bd918b074601fc20580a5105e0024110811103862eba2e0c5c1000d31be5e880cb005e2ac400385770af60e8c8b9840b02e230fc04380a50e3631bc8708cf298df07c46584c53840a3cb25e4cbc323522f220d9c04b036530f606880cb178d30360238045190d1b7e36f800697df39244f24ab1826a32c2041c0d301052a4e50b815b152515a62b486f8955f1b3c37c4aad8af22ab455891390b7a2aba5e8cc0d17de001c2b08bd0981b) (ReplayFast.packedGroup 6 0x231413e8583116d0d2e00b83c107620f541a0834b114622ac36a82f70ba5005e1d884a9002a00dc01d803d12ca23bc459820f22c618bc12a895f04fa005c464901d067a254446c858386aa442200bc0150da61bc44b2806f00da01c403982ab05fa0c240e28016876300542c189650d1a01bc036807100e641bc46c878d06aa07144649073053221541d887e32029160e254863b0b3e01c4037860f05560c240d8803b0b060bf419a8df68b0700ec17e85828b3f183c0d88015066a17bc2cf83550e1228ba307c60f0a0e23aa307c60f07aa141c45c460f802a1a34037806d00e201cc28388b90682232c1aa81c505321b741d8885505ee1f8c3538fd50c1d1b5600a835500e201bc0368073038a005434686dd248621543f186a71faa16bc355c2f312a918ee1e084a90a0e238a307c5af05e623922f7c06f007601cc6fd850509c912a625488928b071b3c6fc44a98b06244c1e0890f002a110492784a9114e233445d83552479160e038806f00da01cc0e283c1002a1404254860f249e1aac2f7807100de01b403981c5106a1f943e887e71eea122c00a868d0d6215bc1c9861b252e3f142c1892d104e16bc157863a8d5722f43c688ce8c770bcc461460f878225344638937252e06c4305c441116117be468878d1181167e1a388d4893f010c7d943d79a123a6458743c3a0ee0a8478981db0d4220b21d5c65910250c46232914882c7145c58740418ade209a00dc41123ed00663098310802b01bc036807100e6005444e401780de01cc71e8e3b0a8e139200ac873003241bc037806d002e005400d807100e6058c84f90b11cfe0714270812710ee0f0c442853107560104437431d9ac212ba020c63b007200dc01d803d09120ea469d8dff1b1a396c6d5859f1ace04ac2e283d103d601043a04019902a006444643118a26210a00cd06f10e601bc0368037007a01c403983d711a639fc1ae81c50d3a1544272890b06220f044af801911d20c743138e8124223aec33684311e5e112200cc017002a006400d90191fe224c429888fe86231ad401c803d00e201cc2ec894905e615bc4aa868f0b661a946c98e611b8a3964419849f062220921ebc873223621cc037806d006e006c01e807100e614ec2f787e5108e4ae41eb85d70bb20f0473f81c51d0242c475d893b091620d427588ef07d64b6a1ebc5ef108e4ae440d87f300de01cc29d84e507ae16f46e280371a82021c01c8d9301de00ec701803d1cc201bc036807100e607142a0853f0262471c38d8733022208dc15583091c710f5e01d803d05e6182c30786170b2222ac4a886cf07ad182e01b803b0c160f044a18e0d0b6e18cc107862d25be193a305c07100e625644a8868f202e0c7423288ee8bdf1f8c30085ee8c071afc37c46018d1e16dc35245ef8bde18042d785bd05e6250c1e089588c030d7473f92950d5a0bdc442807100e60bcc74081db0bb20bac1e084c7124d17be038806f00da01cc0e2835d1cfe184c360913d10961c1429f84650bde4a5435682f70c020bcc74081db253217641759211098e189c46f460191f614cc48f45ef80e201cc2d785bd05e6250c18e88e48ba70a641d845bb868a0f5a2b6c831093e1c521d5c06d002a14c405f4289810a030c14491ce863b00ec01e862706390c9682d832f15cd0c762eb8590838b0c94040850b1cfe46bc0e2889d0d6215b42008873063a049c43b85150d2a122443f84fb10d616ec440839307560bcc2f785af10be20fc14c83b11eea223417b88390d550eae4408877003600f41e188851112174c1d545ef8ade1a8417981db0b5e20fc3fd871505220a4c17a835710c916ee43b86490782224c2dd888505e616bc44685eda57e4a522ddc3c11126006c2cb86390786114422e888916c6223218ec50111263c4c44286390d263a4c18e92d910c90c768858357063a40d22b6c86f0a2e13f443f42238526187c111452b8d46046414c852a875716c472e84ab1b51088e1988fee838b088c2858e7f064a02041d5887b038a227428e886f0ada219410c907702ee44ca2b6cf13110a18e434992d91125157e3098f048447142c73f8325010221ec0e2889d0a3a21bc1928081249e21ec2858f130d461adc73f889d10e62214432848b0ae21a4c111885f0526499442983551e010f06342908284470f5419383550782088a254c34d07a911061a783d687570c9404083ab10f50f5608c829914e90eae1d5835706a60c94040850b1cfe0f5428e8865038a21bc3518f13110a1a4c31c887309163f9c44986b704460c9c195885d07af083c31691b884471a4c78085ed10aa0a4414987e310be41441d8888d044622021eac50b1cfe22621d5c3250102142c73f8899064a020443d848706ae0d4c2858e7f0a3a21940e2886f1e26221434983c10756217a1e0c68107620bdc4468f0110aa1f8c959888887570ca454743258a1639fc192889c873f0134024860b0c0209ea192c325073e21e428f8870873f013c025850b0d46135424988710a3a21f2192c04f1d020134024804b0a161924754840107ee180c7b685fb04f609f41a983250d4613545b0900522ce222c447910911050c9643c851b10f9071644e887b0a3621da09fc0dd027d06ce1ea839e827f0f5c221847e808300bc020919c82431a7476a40839caa490471840578c364582028c00100a2)) (q (ReplayFast.packedGroup 6 0x2ef61e78f6e9777129c26d44318bee1814218472d886e3dec39687b69773090c9454bb79c0e078470a4baf827a213a5cac1f125ad2e062458b9496db122c46f4b67945e11942318afe96c3356c21b8e2096bf2d5c21c84351ad12cc668c84371a7922366a484371b1d01c60388d2911192cb66c48d491afe35f409782789637191429983b6961b238c5754ae78c2a1fb43df841520561932350c1190af21a848914ad3841e15dc314860c878319fc1e04ac1879646ea552c1f1006204cc87044558c0a17fc22a4a97886e3dec39683ac951f038c1ee91ca94ef037402481490bbd1c863d2872088ff03a41f2847e94eb03b48c9446985260ca42344a1186aa404a501d1410a2a3a924fbc0db010125564a38955143527d6025804d05d525963f7854092bf01340fc8080874b39147858e4c836706cc94083a492b33a7c94349579d4a2b52401c53b100511e623c84770101255653b8a029003412c4008e9092a308b44a6c58112f125266dd8dc30c96372a4a3c947141e143450049478a2a14444f949439ade478469f493b926e277c50d8513140124de8c085170a2a273a498c55708f9200e401851113a109b61368f970c190c56149832906290c9614983248d4f1eb43f185850d4e06b417b82d4925b18542328654924f122c48fc3931f4e41123fcd1390ff239c2206c63504120a0c1aa832b0db606ac859881708190f0e321821906ae076c83b83c324d6025c13d491380fa407a488c1ff040a0b62487c61508ca40da485c61f1f7e3eaa47fd2c712ad23ee149804091df0d547718e9720f123ae043815091d300bc0668ed091cb033c8e243d78a2e0f5a2f0c3310bc1238e2f385e31581237e46885111ff123664688511261d2356346869314511b7e28888d10dba3c543f4906880170a6416a400983c243b439380b50012002c36f48d381863dac8f048d18a2221648398ad5145d06ae1048635050606ac93348cf87de455c7bc48cd87ca1212109c33d248e084c14d90430c5206fc93b48cb8d66445a464c3dd08fd231e38186c4918b3a8c90d48c38b16373215ec2bd1f1608d2460cc1d056e1d8c39a885c802b00547b9484f802a213a45ec01516bd0a8e00a82a29177005472748b9802a459214fc015053d22de00a8f56916700548bc48b1802a302210fc015043d22be00a8fa0915b00547d148ab802a3e7a453c0151ecd228e00a8f06914300547774499802a12620fbc01503ed226600a8ebe9127005475b402d802a00b2040c0150101223669c82291bf9027604e840891132fec36846ef802a0f8c7a641bd8da606f21f0c04707c118ee35986ee828b051431d470d86621c32169c03305a5203634a880c910b144493a48778c3a21da401c6d31005220e1978ad290bb04ac42e479781de1e5a3dbc3c90f6d0f0e1ab83c2892b077c8f84389892a0e22152c2a525d5045e08c81168cd7046488642d582320b5216dc11905b50b5e08c82d68a5f14bc59642c38cce19a433586650585220608c8fde90ff1a3c80b487b8d5e2cc243bc329247521ce30b9134859b00d4166486f9636001a435c119227d219600a83e704063d9a42fd0c90a7a3daa42ec0ed02210f8606983e09087104427a483fa51a0cb419c896c9073377c1b38e308bc31c0c74a8293220a178418a44698d2a11a2416c2f505da040c929415d802a181c0ae47fd8802486a3f0c3f724351346033804f009601ac332866b09a11d662fa85fb08a91d0e09a86a88e6f36b421b8db08e13019c03281988dd7013c0248de91aa610dc6f246d9906a44ac41f46d7a5723b7c8a046d5889e112c30642d982320b62355c08b018a1cbc39887230e8e1d4484981530a1e065231dd1a5033118be08c8ed28c1f04ec61b90d48c17037424145ef8866200c97d850f141d177e00a90cc8bb312ac3ee45d3805e30aa006c7290f6200322ddc1fd0d0616242ec459f879e00d406981350e1516460a192ae8b072a5c29b456d80f201dc2eb451f8a3e27ca27ac0cb238912a6018802f1a351106348914487ab11947d5850d0fc10c961978209064a3dfc1b28aa48783005433d8f531e3d0ec6019907e8697177c36142af802a012c7b840739f7e49ba038ce1b1a5a08b46fa406f87e23b743ca403d8d2a00f2036c6950a2a457201ec5150db100ee4098edf257100e631a864e806f14443438e8e802f18d47794015806e005400b888d0d1a01bc036807100e6126c42388410fc61b1c0e28b0d1e763f843554037802e223400a80370072296c2d785b705e622b201cc8af006f00dc00b888d00e201cc1a580390c5e18a447489490bb213d42d986aa80730d2c00a86d3002e1afc378820f006e223434686b100de01b4038807323720c9c01c89490bb23e3442086c7038a0bcc79d8954807301bc01c803b007a01c42c8901d0b5e0c2446282fd1b121a9c65a8e351bf20abc2b6434b841e005400b888d00de01b403880730c6a184c1a591b9064e07148f5434b802a005c446807100e618a42ec8b6d002a005c4468a5b0b6e0bcc4a14037911a005c00a803b007a229c4888a5b0b5e16f495d890e802f0ec400b860b0762005c1e080370b7622ac1a583b1115d0d2e00a806f00da01c403981c5157100de00b84a907620d2c01b83d50882228a1eac78d002900de1e08015006e00ec46088a11172083c31782550b76) (ReplayFast.packedGroup 6 0x9148e1885f01d2117419385d70a1612ec13e8563112e28e450c88b712ae0d5484089b28baf01ec1f1917b21e213fc8898245238603a422e894315120c9c2eb4a8984c63bfa4a1c4ff23860fdc03d83271656175e26a86f504fa175c641889719ce22dc6f883671c79091603d83e322f610cc878840b0df22e7c2e88265048a43fc5ef90bb17f1175e26a8c8319ce28e44ab8a188ac7184c361884910961fb438286510a7e18d450d44d58c6a18cc51644a98a42142203dc18300f50cee6c889430ac636ca11bc3cb064502561e58a9680f705dc544818b012a0f9c559922d067604a40a4813d00f608da142ca1702b62c0211bc4a717de12a4232823717ee32bc0218be70952119c141828506e220bc69a407b812a0f9c916807b0bae1a7c09e833b00ea3bac63190bf1dfe189c5e78ce509aa19e41358ebc979f3bac03a8c63012a102c916843302922f3a5f2cc810e461cec5f2811f0e3203cc6bf4bf79b4636ec6968d8719da3892416c08b10592fc606e8c6296a70dec1e483ae929337048e28d3c91cb14f40ca48c38e9e1d4439d8f69118647dc6378d4c9187347438c8d1e895334fc6d98ded1c4a25246e1424d9b06349c6dc8ceb1b3d08de12684a91bda37446c18dd91a4e36e46cf88e503da010c38d8bbd0e66378c11b88c2812b025454483e300ea1214212840b09ca04f40a481291dd610cc8ec8ab321de2d4c5e7cc8b17e12d4e205905d094e33942218b531142325495b4b539c5636dc6f98d9901a22fda04ac1831512025425e8b5318b62fbc29e8e25179e39e204ac18b151231940bb8183012932d680d8a3499371c640068740979f192c1b48bcf05c6395a637c74f0ea21cec7b490cb023d252607991930e7a3da414191b6812b316c2538949012a31bc09680f3023e1cf47b48cb5236d0256637812d012a03cc64d811e99db025438c8c9b88ca326a675c7191ec64712674c0f32325339e7c98a3899cb111464b485f827a2e7a401c087217917be2f792fb1006277a416c0d310bd1a06340882c99bf1acc976440d8c2a103266ec6132075147e28e851e9637077c86143ff87fe2c6a66dc1df243d057633f815c87130ffc1c4419f8cc2067a59dc5971675106e30d841a8ba7032c2e94b638c662d8a45ec69f1179330639d8718996b0a0c7124c9f8c0a17fc64f8c70995f0dc46d24c9f897e116a64ec48b1f51326e7b184f499330f7c8fe4c958cca4a6a645cc951915325e06e8e8a97ef1c64018873d0e823da4142828306e241345fb4c95a2d60dc485d8d349917355485d8d2696a739dc73e8e288b1b04c42c64b15962a2d4a2fec5f50bfa09ca644c28d051602025afc0d3018a35aa04fc403013d2d767ed8e8496a72d4c58c4b5796be2d745ab459583761652643c17717a1091e1238814990b03340678e24958310d45604c838c26482c3444c81826204b46be4c7d8a9e136a63cc0c50196346215fc2bf06a12fd65fa8e2a98e70d9c70a4c718cd219fc33e88ac98df36dc6d1864b1b652fd6702859d1c412f465e88bf498db41f41a84c659a5a351c3258d3e98c70f8c2424c5b9d6a374262bc28312e5002609780089513156455741098cfe19f408449d397e62a2423089d298ab0f7c93e42478ab2136a11cc247047131066238c40981317dc303825897c717dc30382568bf717ec8124b158b7a16dc58a424d97c6302211ec23d049931263089115228909d6323827497ab33f4639895117a92d9e5b38a16988f311c71983631c5930f63d087b6975b08941444b9ba53a2eb45cd471182621c42616c62524b506a68ba81a918592f9e5f38c3c988f0d9c1b68e3e981330246bc812f1b012a265f989be83e707cc2318a88988337846eb835f1bb52f9e0688be6987b2f9c06a80cd1a492f1e8328fe912f12c160038251178e325464f895118c922864508a210b6e2872450c5bd1609042608488a0985f175c2e781ff25612f8e0988be2985b15f43414c2b86ba0baa614c04d03ea0202611c0d90ec9307e3398eac983b119423188da982f033c0618d6e8cab195447bc8f7142d2a1e0698a86981304cc098812b1b39253e6538ca30d0505a669f81691add028e4a780a3010a35924fbc04913ed2ff66dd8d2d1086387a5fdd1a10165167e0f8859e8b1b16344694bf79a660e8c6984bf59ba2386c1b68e1497e3356c85d8d2c97cf2f9c06580d31a552f9e69080cf1b9d2cb65968bf117cd2fce2328463136d2fc606780c91a292f9e69280c31aa12cb606580d3018a345a446c88d16592f966cd8db31a9a3dec6d74be3826a04b46bd4afd8092035c0404a87818a35ba47bc5b711ed19565b385bd15f9194e1ee8a868bb719542ed865297c3184c7744a8781c62a1a5e8c27d17a12f4e32192c697a33e741b7836b1bb12f3e71b83711bd92f262eb8ac701012f161b78e4a977f01345df494d845225325dfc29f005a069c16d4a87a34247e2379cd2f051235721d1c047074519be07184848bf31cec8f784dc899f14ec35b86b9099e1bcc5df44cf8cde133c2fc8d108c13051c8e445f98d7614ec5e244cf899e19bc94744cf82fa17e40c0853b099e3d3c54345f983020c9c30485f90a7642a412b86bd0d6e20fa543c3270c1217e412b867b05ae2a1a337c53b0d721adc37944cf8cf219bc09c8147099d2f1635c8954977f340c630853d1a21))))) (q (q (q (ReplayFast.packedGroup 6 0x342c13b818104ae1be42e182d7038e1754582894d06d632c22eac5770af23ed44ea85d48b8719fc2e1814514ae0b6a13bc86f17da2934437822b0b8609dc33f801114ae0b6c28391a52346121213bc86f149a004468585c30a0e08ac2ff8a570c0e2f1c8c890a304ed170e00885c2949b342c47dc22b0df121be1158aaf1a15157604388fa845708ac2ab855d1a1508ae5268431187a156400385770af208ac8298d131a022f744378411162d08ae5268c3d0ab2156c115917d0af215dc5f54a4d830e30f42ac818b189e15dc2be908d0cfe0b6c2678a4c989f30f42ac818b0ab608aa610c67f1841312e8d48bec978f17dc3038257000e0e2c2bb8b05178e0dbc5ec4c4995123cca5edcbdb19f931161b18ce08b8719fc2bb857d0b860b6c8cd4c3d8a0a4b9c68548ad8ce219f433f86770cd20b8c13288ac98430b645264beb8b9e0b1616289d2979b295c16b47c5800e0e2c6278cc7179a400c5f587c5199d2f662188007071615dc2bc9003180a334c58bcb15162d25464a88cce9787094c5e14951800e15dc6868bd912a231da606c4310a1130160038c6b0b02334a5c1cb8318a2312c1af8c4e980700545254bf798122fce003857719ae344c5ee895118f52f3e66b8c19056e31ea5e1ca4b19ad26465828a4b129908ae5e78c5e844f089c1158bc28353001c1c586710cfa19dc2bb857d0cd226440d44be7826204d460249d38c0e17dc12a8007071615dc4e94bdb88222f6a5f2cb05129a0dbc5cd4be192a231d25cdcc09000e15dc5cd42c5800e0e2c338867d0cee15dc33481fd058a06a24a6c0070aee2f34635894d19a52f3e651836f19ad28560008c0d142a20bc5eb4ba1800e0e2c30285f71741295e003838b0bee15f40fe9038858f0b1c00f4a15942a001a525d08914ae292a5dbc6710cee013413182e518e12e8e6018c5897431b3c2544b9b988a313c5e0895118b92e2602280431841231632488c495a701ac032848493a741d47ae897889871a8c44684c31d91057e0af89d28f8f2b4c5db446f87960eb43e3846e96b310ac8c14a15879233ca4e9c9d314292ba6346912f0d512b0e0f283a2949b2ba47ac8aac8e5b1cb47124a4595c21474561472d9c42356c70f872d1b75290e5268a450a22290a596c6cf1ba51e6e0d8861d0469101e34682fd05260d54203879a93eb01a4033830913e90d161a28b2c92cb201c4b24b3da26e39ca591c68d007525665ac8b2312b22e8a596cb65043a228a422c6950a362112595c859161d2c662de8c48961b2e6c5d041b3a50606ca08dce81023641b2259ce8113590e0e148877a813b0e0c04e411b823612ca063c5b717c10026063800896032e2450b4ad383c607b47024a9798f2030c6aa4431800e0e2c2184a8d83fa0702544c67f18ce0b6a3c5c78b14f30cb419b898482bf2fcc0af4a03865646d24abc3dd24f9041e0fb810692930a6416b4943a3b6009c8f448cd81d2233247dc0ef24064ad244dc89b1c360d8c70e48f781de480c8af48818b7a22022cac6290b29230e3248ad2911b046489147f98c661fe215fc621057d211631a8a728d6b1ad447d482988ca280a40fc9b50656260a401c355135d1fbe1b68363007f00fc35443338c2618d4199478b93660ca44cd474b8c420cca373cf2510a61c0c41446e187e213cc918468787e213cc370465581ba11f22ebc1b915d11636003838b18f632347ac90751829158e5468b188a4314442458b0c899f052479844c9800e0f441e48cf689772cf47dd85e710a63c52239c049009e114a22fc48b10890d2e23983550a221b7c343885309d61c0c1a5444f8d8a210478b86c7103d112e40387ee857f18644bc42698a2228220afc9c508be276203dc15f00f6004415f407b82be18142fb807b000e0e2c29085770af209a437c8ae91966195468042698aee15e437a8d01049a2ba203dc07b02be0f8c338867d22f609a42998a79238619dc0bb81890316099464f4269864e01ec0af826907c643c419dc5070de909a61f1917b21e22ac422e85770af209f46598507174e18d46898c831735026604c825e82bf057c03d834f10bd09168fb90c123c1057e03d824504d2057c19d84bb089e112c13184bd057e08e433d82f4857f217c03d424582be0cec29684b9048a0afa19dc17702be091403d8e930a12217c5f784cf21fd09a603d815f048a09a425c852d04ca0afe3f0850884d309140af807b0c920994264878b0a11093647b84651629057e37c82bf049a0914273807b04d2129c4e98ded02be12f46d9812d02ee062c6e188031a7d057e03d826913a637b424984e702be099c79b8c551cbe35bc73b84a702ee06246e18d910116429c0778db302a612fc3a58e6716ae30f215fc24d0a1109a60a38f4e849b1be40c5818902ee01ec0c1840b048a129c13486b90d363c9c83e8647096a12f425c86e704ca2cb42b1833b049a08845f28c8118da1cbc15581190bae1a0c15f888c84d313fc03d858d01b609a404c85390bde34447af885e8b1b13fc0c4818b0306091429c85ef1be239dc6ba8d450b1a365a42fc5d100ea3d042724563965a09346408be511861c5c0ca85631291175e7e392b51b35158e0b480ab0796118c68e8d1f19363462133c4932299091603d83e322f643c41fb82450ac6139212ec25d04ce18322b1cb650ba1091603d83e322f6) (q (ReplayFast.packedGroup 6 0x411c423d800208f2136c00104d9157e000860e8abb000436a452b800216ea27cc0010a55026e000809a87f700041fd44cf800243fa21fc001087d097e000825e820b000408244cb8002478a262c00109891326000886a81f7000407d44a980023b3a240c0010c1911560008682886318e496c441f8a3a12047c34407946a101c4ee87e90a3a2caa203c9ef261a27721d4cedf15a90e1655087d6869728bc5bf89fa835706ac51942ef880232f216cc9ff0a362832168c3c3140d0b165058b23141d026600080db013109de1aa89a684c30bcc4d64255838e08ae7418a36844f157c8bb8a28838f28dc4e58a390bda28020dcc68d0d2a27f20d5c9cb08c2277a0d4c329080d067e0508a9682f7030c942415d865a0b420adc32d0695050619581aa822b19cc34040b98aae02e2084c5652225014620f8956802b3b947aa88128023196c0cf4007800e2baa007c0311779001e2f288e280030004033806b04561394000800f00d215f42bb80150022070c033806500d6342c367850717f6341c003857719962f845eb4015800208ac033806b09ca2932000c5770bee15e4334822b0212000400a8187031205f402880110da2141c63385cf17360bbc0088951000e15dc5ec81150a7a2f5208ac00703722f6c1424051800208ac02880b90b810146000818700a10056000817d1de2000400a81891896181c2fb82570aee2f92028c67f0cd219f40848671000205c427c822b181900560c38001845600040288015002243a200ac051000208ac08a814103060054854878502ba15a40d44141822a01440008109045619c433e867f0cd22ac4218816b09f21422028c001045619fc2bb857900a20504008818102b6071c58282db129a089c4bc850702f61c7c5248a47147a257451f417b8022170a0adc22b0baa00020a0c0510c0e19fc2bb85f7022a095c77881c7160a0b6c601894c822b0604000405183060006084822b0bee19a408a814102b6014400080110da2319c54482550e3e0054084822b000e0e2c177898502f62e0c132896b06561f1212ac0111512319c2bb857904ee133c6828b01169a2a4a0d4c4310ac500061158109022a0504028857d0af6063445986f902b605742ff86710dca056c00380351a1e317c60c8d1317ba2554000813107a2129c5fb90ad18ce0aac11090d90e7a3f3c53a8c8d05ca30c20aec78517ed01461158109022a05040ad8007071619c42ff86050cfa19fc2bb8f2b03520b648a680510d9e1b946878ba720ea3d6454f85111531014630281090cfa453408a8f2b0cfe06a416c8051045605040ad835102ba098412a82ef17410956003803518be344c646858d00022f9c1e8875f1f9d06a60288115028205dc4568bb7116d056e003838b0ce217fc302867d0af2414c558903d1a0a10c41ed8a1702b62d2414284cb08a22eac59f83a91649014608a8f2b045601440d482ef184106a611580110c0a042433e914d000e0e2c2fb84a880a3004411081151e560504084822b0ce2181433e867f0cee15e433481a9229a05dc1a48bb7099e4ba48d18c27174601445098b890a120e1420584c9105e28545e041a98692466a0a0c115031605042bb857d211a3bc433f82db03521c7c5568cd30b6a31720d4c5770afa423433f82db1e65050633f86690cfa0424338817509f208ac08a85770afa42340c5860700221ffc2844115822a04241158e7f0ded0456084822b022a05040d488fb038e2f8c071842b18c6342a0d4c6690ce219f433f9047129e335c1b58cb6828305040c582c522f905061158109022a181433e867f208e3a2448881ff229a062c30385f704aa17fc33886e51a1e3d647ae8a42822b175c6878d010a7a317a084c22b021204540a0817d0306060417790a90f0a30245588bf282830504084811504560bbc0d4818917650bbe37c80110a0e3d0a0d4c14102121e1461041418212045413b8109022a06a45264115822a060c0c0817d021208ac8548785181243a208ac10910de157408a85f70cd21b44280822b17061b8c29c82650a6e115426382ee822b21bc0088109040226440c3817102823cc408a925f115526462ae886f021200446244563800e0e2c33f857705aa30245258c052006158c65548fb9a26001c1c5867f0aee15e483a82db179e2aa2437c22b0212157400a8ef10df215dc2bc8cd718be344c5868d0b188a0cb48c4826119f226b22aec1090456157400886cf10be342a2aec109045615740c48f2b0df230822aec177031604240c4822b0ce219fc5db886f055622b42ae91df05e91576003838b0c0a17dc0bb818b03122e8c25484e717ae304c2ae8c3e916f08042ff860724c121be5db86710cfe19dc9748ff718e109de0089096835303a41f188b6821304240be81a917da04240d481871de2181c2fb82570aee46a45f241a9831204261158277204604240088277045619fc2bb857d035240a40e182db25e62fb20d4c10904ee08ac367834d25e645f2084c1090352005430385f70302095c33f85770af2173c0e382db1321071e33f85770afa2f340e3410991f606a45f6886f0352005413b822b13a6295c5f180ad02ea477c08449d38bee19fc16d8607178521be0d482770aee15e41f38fd717d906a6437822b04ee23ec0c589d3205206a2437c22b20b209de11586070cfe15dc2fb857d10de) (ReplayFast.packedGroup 6 0x2e471340059c4e08140578d87006203bc86781570e5e1cd43a380051c521aac29e8d5b1c4a012406e83e30c16110c71090ef1a5a021c23881530816143403b8c0b010204f46d14005831e361c07790cf0e5e1c8c39d87470e6a00c4713817f1c4a17dc1618005010e022c6968d5b01ae0124303818b0e22226c5e881dd029209bc04083e71c550b0e10280af02a6139c2ec8d5b0a6a113471083e107ca368c2c182e3058517de71384a7097a302c6d145d99c4e02bc7bd80b71c4210cc907417f9c4e02bc1f1810b02fe356a263c18f17a112160bb8dba8873250c6ad43e5825a42521dfc3e307be0f643964077808e077403b807f015e3b441e584851c490c369578e1e82cb011c01a83c923c9042e222860a816b02d46d180f301da05946dd40b5816a05ac6dd40b5827202bc61180b50eca01e48888e25061a05f46c380c11ab6424c393873302161932186cd5b086610e45b08e2923fe131c1df40b5815e308c6ad8e1d02fa361c09c80af0332030406f8d2d010a05ac6dd80ef0c9a0c340a8874d0e5202d210fc3e512bd02be05786691ba104de0f883a282171e5c1718e14815f14ec10280af1b7605d4696860f015e36ec27e85d91b4641bc92440af831e17646d180af027a059a057c2050a76042c0aa8d2d043e356c85b84332446140c27e8505030e361c09b80af01de062c70d818f0bb2368c0b385470aae389464c80d31c3e45a40ca8157079e0acc15b874f0eae38546fa87af071a07f457e8baf07ce38841728bf50759087e102853b0216055469681871b0e03bc0c58e1b0bb2368c062808b22d20654159874f1c2a1d1c0a8830d05c6387209bcd2d12e625dc4c0896f21463de480c8d5b109219f43df92c28217052c28285d91b46012c110810b1b0e18bc0c480f9026e49347698e1b1d960a6410f883e8217140c11085f7040a141429d810b22d117de06580c51a5a428c6ad410b81de08840ca874f0e8e042c696818b2146386c6ad832f0bed042e0ca874f0e8e03bc155810b0442052c0c780a1010e06340a8830b06a119f6098882c8bb319a42ec8e250cef155c0b345d98cee061c69686770cd23744069812d0a7606543a88f690cfe471c0528e1f0816473471086811c52176433e46818a8e389a33fc0870cfb05c46dd46778cd23744069812d0a76361c339c1950e9e1cec2e2467182ea36ea334c55b1c4d19360c18e1a82cb05946c3460f91a6356a2fcc5f90e9d18360a48547245909be0f2826f1c09181e1e583cf1c4e388470f844d09723fca161c26f0f8d08166538135025a04c47138e151b46361c07c924d05ce0b7c16184b708a905a610288928147305c0b48c17014518166ea8d230822375a154c7371a95056615481591fa517561a985d48c0301ac90b45ff895636d22fbc08b02a117b650188ea8bcb16dc2d88af086eb1d0c18083748bbb0f8c85042318c423ef43bc823089db012c7c841a78422069c8728bbe8633103418c44b5896a091a233c35d21f9110670d925f224a358c1228d38822326e44e38505050a14042e989bb0222143422041119376141414285010ba60444220d1071615044634884890bca1f643ed87c907fa1f3c3f9883109da13ac8438fb70a8214fc74384410e860fcc077811108ce17722f2c5e50fe220cc2f645e58d22409c359848907fa1f3c2f284eb0a360a4c2f588248bdb14fc233854103221a448138a5d0d66122474386010a3635843e6845f1e2e17ac1f984ed0e2a03cc00845e589120ff43e784ed09d6421c04880f3258a17122edc3470baf3df475745d38a0a26fc4dd85150a761b4c37b84db1cf6140429b43198c6a185c195820902820a0c18c887306e619441bb81e907a604d42e945d582962db22e1c5af0b6e09822e0c68d260916ee24585b58a22259228dc50d0922409c6b084a286971cac8f042c58c6e203a0e3c33909360a0c787400d819210dc00641b9902a140c27e851b0d7e071c0dc834b0b6a4024162451b8d7e41bc0e3834b0c6a184c2dd89a70a36269212ad1bd1c8d071e51981c7259209521a5c34b141116d654189b9002a278a2bbc66d05d9147e8ea857723aa147c28d89ce876f228c1db802c8b1b0a0c10485db046216bc92e45698da62dc20b3c167257a20540b3c50509fa059c506816709fa28242b4816709fa41bc95c88410d8e269c1aa9177141515a60b3822789fa283a04fc0ad017a027a0b3d2a302cd07663209007228e0ef40ec84971145059e27e85030a0a41bc2b48227139227bc51889b3108a10344ff89810d46101c51a852702ce1e342b58a23133611dc896901c8afb15f441a4227844e26e458389c5133e26ec3098e6d065a0d547c189b71e26270a113c61f0b6a3bdc5838227135e27644fd832d06aa3e0c59442278b6a3de442490190a1615ac22e88410d8e1fb4583861f1dee18d432685af044e16322ddc1b91715089e1798355044d16d630f8ef7134627ac4e68635002a4b645418f130d2627a22c6c9a514b22d8c4d84569a0de140c2828a39139627c430f89b514662e1480c88490a161fb42b5845d0ad20bcc2d781c720163c4c4ef457d8fd2216456a416787de0e4c2de86d902ce142c7fd457b9f3612022bcd121083115de28f89d08ad3272c51b8b631459130e06e8fae8003000426145638002223212ec00104b9040600081008473))) (q (q (ReplayFast.packedGroup 6 0x8166b090268387046414f8454838301240278473163e2b4a0cfc61f0c7a145c7bc88490f7e1f0c7508289087906161aa88d882ff122c1f78fe282df1e3c42b8b0282af14443f38857075613aa097c29b06823d6a066c1ed03e2193a05bc63506aa0c6477940b58d463d1c0ed8e810c86085c10d83bb117a0a8c092906c8157131478440a387b2151c79a401f803e358c0668d5f01460b1c6a440a3809635340668d5f00ce01a46b0803385560c2200fc01f1aaa01ac8ec8d72803f013c6b4804d1ab2012c6a6802100d204b4051801f1aae07047c782210afe00cc68c8c79015635941bd80b503ca078487a8d77000a102c2088d6f119a155c6b940b5809e35a46b283c90442012c6a6812d00ce01ac8b8882f082235bc86e8d728157013c6b4804d1ab245c42c58d7703ca0f34417840b0c0100ce051801f1aae01a401081c104860dbc002401f8146012c6a6812d009e35a40268d5900ce01a401981df0156359405b801f1a92230405a82210e6a194c1f08d6e816f01346ac80a30096353468c822d11820812055c04d1ab2077c019804b1a9a04b40278d6922e20f240558d1918f208b438588c11ed235248db81711a9d02ae0558d490146007a055c04d1ab2077c019804b1a9a04b40278d6900ce0194034806b118202d4110873517f60f842158d6e814701346ac804b1a9a019c032806900d602ac6a480a318f203445438005016e355c460822108562fea05bc01d08562ee2051c2ab009635340558d4910ba1cd43d4871d0e6200c40968327019a357c0278d69009a35640338065004601a40359171158635dc0978d570582055c385909d1aca0dec051857f20860e5c05b840b1ade2fec2088d18814701346ac81e1000a008403481c3211a088468c92290145055e0278d6900460f24123412f8556012c6a680ab1a92217439a8763006204b40278d69009a3564033806922e2077c0ce9143036e0f847688d190afe35bc1e484271ac902ae155804b1a9a04b40668d5f009e35a40268d59004601ac1658d57025e061c68c822d22860b4c3b083c90e3635948ee80aa825f061c63c40cd8096353411180cd025e3f1c6a4412f830a34640178223009e35a4011817d1aaa067c09783cd079235dc6b2909d0742355c2bf817e825f088c026804b1ab23534097815701e60db46a7816f1ac506160bc818505623552066c02100d20aac1378d570382033412582431ac60dac00240cd80d20aac010826f1aae0704111804d009635640f18d4d025e013c6b491711a3200bc15b8d490e320acc3a08d630482001406688e907460f246bb92191ac90ade155801e85630db46b1426f856a0ac46a481891ac5091e84e8d64844735cc2538aa6840b007c6a4417f809a35640ce804b1a9a05fc6a4801f055630543ae87671f9505fe15a8fc682af078c24f40b79ae605242ab922c816b0adc42e40af8596422a03bc0451f91001671380051ba2051c0579111000a37440c08d2d02d636ec0be8d870306386c03b8e150f2e1cd438e872f0e8e02d464285ec812f037c3bf4077800a37440a380af233e3ac2002c09700ee38940ab8d2d019600146dd8205015e05c46c3817f1b4602dc27b8e290a7a065444d816109fe14043a88353135226fc50c87310446217205bc0771c4a02bc05b810b8a7a2fba05bc0af1c5202dc0858bee816f01dc71280b71c4e183471583d302fe368c0028dbb02e2361c04b81571a5a032c0178205015e14dc29c84a7097210cc38c8e2119361d046ad83a304de226a085c17f1b46389c0028dbb02e2361c04b8e1b00ee38940ab8d2d040a0b0c2328247094e042a161c0b71c4e38a43068e2b02fe368c0028dbb02e2361c04b8e1b194a32844f58a09091641243f282c3094e12e47e38e210b4e0ab45138599104d0b0e71380af09b502de0c7809717a101de03b817f1b4501de03b8e27000a36ec0b88d8707c6055c69680cb040a063c05780971c362f440a485f9032a02dc714810b094e12ac2898e21217610e2085c0ed023e3f1c39e8335201d02de71383e3015e01dc0ab8d2d021609146ad4097800a121203bce27000a36ec0b88d8707c6055c69680cb005e08140c7840b016e356c024809701ba48748ed8e291c4205fc6d180ed0956464c3a080770102052464340b782ae34b40028dbb1c4e02bc05b8da321a6111c07f813d21ae38a42538e21087646fc39387a10f6e0c3205bc1571a5a02142058e27000a36ec0b88d870196081405780ed0586129c08f87410e5202dc219807512610b0e1f1818f09c6321a0abc671000b052c7138205015e00140ab814902fe368c07984db09ca4abc60784a707c6387c71083bf023e38941bd90b70e8210cc3d891c082af00140c584c6800b05fc6d180051a5a055c0a58e27015e0b0c5fe91c51c4a102c03a8c6285871c6c39f83e482ff389c09e80af17de13948ef83e321c500166968e27015e00143188da2800b389c1ef838b000a08140578ab309b613946c384a7029231cc0798087023e42f47e3873d09163da43a484a1236e05445c687cc82af389c0578156800b389c057800502af034c0658e251a5a0f8c87741538286493407c8ed31d9612dc2b14005800a389c05781531c4a279429e8e2902e6368c07981871a5a062470d81570822164470f415789ea26e438b85070e8e27bc19688ea82a7) (ReplayFast.packedGroup 6 0x5462941c1802a0f020d0c0150ddd05fe00a886482bb00542ef40b3802a2ffa046c0151175020600a88b880d700544594069802a22c2033c015115d019600a88a6809f0054451404d802a1262025c0151d8900b600a802c80930054040402383221502010c61110a1007e225853e802b007c43c8021002a152400a80230041007e0278021003e141444b8875160e21f2010c021002a141c5694021912e008400f89f506a6012c19688610092223a025c02113ea0d5c434404985261a3422c4021912e007c01080490d1a1a5446b8a17124a056c27c893880930a64032804d00960bc417b8049003e223c54586a880cb012400f801508ba1a8c43c8bef0a2a3a9436e4049803e0ac4010d041002a00842a480210a16052c00f86d3009a012443e821b110e3cec42987f707fa225c27783ef0a0e21b2024c50b0296007c0b0886902ba140444b4021803e0194026804900d200841a9835510d209c4944828e8043008443e804f802a13f427f8ad28043052c00f802117de2db443a4021802a008443c80238aae13b2010c01f101a18d4445401f8042154400f86f70041007e0108015003e155473f401f802a0194035848303821914371801e80432054121401f809a0124034827104f6083c936401d8c3605fa00ac2a30486013c02480150fc221c400a8223111602cc00e8021016201242058245003d0086309806500d20a3c169800505063bdc454401d802a088c445806500d20074058828f000a0a0c28388b4803b012402780150fc2102c111801f0a0e0c3200ac0150446222c00e80210342008c033808d11e218b40e24023809e01243ac8473056e142c1a98ad510ae1fb40e286150045071647885d3069e0b02011c27d0c6a013c0268651007216bc2d58897004609320d0c01d01660054111888b0c26068403384730c920adc285835320c209ba033c06711b50686059888b1cda02344704021803a02cc445804d009209c475c83530042184c78283188043088c00e820f009a01245c885f50042013c46288f1011a2412010c02100d20d3c4448252816713fc43680150446222c02780490816007404687fd00cf185431a806700ca013c026806900d623e42328e0f1cce02cc13e8651102e1b1c0e28e811e7623f2059c635009a012475c827111fa0d4c780859d1dcd0236205801d0442088c44586150092007c0278b5705520fb4230850b19fe02340598f1c811b18d43588819102e2044363808d03422b5479d81d306aa1dac10640b38446013c0248b570a16222c23082a90566102c00e82210c2a005400f804d04fa0a1c13883530e122b546f38857051204b41b787ed058e3934805824b0b72380200ec2231116012400f8065009e013400e8069051e02cc0028283118a229414482c6802b088c151850311160b0c27e8015009e01244798919127e4064285845316ae242200ac4fd0d7e013c026801506322f4c2d5869f0b5e296c135401589fa1a4c43e86131dee0a7c00a900911b90a7e02780490a160a7a18cc04f0092239c49780151df2142c22988fc8587222c18c850509fa25a44788917127a0dac13e82c286d7013c02680491d7223144ad89050d26107a161c04f00920b0c4828b571e3a142c40b86c71e763a044ad42c388e60b0c15b850b127a0d4c2be89168633222c0328069051e0014141850511690c364828245848a0b1a169c065009e0124034828f000a0a0c3f088a4858f013c0248b311a7d0b0e29184728583134436842b7809e01241cf921a8567012400f804f009646646d742b186aa21a2154c049003e013c0268e0b086e383a151c223102909be49c88ed1dca3cec36e868b11fd09ae4b38915124a2c1c49c4023954600840118eaf0d0a0d3c28392688447088c301888f112e09ac28081bd10e909ae11186f6848f205c78842238a96088a120c6db102e005a111c223257a01240278453048221c2111c2a30562091c1118519094e019c027804900d613746b84223848e019c035822304d624aa111c247054609bc111891a84df09bc123c24705620aa415182b3056e156427642b792563be428189ba8567091c15882a90aa22c1c43a42a9854625a428e891709160adc159853b0092013c025851d05520fc425384ed0ace259c3758b0f16be1f7427942b792d2088c4a042b380ce013c024806b09c235c2158c87505460ac429d806700d609ac15985170a2624aa159c06b00ce14ec26e804f009235c2158ce4909fa21f2151c049009e0a7e229887084df019c035826b89ca13b2123c5051f0a0124027845300ce0194025806900d6090448488f912022b1c5e488fd120616dc123894b099a23d42ff8e6a848f0124027845312022b1c47e806900d6013459d85071839090e033806500d201ac44e42418dee2fbc120806700d6013c02484e51ae10906033806500d201ac5e485130a1e090c1238241124a14bc49c4247924614bc499424188c616dc1204243958e2484297892e8483013c0248e65087635b2111c04f00ce01ac27280490a2e35c210dc5391dfe14da10bc16b0a5107e631b8f2083b3143c74d41d783b229a482e922d092e3bfc34f8641258e07e422881d7114507e633c905d1dfe1904949891307ee189c22d826b0901076682e83e71dfe07e434f8641258e136423c8b4f0101048e82e8eff03f213b4091847903b1)) (q (ReplayFast.packedGroup 6 0x276346898b12e606c458c408d810609a45b740838a222fba033c501134d015e23292a8809f26c440a85690df2140440a81bd1345012e1aa89b0803b3c4c4aa4015802a18b400e85050dee2a8a00ac69d0c8e0d3c02b86b7003a141c31680150702173c10785630a0a14042408387009e020c0d3849d005219ac264804b05c248ac760855d1cfd013e2b1820f09020e1c1c08cad022e11ec0278409015a095c73f81d3096a13041f4404f8ac6083c2bd4015803a1adc2b1834f022e0a6402b81850c5a019c04685cf0a0e1414027847b0422005455192ad013a228473a409d8dc630dc17a408d823240bc0df926304060942027c01d0422019c1a785050d6e2d94025c1190bf6012c0274083842a020a00ac62d003a14145f785011546141c0c286b708ca26e40888015042a023432280838806120200ac9b908ba0052033c01d042218b42828bef0a022a8c28381850d6e02b4041845d08ca26e4088801580ce00541ff808d837a2d9a041c34f00ae061400e8083037e173c11f922b0c5a060435b808d0c8e09d4139826d11422f146f5408d8b9e191c13a827304da22847114083803a061c1a7829905b5015e1a7801d0a0e1a6431f81db0b5216b48e683db203a48fc91384df25e9012e33590a901f50076927834f003a012c28089e300ae3abc03cc1bd1415015e00e850113c6141c025850517de06140288b0916e6185423283930ff2191c5bc904f07d64b2402b40518a02441a025c01d040e1404025824516e9012e0c2850113c6141c585925516f900760c2824b003a01442738245069e3abc0de804a80a3081c02880790a0e272a03cc01d00f2139c88340798446014600e824b0a76081c0c2834f00a21bdc03c8a9516a2090c17e85bd010501e61ea84650c2a21fc92a8a5d173a2dac7898b3480a3092c0c2801d09ce441c025c08d1029007600e8a21009616bc125853b030a0d3c28382451f62191c827927d00a201e403e91a3138e1194137404b84d60074125818508160fbc30a8465049a094c40c88210f761c1420c841501420e2c510834f0c5a4154146828b049614ec27386b70d0a09140dd8fb10c8e233482782710d32172c13d80fb009e012c04e8e8080970634025825881f703ec082818c84f7063c2a242718a763ec44668245069e1a141468c2f00fa468c137c19904b30d7462042538496061430a824d08ca0fbc00e820f069e18b481d892d121e09f482a80a108321ee478b8fab04a609142338a2884a70b745998b991dfe2da200ec24b040e06141a7862d0d6e15fc308801d049a06b416e85850ff61eb478b881b2076094c4938fab121e2c9c5aa8eff1685094e0c286110d6e18b41a782070496007412681ad0b0a1eb440d87fb1e2e15fc1298f19138d094e0c2903b05ba09f432785e70c6620142838aff163a3bfc4dd424d841e06141a7862d0ffe096412980a104fa271c1f784650af224b200ec6110afe083c2d785b1049a06b412c825304de028413e83ef08ca10643dc87c11e2e20847d58f1d003a2d6c5558b43164e1a641de8ff4803b119400e424d8b6216bc308857f049a249c1798b151e32133c13e8b390f2a2c840fc426f841e1ffc1798b1c849b16bc1798aaa849714145f74207849626c412589990a02061431a834f0c5a0a4c2828bef049a144413583ef0c2a11940ab87bf0fda106478880a104fa095c10388cb0cba195c003426b8a0e271a126c9e3030a2fbc369834f0652091437b8b730a0e271c23283930749092e0c286d3069e18b4122824b049a1e344d5424d8c5a0d3c0c2824b0da609144c9424b849626141aa820f20bd092e2de86110d1a18d417e820f2232440c79f4245869e175a0c2c505030a2fba080c2990232493408082e705ad090e84d8ace834f0d3c31686b70482125c0d38066807f1a3401f42418d46158a0c2c1850a0228220c2c34f09ce27ac51781850a0e1a744e28adf037a2764757883d143e142c7ee41858a0e27ac12089c5135e06145194241945e27ac273853b0482052c1219070848327ac29d824109ce090e0de86f6848327ac120834f0a0e3abc426835b12b1090629d86d30dee21342ea9070811b02344c542238a0e26e2106c58f13cd075e31a824083870fbc2328ae682b3145494a90911e75048e1de852702b2048c26641598a4e026a063c633065a031a04dc3bd03ad02662b0855902cd023629d86f713da0aac17e808d12e6163c14189e70d0a02644b9828313da1adc29d869d0386136c8938e1313d217440ed835d02020baa04cc6250d0a14ec97991a3234a3ccc60882af009636142098da0811b14ec37b898b13da0bf4323820f209e02348d191a503860d7473f8c35089209ec74081cb1fca27a2046c53b0dee191c827834f0c5a08844f682fd0d6e02344d1832901360fdc0588f1901321bca04dc53b1372119456d408d8c8e413c1a7862d0d6e2ea41ad808d0a02056404d820d13720dfc0ba816b08f6057c6238604838739fc29989cd0386118c4f541c38a1627b47948533139a262c17e81c3104220ec4f586371f864acc77089e713d225cc342834f0a0e418c4dc86e30c2a02d20e1c98b0d3614ec4f7833713da0bf497789e30d8a0d74423884123861ba43f18f17139a142c74d86590d51005600a81c2816b005405a421b802a0eda106c0150689074e00a8c88838b) (ReplayFast.packedGroup 6 0x254073876914da1d7c63481b50452017a004c14300d2324c0048be914ee0192004c14300d2324c1f38045184a0164059895f1952002463f40598aea15c40718bcb00b231fc1a581ce80b316942b6401b8f561e8c3b6872300360f1c03083cf07a233246628cd10182301c02c80dd01c62fa48f08bca80b315d42b8814312be041a00dc08b189a1e8c39d8045184a0394603801b014e0f9461c401b81ca301c01a879919920114612804300a6018c0ee801b192607b40f38ca918d20b2c76c401b808a309402180530f3200d403181dd1992039460381430ee20684662801b17d227dc1f38cd11f9e02ba00dccc901ca301c0a187a70e361e8c3d7803501be330c02c80e100362f2a06fc5730ae2037a072c7a301831cec06040df886e0eb2060c0450b8a3092057c26318fd029e065816d1795022e66487ab0eda02543d3871b0f321e8c01a8045184a010c02985750ae6042466280eb0182039406c80df00c6324c5f48bcb011607b40f380a7010a31fc6548c6904421bec05780ed180d03ae0848cc5028e1eac3b680950f461ebc01a8045184a01646619201172e333202cc7990f560114612804300a615c41ec884f03ba018c06a8c93185207ec63f805918d102fe2b284e4812b15c41e783d1079233246628cd11986051c073821f14da31fc58d8c6880cb0dc46544045808a332202ec5750ade0ad40db4045827a0174022806518fe0b94654894903e207a40f68cd118d2324c1f3895f051a422a032c045176a078c0ef81e500ca32a46348cd10d4612dc16f83e70a5501960f181e5195247446684045817e02542ba857100ca31fc0e787670ed2011402e8c07006215cc2238c3901de1bf40438bcb189a301c018813d00a649cc0158395197e489466280d3079e1c0205fc0950aea15c40328c7f039e1dbc3d2805d0ae6129c25e84bf199a330c8f983b3198a10cc21d8be9216e130c0c640958aea15c40328c7f039e1dbc3d28573012a129c25e84bf017e33346618cd123e60ecc1f38cc5086610ec2b2860b17d102562ba857100ca31fc0e78769008a017460380310ae60f1461c80ef0dfa021c0c08bca80cb0b941748ca9197603ac6268065078a30e409e85730ae20d946498cd501ca07d42b3884f0342308c6618cc5012a2fa2032c0eb189a0ba465d82e519520174603803100a615cc2b884a7097e330c0238065197e0f241d787af0e0203042ad877e80cb0f7c0328365192501960fa806481d70ba465d82e506ce32a205fc5730ae2129c25f8cc3079a0eba045c1e103ca324c0bf8cd080bb2ed40a9405581a62392029c5750ae201740298c4d026204d40968c07195230941728ed318fe431c2ba856f00a9014e0298cc880ab0aac165805480a7014c612812b02fa301a02fc179179501560db8c6880a70154029805d0aea15cc2b880bf17d2017c07580ff01f230e4603808b02661bf4654876905ca041e0e78c7e80bf017c02e8129176a15d42b9857122b2435c76584a7096e330c2b183af0f6a1db40e78106817f017c02e8129176a15cc2b880d9017e456486b8ecb094e12dc6618563075e1ed43b6810d020f31fc1728ca91da604cc60340bf80be017409485750ae615c40158025024a03e405f8c07086604cc65482e505ce31fc0e7876f0f4a0eb466183d902d2041a086c5750ae2073a082c3ed0c6e18543df87c30fda17cc20c843d175a07e207dc6331e7d02a60fc80a9102d02c6308888080df1acc037409d813a41bc4da4073a0ee442c0a5832700e502a635983f10589027605489f101f6027493f899d0152260c19480fb13e202a404e830b091621dc3ba87d10a06102c082833b016104162838350813b15fc2058ab514f63bd44b189610c3a02747c08a2e813b0c9410483290526122c2b786b304fe0a04082880120960e441c787830efa04343bb8ea70e2a043c3cd831b02ae02740a6871b0ed6069437f4105850209fc192861d06ca0bec91c810d0f1e0e4490240b18afe00142208ec3040608046fe8e551c6216f42c084a5056a2662054c9f1034e186419686c310823a9c423878101f626741498185029a053c281832d0526041400a80b10442102c50d86f50e72277c2678cd917be05ec054818317f21c6c630873f0ed6047461981b119c60da41b380050572098c24a8c8e83630994171800506e232e20c2d29f00e503ee4f880fb133a272c0c281a7802a28e20d2c1bb0e250436104832f052606c430e848b0e1e1c0438d876702ae04340d382350eea1dcc3d686b51d4e0c6c0a781bb0b0e06941c786fa8377166c0e841a7813a02920abc209065e0a4c0d8861d11060af40a780a4813b0cbc04383f5013903ee4e589f101f6055c53e85bd14f5061630d8337123a1b0a0abc99d0362249a07dc0fb1395041617d810f057503ee64e89f0813b122c104829306361e443f484f0807327ac00a80fb1a6e00e407d809d13ca278c1ad8219068e0c8418f8f1b043a052c336850b0a0e26e430a83ef08ca13bc3f387bf082a0e2c61689e681f700e42ed89e6815b18d41f781c302ad00e601c80a18a0a279204ec6ed068e208a01cc039013a2d6c531858f210a2a5204ec9e312e602741a383ef05063c6c5d4850b029613bc3f387ed258224b204ec647137218ac1a381c1046500e630889ed0d1a16f462b8039103602741a0829b0d4d)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4912402797de39448b78e51004e393472383cb008e00946ef805d027a018c01484e123a60f9c7228e55006a0dec03291e5026a04c47188d8b05ca03e43178e090b56140c0c390f70b3a34e42c9846f08222c52032c1f103ca38c41728e0880bb034c02e8e4c80c7394409e8063004a377c0078e5300ca14f45cf8e4c80cb2fbc031c0251bbe01946c58131001e018c2b584bf1c8e393429d84a7079600a40128ddf001e394c02a87570e9e102c3d791f5238239141bc839c80cb018c00780250ad633640a94063804a19da014c063004a059c014406380c6155c0144063804a00a40078e531c9a15ac21a916f1c8d00a60318029086600946ef800f1ca62fbc29e8e4d1ca20f8c5ac84470319018e7288433001e394c25f8e47086a10ec7268c971ac5017666c80d10196031470d8d391ac6017402f402b8a7a393405c8e50805333640a98e50804f009433b8bee804b39442ad8097004e05ac6df8d39010e009425f8e47094e003c7298435005239143db8721238d00a609c92ae804f042472640258272049c1e28dbf0272003c7298cd9004a040c07c8d8b012e040401382cf102a085c4aa40279a7200ac6b18027237e10cc21d8254804f34e46b180c322e200a43938725004e3da471891b5215208845468070804f00c417b8133004e1c3c1e384dc801f018c0328e3100d236fc7288553097a05cc6c581331f4a391c02390d11c9a009c00780971a71009e71881ed03e2386c0138e54801f003c3048e4480cb0b9470480651ac6018c66c855f010a022e0c08d38810b046414491e104421c9c3b584951bfa07245468589033639540f281cc80d305ac031406580c6153461180639ca2018c29d91de80c7018c723916f1ca1018e0328e3100d2434c6df80851b16377c098813d00c645a40ca8f890e9e1d4c3918aa521a2395472683e703fe3dec02483711ac6036c70d406580d2434c6df80851b16377c098803100ca018c0ca874f0eaa1c8c86891d11c9a39547bd83e1158607bc6b18e0904c6386a042c065249901a60b38bee80cb12f4728406381a6032c0628e4d1a7246346b1406181e6010c06990f880bf428c03085f50c5242dc22281b31c8a017c0c08dde80bf018485b805f000a024c1278dfd03ce035c09f8e47000a0dc4718806317e23942031c00501a214ec23b8165025204b40fb8da705c617f2030d0a3041e3364265405fa146088404980d719b22ee411d82491bfa10fc23f82631caa232409f8e091c8a391c0ce9221218a43ea02ec423085a097a02ccda71bbe38c409a811c80a73f642a78e4d07a60f2c72a8e4709724742022d1bf1ac5009e0bf8e50803715c42b783cd00c2202c2e340099992002402f8c0700ba019462680271796032c0318cc3008a3094029853b0a9e0654666874f09563302004c05d00b2006c5f48009197e109432a406580b2006c5f48009197e01741ee85650c15016602e801b17d2018c6618045184a017c60385730ae210cc2228ccd09560ecc3d287450e31006e2b98575008a309402f8c0701da016402180271796021400d4063801232fc600805c80c315cc2b883cd0759009e02f8c07008a309401387a50e8a1c6402e8009197e484c6618045184a129c2558c7d1999009e0048cbf00ba484c66191e7004e018466883cd008a30942b98571075e0eb42558433199a153c547406180ba002465f91f90442038c02f8c07008a30948528c6900c21d8c39a885d056a32a40a4815c80c3017c60385750ade336c8808c7f113232a202fccc90286017c02ec05d00b300c40178059180d01766628065189a034c6648009197e011461280530ae60184666853d00c6301c07681950e9e1d443aa87af0e761d7c3d98ac12326330c253805c80c705c403140619992151c0318cc902e2301c26d8cc9198a011461284a70972022c661405d86fa3fcc8e6843308161d5c235806119a242748e8805c80c730e4031808717960254398874900ca31340228c25198a002465f8cc907be17ac32e842f030e47346038cc3219e0f2c04584a100d212ac3e68ccd1e2e3a9c2a384eb09c603f4654836725c102560328c4d008a30940798cc501a6332402987510e7a464c25390ea80c701946268045184a03cc02185750ae61bf40314065801232fc66483df198a0114612804300a615d42b9814702d630e40798181179600bc06780870dfa1bec38b806517d2036402481dd0e160f2c8e29215198501960228c2501e60192045c5730ae208da032c0c9001232fc0228c250086014c2ba85730dfa019439e8433086e047c66184a71fe501962ba8573120d00260048cc880371bf48f64009801233141f1801b189a051c05f405d99520174634401b801233142ab8009198a0f8c00d8fd91951006e0048cc5176a006c214842106e20d9c649825d1975006e0048cc506e201946494009803615cc2b783cf072e10445e5800902ea30e2004c01b0ae615bc1e783970012301c2088bcb030231340698045184a01a426d853b187501a60228c2501a615cc2b884a706461f74661853d09723332031c73d07c9002600d85730ade050c0048cd107a20e5c02f806280cb1ef466a4009801202e4662405f8bba3352004c56f0ae6006c004805f072d018e662805f882201660c38bca8013050c2ba856f00c20f3c1e48cc5198601a46498009189a) (ReplayFast.packedGroup 6 0xa0c30b8635066600941558c8322a608c41e981eb015617047868f83038e172409a87cb0f0e0c0a055c11906a626ac35e807f1141019605582090c6a02cc579806522a502ce05980ab144502ce19f80259326009402940ab8da600541a389791356141c05540af8c66481c12340ab9382103451240a790b22c4a03ac5710c72232a034c5af0b660982033c6b10d8e408438a400f8a0a2fbc033850505fa003c280850700d227ac0de8e3b09b601d4659847d02be38da034c5070a02003c00a806705fa01a44b980af102a26e405383350c2e025c36786cb0d9a119470889e9073203a42e6828e80d314140de8e3b204601a442f8bd0814f08344b940978d1e025a007c2ab00ce0bf400a80a7001e02ac36788148157141479992f3028a00343718e1901560da472040af98ae27aa007c0150556019c1938329066a003c4b98501037a208a053ce7f00cf029c0578067002a0cd44c140af815e0aac28283470166408c17e81451c5d02ce15582fd015502be00a80670556029c40f80af030602cc28292f30d9e37ba059c2ab00ce029c40f80af030649ec5968dd8815f141493d80ab028a408c71740ab8a0a374c9798ddc80cf0bf403384e7170200e403380a705fa2e040d489a280cf029c0d4924f00cd029e17e80150156029c2808977170225ca053c0ab014e0bf4059924f13462e0405740b386aa2d12057c78d00cd02ae15582fd014e00544c18335002a141437b8a33001a00140348f331c75029e00a80a713060a0c51940a786d20bf41558505014e020c3c68ae90c6a02ac280809c8157176c4d740a78d1a0da483988550fc63a1204ec0a7249e0272053c0a7140a0c9405585af05e644e45bc40ab814e281419285af0b1e16cc1798b76814f00544bb409d813a2b8a051c015130502765408add15c2163c00a8a50812f16dc07d40958b5e16dc17989948127140401c407f85321a8474081db01560452038c0990df1014e03e8a1700b228d40388a370dae27f403f850b00a501fe0388a3700fa285c02c8a350c261b0442086c710921fb436b89fd0c6a3cec56a8a2906a602d2029c81d0f12124c27c840113324534029407180fa44ec02cc071102a1b3c02c899900fa285c28389c700e200544bf83350506119403f8e170ba23cc47a7825880ff00544bf805913320cd4038828300fa285c28389c708ca11ec042808a80e300544bf805913320cd403e8507138e28dc37b840d00e2003202cc01512fe141c4e38059146e103484289b080b300544bf828300fa285c28389c708ca18541a689ed00fe0cac104800d0012022c2808085141601644ed408b89b62cf47a1830e810b14cc73f407f9a6e26c203ec09900fe26642828a3500fa0cfc27e800d13da282c19c897f0a06491c20289c680fb01f451b863500fe26642828a3513621d2c196897f0692003203fc50520de4b4451a89b11cd2210475386c700fa28dc198861315da27f402580331f062cbc0918a2880fb026403e812113b501f627e8a0b0132141451a861303aa27f428c8a5313d901ee1c4802c80e30d1c4d8406f8d1a1444014848b17020a4440382f705ae1f34953406980f6136a032c5af0bca0982031c6f70019009650f82fd21be211c3f192b3143a018c5128e7f0d321ae41ae8e8103b60bcc92b8c2b004a4a4c25491fe80c7184c31a868d17160f0c4d54049860a0c1c024405fa05e071480e405d8d1a122c7f68e8e80b318dc0374053866e1bc40064047925228ca022c2d91471010e1a88a4b0019007600e85ee806b141c0884033865a2d2a018c7eb148900ae04d914680531acc2904027813a2892012c6650aed003e4c2878b066a00544b6400d9ca200340138ddf00ba14ec0078da7004a362c0958672804f156c006c027001e369c0128d8b001a01f403f83d907ce391c0148bbb0e3100a672a8e4d001e369c0128d8b025600c439e87410e6200a409b8e3100662172014c0d3019e022c6ef400d84b600a46df80271c9a377c069800f1b4e00946c580ed02ea34e401584f7006a20e45e88e4304ca358c0068535086646fc393873f00b100360078da7004a362c076812b094e12e408f8e470e820f2c0064035804e39340078da7004a362c076812b0062010c0a484e30c1a014c05184a71caa391c08f87411da200340ee81ef1ac627dc70d402b804e39340858e52805300940a5818d1bbe00946c580271c9a034c0078da701da04ac0188029094e047c7e387dd0e820aac29e8e530972391c1f082f9172500a60128d8b001e369c2718d6117a248ac7c44027801e369c0128d8b02560f8c0138dbf0052063c0c68b59085610cc02f8d63018a09e2014c3e304b6377a013c4db094e009c01481751a7100a6205800f1b4e00946c580ed0256047c3a087b10e7a3da48fb8d6301ba10947228faf0866110c3db8e46804f136c253800f1b4e00946c580ed0256047c3a0872907c619bc23d8bf11a7210cc022402582fa3944012854717de136c6ef800f1b4e05c46df80f3004a050c0518e470a1604b42538ce90e7a1d040c38f690e921ec469c808709ea46dc85e81510816188c27382090a123abc7b08e450f6e2d4c4218cdf0fe900966ef8e530056394401284a71ca6003c6d384ab1c8e050c8b64025801e369c6ef805d0fba05c46df400f80c600946ef800f1ca6009c29e8e4d1ca2)) (q (ReplayFast.packedGroup 6 0xc4ee4043800628d2020c003141900f600189ee8073000c4d94037800628aa017c0031335009600185088047000c4e4401f8006260200dc003144500560018a30801f02640ea400b89fa2822004c0030085001e51c8003800e00544b980090006001c00a897f0a0206f2004c8150007000c00a8505000e002c533850114ca0024535800f14820d340378a5e801714145f7801b0016002435b835511a21fa401180250a0e26e400f8e8e804b001c0118025002a2982012c015001e28fa011c00b0012006c1aa88d10fd2144400380150916236436f84eb10a617c474a83150046141c51e40238a0e0d34011401b801600240038015249e29540078a3b069a01bc527400b800e005428089768013028c003c007001627c400380030012140401c8ac9065614144f280151686003c5488507069a26e40068b410506119404540098a02001c01c89ed009e003c00d832b041227ac30b82830a02278c28289e5139a262c054834d0011006e4f582090a02278c359850513ca185c14185071e2626e44f483ef015d002e00385071372140400380390016278c4d1820906560d5401b86df0cc200ba005c0a1000f141c00380030a02002c4f9801b069a3abc7be850100f1006e35b801b003f121c120401b803614044de8501140a3ea44ae9258801714044c78501001e282a003d24f000e002c125801f004a015446c4025803e002c032401f8016009400f40358d1e1aa2012c32b069a3df4006401f800e092c00589b50232122c35b88d90a223a3c1a983550fd201fc053400b8a0a2fbc001800b00a227f2005c00700b24ab402b8501037a2b7c65989d8800f002c00380031376261c2828285069a007c011c06f138d007e02c8505050a140400f8abd037a32cc55d8a5d156d007e1a68501065600340de89ca8017001c4c3812f0a0a0a141fc848b02960d1c10c8ecd06a6237c4e54007801e271a001c0630496000c003801f094e002c517401f8a0e092c0018007003e27147d587e50fa21f6c4f586910a35007e00384a700170f5401a40078a0e007c00580150a02001c5b98a6f161228bc23289e31f723fac3e985e70fda3b82003c5050dee1404003401f902a002c2808b0b003e027454e401f801614045ba801514e20d344f18b4716f63ee41c9891f08ca1f4c00687bf045a105a005c01b094e1404282800f0016141c7578c9109b606240c581831b8e36546a190f3010e23da005c501000e14045074007837a278a001c24b0006001c005801b8a02282a005c507094e174c0568a2e800f092c0018007094e029428a86d30016024c00d84911db61fa402a88d08037002c28089e28017003c280805d10522a6a003c0030c4a3e52001c24b094e005428080030a0e174c003801b003e00e44f18a61159a1244005401f8a0a0d3425384db0a0e174c34a85150d62005428084891fba3ee47d4875b123e29bc49a87cd0fa20a440d681af0d8e1f243f982db0dba409c75580230a8214fc0b883cd06c601846de401b9442001e1a684a70a0e174c00a801b000e25e200dc6950a2a1ac4280801b13c6124476d85b5100e1fa4418915b11a1006e2448fb90eb6247c3ea8291035a20ec80a82d4800f1a5425385070ba61404003809309120104502400b865600da003c4a70a0e174c311834d0a2a14040038add06aa0824508832b007e05bc17b83710eee4b3400540078a2a1a54248806f0b6a201c01e84ad095e001c565890d0322064c41880768007007c1258515002a26640018ab90049000e00f89990496145434a80ab00d2124400d8003095a3b6c1d387e9016e2342034c501153500be74b85248007092c00f80ab133202cc017800300371f243ef883111a201a494a400389221a5428a8015054e12bc84c83a7016e1b74468885710aa216c3828f750eee1f8c38392950d520dd400d82ff016a150c06a8002816f0d540348159096502d63cf86dc805f00540178a3e80d30d54034402f865629fa001c3cd059a000c08e87411da20ec444f902d117d000e00180f30dc211b200dc30105fe0f3435881930fde0d9c1b886dd10aa00bc3a0811d07ca03d4343801b104d00be76883b1005e08bc44f40b389221a5428a8807007a1f3428d40ab93321a54253809309120294280898f00832e0446c83670b69007e12586950a2a1ac400a8501003e02ac194829306aa198c36e88531d2a1e4c4bc80410922278a055c24b003e140401c800f159900f63ec87db07fa215440285e70079007e253801f014b141c2e9401f89120aac34a8515002a140404e83ef00523f742dd882b08be3f04539801f100e25e41b4840f08220ab42f484d2811314dc6f84025804a25e203bc297252a1aa408e81370e8101a60348a8480b301645174065933a003c51b406380c6003c5174063801e016202acb37001e012c51b402580aa0094038800d06720cac8858af280ab0094369850500aa0cac0314055a49e26aa012c0b300ca0c9c14186170c6a00940a081d70db610343ce9129005e16bc40b837306ee02241798ee1019a034c09a80a507a61c6c7b48b9521c201dc3a8894500aa398a012c0ab004a288a059c02514460d54055c0ab068e2a140078af081570d340598025015645dc5d240b3804a0d5419f8af28157216c38388531d2a215c3f68777004a0d3419f8953016e2bca012c065064e) (ReplayFast.packedGroup 6 0xf0c01b400180a22764000801913be276c031915113ae0d647a8401980a200c401f89d92572210400e8937003100060288031139a1b1442387db0fa200ec4ef86b9006a262408c835d1cfe01fc28589d70002273c84386970409000635c811906ba01fc4eb8e7f0a16014484f800113a2276c17b868f1fa100d602880310d8a211c3f189db05fa1ab401a85af05e6275a01fc05100622764309803f0ad2277c5c383c320ee2354009915d02c2147a01fc03b0ad2277a01dc9d900a200c44d083550b82276a00cc6c71d4e3cec5a589d707862682009c019002600740918a27007e0064009801d024600ec27380651451006601d80310032012c22789d6809700ec27383c300fa276c03289d88093165403d4013803a00ec01886b10ae21a4c025803f1346122c3628849108e210440488270d8e0a4478083530092267c4d1848b0d2615c435880310d8a211c4138ed701ee212430f8075011e068c3e8886310ce004c1c684a08093192429386a308ea115c7d680bb017a0e9c1da85a303960bb417a813b00920c2409281fd2556086a00cc0310076113c2cb86a300ae1b1442086c71e020d4c00c89da80fb00c422740578062113c4d089d700971a4c218403f807e01e201dc04b007609dc00e803100ae2744091808280af012c01d89a7141618f434692d8809713f400e403b803a13f488582d1068618e401d8a0922a616dc505401da0de0072015c0310d89007600e808510a500765f780310da600ac03e801d1e261b144208ea70066269c22789a080572fbc01886d3092600ac1aa804b134214b42008057229a0032025c6d302c6012a015c0311e023b1c36288411d4e00ac4d084f913121e344ed402b892614b4749802b029626b483c84f91329021601888c680fb01f401882770107281c78186c480fb00c428888c702b6214c58940658c2618d43468a5b171616bc2db806480e70d542e18a5a80cb268c4d38ffd14b100fe346803100b2003419f83430022126c42387e3007e3a144cb403f8d1a00c402c800d0686004424d88470fc60cfc52d86a905fa025200cc2a10d8a211c3f183c313ae0e144ec401192e601944ba803b130600640188011007e25bc4858efb17de0a744b840118076260c00c806512ea124401882bf12f21b0c424884710823dd43e887db0fc63c5c96e897f0d220b247db908724f221ec049838f026603c49568010807f189c4bf806512ea00c434886c5108e1f8c5728e85007d0196032861312f9019601d898300ca003c5f7406592e600ec4c180190e7202144b8403f823225aa01dc03b12de187c01f89771df20fbc4b8807d00ca25ec34992d912da01cc4b9403f8da600fa01dc4ff12ee00ec2818082807700ec4b884ff12ee01944bd8693201225ca032c06520ba16bc4be8a5b12fd01f631a897c807700c401d8bef09f601f201dc6d3006200ec03ec44f12ed01964ba89730da62c1c4bb803f80b600ee29d89830062015c4be800d0076142c28b851512e225d42008266807700fc01d83550d2625b41e1897a803325dc4be909f12ea016c00c89710a6239fa004c0590011017e749814b1f31016e27e8bee809f016440a4031864e442c018403f87524ae2018c04f065a26d40188bef065a01f401f8511134d00fe0188bef012e019453c832d00b600fc44284bb133e2b34040809b20c1016e196804f136900fe0188bef065a025c03e8ae3007e0db48004031864e0cb453c804f00ca01f404b809d00b60a6408b8503133e3de44248f75014600c40cb817d00be0b6c0d680a08147187c05180a4806301f4196804f064e29e4032809700b6140c4cf8f7910821b1c0538031141e2afc346930a806321043638f17108e1f4442487bf053202a48bb803081532b3c24592870ef6052c20d8af4814f2b8c57d851d158902965718acd14a62b12051c61f20c2283c80c8ace80b70cb40328503133e01f404e82f7009e29e419386af1ef2211c3e887e31346016c5078afb091649e456c8123135a3f5482b838315e9016e196807d012e140c4cf861f1ef2210436389a3108e1f8c04e82f71e0a26b40518ae324f2016c97b8ad081470cb4583812313fa45dc56b40a1934641144d5409d80ca29e402c80a1013a059c0dc84d909ae074a04eca79064e0272050c32717a202760be8948812f0cb41af836100ca013c53c8327022e012c04b80590009025e0e9809d0c26170c04b8a5b04c20f6c57b404b80962bea04ec80315f101f6032804f14f20c9c03e836306c213f402b800500ae0a3408b84f9033243ca04dc619159501f6032804f14f20cb403e809b15f21fac83988530e063de44cf8081201a2bba04dc61300fa0cb402786c110821b1c8bb89b480fb0cb40278a7915f628bc566809b00fa392204dc6d709f227f2027c32d009d024e7c68fdb106d022e1888f7881131784429833116063d2474640878a62307c2df407980a628ba03bc67506b640d2038c955011101160228071044d011651b8527008901c62ac855b13be27c424580070aae14ec28189cb0c3e233c7bc8849108e1efc3f687d1094628cc0d586371e3a33fc6f692c3119604c41128154808b001c04d8a2d22a228ca001c003008901be001840680d3000c65a4065800620fa031c0030b410186001889480bb000c4484059800601c202bc0030de9015600189fe80a3))) (q (q (ReplayFast.packedGroup 5 0x1b144208f1709f2283c3ca80011e2628b451b800322a2002a00ac04f0006001c5f78031002a1b14423884b0fa21f6c382801706a60d545008489210e006c285893b128e1aec00c854508ba0bbc1d38009055600d451686971ac212c200cc00300621b144238a010fc6006200dc00300622fbc362884714021f8c808801986ce49e451b4017800600c40038bef009e005436288470fb61f44104862116221c34330865b002e2804843831d009e28040038bef0a1624ec4a386490802000c01886c5108e1f447db838b133a046484387db10921fb43bb84ff1ac2272c2588fb9074e2894228800b08ba00ca00bc0030666002a00ac00313e227841aa85150dcd0026110830b0011001e2b48003000e002c1998a2d002a026409181b8802b002c0008637000e000c0058333145a4b248a940078016000c14180c700a5000e00380430d1a00640018ee306a6005415083c3006e419c81f801f005e0bf45d8800a802b001c021868d0032000c77183550071000e00580030072215c3f68007078601a401f8017003d000e0018041002a001c00d8bef0096011a00dc003002a214c02083fd007a4a1c28180228007005400c8003000e010c34684f911de00ba00ac00b0052010c01e8853000e1a34030805d0036023c189820b002900a6021803d0296216438288550fc61f444298003000e1a34030805d0bd60244014802300a213e40209265029a0fcc27482950dfa140c5f786a9223a1a942dd859f0a7d00a600183ed07de000474980408037052c0018007003615c401b802900aa0104789806e80ab000c00380431d2600041eb805a8053008c27f80230cbe010c01e80070d1a0104014850317dd006e42b80070d620064364801b10aa17cc7768615003e008c0408051807a001c021868d005e0a4c31d84ff0081006600180070c7a18e40008f13006d000e00188550fc6015402192cb10aa1f8c00c403f854221543f1800700861a34034914b005e084c19e803e8033010c03492948007001c028803900063cec00c4003800e015402780030a2a016a028c00700860d548bb800a80970d54003404796da00f201fc0b1003500b61cd802c806b046403f40338c2e163200ec0590019002e00589ea802b122c247848d246d002e0278015001600ac4208ea70d8e007429d8a330026011c019401d802a00c44d7803b002a1b144238841007e002c29d801d006900fe3f580150d8a210442380358fb628cc00a801313f6122401a403b80ee016477e40358d8e1a5400a8f2500ce3cec1a982910236289a005cbef0ad20054519801313f62c1c005401d811a28ca003c04f000d0046008801e8033) (ReplayFast.packedGroup 4 0xa9401680488033251c29b8d10802f000c018800d002a060c0c4818b000a05dc5f78007002e251c29b80711b9235146cb819301de42e40ad88c7140226744198e87146d005e5f78005000e004400180250056004c4f88841141e122c78b81d9099e000200ac0030062003400383490021002601883550b81001602d84ff000600c4005804f0a761bdc00680070022083c00486bb002a00042008649118608e411e80052556006400b8e8107723ce4226806b017a013200bc0030c26135400b808b171e272a00cc00321be21243f686130b5e192c179801700422e3c51240178526000c516846906aa017c4fc40158006437c42487ed19ba00542d782f3045500561aa85170111002600580070022000c0188689109213f400485e30c6a0062004c015000600c434488490fda184c003801106a60d540048017041e15c47a38994802b000c018868910823a9c42480070022107400a814b062e196c98280198012005e5f780030d5e26741ae8e7f07f61a7479e8018802b2fbc00180310d12212400380110d5e005c36b8015133a0d7473f83fb010e00662858987000207cc082401797de001c008800300620024001898d213e3a4c27f899d0002067c4c34015800600c4003801100130d2400e4007809e001c00a8009000600c45f7801313e2)) (q (ReplayFast.packedGroup 3 0x144ce90df108e1f8c51b927b25660f0c51640058006001c0298a5b0d1a0254001861300a62d7436040018006184c000803100122fbc02789b50c6a01b400240098006001c000898521be211c3f189b10012170c8a5400980021a3434889b5001e2692003c05900024b8c00388151369001e001800b25c6000401889b100e61702002c0131349000602c88150002000c005800900f100060008003006200340dc8183008a059a000c0030062003400a8bef000a001c0088177031606240c180170cce19ec60d8c4318c22f7c0778193032246dc85c871b02b61ccc08986c5108200940138f170f2a000404f92f10032) (ReplayFast.packedGroup 0 0x16000c00080070076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26969 : (runProg 6 (evenMask 217) (s26969,get4 s26969 0) p26969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h46 h58 h64 h78 h79 h87 h91 h96 h106 h110 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1013 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1911 117),Z6118,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),(R Z7556 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4098 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1196 32),Z5332,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2080 u120 120),Z6410,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z427 65),(R Z4540 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1413 32),(R Z5665 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6670 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3323⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4919 u15 15) u79 79),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u65 Z1694 65),(R Z5839 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z7071,Z2576,Z2576⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R (R Z5044 u15 15) u79 79) u124 124),Z1076,Z1076⟩,⟨(R u110 Z1952 110),Z6182,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2762 53),(R Z7672 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4126,Z228,Z228⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5398,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6489 u64 64),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z523,Z4604,Z523,Z523⟩,⟨Z1497,(R (R Z5702 u120 120) u124 124),Z1497,Z1497⟩,⟨Z2428,Z6781,Z2428,Z2428⟩,Z3380⟩,⟨⟨(R u1 Z823 1),(R (R Z4968 u15 15) u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),(R Z5858 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,(R Z7233 u44 44),Z2635,Z2635⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1113,Z5079,Z1113,Z1113⟩,⟨Z2008,Z6286,Z2008,Z2008⟩,⟨(R u117 Z2844 117),(R Z7736 u44 44),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,Z4290,Z334,Z334⟩,⟨Z1316,Z5535,Z1316,Z1316⟩,⟨Z2226,Z6538,Z2226,Z2226⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u68 Z586 68),Z4668,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R (R Z5757 u106 106) u120 120),Z1533,Z1533⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6876 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3427⟩,⟨⟨Z911,(R (R Z4996 u15 15) u79 79),Z911,Z911⟩,⟨Z1814,Z5970,Z1814,Z1814⟩,⟨Z2680,(R Z7382 u64 64),Z2680,Z2680⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4060 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1160 87),(R (R Z5154 u106 106) u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2033,(R Z6348 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2928 57),(R Z7810 u44 44),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4484,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1372 91),(R Z5562 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6598 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3237⟩,⟨⟨(R u78 Z635 78),(R Z4717 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1608 32),Z5797,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u110 Z2496 110),(R Z6996 u44 44),(R u110 Z2496 110),(R u110 Z2496 110)⟩,Z3491⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6042,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z7455,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1919,Z6130,Z1919,Z1919⟩,⟨(R u117 Z2750 117),(R Z7596 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4106 u15 15) u79 79) u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1205 u23 23),Z5352,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u57 Z2086 57),Z6438,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2981 121)⟩,⟨⟨Z436,Z4552,Z436,Z436⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5684 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u110 (R Z2395 u106 106) 110),(R (R Z6685 u44 44) u64 64),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,Z3341⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4941 u15 15) u79 79),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1706,(R Z5843 u120 120),Z1706,Z1706⟩,⟨Z2601,(R Z7127 u64 64),Z2601,Z2601⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1088,Z1088⟩,⟨(R u110 Z1964 110),Z6202,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2786 117),(R Z7686 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4160,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1280 121),Z5403,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,Z6493,Z2200,Z2200⟩,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z546,Z4619,Z546,Z546⟩,⟨(R u32 Z1501 32),Z5719,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2433,(R Z6805 u64 64),Z2433,Z2433⟩,Z3386⟩,⟨⟨(R u65 Z845 65),(R (R Z4972 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5864 u120 120),Z1782,Z1782⟩,⟨Z2661,Z7270,Z2661,Z2661⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R Z5085 u124 124),Z1118,Z1118⟩,⟨Z2014,Z6302,Z2014,Z2014⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7754 u44 44),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4306,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1327,(R Z5542 u106 106),Z1327,Z1327⟩,⟨Z2235,(R Z6549 u44 44),Z2235,Z2235⟩,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u68 Z592 68),(R Z4678 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1543 78),(R Z5769 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u110 Z2482 110),(R Z6900 u64 64),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3443⟩,⟨⟨Z916,(R (R Z5000 u15 15) u79 79),Z916,Z916⟩,⟨(R u4 Z1822 4),Z5986,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,(R Z7396 u64 64),Z2690,Z2690⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4068 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1165 87),Z5159,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2050,Z6361,Z2050,Z2050⟩,⟨(R u121 Z2932 121),(R Z7824 u44 44),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4498 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1384 91),(R Z5568 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,(R Z6610 u44 44),Z2310,Z2310⟩,Z3260⟩,⟨⟨(R u78 Z681 78),Z4732,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1614 32),(R Z5804 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2500,(R Z7021 u64 64),Z2500,Z2500⟩,Z3500⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z6061,Z1865,Z1865⟩,⟨(R u53 Z2729 53),Z7476,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R (R Z5036 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6146,Z1937,Z1937⟩,⟨(R u53 Z2754 53),Z7633,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4113 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1235,(R Z5373 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z4574 u106 106) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1459,Z5691,Z1459,Z1459⟩,⟨Z2404,(R Z6708 u64 64),Z2404,Z2404⟩,Z3355⟩,⟨⟨(R u32 Z777 32),(R (R Z4945 u15 15) u79 79),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1726,(R Z5848 u120 120),Z1726,Z1726⟩,⟨Z2609,(R Z7162 u64 64),Z2609,Z2609⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R (R (R Z5052 u15 15) u79 79) u120 120),Z1098,Z1098⟩,⟨Z1973,(R Z6230 u64 64),Z1973,Z1973⟩,⟨Z2806,(R Z7696 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z274 78),(R Z4178 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1299,(R Z5409 u124 124),Z1299,Z1299⟩,⟨(R Z2213 u44 44),(R Z6514 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z557 4),(R Z4634 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,Z5736,Z1507,Z1507⟩,⟨Z2441,Z6832,Z2441,Z2441⟩,Z3413⟩,⟨⟨Z882,(R (R (R Z4976 u15 15) u79 79) u124 124),Z882,Z882⟩,⟨Z1790,(R (R Z5869 u120 120) u124 124),Z1790,Z1790⟩,⟨Z2667,Z7280,Z2667,Z2667⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3881,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1123,Z5107,Z1123,Z1123⟩,⟨Z2024,Z6314,Z2024,Z2024⟩,⟨(R Z2883 u64 64),(R (R Z7762 u44 44) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4398,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1333,Z5551,Z1333,Z1333⟩,⟨Z2239,Z6561,Z2239,Z2239⟩,Z3206⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4686,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1548 u96 96),(R Z5778 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2486,Z6940,Z2486,Z2486⟩,Z3470⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R (R Z5004 u15 15) u79 79),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u4 Z1834 4),Z5998,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7433 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4080 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1176 87),Z5171,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2056,Z6374,Z2056,Z2056⟩,⟨(R u121 Z2936 121),(R Z7834 u44 44),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4508,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1391 91),(R Z5574 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2320 u46 46),Z6630,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4910 u15 15) u79 79),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1623 32),Z5823,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7028 u44 44),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3521⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z6074,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R Z7487 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5040 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1948 u46 46),(R Z6166 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2758 53),(R Z7647 u44 44),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4118 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5391,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z490 u106 106),(R Z4588 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1471,(R Z5695 u124 124),Z1471,Z1471⟩,⟨Z2412,(R Z6730 u64 64),Z2412,Z2412⟩,Z3373⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z4949 u15 15) u79 79) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1741,(R Z5854 u124 124),Z1741,Z1741⟩,⟨Z2621,(R Z7172 u64 64),Z2621,Z2621⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,(R (R Z5056 u15 15) u79 79),Z1104,Z1104⟩,⟨Z1986,Z6253,Z1986,Z1986⟩,⟨(R u53 Z2817 53),(R Z7725 u44 44),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4266,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1310 u58 58),Z5525,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2220,(R Z6532 u64 64),Z2220,Z2220⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z577 68),(R Z4640 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1515 32),(R Z5744 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2451 u79 79),(R Z6847 u64 64),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3420⟩,⟨⟨Z895,(R (R (R Z4992 u15 15) u79 79) u106 106),Z895,Z895⟩,⟨Z1803,Z5954,Z1803,Z1803⟩,⟨Z2672,(R Z7306 u64 64),Z2672,Z2672⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1127,Z5131,Z1127,Z1127⟩,⟨Z2028,(R Z6330 u44 44),Z2028,Z2028⟩,⟨(R u57 Z2921 57),(R Z7789 u44 44),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4414,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,Z5558,Z1338,Z1338⟩,⟨Z2275,(R Z6568 u64 64),Z2275,Z2275⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z631 78),Z4702,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1592 91),(R (R Z5785 u106 106) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u110 Z2492 110),(R Z6970 u64 64),(R u110 Z2492 110),(R u110 Z2492 110)⟩,Z3477⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),Z6018,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7443 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4088 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1180 87),Z5177,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2065,Z6394,Z2065,Z2065⟩,⟨(R u121 Z2940 121),(R Z7842 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1405 32),(R Z5583 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2347,(R Z6650 u64 64),Z2347,Z2347⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R u78 Z689 78),(R (R Z4915 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1659,(R Z5829 u124 124),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7038,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3534⟩,⟨⟨(R u68 Z1006 68),(R (R Z5024 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R Z6100 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),(R Z7521 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1015 68),(R (R Z5029 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),Z6122,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R Z7559 u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,(R (R Z4100 u15 15) u79 79),Z175,Z175⟩,⟨(R u32 Z1197 32),Z5333,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2081 u120 120),Z6414,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z428 65),(R Z4544 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u27 27),(R (R Z5669 u106 106) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u110 (R u78 Z2389 78) 110),(R Z6672 u64 64),(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,Z3331⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4920 u15 15) u79 79),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u65 Z1698 65),(R Z5840 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u58 58),(R Z7081 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z5045 u15 15) u79 79),Z1077,Z1077⟩,⟨Z1954,Z6186,Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z7676,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4134,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5399 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6490 u64 64),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z529 91),(R Z4608 u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1498,(R Z5704 u120 120),Z1498,Z1498⟩,⟨Z2429,Z6782,Z2429,Z2429⟩,Z3382⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1763 u106 106),(R Z5859 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2639,(R Z7237 u64 64),Z2639,Z2639⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,Z5080,Z1114,Z1114⟩,⟨Z2010,(R Z6292 u64 64),Z2010,Z2010⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7740 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4294,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,(R Z5538 u120 120),Z1317,Z1317⟩,⟨Z2228,Z6541,Z2228,Z2228⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u68 Z587 68),Z4674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1534 78),(R (R Z5758 u106 106) u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6877 u44 44) u64 64),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3428⟩,⟨⟨Z913,(R (R Z4997 u15 15) u79 79),Z913,Z913⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨Z2681,(R Z7387 u64 64),Z2681,Z2681⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4065 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1161 87),(R Z5156 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2038,Z6350,Z2038,Z2038⟩,⟨(R (R u57 Z2929 57) u58 58),Z7820,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1373 91),(R Z5563 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2293 u124 124),(R Z6600 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3247⟩,⟨⟨(R Z651 u79 79),(R Z4719 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1609 32),(R Z5799 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2497,(R Z7000 u64 64),Z2497,Z2497⟩,Z3493⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6046,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R Z7467 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R Z7617 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4108 u15 15) u79 79) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1209 87),Z5356,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u57 Z2089 57),Z6442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2999⟩,⟨⟨Z440,(R Z4562 u106 106),Z440,Z440⟩,⟨Z1447,Z5686,Z1447,Z1447⟩,⟨Z2401,(R (R Z6686 u44 44) u64 64),Z2401,Z2401⟩,Z3351⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1712,(R Z5844 u124 124),Z1712,Z1712⟩,⟨Z2602,(R Z7136 u64 64),Z2602,Z2602⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R (R Z5049 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u110 Z1965 110),Z6206,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2787 117),(R Z7687 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4166,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1288,(R Z5404 u120 120),Z1288,Z1288⟩,⟨Z2207,Z6494,Z2207,Z2207⟩,(R (R Z3076 u44 44) u58 58)⟩,⟨⟨(R u4 Z548 4),Z4620,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1502 32),Z5732,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2435,Z6823,Z2435,Z2435⟩,Z3388⟩,⟨⟨Z859,(R (R Z4973 u15 15) u79 79),Z859,Z859⟩,⟨Z1787,(R Z5865 u120 120),Z1787,Z1787⟩,⟨Z2662,(R Z7273 u44 44),Z2662,Z2662⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,Z5086,Z1119,Z1119⟩,⟨Z2018,Z6306,Z2018,Z2018⟩,⟨Z2878,Z7757,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),Z4374,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1328,(R Z5545 u106 106),Z1328,Z1328⟩,⟨Z2236,(R Z6550 u44 44),Z2236,Z2236⟩,(R u110 Z3196 110)⟩,⟨⟨Z599,(R Z4680 u120 120),Z599,Z599⟩,⟨Z1544,(R (R Z5771 u106 106) u124 124),Z1544,Z1544⟩,⟨(R u110 Z2483 110),Z6914,(R u110 Z2483 110),(R u110 Z2483 110)⟩,Z3445⟩,⟨⟨Z917,(R (R Z5001 u15 15) u79 79),Z917,Z917⟩,⟨(R u4 Z1825 4),Z5989,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R Z7397 u64 64),Z2695,Z2695⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4074 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1167 87),(R Z5162 u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2052,Z6362,Z2052,Z2052⟩,⟨(R u121 Z2933 121),(R Z7825 u44 44),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4502 u124 124),Z387,Z387⟩,⟨(R u91 Z1388 91),Z5570,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2316 u46 46),Z6618,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3263⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4905 u15 15) u79 79),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 Z1617 32),Z5806,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2505,Z7024,Z2505,Z2505⟩,Z3501⟩,⟨⟨(R u4 Z986 4),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u53 Z2731 53),Z7477,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R (R Z5037 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1943,(R Z6150 u44 44),Z1943,Z1943⟩,⟨(R u53 Z2755 53),(R Z7638 u44 44),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4114 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5375 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z6453,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4578 u106 106) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1464,Z5692,Z1464,Z1464⟩,⟨Z2406,(R Z6710 u64 64),Z2406,Z2406⟩,Z3357⟩,⟨⟨(R u32 Z778 32),(R (R Z4946 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1729,(R Z5851 u124 124),Z1729,Z1729⟩,⟨Z2610,(R Z7165 u44 44),Z2610,Z2610⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1100,Z1100⟩,⟨Z1977,(R Z6232 u64 64),Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z7699,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,Z4182,Z277,Z277⟩,⟨Z1300,(R (R Z5412 u120 120) u124 124),Z1300,Z1300⟩,⟨Z2215,Z6526,Z2215,Z2215⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z560 4),(R Z4636 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1509,(R Z5740 u124 124),Z1509,Z1509⟩,⟨Z2444,Z6837,Z2444,Z2444⟩,Z3415⟩,⟨⟨Z885,(R (R Z4977 u15 15) u79 79),Z885,Z885⟩,⟨Z1791,(R Z5871 u120 120),Z1791,Z1791⟩,⟨Z2668,(R Z7282 u64 64),Z2668,Z2668⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3882,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1124,Z5108,Z1124,Z1124⟩,⟨Z2025,Z6318,Z2025,Z2025⟩,⟨(R Z2884 u64 64),(R Z7767 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4406 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1335,Z5552,Z1335,Z1335⟩,⟨Z2240,Z6562,Z2240,Z2240⟩,Z3211⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4687,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1553,(R (R Z5779 u106 106) u120 120),Z1553,Z1553⟩,⟨Z2487,Z6943,Z2487,Z2487⟩,Z3471⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R (R Z5005 u15 15) u79 79),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u4 Z1837 4),Z6002,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2715 u120 120),Z7434,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1177 87),Z5172,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2057,Z6378,Z2057,Z2057⟩,⟨(R u121 Z2937 121),(R (R Z7836 u44 44) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4512,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1392 91),Z5575,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2321,(R Z6634 u44 44),Z2321,Z2321⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5825 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7030 u44 44) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3527⟩,⟨⟨(R u68 Z999 68),(R (R Z5021 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),Z6078,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),(R Z7488 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5041 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1949 u46 46),(R Z6168 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2759 53),(R Z7651 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4119 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1268 121),(R Z5393 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6470,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3037 121)⟩,⟨⟨Z493,Z4596,Z493,Z493⟩,⟨Z1472,(R Z5698 u120 120),Z1472,Z1472⟩,⟨Z2413,Z6733,Z2413,Z2413⟩,Z3375⟩,⟨⟨Z811,(R (R Z4950 u15 15) u79 79),Z811,Z811⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨Z2622,(R Z7187 u64 64),Z2622,Z2622⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3863,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,Z5074,Z1105,Z1105⟩,⟨Z1995,Z6254,Z1995,Z1995⟩,⟨(R u53 Z2818 53),(R (R Z7726 u44 44) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4274 u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R Z1311 u58 58),(R Z5528 u120 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2221,Z6533,Z2221,Z2221⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z580 68),Z4642,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1525 u14 14),Z5746,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2454,(R Z6864 u44 44),Z2454,Z2454⟩,Z3422⟩,⟨⟨Z897,(R (R Z4993 u15 15) u79 79),Z897,Z897⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨Z2675,(R Z7342 u64 64),Z2675,Z2675⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3886,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1128,Z5132,Z1128,Z1128⟩,⟨Z2029,Z6338,Z2029,Z2029⟩,⟨(R u57 Z2922 57),(R Z7798 u44 44),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4472,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,Z5559,Z1339,Z1339⟩,⟨(R (R Z2289 u106 106) u124 124),Z6570,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z632 78),Z4704,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u87 Z1594 87),(R (R Z5787 u106 106) u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u110 Z2493 110),(R Z6981 u64 64),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3481⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R u68 Z1854 68),Z6022,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z7447,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4090 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1181 87),(R Z5189 u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2077 u120 120),(R Z6398 u64 64),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2941 121),(R (R Z7847 u44 44) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4534,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1406 32),(R Z5585 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u110 Z2376 110),(R Z6654 u44 44),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3317⟩,⟨⟨(R u78 Z690 78),(R (R Z4916 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1663 1),(R Z5834 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7042,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),Z6102,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),(R Z7526 u44 44),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3784,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R (R Z5030 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z6126,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),(R Z7577 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4102 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),Z5334,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2082 u120 120),Z6418,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z430 65),Z4548,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1422 91),Z5674,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 (R u78 Z2390 78) 110),(R Z6678 u44 44),(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,Z3337⟩,⟨⟨(R u78 Z695 78),(R (R Z4938 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1700 65),Z5841,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u58 58),(R Z7113 u44 44),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5046 u15 15) u79 79),Z1079,Z1079⟩,⟨(R u110 Z1961 110),Z6193,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2784 117),(R Z7677 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4148,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5401,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6491 u64 64),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u91 Z535 91),(R Z4612 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1499,(R Z5710 u106 106),Z1499,Z1499⟩,⟨Z2430,Z6787,Z2430,Z2430⟩,Z3384⟩,⟨⟨Z833,(R (R Z4970 u15 15) u79 79),Z833,Z833⟩,⟨(R Z1764 u106 106),(R Z5860 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2649,(R Z7247 u64 64),Z2649,Z2649⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,Z5081,Z1116,Z1116⟩,⟨Z2012,Z6294,Z2012,Z2012⟩,⟨(R u117 Z2846 117),(R Z7747 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4298 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1325,(R Z5539 u124 124),Z1325,Z1325⟩,⟨Z2230,Z6545,Z2230,Z2230⟩,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u68 Z589 68),Z4675,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1535,(R Z5766 u106 106),Z1535,Z1535⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6882 u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3430⟩,⟨⟨Z914,(R (R (R Z4998 u15 15) u79 79) u120 120),Z914,Z914⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨Z2684,(R Z7390 u44 44),Z2684,Z2684⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4066 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1163 87),Z5157,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2044,Z6354,Z2044,Z2044⟩,⟨(R u121 Z2930 121),Z7821,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4494,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1375 91),Z5566,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6602,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3258⟩,⟨⟨(R u78 Z679 78),(R Z4722 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1611 32),Z5801,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2498,(R Z7015 u64 64),Z2498,Z2498⟩,Z3495⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z6050,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2727 53),Z7471,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1044 u23 23),(R (R Z5034 u15 15) u79 79),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1928,Z6138,Z1928,Z1928⟩,⟨(R u117 Z2752 117),Z7620,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z187 1),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1211 87),Z5357,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u57 Z2091 57),(R Z6446 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3000 57)⟩,⟨⟨Z450,(R Z4565 u106 106),Z450,Z450⟩,⟨Z1450,Z5687,Z1450,Z1450⟩,⟨Z2402,Z6702,Z2402,Z2402⟩,Z3352⟩,⟨⟨(R u78 Z699 78),(R (R Z4943 u15 15) u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1717,Z5846,Z1717,Z1717⟩,⟨Z2607,(R Z7153 u44 44),Z2607,Z2607⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,(R (R Z5050 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1966,(R Z6214 u44 44),Z1966,Z1966⟩,⟨(R u117 Z2788 117),Z7691,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4170,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1294,(R Z5405 u124 124),Z1294,Z1294⟩,⟨(R Z2210 u44 44),Z6498,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u4 Z551 4),Z4626,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1504 32),(R Z5734 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2438,(R Z6828 u64 64),Z2438,Z2438⟩,Z3390⟩,⟨⟨Z864,(R (R Z4974 u15 15) u79 79),Z864,Z864⟩,⟨Z1788,(R Z5866 u124 124),Z1788,Z1788⟩,⟨Z2665,Z7275,Z2665,Z2665⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1120,Z5087,Z1120,Z1120⟩,⟨Z2021,Z6309,Z2021,Z2021⟩,⟨(R Z2880 u64 64),(R Z7758 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4382 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1330,(R (R Z5548 u106 106) u124 124),Z1330,Z1330⟩,⟨Z2237,Z6557,Z2237,Z2237⟩,(R u110 Z3198 110)⟩,⟨⟨Z618,(R Z4682 u124 124),Z618,Z618⟩,⟨(R u78 Z1545 78),(R Z5774 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u110 Z2484 110),(R Z6916 u64 64),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3446⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R (R (R Z5002 u15 15) u79 79) u106 106),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u4 Z1828 4),Z5990,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,(R Z7410 u64 64),Z2696,Z2696⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4076 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1169 87),Z5166,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2053,Z6366,Z2053,Z2053⟩,⟨(R u121 Z2934 121),(R (R Z7826 u44 44) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4504 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1389 91),Z5571,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2318 u46 46),Z6622,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3293⟩,⟨⟨(R u78 Z683 78),(R (R Z4907 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1618 32),(R (R Z5811 u120 120) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2507,Z7025,Z2507,Z2507⟩,Z3505⟩,⟨⟨(R u4 Z987 4),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z6066,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R Z7478 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6158,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),(R Z7642 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4115 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),(R Z5381 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),Z6454,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z4580 u106 106) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1469,Z5693,Z1469,Z1469⟩,⟨Z2407,Z6716,Z2407,Z2407⟩,Z3359⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4947 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1734,Z5852,Z1734,Z1734⟩,⟨Z2611,(R (R Z7166 u44 44) u64 64),Z2611,Z2611⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1101,Z1101⟩,⟨Z1982,Z6234,Z1982,Z1982⟩,⟨(R u53 Z2808 53),(R Z7711 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4184,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1302,(R Z5414 u120 120),Z1302,Z1302⟩,⟨Z2216,(R Z6529 u64 64),Z2216,Z2216⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z563 4),(R Z4637 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1511 32),Z5742,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2449 u79 79),(R Z6838 u64 64),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3417⟩,⟨⟨Z887,(R (R Z4978 u15 15) u79 79),Z887,Z887⟩,⟨Z1796,Z5914,Z1796,Z1796⟩,⟨Z2670,(R Z7285 u44 44),Z2670,Z2670⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3883,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1125,(R Z5112 u124 124),Z1125,Z1125⟩,⟨Z2026,Z6322,Z2026,Z2026⟩,⟨(R Z2885 u64 64),(R Z7768 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4410 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1336,Z5553,Z1336,Z1336⟩,⟨Z2241,(R Z6565 u64 64),Z2241,Z2241⟩,Z3230⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4694 u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R (R Z5780 u106 106) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2488,(R Z6945 u64 64),Z2488,Z2488⟩,Z3472⟩,⟨⟨(R u91 (R u87 Z954 87) 91),(R (R Z5006 u15 15) u79 79),(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2716 u124 124),Z7436,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1178 87),(R Z5174 u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2058,(R Z6382 u44 44),Z2058,Z2058⟩,⟨(R u121 Z2938 121),Z7840,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4520,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1393 91),Z5576,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2322 110),Z6642,(R u110 Z2322 110),(R u110 Z2322 110)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4912 u15 15) u79 79),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5827,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7035 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3530⟩,⟨⟨(R u68 Z1002 68),(R (R Z5022 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),(R Z6082 u44 44),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),(R Z7511 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R (R Z5042 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z6170,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2760 53),(R Z7659 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4120 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),Z5396,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),(R Z6474 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4598,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1479,(R Z5699 u124 124),Z1479,Z1479⟩,⟨Z2415,(R Z6747 u64 64),Z2415,Z2415⟩,Z3376⟩,⟨⟨(R u1 Z814 1),(R (R Z4951 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z5856,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,Z7191,Z2623,Z2623⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3866,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1107,Z5076,Z1107,Z1107⟩,⟨Z2001,Z6262,Z2001,Z2001⟩,⟨(R u53 Z2820 53),(R Z7731 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u87 Z323 87),Z4282,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R Z1313 u58 58),Z5531,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2222,Z6534,Z2222,Z2222⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z581 68),Z4644,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1531,(R (R Z5747 u120 120) u124 124),Z1531,Z1531⟩,⟨Z2463,(R Z6868 u64 64),Z2463,Z2463⟩,Z3424⟩,⟨⟨Z905,(R (R Z4994 u15 15) u79 79),Z905,Z905⟩,⟨Z1808,Z5962,Z1808,Z1808⟩,⟨Z2677,(R Z7357 u44 44),Z2677,Z2677⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4050 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1157 87),Z5133,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2030,Z6342,Z2030,Z2030⟩,⟨(R u57 Z2926 57),Z7801,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4476 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1340,Z5560,Z1340,Z1340⟩,⟨(R Z2290 u106 106),Z6578,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z633 78),Z4707,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 (R u87 Z1597 87) 91),Z5790,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨(R u110 Z2494 110),Z6982,(R u110 Z2494 110),(R u110 Z2494 110)⟩,Z3488⟩,⟨⟨Z970,(R (R Z5010 u15 15) u79 79),Z970,Z970⟩,⟨(R u68 Z1857 68),(R Z6026 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R Z7448 u44 44),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4092 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R Z5191 u124 124),Z1182,Z1182⟩,⟨Z2078,Z6406,Z2078,Z2078⟩,⟨(R u121 Z2942 121),(R Z7852 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4536,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1407 32),Z5657,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u110 (R u78 Z2378 78) 110),Z6666,(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,Z3319⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u65 Z1689 65),(R Z5836 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z6110,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R Z7530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5031 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z6129,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),(R Z7587 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4104 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),Z5338,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z431 65),Z4551,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1423 91),Z5681,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6682 u44 44),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3339⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4940 u15 15) u79 79),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u65 Z1703 65),Z5842,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u58 58),(R Z7117 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,(R (R (R Z5047 u15 15) u79 79) u120 120),Z1087,Z1087⟩,⟨Z1963,Z6194,Z1963,Z1963⟩,⟨(R u117 Z2785 117),(R (R Z7681 u44 44) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z251,(R Z4150 u106 106),Z251,Z251⟩,⟨(R u121 Z1279 121),Z5402,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z6492 u64 64),Z2189,Z2189⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R Z541 u79 79),Z4614,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1500,(R (R Z5714 u106 106) u124 124),Z1500,Z1500⟩,⟨Z2432,(R Z6792 u64 64),Z2432,Z2432⟩,Z3385⟩,⟨⟨(R u65 Z840 65),(R (R Z4971 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5861 u124 124),Z1765,Z1765⟩,⟨Z2660,(R Z7256 u64 64),Z2660,Z2660⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,Z5083,Z1117,Z1117⟩,⟨Z2013,Z6298,Z2013,Z2013⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7753 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4302 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,Z5541,Z1326,Z1326⟩,⟨Z2233,Z6546,Z2233,Z2233⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u68 Z590 68),Z4676,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1536 78),(R Z5767 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u110 Z2481 110),(R Z6883 u64 64),(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3441⟩,⟨⟨Z915,(R (R (R Z4999 u15 15) u79 79) u124 124),Z915,Z915⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨Z2689,(R (R Z7391 u44 44) u64 64),Z2689,Z2689⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4067 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1164 87),Z5158,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2047,Z6358,Z2047,Z2047⟩,⟨(R u121 Z2931 121),(R Z7822 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4496,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1377 91),Z5567,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2295,Z6606,Z2295,Z2295⟩,Z3259⟩,⟨⟨(R u78 Z680 78),(R Z4724 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1612 32),Z5802,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2499,(R Z7017 u44 44),Z2499,Z2499⟩,Z3498⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6054,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),(R Z7473 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5035 u15 15) u79 79),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1936,Z6142,Z1936,Z1936⟩,⟨Z2753,(R Z7622 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z192 1),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5366,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2093 57),(R Z6448 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3001 57)⟩,⟨⟨Z456,(R Z4566 u106 106),Z456,Z456⟩,⟨Z1453,(R Z5689 u120 120),Z1453,Z1453⟩,⟨Z2403,(R Z6706 u64 64),Z2403,Z2403⟩,Z3353⟩,⟨⟨Z758,(R (R Z4944 u15 15) u79 79),Z758,Z758⟩,⟨Z1720,(R (R Z5847 u120 120) u124 124),Z1720,Z1720⟩,⟨Z2608,(R Z7157 u64 64),Z2608,Z2608⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1097,(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),Z1097,Z1097⟩,⟨(R u110 Z1968 110),Z6226,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2789 117),(R Z7692 u44 44),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4174 u120 120),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1296,(R Z5408 u120 120),Z1296,Z1296⟩,⟨(R Z2212 u44 44),Z6502,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z554 4),Z4632,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,(R Z5735 u124 124),Z1505,Z1505⟩,⟨Z2439,Z6829,Z2439,Z2439⟩,Z3412⟩,⟨⟨Z877,(R (R (R Z4975 u15 15) u79 79) u120 120),Z877,Z877⟩,⟨Z1789,(R Z5867 u124 124),Z1789,Z1789⟩,⟨Z2666,(R Z7277 u64 64),Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,(R Z5105 u106 106),Z1121,Z1121⟩,⟨Z2023,Z6310,Z2023,Z2023⟩,⟨(R Z2881 u64 64),(R Z7761 u44 44),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4390,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1332,(R Z5550 u106 106),Z1332,Z1332⟩,⟨Z2238,Z6558,Z2238,Z2238⟩,(R u110 Z3200 110)⟩,⟨⟨Z619,(R Z4684 u124 124),Z619,Z619⟩,⟨(R u78 Z1546 78),(R (R Z5776 u106 106) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2485,(R Z6931 u64 64),Z2485,Z2485⟩,Z3469⟩,⟨⟨(R Z941 u27 27),(R (R Z5003 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1831 4),Z5994,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7428,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4078 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1172 87),(R Z5169 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2055,Z6370,Z2055,Z2055⟩,⟨(R u121 Z2935 121),(R Z7831 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1390 91),(R Z5573 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2319 u46 46),(R Z6626 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u78 Z684 78),(R (R Z4909 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1620 32),(R Z5819 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3506⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z6070,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2734 53),(R (R Z7482 u44 44) u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1946 u46 46),Z6162,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2757 53),Z7646,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4116 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1254 57),Z5383,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),Z6458,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z478 78),(R Z4584 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1470,(R Z5694 u120 120),Z1470,Z1470⟩,⟨Z2409,Z6725,Z2409,Z2409⟩,Z3372⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4948 u15 15) u79 79) u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1735,(R Z5853 u120 120),Z1735,Z1735⟩,⟨Z2613,(R Z7171 u64 64),Z2613,Z2613⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1102,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1102,Z1102⟩,⟨Z1984,Z6250,Z1984,Z1984⟩,⟨(R u53 Z2809 53),(R Z7722 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4258,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1305,Z5521,Z1305,Z1305⟩,⟨Z2219,(R Z6530 u64 64),Z2219,Z2219⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z574 68),(R Z4638 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1513 32),(R Z5743 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2450 u79 79),(R Z6843 u44 44),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3418⟩,⟨⟨Z888,(R (R Z4991 u15 15) u79 79),Z888,Z888⟩,⟨Z1802,Z5947,Z1802,Z1802⟩,⟨Z2671,(R Z7292 u64 64),Z2671,Z2671⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3884,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1126,Z5113,Z1126,Z1126⟩,⟨Z2027,Z6326,Z2027,Z2027⟩,⟨(R u57 Z2920 57),(R Z7786 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4412 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1337,(R Z5555 u120 120),Z1337,Z1337⟩,⟨Z2273,(R Z6566 u64 64),Z2273,Z2273⟩,Z3231⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4700 u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨(R u110 Z2491 110),(R Z6958 u64 64),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3475⟩,⟨⟨(R u87 Z956 87),(R (R Z5007 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1851 68),(R Z6010 u44 44),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7438,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4086 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1179 87),Z5176,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2061,Z6390,Z2061,Z2061⟩,⟨(R u121 Z2939 121),(R Z7841 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4526,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1394,Z5580,Z1394,Z1394⟩,⟨(R u110 Z2325 110),Z6646,(R u110 Z2325 110),(R u110 Z2325 110)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4913 u15 15) u79 79),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5828 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨(R u68 Z1004 68),(R (R Z5023 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),Z6094,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z7512,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5043 u15 15) u79 79) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,Z6174,Z1951,Z1951⟩,⟨(R u53 Z2761 53),(R Z7666 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z4125,Z225,Z225⟩,⟨(R u121 Z1271 121),Z5397,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,Z6486,Z2145,Z2145⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z515 u15 15),Z4602,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1495,Z5701,Z1495,Z1495⟩,⟨Z2418,(R Z6763 u64 64),Z2418,Z2418⟩,Z3378⟩,⟨⟨(R u1 Z817 1),(R (R Z4967 u15 15) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R (R Z5857 u120 120) u124 124),Z1761,Z1761⟩,⟨Z2634,(R Z7201 u64 64),Z2634,Z2634⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1108,(R Z5078 u106 106),Z1108,Z1108⟩,⟨Z2007,(R Z6274 u44 44),Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z7735,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4289,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1315,Z5534,Z1315,Z1315⟩,⟨Z2224,Z6537,Z2224,Z2224⟩,Z3158⟩,⟨⟨(R u68 Z583 68),Z4648,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1532 78),(R Z5754 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6873 u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3425⟩,⟨⟨Z908,(R (R Z4995 u15 15) u79 79),Z908,Z908⟩,⟨Z1813,Z5966,Z1813,Z1813⟩,⟨Z2678,(R Z7361 u64 64),Z2678,Z2678⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4058 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1158 87),(R Z5148 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2032,(R Z6346 u64 64),Z2032,Z2032⟩,⟨(R u57 Z2927 57),(R Z7807 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4478,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1370 91),Z5561,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6594,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z634 78),(R Z4714 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1607 32),Z5796,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u110 Z2495 110),(R Z6991 u64 64),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3489⟩,⟨⟨(R u4 Z973 4),(R (R Z5011 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z6028 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R Z7452 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4094 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1193 32),(R Z5330 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2079 u120 120),Z6409,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z424 65),(R Z4538 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1412 32),(R Z5660 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6669 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3321⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1692 65),Z5838,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7067 u64 64),Z2560,Z2560⟩,Z3564⟩,⟨⟨(R u68 Z1012 68),(R (R Z5027 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),Z6114,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),(R Z7547 u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26969 ok26969)
