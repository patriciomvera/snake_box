import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s33547 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473751) (lf 548869) (lf 548869)) (node (lf 130304812884109) (lf 139650460008506) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 963882476483821644) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 1044957168870866958) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 9297942734051098345516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 15033303140) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056371) (lf 1153043560464629782) (lf 2056371) (lf 2056371))) (node (node (lf 118207768879251) (lf 102258474139655) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029082) (lf 963865983809404974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804653068439) (lf 855780694478536752) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513900345131196) (lf 7305757426680649449520) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88858040197222780681601030) (lf 95669054717996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 116554273030198) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 6493947545257412608012) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457325) (lf 1153030369009254462) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3375461) (lf 1335435) (lf 1335435)) (node (lf 91277957943849737030778894) (lf 126457662455886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 9298113889528636407886) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1044936278552281108) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 12483338298) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322458773) (lf 837764096207568940) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 1022401787338113038) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549845) (lf 1044939577489866778) (lf 16980549845) (lf 16980549845))) (node (node (lf 102264984453258) (lf 1135009369605242938) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 1035926877187260468) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709622493385) (lf 124809335210040) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310257855) (lf 990906279042613296) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3825541157) (lf 11677384750) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 15033303094) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1044916486940033038) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 1153043563551637572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3375473) (lf 122887) (lf 122887)) (node (lf 8781505959233624260750) (lf 14362214486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 963886876006727764) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 8191048005539336503318) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 917511) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 9298122878036193493036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 1022408384944848918) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783959) (lf 1044936279626022948) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812127759) (lf 1144027563976278094) (lf 1812127759) (lf 1812127759)) (node (lf 1040447) (lf 98963563429940) (lf 1040447) (lf 1040447)) (node (lf 139103053717709) (lf 120958896332860) (lf 139103053717709) (lf 139103053717709)) (node (lf 3416479) (lf 1153024871048380472) (lf 3416479) (lf 3416479))) (node (node (lf 11745468587) (lf 113261777895476) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 7822347331036307374138) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 8191048001141289992206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 140752254074968) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384581) (lf 3424633) (lf 1384581) (lf 1384581)) (node (lf 3959873587) (lf 16912449636) (lf 3959873587) (lf 3959873587)) (node (lf 8191291231262545068174) (lf 1135024762163773526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 7969822184643240591382) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 927837189676056622) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487963) (lf 1035923578652377134) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641372183) (lf 140754333941786) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 1153024869840420902) (lf 2072701) (lf 2072701))) (node (node (lf 12013854883) (lf 138547391594586) (lf 12013854883) (lf 12013854883)) (node (lf 4228358201) (lf 102261292744758) (lf 4228358201) (lf 4228358201)) (node (lf 8523604055) (lf 127558584238160) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 1153040264211398712) (lf 3277077) (lf 3277077))) (node (node (lf 33538124849165) (lf 1835062) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 123157785477178) (lf 15638012101) (lf 15638012101)) (node (lf 1007727) (lf 990895281644470286) (lf 1007727) (lf 1007727)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 8707709976289488486540) (lf 13690945612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386380) (lf 112157702963276) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1663147) (lf 1153003977911222292) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740181) (lf 810742498443296812) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 126451354222692) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 7010555466210603302938) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117657878806662) (lf 8926216246) (lf 117657878806662) (lf 117657878806662)) (node (lf 1548349) (lf 95665028546606) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 140749300326448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 8191201142220318539824) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 112161729380396) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 117654455762998) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 990888684440387596) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457327) (lf 127558114328638) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 97318524477583) (lf 117661971955796) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 123159127474254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 138554371571884) (lf 1044943975133790228) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 5301985295) (lf 14362001413) (lf 5301985295) (lf 5301985295)) (node (lf 9002839869819446395028) (lf 9298077842039919706156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623812) (lf 1022431474152505358) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 1153035864151556122) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 112159112249420) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198956) (lf 1008908583192444980) (lf 138551150198956) (lf 138551150198956)) (node (lf 977398781112287384) (lf 140749837197368) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099733975230) (lf 999920075367235632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416524455) (lf 116559910174766) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 126451354222646) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 6936651389728249266190) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 140752253927494) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 7583703085) (lf 819290) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 116555749474388) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 6494001593950499291158) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 1144008871808548908) (lf 3825655849) (lf 3825655849)) (node (lf 8117540287063797563540) (lf 1022431474689376278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206716105818200) (lf 140752253648932) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 6375530511) (lf 123159530479700) (lf 6375530511) (lf 6375530511)) (node (lf 69823216705583) (lf 1135030263480287284) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 140750105632828) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 1044939579503132728) (lf 3178761) (lf 3178761))) (node (node (lf 11745452195) (lf 15033860148) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 990883187016384526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 140753059430494) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646737) (lf 3539321) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092016033906830) (lf 1135024762163953750) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395718072385586) (lf 8191201127926667378710) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243039678052057092) (lf 1144009971790233646) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 7896044228741662457902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110882003) (lf 1022420480512458788) (lf 122610110882003) (lf 122610110882003)) (node (lf 1711436586065690684) (lf 1153043561538371622) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88253503491431971867082756) (lf 138553498574972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516153) (lf 954875276826345526) (lf 516153) (lf 516153)) (node (lf 140202833862863) (lf 17181671523) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 1153043562746331192) (lf 3277079) (lf 3277079))) (node (node (lf 103915728511147) (lf 16912449590) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 1035930176393625658) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 990896381156114446) (lf 811051) (lf 811051)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 34637904994343) (lf 13691125836) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 1135019264605716556) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 6789194534027151147028) (lf 8389533805) (lf 8389533805))) (node (node (lf 1206988890263601156) (lf 11543830572) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103916265447589) (lf 954857684640120876) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 1144040757645934694) (lf 6107586579) (lf 6107586579)) (node (lf 958549) (lf 1153018271965249562) (lf 958549) (lf 958549))) (node (node (lf 12416393365) (lf 139646903238710) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 1135002771931299886) (lf 33539064504365) (lf 33539064504365)) (node (lf 5973401685) (lf 846777891659677752) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544365527102) (lf 990896383437815856) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1035920284480454790) (lf 11543461932) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55530505183301) (lf 1144031961552699446) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564909264) (lf 1044936278015410188) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277107) (lf 7674737355146901635140) (lf 3277107) (lf 3277107)))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (node (lf 105015105904783) (lf 126458065109076) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854107422429315212) (lf 113257214672974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 1153043560330412052) (lf 7584211023) (lf 7584211023))) (node (node (lf 783705509597364358) (lf 1835141) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638441930791) (lf 9371873825534146887724) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530437) (lf 1022407285298987028) (lf 119311307530437) (lf 119311307530437)) (node (lf 974903) (lf 1044957169676173338) (lf 974903) (lf 974903))) (node (node (lf 516123) (lf 112159112429644) (lf 516123) (lf 516123)) (node (lf 4228341807) (lf 927840486801653812) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844703002698) (lf 855787289937690684) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304291885280) (lf 140753059053616) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15637749925) (lf 11677761582) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821732469624815622) (lf 139646433361974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400238163494748198) (lf 8191029986742780477454) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522875) (lf 1153040265822011472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598057) (lf 3391859) (lf 598057) (lf 598057)) (node (lf 797232803100295312) (lf 17046683738) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609573945487) (lf 1035951073825439828) (lf 122609573945487) (lf 122609573945487)) (node (lf 1657386792662171696) (lf 7010555464011580047382) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10134659219) (lf 837764097616855084) (lf 10134659219) (lf 10134659219)) (node (lf 466985) (lf 1144008871808630828) (lf 466985) (lf 466985)) (node (lf 9003002018649834291348) (lf 127558583762966) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206715971371064) (lf 7010555472807673069606) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 3422855203) (lf 1144030862511161428) (lf 3422855203) (lf 3422855203)) (node (lf 8523341879) (lf 1035926877858742324) (lf 8523341879) (lf 8523341879)) (node (lf 52232909938767) (lf 1022425980218163268) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 1153029269094957112) (lf 3293449) (lf 3293449))) (node (node (lf 12550758539) (lf 138550545711156) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 954865383100809274) (lf 5973286981) (lf 5973286981)) (node (lf 128108541313192) (lf 7010555459613533536270) (lf 128108541313192) (lf 128108541313192)) (lf 3162439))) (node (node (node (lf 7379454317793767374980) (lf 3391869) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 837768498751226002) (lf 6641611587432091074604) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1513254010252525640) (lf 139653010145370) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007251) (lf 1044939577221431318) (lf 2007251) (lf 2007251))) (node (node (lf 117110136316053) (lf 954862085975212084) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559979) (lf 1008918478394589230) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653084887) (lf 127558583894054) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224719037) (lf 7231952435987167510576) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413531813) (lf 139647037456484) (lf 99517413531813) (lf 99517413531813)) (node (lf 499761) (lf 1144026463994478646) (lf 499761) (lf 499761)) (node (lf 139653010940110) (lf 127558584352862) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195173) (lf 1153029269363392572) (lf 3195173) (lf 3195173))) (node (node (lf 103915728511141) (lf 116560715481146) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214667) (lf 927853679464792140) (lf 5302214667) (lf 5302214667)) (node (lf 1958125) (lf 7674728318260832927758) (lf 1958125) (lf 1958125)) (lf 3342673)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 91276186993368266130636814) (lf 117661569302606) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 9372081008709192351820) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 1153018271562596372) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 12080701492) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 94565516623916) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134467) (lf 1022420478901846028) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 1153022670011826202) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 963872580610506759) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 927840484519755828) (lf 8389107757) (lf 8389107757)) (node (lf 119311441764553) (lf 972878681226281016) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358953151) (lf 990899681972748336) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2751782949) (lf 11543642156) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 7516930102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 140753058758668) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 1044949475913236548) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651750) (lf 14362034262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1144027563506401358) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 6936669408524805292054) (lf 7449927727) (lf 7449927727))) (node (node (lf 927837190347636870) (lf 15435874309) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 34638307581975) (lf 9371900847131911159852) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007239381) (lf 1022420479438716948) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798679) (lf 1153018272636338212) (lf 7986798679) (lf 7986798679))) (node (node (lf 778263) (lf 113258623877198) (lf 778263) (lf 778263)) (node (lf 516151) (lf 954862084565925940) (lf 516151) (lf 516151)) (node (lf 104576584825607806998102042) (lf 891816086956720188) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249059040) (lf 7969840217733447778360) (lf 17249059040) (lf 17249059040))) (node (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 918836584605384762) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 6789095451536813932558) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375425) (lf 1044957173300052048) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384583) (lf 3539315) (lf 1384583) (lf 1384583)) (node (lf 97318323159184) (lf 16913268860) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609439662223) (lf 1135023662652325972) (lf 122609439662223) (lf 122609439662223)) (node (lf 958563) (lf 1153018271696814102) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 1135001673023848492) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 810743594062610478) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232775721031) (lf 1022435873004388378) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 7010591501604692099110) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1144031962022789206) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 918836583665713206) (lf 139650796044462) (lf 139650796044462)) (node (lf 6376087631) (lf 1022439174492110918) (lf 6376087631) (lf 6376087631)) (node (lf 3260685) (lf 8191291218610912624696) (lf 3260685) (lf 3260685))) (node (node (lf 33538124898317) (lf 13825065014) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564270279) (lf 9298122885732774887482) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 1153018271159943182) (lf 893027) (lf 893027)) (lf 3342663))) (node (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286629) (lf 7822203208151649861676) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085573265) (lf 1135033558256894042) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023635) (lf 1153035863883120662) (lf 2023635) (lf 2023635))) (node (node (lf 954862087250813060) (lf 98964972896308) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911276715) (lf 8486430111093989425198) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804250415255) (lf 1022420481317765168) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664527069) (lf 1044936280431329328) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 810742502000967812) (lf 138547391594608) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4765294659) (lf 123159127375926) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490653) (lf 1152999579327774732) (lf 141302345490653) (lf 141302345490653)) (node (lf 3260711) (lf 1153040264479834172) (lf 3260711) (lf 3260711))) (node (node (lf 130304812916909) (lf 12483067962) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 954875277229064268) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 8191327224318187470862) (lf 1958115) (lf 1958115)) (lf 3490133))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 6936768500368374268044) (lf 113263388508236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 963882477960216652) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 1153043559927758862) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 3441023) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337364) (lf 9371729710346070769708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229322190992) (lf 139653010145380) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 140753058840598) (lf 1859795) (lf 1859795))) (node (node (lf 83573018345606) (lf 112159112134710) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227824150619963546) (lf 963865985285799982) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061571270) (lf 120958091026480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 7674692308155511570480) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811084653856798556166) (lf 98967589650476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 123159530078262) (lf 14161600707) (lf 14161600707)) (node (lf 141302345474265) (lf 6936768482219049484300) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522861) (lf 990906279982137406) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 105015240155307) (lf 13825343566) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793800333) (lf 9371900865823608832078) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 1153022669609173012) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891447050372) (lf 12482723847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 918828888023990316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369429) (lf 1022408384407977998) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549813) (lf 1153025968546758682) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403070090) (lf 1144016568860000314) (lf 10403070090) (lf 10403070090)) (node (lf 139100905971885) (lf 98963563135028) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709622493337) (lf 120958628094008) (lf 123709622493337) (lf 123709622493337)) (node (lf 140203773386943) (lf 1044949474571059248) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825606697) (lf 102266258800686) (lf 3825606697) (lf 3825606697)) (node (lf 954873085387358340) (lf 138553498501174) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859747) (lf 5682272792713718054926) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 140753059217476) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 9298122900026426048596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1044919786011836438) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 1106032) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 123156845772844) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 846759199962005526) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 1153022670682914852) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228079639) (lf 1144027563506122759) (lf 4228079639) (lf 4228079639)) (node (lf 4228341815) (lf 1144013269855060020) (lf 4228341815) (lf 4228341815)) (node (lf 1135030266232471756) (lf 999902478013808700) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3514795) (lf 7674701319752812838968) (lf 3514795) (lf 3514795))) (node (node (lf 11611234467) (lf 116560312827956) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 7896134307331279798330) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 1153006176531857422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 1153043564893814872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3449251) (lf 1646725) (lf 1646725)) (node (lf 3691405347) (lf 17046683748) (lf 3691405347) (lf 3691405347)) (node (lf 8781587041621250719886) (lf 1144037465016746070) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 8191183113528157863958) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1035923580733145134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 1135002771930923054) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038939215151174) (lf 1022413883442593828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756268) (lf 990896382766727206) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8338730055520019054755) (lf 139646903238746) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228358193) (lf 1035930175722176566) (lf 4228358193) (lf 4228358193)) (node (lf 8523604047) (lf 1022439175700070488) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 999920075904106552) (lf 3293461) (lf 3293461))) (node (node (lf 90673421238059478307651620) (lf 819254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564335817) (lf 1135030263882940474) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 8191201123528620867598) (lf 909387) (lf 909387)) (lf 3408207)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 8707709974640019669132) (lf 15034056780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 1135019264605634636) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023323630321834) (lf 6789095454835348815892) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 98964972404743) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995749) (lf 837764092583657516) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 1144040757645852772) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7231916395095520575514) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 8926298166) (lf 10268893333) (lf 10268893333)) (node (lf 4094124085) (lf 1135002771931217966) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061472918) (lf 140752723509296) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 1044938479454617648) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338427555) (lf 113261241024556) (lf 127005338427555) (lf 127005338427555)) (node (lf 46734143692867) (lf 1035945568885194806) (lf 46734143692867) (lf 46734143692867)) (node (lf 1013431976714764496) (lf 1044931879968833548) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522863) (lf 140752253861950) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 14227816532) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 113257214591054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1153030366190682132) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431691) (lf 14362386518) (lf 113809185431691) (lf 113809185431691)) (node (lf 9002857884217955877012) (lf 9371864818334892130348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063486623764) (lf 1022435872199081998) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1040503) (lf 1153040262198132762) (lf 1040503) (lf 1040503))) (node (node (lf 102264984453258) (lf 123158993608780) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150149804) (lf 837768493448773684) (lf 138551150149804) (lf 138551150149804)) (node (lf 1008925627905540248) (lf 140752723574840) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099197104318) (lf 127558114213936) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637749927) (lf 117659421818926) (lf 15637749927) (lf 15637749927)) (node (lf 47834057990211) (lf 1135033558256894006) (lf 47834057990211) (lf 47834057990211)) (node (lf 1892455) (lf 7010438366023221690382) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 140753059233862) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3506545) (lf 1237127) (lf 1237127)) (node (lf 7583703081) (lf 15435874394) (lf 7583703081) (lf 7583703081)) (node (lf 122609573945543) (lf 1135023662652145748) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040714415) (lf 7305658333195195957270) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 783720902088310828) (lf 1543675923) (lf 1543675923)) (node (lf 466999) (lf 123156845854764) (lf 466999) (lf 466999)) (node (lf 9003002018649834406036) (lf 1022435872735952918) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716105818168) (lf 140753058955300) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10551960982613441822734) (lf 116557158842452) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8523341883) (lf 1144037462735044660) (lf 8523341883) (lf 8523341883)) (node (lf 138553297895628) (lf 140754334220348) (lf 138553297895628) (lf 138553297895628)) (node (lf 3211529) (lf 1153025970560024632) (lf 3211529) (lf 3211529))) (node (node (lf 12550791339) (lf 12080414772) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 7896161328929044070458) (lf 5436416071) (lf 5436416071)) (node (lf 15638249672) (lf 1044926382544830478) (lf 15638249672) (lf 15638249672)) (lf 3260741))) (node (node (node (lf 1384601) (lf 3187075) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 16912449648) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1144031961552912470) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1153024868766679062) (lf 2023669) (lf 2023669))) (node (node (lf 10182981059645083369476) (lf 98964972421172) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178115550791936065562) (lf 837765194242801710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748167) (lf 127558583877668) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347516) (lf 140753058971686) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 8926396516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516145) (lf 963882476215304246) (lf 516145) (lf 516145)) (node (lf 140202699579599) (lf 17181728988) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522847) (lf 140753059119160) (lf 3522847) (lf 3522847))) (node (node (lf 97318390292621) (lf 17046683702) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 1135009369001164858) (lf 5302231115) (lf 5302231115)) (node (lf 1007659) (lf 8191210130727875624974) (lf 1007659) (lf 1007659)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 138552156323916) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1144026463994675276) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 6936768486617095995412) (lf 7584194637) (lf 7584194637))) (node (node (lf 1207006482449645572) (lf 11678031918) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 103916265447573) (lf 963864884029079596) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 138001326563388) (lf 14430150867) (lf 14430150867)) (node (lf 958517) (lf 6936804518712649908250) (lf 958517) (lf 958517))) (node (node (lf 14563877013) (lf 139646432886791) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860077) (lf 9298194936729743179822) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973385289) (lf 1022420481854636088) (lf 5973385289) (lf 5973385289)) (node (lf 115457101795695841518534718) (lf 8191210149419573297200) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035923583082487942) (lf 15033794604) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55531042054213) (lf 15033122870) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214430691536) (lf 999920072951316492) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375413) (lf 8191246189211708604484) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (node (lf 105015105872015) (lf 14227996756) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 1035941171509903438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 140753058824212) (lf 7584210991) (lf 7584210991))) (node (node (lf 927820697673220230) (lf 1835143) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339772698647) (lf 1008922876306948140) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 1022408384810631188) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 1153043560733065242) (lf 8523800679) (lf 8523800679))) (node (node (lf 778267) (lf 1135019265209892940) (lf 778267) (lf 778267)) (node (lf 516155) (lf 7896161325630509187124) (lf 516155) (lf 516155)) (node (lf 12765696389844703002650) (lf 1022421581634715708) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249059068) (lf 7010609525898806263864) (lf 17249059068) (lf 17249059068))) (node (node (lf 12416589993) (lf 126455514972206) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848774) (lf 1144052852273938486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 1044917586451677198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244349) (lf 999920077514719312) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1188989886728814596) (lf 3424627) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 97318457409704) (lf 1835108) (lf 97318457409704) (lf 97318457409704)) (node (lf 131405666967695) (lf 123159530307668) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 990888685111476246) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 954857684640038919) (lf 10403094675) (lf 10403094675)) (node (lf 101716906541208) (lf 1035922479812231212) (lf 101716906541208) (lf 101716906541208)) (node (lf 1761367) (lf 846761398985261082) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 990888686185218086) (lf 1024123) (lf 1024123))) (node (node (lf 3422871587) (lf 117656670388310) (lf 3422871587) (lf 3422871587)) (node (lf 8523341871) (lf 1135006070466281524) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451415) (lf 127558584139844) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 7969885253729721565240) (lf 3326217) (lf 3326217))) (node (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 963872580879171642) (lf 5973352521) (lf 5973352521)) (node (lf 128108541313192) (lf 990888684574605326) (lf 128108541313192) (lf 128108541313192)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 783720896786710572) (lf 1482805) (lf 1482805)) (node (lf 1513271052884082760) (lf 7517012058) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2007219) (lf 1153025968278323222) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 963869285229969460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 918829989012013102) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110881943) (lf 828759095103651888) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224653533) (lf 7674674293757002055728) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6641602578041397330052) (lf 126452763590758) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 466993) (lf 954876376337989686) (lf 466993) (lf 466993)) (node (lf 139652943757518) (lf 140754334498910) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260709) (lf 1153030368875036732) (lf 3260709) (lf 3260709))) (node (node (lf 97318390243469) (lf 117660227125306) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107521091) (lf 927853680941187148) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 8191237152325639897102) (lf 1941731) (lf 1941731)) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 13825163342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 7896161339924160348238) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 6936804515414115024916) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 1089590) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025301) (lf 1144008871808253996) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1022425976460066828) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 1153024869035114522) (lf 7852564565) (lf 7852564565))) (node (node (lf 6107127827) (lf 102263507599418) (lf 6107127827) (lf 6107127827)) (node (lf 11658900734477227950124) (lf 954862082686631988) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 119311441764505) (lf 1022435875017654328) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304358887647) (lf 1044942877501194288) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288670247) (lf 138550008840236) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 138546787336246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811075) (lf 5682263785514463297550) (lf 811075) (lf 811075)) (node (lf 3522869) (lf 999920076709412932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 8781442908838841073806) (lf 15034138710) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232238784527) (lf 963886874530332756) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 7010456384819777716246) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 15436144742) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 963864884297777196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237781) (lf 1022431474555158548) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 6936804524210208047140) (lf 7986798647) (lf 7986798647))) (node (node (lf 516111) (lf 113258623959118) (lf 516111) (lf 516111)) (node (lf 8523341879) (lf 9371900851529957670964) (lf 8523341879) (lf 8523341879)) (node (lf 123709890928845) (lf 936852083230507068) (lf 123709890928845) (lf 123709890928845)) (node (lf 17249042656) (lf 990895284463042616) (lf 17249042656) (lf 17249042656))) (node (node (lf 3154485291) (lf 12080037940) (lf 3154485291) (lf 3154485291)) (node (lf 127008023109831) (lf 1008918479199895610) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 7010456380421731205134) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 1153043564356943952) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 17047486590) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1144030862041284692) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 6936804516513626652694) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 810743599364210734) (lf 12013723795) (lf 12013723795)) (node (lf 12416516248) (lf 810743597954924590) (lf 12416516248) (lf 12416516248)) (node (lf 52232775720983) (lf 124809334964250) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072827) (lf 1044936279760240678) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 1144031961552699399) (lf 11476967587) (lf 11476967587)) (node (lf 17047216314) (lf 927843783054671926) (lf 17047216314) (lf 17047216314)) (node (lf 8523604059) (lf 127558584156230) (lf 8523604059) (lf 8523604059)) (node (lf 3178773) (lf 1153035866164822072) (lf 3178773) (lf 3178773))) (node (node (lf 33538393350181) (lf 14227767350) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 102262098313274) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 7010591488410552565774) (lf 893003) (lf 893003)) (lf 3375437))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 7895990184446622285868) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085556937) (lf 138546787516506) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 999920073622405142) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1135006071070359604) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 927837188266770478) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631447) (lf 1130506872374657072) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664395965) (lf 1153022671488221232) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 810742502202318980) (lf 139646903238768) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13356277955) (lf 113256409186358) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 7231790286609372577804) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 140752253845564) (lf 3309863) (lf 3309863))) (node (node (lf 130304007577741) (lf 126456320278586) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 1008922878454431820) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 999920073085534222) (lf 2056431) (lf 2056431)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 8707709976289488486564) (lf 116561923440716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 9298122895628379537484) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 140753058775054) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447603) (lf 810742494550982700) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322158224) (lf 139653010145392) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859763) (lf 6789194537325686030362) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 116557158711350) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 9298122879135705120814) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8191327264458147414166) (lf 124809335144496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 7969840213335401267248) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120682653817520134) (lf 11543167020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 1135023662652096566) (lf 14161633475) (lf 14161633475)) (node (lf 141302345474257) (lf 7231916387398939181068) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 1153035866567475262) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 97318524510351) (lf 138552290541646) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 963883575995449422) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 1153024868632461332) (lf 16980484269) (lf 16980484269))) (node (node (lf 918828891648401540) (lf 12483354682) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759972) (lf 1008918478260371500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 846754801915494414) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 8191291202118238208026) (lf 16443416757) (lf 16443416757))) (node (node (lf 12483518610) (lf 927853682350473292) (lf 12483518610) (lf 12483518610)) (node (lf 103916332548268) (lf 1135006070465806388) (lf 103916332548268) (lf 103916332548268)) (node (lf 1008925627905638600) (lf 999900278990553144) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9445881521099734106334) (lf 1153035865627951152) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342766245) (lf 112161863598126) (lf 11342766245) (lf 11342766245)) (node (lf 954875284410613892) (lf 126450683117622) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604257418382426180) (lf 6493929531958414721038) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522871) (lf 1044949476047454278) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 3288719405) (lf 139652339056726) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644899552838074382) (lf 123159530127444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 1153006177068728342) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 16912523388) (lf 14027202705) (lf 14027202705)) (node (lf 3825655861) (lf 94564711612460) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 1022420479572934678) (lf 121510330671253) (lf 121510330671253)) (node (lf 139654554501334) (lf 990895283120865316) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 6375858203) (lf 963886877416013908) (lf 6375858203) (lf 6375858203)) (node (lf 69823216705591) (lf 123157382725684) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160135106764) (lf 127555966099516) (lf 123160135106764) (lf 123160135106764)) (node (lf 3547567) (lf 990896383974686776) (lf 3547567) (lf 3547567))) (node (node (lf 12550774955) (lf 117659824472116) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 927843783860142138) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8781695141208057757862) (lf 7674584203072756809742) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178821) (lf 140752388325470) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 3473785) (lf 1253521) (lf 1253521)) (node (lf 92484965266054652776169490) (lf 15435956326) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297806) (lf 117655261184086) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811059) (lf 1153022669743390742) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 95666438012974) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1144009971319881774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151126) (lf 1022418281489170468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 1153030367398641702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 139646433181703) (lf 1351717) (lf 1351717)) (node (lf 516157) (lf 102262098051126) (lf 516157) (lf 516157)) (node (lf 123710025162959) (lf 127558584303704) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326229) (lf 127558114279480) (lf 3326229) (lf 3326229))) (node (node (lf 90673421238059478307651596) (lf 15435874358) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077641) (lf 1135009369001066554) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 1044938477172916238) (lf 909355) (lf 909355)) (lf 3440975)))) (node (node (node (node (lf 548899) (lf 3293529) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 13691027532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1144026463994593356) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 8191048004439824875540) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 11543085061) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 918828887084285996) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 139646433362020) (lf 6107603027) (lf 6107603027)) (node (lf 1024117) (lf 8191147086930162090010) (lf 1024117) (lf 1024117))) (node (node (lf 12416393367) (lf 8926396470) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 1144009971320176686) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 140749300523056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 1153024870511509552) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 783718705347707014) (lf 116559775957036) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55530505150531) (lf 117655261069366) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153045214564942040) (lf 1153018271025725452) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162419) (lf 1153043563148984382) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 131404458762415) (lf 15034122324) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 1135020364117262414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 127558113984532) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198713999) (lf 1106010) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424645268) (lf 927836087278747692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308434414017740820) (lf 1022439170734014478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974951) (lf 999920073890840602) (lf 974951) (lf 974951))) (node (node (lf 221207) (lf 112159112331340) (lf 221207) (lf 221207)) (node (lf 1564735) (lf 9297996781644673400884) (lf 1564735) (lf 1564735)) (node (lf 1008925627771322520) (lf 140749837393976) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9408965512754617893054) (lf 140752253747248) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11879653541) (lf 11677679662) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 1144040757645852726) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219142) (lf 7674521152677973508110) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473723) (lf 990910679236673616) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 97318524526761) (lf 917594) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405666967751) (lf 1144030862041104468) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856716849) (lf 6789194535126662774806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 810742499852582956) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 123156845953068) (lf 3825639465) (lf 3825639465)) (node (lf 9002984002601856041108) (lf 124809334931478) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338862694456) (lf 6789194543922755797030) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 2617548835) (lf 116557158940756) (lf 2617548835) (lf 2617548835)) (node (lf 4228309039) (lf 98963563511860) (lf 4228309039) (lf 4228309039)) (node (lf 1135030266232471756) (lf 127558584090686) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227913) (lf 990899682509619256) (lf 3227913) (lf 3227913))) (node (node (lf 11745452171) (lf 126455917625396) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 954865381624414266) (lf 5973286983) (lf 5973286983)) (node (lf 15638249640) (lf 6789194530728616263694) (lf 15638249640) (lf 15638249640)) (lf 3293509))) (node (node (node (lf 1646745) (lf 3219847) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 17046683760) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 15033204826) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056437) (lf 990896381692985366) (lf 2056437) (lf 2056437))) (node (node (lf 1243039680132456452) (lf 837768495663366196) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 94905178124557991190806554) (lf 7896125293534955274286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 846767996055027750) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719085) (lf 6936804530807277813808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044227608580) (lf 138547391594596) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4094107697) (lf 112156226453558) (lf 4094107697) (lf 4094107697)) (node (lf 123160269340878) (lf 17181671547) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457315) (lf 7674701321951836094524) (lf 3457315) (lf 3457315))) (node (node (lf 103915460059301) (lf 112162668904506) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107537483) (lf 1144016568390123578) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 1153025967741452302) (lf 614443) (lf 614443)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 34637904994319) (lf 139651667968076) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 9371981929517390020684) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 7674638249566820237332) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270128132100) (lf 11678048302) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859493557) (lf 123156845477932) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916739) (lf 15571116155) (lf 14295916739) (lf 14295916739)) (node (lf 8389566565) (lf 7010591495007622332442) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 927843783054671879) (lf 14564139161) (lf 14564139161)) (node (lf 4094074925) (lf 1135002771931398190) (lf 4094074925) (lf 4094074925)) (node (lf 1549287205854937160) (lf 855785090914435128) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141304358953199) (lf 1044939578966261808) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1035923583015338118) (lf 11543543852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042086981) (lf 6711623734) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 140752253452300) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 1044943978355015748) (lf 3391797) (lf 3391797)))) (node (node (node (lf 565253) (lf 3506535) (lf 565253) (lf 565253)) (node (lf 131404458745999) (lf 138552693194836) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 9371981930616901648462) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 6493947550754970746902) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 1089636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638307680295) (lf 954857686519414828) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 1022418280415428628) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 140753058873370) (lf 8523800663) (lf 8523800663))) (node (node (lf 188431) (lf 1144026464464650316) (lf 188431) (lf 188431)) (node (lf 8523341883) (lf 1008922876843819060) (lf 8523341883) (lf 8523341883)) (node (lf 12765696389844702937114) (lf 882808887701962812) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304291885280) (lf 7231970454783723536440) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15637815465) (lf 11677859886) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768159698950) (lf 7600977394952135344186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 1153003977508569102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277117) (lf 127558114476112) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1187975) (lf 3473779) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 15436873830) (lf 97318457409680) (lf 97318457409680)) (node (lf 113813078204559) (lf 1144037464882528340) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657386792527724592) (lf 8191147084731138834454) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013707411) (lf 94566926204972) (lf 12013707411) (lf 12013707411)) (node (lf 12416614568) (lf 1135001672419770412) (lf 12416614568) (lf 12416614568)) (node (lf 48934106587207) (lf 1022420479841370138) (lf 48934106587207) (lf 48934106587207)) (node (lf 1040507) (lf 1044931881713664038) (lf 1040507) (lf 1040507))) (node (node (lf 3422904355) (lf 117656670470230) (lf 3422904355) (lf 3422904355)) (node (lf 140200551866543) (lf 1144013269855240244) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376087639) (lf 1022431477910601798) (lf 6376087639) (lf 6376087639)) (node (lf 3195149) (lf 8191246182614638837816) (lf 3195149) (lf 3195149))) (node (node (lf 26941055131685) (lf 12482723894) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 963872581550260282) (lf 13490512069) (lf 13490512069)) (node (lf 15638003880) (lf 8191147080333092323342) (lf 15638003880) (lf 15638003880)) (lf 3227975))) (node (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 33538661834773) (lf 7527055302971760164908) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573325) (lf 139646433263706) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 8191291199919214952470) (lf 2056439) (lf 2056439))) (node (node (lf 954846693886673028) (lf 98964972716084) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648923) (lf 927837186790375470) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653501) (lf 990893084902883376) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 774711505958748292) (lf 1135033558861054054) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441185969646010416) (lf 963883575726948406) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 123710025212121) (lf 17181769827) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309861) (lf 7969930291925018607676) (lf 3309861) (lf 3309861))) (node (node (lf 130304007577765) (lf 12482986042) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 9298086866831360507980) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 7969885230639977381902) (lf 1941707) (lf 1941707)) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 15034073166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 1008922878588649550) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 990893083023835156) (lf 8389501005) (lf 8389501005))) (node (node (lf 774698310208405636) (lf 1105974) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996881045) (lf 7822257251347178405932) (lf 103915996881045) (lf 103915996881045)) (node (lf 963886882651390098) (lf 127558583681036) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7852564533) (lf 990896381961420826) (lf 7852564533) (lf 7852564533))) (node (node (lf 6107127819) (lf 1035930175722176519) (lf 6107127819) (lf 6107127819)) (node (lf 103916399665325) (lf 98962086740020) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709622509769) (lf 972878682836893752) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358887615) (lf 1153029268558086192) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825541159) (lf 139649520484396) (lf 3825541159) (lf 3825541159)) (node (lf 117111747289283) (lf 139646433181750) (lf 117111747289283) (lf 117111747289283)) (node (lf 811043) (lf 6493920524759159963662) (lf 811043) (lf 811043)) (node (lf 3359031) (lf 127558114377796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1613957) (lf 3539307) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651726) (lf 14362116182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104501263) (lf 1008923978502946900) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 7674539171474529533974) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 917509) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 1008923975818592300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 127558583746580) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 7231952429390097743908) (lf 7986667575) (lf 7986667575))) (node (node (lf 778255) (lf 113258624057422) (lf 778255) (lf 778255)) (node (lf 516143) (lf 963869283820683316) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 1022431477239513148) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162371) (lf 8191201146618365050936) (lf 3162371) (lf 3162371))) (node (node (lf 3959791659) (lf 102266661453876) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 9298077849736501100602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 7674539167076483022862) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 140753059315792) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1187973) (lf 3375481) (lf 1187973) (lf 1187973)) (node (lf 3691421747) (lf 15435874404) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491791) (lf 123159664345174) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 7010591492808599076886) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 95666437537838) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 927837185984872494) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106488855) (lf 1022439171539320858) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 1153022670817132582) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 8926298202) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 954865381221548086) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364418639) (lf 1022435876628267088) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 990910677626060856) (lf 3195157) (lf 3195157))) (node (node (lf 26941055082509) (lf 14362001462) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 1135009369000984634) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 8191183109130111352846) (lf 892971) (lf 892971)) (lf 3457357))) (node (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 783720899202629676) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 139646433362010) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 140752253534230) (lf 2056419) (lf 2056419))) (node (node (lf 5838921751) (lf 1144013270325116980) (lf 5838921751) (lf 5838921751)) (node (lf 105015911211163) (lf 9298086850338686091310) (lf 105015911211163) (lf 105015911211163)) (node (lf 118211661586583) (lf 855780692867924016) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104127525053) (lf 7010609521500759752752) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 139646433361927) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 1135020364117164086) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490649) (lf 6493929530858903093260) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 1153043563014766652) (lf 3375405) (lf 3375405))) (node (node (lf 103915460010125) (lf 12483166266) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 9298113888429124780108) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 127558113935374) (lf 1958091) (lf 1958091)) (lf 3408215))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 8707655931444491223180) (lf 117661435084876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386436) (lf 1035940071327088716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056363) (lf 6493929535256949604372) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 810742496966901804) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 1144052858850623612) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 6936768489915630878746) (lf 1728691) (lf 1728691))) (node (node (lf 117657945956486) (lf 117656670355510) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227823600260169882) (lf 1035923578652672046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061571222) (lf 127558583975984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 990895283926171696) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 117653784674358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441489) (lf 7674638245168773726220) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408175) (lf 990910678028714046) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 105015240155303) (lf 139651802185806) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 963883576666538062) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 1153029266679037972) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 14228168788) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 918828889500385324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 1022420479036063758) (lf 48933972254741) (lf 48933972254741)) (node (lf 138554908508340) (lf 1044949473094664218) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 12483518602) (lf 963882479369502796) (lf 12483518602) (lf 12483518602)) (node (lf 138551150198964) (lf 1144013269854765108) (lf 138551150198964) (lf 138551150198964)) (node (lf 1008925627905638552) (lf 127558584041528) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445881521099734106302) (lf 1153040263674527792) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11879653543) (lf 113261375242286) (lf 11879653543) (lf 11879653543)) (node (lf 954875284611965060) (lf 139646433263670) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13134604257418382426148) (lf 6789077437138304417806) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359035) (lf 8191327255104513048646) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 7583703087) (lf 1835098) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 1035944469373599828) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 6493992586751244533782) (lf 17114718415) (lf 17114718415))) (node (node (lf 936845489248256140) (lf 16912539772) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3825655861) (lf 94565516918828) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 1022425977131155478) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986683961) (lf 1044943976207532068) (lf 7986683961) (lf 7986683961))) (node (node (lf 4228046863) (lf 116557158760532) (lf 4228046863) (lf 4228046863)) (node (lf 4228341807) (lf 123157382823988) (lf 4228341807) (lf 4228341807)) (node (lf 138553499295956) (lf 127558584074300) (lf 138553499295956) (lf 138553499295956)) (node (lf 3383707) (lf 8191210153817619808312) (lf 3383707) (lf 3383707))) (node (node (lf 11611234443) (lf 12080332852) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 927843785336537146) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 1044925283033186318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 17181769948) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 3506553) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125265038) (lf 1035945569556414550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 679987) (lf 990895282181341206) (lf 679987) (lf 679987))) (node (node (lf 1243022085866012676) (lf 1135002772535476270) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038389123694614) (lf 846766896543399972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065756220) (lf 127558114132006) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 55528894341157) (lf 15033475184) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325425) (lf 1135009369000722486) (lf 4228325425) (lf 4228325425)) (node (lf 140202833862871) (lf 15571116252) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162391) (lf 140752253812792) (lf 3162391) (lf 3162391))) (node (node (lf 97318390292645) (lf 917558) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143177) (lf 1144016568390025274) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 1153024868229808142) (lf 811083) (lf 811083)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 126457528238156) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 1144037464345657420) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194661) (lf 7231862348601457147924) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 11543085063) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 927836086473244716) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 1135033558256975974) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 1044931880908357658) (lf 958565) (lf 958565))) (node (node (lf 14563877015) (lf 138547391594550) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 123156980170798) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 140754334122032) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 7969849220534656024624) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042021443) (lf 1135024762163740726) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564942032) (lf 7231952416195958210572) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227955) (lf 140753059168318) (lf 3227955) (lf 3227955)))) (node (node (node (lf 106501) (lf 3408231) (lf 106501) (lf 106501)) (node (lf 131403519221903) (lf 14227898452) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 1144037464479875150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 140752253517844) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198697611) (lf 1835013) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339772796967) (lf 927836088755142700) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510599237843) (lf 127558583697422) (lf 121510599237843) (lf 121510599237843)) (node (lf 974935) (lf 140752253567002) (lf 974935) (lf 974935))) (node (node (lf 221199) (lf 1035940073407561804) (lf 221199) (lf 221199)) (node (lf 4228341815) (lf 918833287546896436) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 140754334187576) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304359002337) (lf 1153043562209460272) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12416524453) (lf 15033810990) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 138546787516470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 990874390923231246) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506491) (lf 8191327260602071187536) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 97318524526737) (lf 16912449626) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858267791) (lf 123159530209364) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657386792662171728) (lf 6936768487716607623190) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3422773267) (lf 94566925910060) (lf 3422773267) (lf 3422773267)) (node (lf 466997) (lf 1144037462198173740) (lf 466997) (lf 466997)) (node (lf 9003002017000365523092) (lf 1022439171270885398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716105588792) (lf 6936768496512700645414) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 2885984291) (lf 1135023663256404052) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672815) (lf 1144013269855141940) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 140754334236734) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 1044942878038065208) (lf 3260681) (lf 3260681))) (node (node (lf 12550758563) (lf 12080513076) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 1008922877246472250) (lf 5436416069) (lf 5436416069)) (node (lf 128108541313192) (lf 6936768483318561112078) (lf 128108541313192) (lf 128108541313192)) (lf 3342661))) (node (node (node (lf 1646761) (lf 3375485) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 15033303130) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 8191210135125922136086) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 918833288956182580) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559987) (lf 918829987535618094) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610110881991) (lf 1022435873809694758) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719069) (lf 7010591507102250238000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413499043) (lf 139646903238756) (lf 99517413499043) (lf 99517413499043)) (node (lf 499769) (lf 1135019264605519926) (lf 499769) (lf 499769)) (node (lf 139653010940118) (lf 17181925596) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178789) (lf 1153025970828460092) (lf 3178789) (lf 3178789))) (node (node (lf 103915460059277) (lf 113262180548666) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107553867) (lf 7822347340931912024140) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 7305793436785970806798) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260753)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 34637770711055) (lf 116562057658446) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 1144026463994773580) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 8191147083631627206676) (lf 8389501029) (lf 8389501029))) (node (node (lf 1207006484530044932) (lf 12080685108) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 101716973625493) (lf 1035922479140749356) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 846753702403866636) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 8191183115727181119514) (lf 8389566549) (lf 8389566549))) (node (node (lf 972878684850667668) (lf 954865384510095418) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107765) (lf 1144009971320356910) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509781) (lf 1022421581366280248) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304358953183) (lf 1153025970023153712) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1384489) (lf 126455380754476) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 126450683035702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 1153043559793541132) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 8191291225207982391364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 7010555477762724118670) (lf 139652204838996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784583) (lf 1135020364117442638) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 6789095455934860443670) (lf 7449927759) (lf 7449927759))) (node (node (lf 927837190414786694) (lf 1106020) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34638307680279) (lf 9298113870836938735660) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510599237829) (lf 846758100450377748) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 6936768495413189017636) (lf 8523800631) (lf 8523800631))) (node (node (lf 516119) (lf 963883578881130574) (lf 516119) (lf 516119)) (node (lf 4228309039) (lf 954862083760619572) (lf 4228309039) (lf 4228309039)) (node (lf 12765696388194831515674) (lf 1022424880169648188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304291885280) (lf 7674692312553558081592) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15637881001) (lf 138550143057966) (lf 15637881001) (lf 15637881001)) (node (lf 118211393151171) (lf 7822338323837052616762) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288199) (lf 6493947546356924235790) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 140752254009424) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3506547) (lf 1253511) (lf 1253511)) (node (lf 97318457376912) (lf 1835120) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609439694991) (lf 9298194957620464107604) (lf 122609439694991) (lf 122609439694991)) (node (lf 974965) (lf 1044931880639922198) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 94566926385196) (lf 14161191059) (lf 14161191059)) (node (lf 12416614552) (lf 1144008871808729132) (lf 12416614552) (lf 12416614552)) (node (lf 48934106587159) (lf 1022431474957811738) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007707) (lf 1153018272770555942) (lf 1007707) (lf 1007707))) (node (node (lf 87650737709102135901454371) (lf 117656670568534) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819316910) (lf 9372080995515052818484) (lf 12819316910) (lf 12819316910)) (node (lf 69825364451407) (lf 1022435875957178438) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 1044943977549709368) (lf 3244301) (lf 3244301))) (node (node (lf 33538124898341) (lf 13690830902) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399367) (lf 963872582355566650) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 1044931880103051278) (lf 909421) (lf 909421)) (lf 3260743))) (node (node (node (lf 1812045835) (lf 3473789) (lf 1812045835) (lf 1812045835)) (node (lf 29140480991253) (lf 7600842279266732589100) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573321) (lf 126451354222682) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 1044949472826228758) (lf 2023651) (lf 2023651))) (node (node (lf 954862087049461892) (lf 98964972798004) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399583387) (lf 1008919577906233390) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 846773493613166640) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224522429) (lf 8191183127821809025072) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 810740302977712260) (lf 1144040757645852679) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1597507) (lf 113255738097718) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 17181769955) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 1153035866433257532) (lf 3162407) (lf 3162407))) (node (node (lf 103915728511117) (lf 15033909306) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 7896161338824648720460) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 990906276760911886) (lf 1941675) (lf 1941675)) (lf 3473749)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 13825245262) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301325) (lf 954876378217087054) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 8191183112428646236180) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 12482723845) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460757) (lf 1008908582655574060) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 1022399588314824718) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 8191210137324945391642) (lf 7852433461) (lf 7852433461))) (node (node (lf 6107389979) (lf 102263507779642) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 123157382348852) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622509721) (lf 120958627897400) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304358756543) (lf 1153030368069730352) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3288670245) (lf 98967723868206) (lf 3288670245) (lf 3288670245)) (node (lf 7822338331541218279556) (lf 15033204790) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892579) (lf 8191020979543525720078) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 140752253911108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 126458199326806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 8486466160781729382484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 990876590483390486) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 1089648) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 963864885774172204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 1022401787874983958) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 990893084097576996) (lf 17114783975) (lf 17114783975))) (node (node (lf 778303) (lf 1135020364721520718) (lf 778303) (lf 778303)) (node (lf 8523341871) (lf 123157382643764) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218701) (lf 972880880249536572) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260675) (lf 1044938479991488568) (lf 3260675) (lf 3260675))) (node (node (lf 3959808043) (lf 112162266251316) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 990876589946519566) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 127558114541656) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1253509) (lf 3408249) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 917604) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 117655261102166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 7305739397988488773654) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 918829990421299246) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 95663551856686) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 127558583795738) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056379) (lf 990895283255083046) (lf 2056379) (lf 2056379))) (node (node (lf 11476983971) (lf 8926396506) (lf 11476983971) (lf 11476983971)) (node (lf 17047216302) (lf 123157785034806) (lf 17047216302) (lf 17047216302)) (node (lf 6376054863) (lf 1022439175163199568) (lf 6376054863) (lf 6376054863)) (node (lf 3227925) (lf 8191327247407931654200) (lf 3227925) (lf 3227925))) (node (node (lf 33538393350157) (lf 737334) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 123157785378874) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 1153022669206519822) (lf 909411) (lf 909411)) (lf 3490125))) (node (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 1008901985585709100) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229322191048) (lf 1144052852273938522) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056403) (lf 1044957169407737878) (lf 2056403) (lf 2056403))) (node (node (lf 10256777044238822162438) (lf 102263507337270) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150620029098) (lf 9298113871936450363438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976533143) (lf 1022421580829409328) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131228) (lf 7231970450385677025328) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 56628540203047) (lf 1144052852743716988) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 1144027563506122806) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 1153003977374351372) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 140753059151932) (lf 3440941) (lf 3440941))) (node (node (lf 130304812884133) (lf 138550948364346) (lf 130304812884133) (lf 130304812884133)) (node (lf 927853687049044106) (lf 9371900864724097204300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958059) (lf 140752253468686) (lf 1958059) (lf 1958059)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p33547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1e3a387a6a21b1a5430b86e58da61b923c0c8490f01442e19d88cea2131e8443a510787de3f5a882c17f1db11b9e36986e69fcb06fc7f2510383d2182a880c48f0aa614ca3f3c8490fcd43fe2a9870a8dd71bac3d350fd90f61f041ba50fb89d61a223bfc1670efd43e612f8280a1ef09c434448278502209c4248798a1eb06f418690c48eff1a742cb861b048a06ec18a85a703c62094431877ea1e7097416282ba9fef3fdc334478590fe1e12878c19919e143a602990e9012d20c62ff82068f733fc43dc47e59062218c3f250ef9092209a1aec6dd0dbe08ac1ae50ed8c6a16b23a6c85b0e9a014a870d0e100a543ae412886310e9353e1b48d4e831f089c0c7476790d61d9a428c87310a219a23aec86d0eb943a63aa874aa1cf043c08150e5878211a2871c2bd11061e8643187a090a7218c42986688f2b21cc3ca475590da1d523a7c0530e9e202a870d0e10e99202640490e190b61fb24b8c96f12e201c27e8cfd106e9049e08a8070824b049c00f8124a1bf06f418982e8a1bb3f5c34b85db0dc5134617487b10a711326264867109a1436e30f83190dd14366137826d20f920e636e864910711ec63d887c31035435e36e86bf0c821c9a85cc6d9068a21f2853c6bd2171412e36d904aa0bf429c39347ff90c61ffa41bc5ef0c9e417c41b50d5903e1fa2869c0c500e143463e187b0a19f1e8c419c8491065413636c834520994336122821c8e1b1b54386866305c9432e7f8886ea193090c11c50c790de204643f87a710220c3c80050c58db20cbc82650018db20ccc08f90c105ce17b480050c380de0962860c3331fa942fe36f87010ce60bfa3f0c87f0fc142f635986350e1542ee05e80b2a17303f416050b7875a16b285ac1b305b942ce1fa8428a1630f8403850af8e9e014a856c48f09c9427628b909ca1571b7c1aa872aa15316ec2e847478e8e1df2836c62f20d9429e33d82fea14b18bc385483b907617ba851c6c10e4921c636986b50e1d1d063a08870a14311b432950578dae0fb430e9056a13f072c30550838dbe072c1aa86490e5a19ec183506d8dae149c841906ca12342443ff509d8926141a84dc6730d0e132a84cc6df03960d5432482ff0cf61cb2841c8110e161d1c32b9082a12f21fc408506d8dae14d429985e320d91c4636a8710a12b18ec388509390e221cc3dd487d8d6e1c3a293c6d310fa22043a3874110de204c29a85330bb6196c371452581b20422285c52500da149a12ac495092e00aa129c25500ce094a282c50b0cf21412848c8631105423e1fe83fb005542361dd86c30b9211a422f8233017e02c2845c6d50d6618d43865089836a17422d9c5990b65421e2cf864307761b0c2e4508587ea417241cc3550e4d20663a388370bdd086e2f7821b107221cc3c347438e862062841c86f0dc5420630e8fed8aae1b5484086e310de1d1c408887d1fd942062ab83ef0c761b5432b865b0e16120c298507f90e6204a83ec3f907ee00aa83dc70b0907120c4095079804e048a83bc689070b022c1c280e1005541d61908625040941ce1138256a0e30924328506fa09e220a836c6610e1541ae2d085a300551f7642487dca0d314fc3118704a0cf1944832c87110e6210a831cfcf108141863c2905f90fe210282ec627204d416e07e84e6a0b314f439c505791021d04409887d0e8e21bc371865b0a61415631790538daa1c32828c2490ca541160e5823c8f17411443e47458e8a1e2a827c86310610b5e16b85eea09b0984172470b8daa1c2a825c53d0d421bfa824c81110fe1f6a823c811208b21fc437478990921e223a7c83f0e9d410e1bd83be855b00ec0d2815902ed0a8e15186730559410602681a7044e063204ec03703ee027281fc0d701aa1a2281ec26705fd40ee33d86870a0540e627484f10d1140de01c811100e116f62cf85bd0c1540d60ac8174a0670a8c818c1b10ba140be15386a5074540b6027838107ea0ef2815c5a1074140a61ea83d70851409e36f81c50c15409608a83e7203d408e321902187ea182a80bc1c1202d407e02681a900e1407606980f2a0370d5c324835aa033034c08880f2a02f191411d5015809e0f6c03850138b3e1b7435f8688a023403404f86270409403e1798120a01b00dc04e477190da1dc2804c04d2011402e0d2804d02b20642804c191002a01c2803c04d034e064a3e8c86b0fa1401636990030a6a0b9c408865d0dd71d1c43786eaa0071b4c3d387af0e8e1d0c43788190a6614d432d85db0dd5400633385369fff07141058205060a01f4060809e9ffb1b5435b83510e253fee1f280709ff33fe4375886f0e8e1e9c42782e50bd219a27fcc5d90bba19a41728ff790a6218c3d54ff581a203da7f9c64b08d13fc643f87a689071d04440447f88fe01a42414fe38b2e1a7430d8fe29fdf099c1554fed8daa18ec1f7870b0cc214c23e0c7450f813fae08f82ec9fd31ba42ee82e49fc30b9c32e8fe09fcf22043d4c8730f513f9612f82e49fc7059c2d44fe185d217743724fdf8daa204440987470e8221bc44086e30bae1c2a16bc87310710b5616b806b05a93f76346861d0dc93f6e13681909fb31a4c16786cc9faf1b5c24685309fab1b5c08f82e89fa7091431e833f06ea1c347e8c7b91f9f21fc43e4fcd8d421c1a7e5c743110d1736032806b04b1172e2e5806f0b99) (ReplayFast.packedGroup 6 0x6ac2ea51a38926131a8d0c12d1ce5467e1d084c6a33b040c00f80b8a33706ac0c6519982220b4a8cbd07f0a6146561cb87b700a5464e34785a4a32321b4231518f90ae1b248c6c7fb10b9462e40786c8a3130b0c1525187810602c28c2c74110bd460e06c9181821a040a8bfc49b004e0efa8bec29105a945ee34786caa2f306dc2e95177901e205241ac3ef091e20bc41a907f21aa200c29c84450282139a8bac53d099545ce3248239047e07340595171847a08fc0e4819089c7123c2888fd709c645be3ff8814a2db0444079516b83960bfa8b4d15f0a69459e2f98688a2cb020c05c5163a07e03ca88cd1191e5d42de30c90b6a1bb43747f45161910241fc7f4515fa08e1b92431d07f0e82218a8aec6230dfd1d3e3a78514a2b7020c85d5159810602ca8abc47507ea117a8aac6492145454e324872aa2a31694254914f8ff220a28a6c61d0dc5452e34691498c3a44e48a3d0470dc5451605f80b6a2871f9c40b51418c461c0289fc647214544f631185410dfd44ee277852aa273123c899c3ed0a61440632385690e4943b62a083a2a1d304dc6da50e5835a05ea86fc3ef0a61437625487f51029436e06c810289371414281849b020542de1ca85a4a11b1894129505f8c8e1c92817c0bd016d11862fe8460a0230dec1e04fff8e7a1cfa7f5c5110d913fa61f68fd69fcb190c8464fe1805e43a2268c6d909a13f4e01e902e90ff1b7c7ff487d8da63fe2439c6d31fd121b6024913290d7006487248638da64372430c0372021216e3698fe090b31b547e948578d7242da42ac6dd20bd213e36c8fea90931b647f248478b3243b20c7c04d031d20fe36a9100907b1b6486f483b8da6436a416c10d05a5208e36a887c8b6316642d842e98db20ba22d2c5970b49039e01880e68b5b16642d6416b806605aa0b4c03302d10e6601a8398872f00d41cb439b806a0e6a04ac02f012902460178090812700bc0494097805e025a07fc04301fd03ae01880ea830701140c14185808a06120c0c045030103b601880ec82db00cc0b64187808a061a074c03101d10ec602383b0875f011c1d743b5808e0ed21d9c04707651c3e36a870e8fe721cc3f9481f90e6208a3b6c87f0ed91fee43f882c8fdf21fc3fd479d90fe1e72007c83f001d1f2e41f87ca8ef320fc3bc4773907e1dca3acc83f0eb11f5e41f87ee8fab20fc3eb475190b61d423e4c85b0f911d7e42d875e8f87216c3ea47a58f861e923cdc7c30f351e0e3e187828ed71f0c3b54803903e200a3fcc81f0ff11f7e40f87de904b212441d41579092055a40ec849108d203e43188608f2f218c3cb47f590c61fd23e7c86310491ede3db87ce8fe31edc40747d98f6e1fc23e3c7b70fb11dee40e877a8eeb20743ba479190da1f1a3a9c86b0ea51cf6435873c8eef21ac3bb466990b219a23c7c8570cd11e3642a86688edb213c33445ef907a17ba132c79104c91d4e3c682648ea31e3c13241578eda055a029c75300a51d2e3a880528e931d2c029473f8e92014a007c73f001d44de1ca86190d36102c047820b02ca16a289ac62d0b5f16642d751238ab60d2c08f82e70cce1b5417485ed0cc617943898813910221cc4098538a12b1b5484a42e58db20b92176c6d905d90b9e36c82e685d71b6417546e38da61b8a374c6d30dd13f763698fdc8e271b5438945358dae14d229cc6d70a7114c636b85308a671b5c29945378dae14da2d3c5970b4d16a62cb85a8a243013c8914447809e111a88ec0492241439e02590e6a177012485d50ab8c9242aa851c6dd21450276060809c9f9b1b6c7e65043809e410a83ac1c520e914960258524a0d31b6c834503d8dbe40f281ac1a52069406601c9018a03b00e480e418d809a06320c8c04d0321065602681948783013c1e043c5809e0f121dfc04f077d0ef602783bc8787013c1e147298dba1ca2393c6dd0e4d1cae36e872a8e4b1b74392472d8dba1cb20c9c04d032505d601d81749fb701347ed43078dbe0c1a381c6db0e05028e01b80a2813f00dc04f41638b46058a1c3c5a1070d03de01c80f681eb00e407a40f3807203ca05ac049016902e602480b88b93167c2e44ff580723fd2082c04b020904260258108820f012c08340b7809202da058c049016102ce02480b2814300dc05040a5806e0292081c04b020503e601c80f88b8f167c2e345c58b3e17122e1c59f0b8517062cf85c082e700ec0b9417b807605ea0bbc03b02ed05e601d8178874300f41d0439f807a0e7a1d2c03d07490e8e01e83a2874f00f41d342ff8dbe0bfa180c6df06010c0e36f8302860b1b7c18247078db61c1a382c6db0e091c0636d87008dff1b6c37f444980921122815c6d322393a3e01e902a8e7b1cf40074dd79d1e04bc6eb513381620214898c0870c152b56702812f1d692a0656a824704922a0256acb15048a2b52897c3c10b420e0c344512d8c0607440e786892257126424d802aa253180c300808d20d5449e7678eed0566393a892cf4106e63c327e5c027003e0ffa3f4c6d50c76110c3898fcb0fd1112605f84492241111e223912387020efa890c0870165447e024804d0475447636b86d917b9446e30d816703c544661b98f68a1cb008c1fe90e4a22f124c2665115822a0b4a889c3f508c9444600c801b02451bae36986eaa21f3f3c41047a78b3218e435d817f0b5d)) (q (ReplayFast.packedGroup 6 0x219a962c5531fbd4b0e247848b18954b06352825509994afe34786ab0d96219442e90ef1f9e169495ec5d720a54aee7fb8848a5731ac43578b8ea56f1db442e487d84c221f295ad0eb0b494ace088829305b94ac625389c29c1f00c401a80331c1d4abe08882aaa55b08ac1af52ab817a08ac1ae886ca55301b403782daa547019c95152a780ce019416e4c4d891e122c62652a5821a0b6a59dc6910d262cea895d12b0a0d41be359908b20de211a951c06505b54a8603682daa0230f54808529f8d66422c8bd929d901e220a94dc14d02d14a660f98174a52f32f413f8ceaa52b0c2c18a8986a527008c80651e1860a4784180529186a2279a947c1c525122fa2946c11301f14a2e0e28302a51319cc182528784de0c12942c6430c154a0e03e8122a503020c091527f8d460c7c13387010bee0c12131c263149948d619c9234a4fb0d540e588390cf60c1a93dc68d0dcd48ce24592329183186446052618eb21d8292ec25f06160b9a907c06504ad098e1318a570a7a14fc92e920f0e864984536527983960c1a8b3d1670e0149b6355870ea4970464182520f84c6295c29e85670ad2483a24ec0e1093a008c091520fa41e279a91ac0fd0d7a49ba907d235102a1ffc9078a33148248ee35e923290ab0d5442a5003a25a0bfa5f4c62506421c02164c26101fa1af4173836f0579098e5358a5704c60b2440d874321a221e45f4924b17da48ec32e811f2005492e1a0926ca4770c3c91690c097d3295c13182c9102a1ffc3d085670ad2279c19c924b17ae2f1c24780fd0d7a139c1d483ad17d21afc32085c902fa0b2c15f426384c6295c93c849f14da48ec1a09057210221c45118565148149e62a5840114da48ec93bc34124eb218c93688810e861c442f18fd6a47748ec519527381b20412938c12f1bd949be162825d0579492e19c811f249549b644388790e221c3c2eb86570dc549ae08f833310b5400e18783332005216e187885aa4970c3c92552698c4a1c02933c6ab249949963528688a4ab206c3a190d1110e4952931c06501e94986443925fa44e279a92ed23524ba1594907525d8a620fb4508525b82ca169a92cc6430d860eec2e0525787ce175291ec1670d3a169a913c3511045488612e885297e717b417642c98592159491e848f241e2f5c29d811f24410b26164853b244e2fca91ad235091a28ca92ac34b0e221c3c2f2866305d9494e30b86e2a4a31a5c373524f8d461c02918c6ad10a50d1e1a381bf109d48b62ee86e4a457070430542c98592047c5e89107178d486e0b382809fff18749164c1f891a14ca55ac64906aa1cb2460c3950b5122f61f7863f08890eae16586cc859314cc29a848d07de307a131c2630af21cea160c2f50d11098e4f38a570ace15a419c89e7156a14ec90d811b023a22f44608a111482288c07e86bd091e44e440a87a10ffe139c856923107520f341d586bf0c8217240be82c1057e098c1648ffea437279c910881510361d0c3ff876b10f248ac1aa90d710aa0c2490d848f2461486e7ee8c02956b483c91a88150ffe2ad451989b5144648c434b83ef01521afc320921aa457493c4da4ab58e8621e440a87ff06aa215486b86b10d1a0c2491586e5063a187c55a9233157d493e52080fd029602a451145ef8e8a17ba926c6e30f161c3a925c261200549268968304a48f11d4922c3f52487190c8e452418bce14c291fc07b005548f69138532a47714ec50852398d1a1b8a5f9cbf30a6948de31d8ffca46703f4272c51109c948c69188a41144648cc53252358a620fbc511522b8da620543ff923504ba1a649158a64a46b48c45988b3d16a248ce07e83ad09cd48c635d86bd18cd48be0858102a45b187c55350cf8d7605fc3d390cf057548ae2cc86bb10a548a6136818ca44f047c4fe52258a4e1c3a911c1d10605488629a853307da123c6014bf387de0fb45f9521f837a0c4c862521d901e1b3210ec0a90c7e087290dc63f102e1d0c3c487e710f2111437183a90bba17240be8220a4331db443752178f6214d290ac68d2299484e07e90aca4231824104520f891e1234620520d81fa1af4856520b87de02a431f8442a41309841735003a0060b9a903c10f020d48163cd8668a4070fd42b652018352064a42ac6490396215283bc71d0e3241dc81351ff8bda14e28fec24506e947ee24984caa3f3099c15351f785e604928fac563212947ce0ff860aa3e3019429651ef867a08728f6c5db0dc547ae18f8706a3d30c340de82e8a3cf192c30551e5838a0bfa8f1c2670d1147860e5835ea3bf1d0c443870e9fbf1aac7ef51dd9102476e3a086e2a3b3185c34a86e2a3af021405c51d5838a40f28e9c1cf23a3074412a51cf80fe40328e1c6ab2385473624691c0a39711ac8e4c3bb08bd42561a09094a38f1afc32087249fbf1a347ef51c58c3e0c643724fdf9fbe14c42ed85e30dc61e2c38551c18d2e218c7ef8531110247028e1c3410e1d424684884e48f871f0c3f651c18bc61c2a8dfc50f0d9146f63c586e4a37719142e051b982fa0ea42e451b786f60ef28dac12d09c946ce37290cb05cd1fde1ca84a9080e1f743fb51b18d2a185c40b874321de21e42d386e502ca0c2415151af8d1a1abc2888fd7231620528d6c53f22b946ae32086bf07b20f9c2e051a990a6205429851a78c821afc2e485c1234b) (ReplayFast.packedGroup 6 0x14e290ec33b10460b2c90e8882a38312342ab91c0a7171adc82952538e82494a0bdc1af02f54d169a289b4a4cb167c3619264a713133421184caa70f0c7c9275265892649929c2d1bd0e154e0e0b39204a703123c9bd537d8d6a49361a0924c90af166442b5357a08e14da9a2d35726fa21d44079344a6ff1ac416586caa0b70ea482d537d935e0a0491c89b6a6f71b8c82390dea6f320744d55377a38a41944d5536f8dc64614364536d9e260d94784536b877649644d8850d0b92439c0d59361804a06329adce9302663cf28c7c6310b32463a9a5ce811ed248a60868106a1ff1fec437502390ee35b640e864e937306ac91449b187761b0c28149ad8d6a43fa4d2c2790b4d268e2a08fcc933f167c8114981861e46ca43fc11f1c8920a608f8eae8ff3434444490528fbf4cdc2d3479b8676414a3ccc35f05fd1be699b86c88b531b248c685ac85034d5c3ef86a10d4626c44d4899f050216a439786ef0dda26e44da86ab0c5e0b3c30786cb10ca43bc40e85a50b4e194432789ab07120e540b2824308d626044d292f9085116a6140879b0b521c1431289b51302094c1248f0c8b531e644d187df13621a844d4828120d226941ca861926b6165c351899f0ce64d5c37c89ad0dae12343fc85a910424d843b647f9912620a23cdc79913461f7c4d886a113520a0483489a5072a18649ad85970d46267c339935711261e6c37c89ad0dae12343fc85a9105305940b3887f13011fe641088290eda1fe413a84ac8f371f7c14086a3133e1c14312831513011e663ef86a3133e097c36c89b10d4226a41409069134a0e5430c935b0b2e4d5c4d6848d0eda20842d242818fbe1bc49ad86fb061226c4351899f0d4226a4167934b13460c844d8898102ce186c9ab93610b2e0a043cc87930f3643bc43485a90d9a12846b6876ca6974d6c9ab934b13694d3e82985e505c94d2e12f86d9059e165c30786cb10ca217c877879510a216942528282a1f31e5c40788530506128c36650718d9635d64078844936709240f149a7859e43e23efc7df0e5e26e44da862f0d564d5c9a79053134e220a4d5c61520e1269e407934b0d950b8e2f482e310a11f7e4da935b235a26949ab86131aea1c0438189b10be217d429e89a9135a0e5424683ed0b4a208441490970ff61f7c3fc8531080e12a42a7846b08da14444d389ab08be44fc92183a91372211c4d94d759aea189437e898104a60924796535b8d5a4ddc4d94d75a6b626b482589a9091a1b5c9ab8d7526da26cc9b7898106462fa44cf89a3059e097c9b593778d5e1aac4d589b90ace471a9b7d35b03a64dba9b6d36d26df260412982491e614d76412878ca6b74d6c432935726894d6e8d689a5135a184c9ab881d26de26cc9ae935b13020c8c5f4899f13460b3c327846d134e4dd44dc86ab066a1b2c9b9d29d20a54d6e40e83ed0612184c9b9935b13454d76317935ca6eb15a48e3535b837a09249ad865126bb26e4318935d238d4dce0e9831f133e094c167824926e30b5477d536f8b56172a9b6c6ad0b324d5c1918be9133e268c167825f26d7214442f86caa40b4b1c12e9204a6d343bc40b5367836205ea9b2c3e1074d4d8e12e876ca6c309744d0535f87c20e829aec569134d4d6e3178335259d4d6608f80fd1c894d5e34789b0a6ab0b2c19790f50f731ee41ba535384920dd29a8c1bd05c94d3e19d89a0a69b1cbc8255345a6964d14365534b859626829a4c10d268f06dc16d53458d6226829a1c62f0d564cac82951d18d0e4c8c8e88304a16711d48595189910a220c877880f0b4e1b2c0b29188a68319ec152533fa662221299ec2671fde0a9408880f4903f207c421486790ce220a91cc61124714cee2d393398d964cde40f885ea4b743bc92d53359f9e414a999c30f22194cc640e8650a65f443c2d3532d861e1ba2995d0630c9d44ae23f8487017e11a2080c025003e0404895528584fa05a2816c3c1077a40b4942532981ba036c344532780f602ec806809f25a202c4992c3f50c964c2a219c4a7019603aa215c5f10bfa10b2213c4330bea10aa20ac427082a182a991c26d039e0c12990c3c906f203a49848396a63f00bc07687610eb242bc0018092a63b10641d0531b8b6e13d41e053198e921d7407453178bee18242174467894e0de41cb446188c2119a3b7c6410e59060e0c1876ea6234c442e95315818a121a989c06f262301ac295520f80d6483a889c64722254c3e335867909954c362f885fd085d4c2e313922aa6131edc3b2530787ce174a982c11505b54c0e037806709094c0606c90e6a5ff12ec29650678c22419a97ec06f04ad4bee3088699062e1b9297cc5f50c120812210c6250d461c1a208c4110842182a97bc1b724ad4bd625884bd0d114bce06f807d05ea04a2978c26b05b1060e3bb8182a5df037c34452ed877a11e429552eb82ba05da974c28f01e50a860d88025207e0a840bb52e7834a0632972c44f07854b8e2c0852c8013039c0048090a5c316dc2e852df81a603d296ec0cd01d14b6e03e809e8ec71dd43b152d9897603d296bc48525ab019429552d3897a0e8a968c07b017602ca386cfcf1fe21c32967c6d90cbe20943d688850e19197e32f8665259b414c7f382e4a59706b40bb5067a0ce1b8a964c1af02e94b1e12e82c5050142c601e90b090cf203c36548039006))) (q (q (ReplayFast.packedGroup 6 0x4bc4a3b53a582820ec4727819719f64ea4782811528ee0f9c978d1150ba24bc49324141a8d2384c78582d504e6050478083b11c9e065c01394511dfe4ea49d254699e160b541358197004a33e467d80d7053651a43448ecf0b7316e40c853a989ba014421984a727514e969828f04a153007c80645bfa74a14522dbc5bb032105060cb94891e0a42a42df8e1305aa0b6c139826b00da3c2c1d88e4f00a2009ca288eff094e10cc3b287f10a2a0ec4727802719f233ec26984db290e3c242db94230d12373c07081411d0d16fe0cb802519f233ec088903f05b251a42df8ecea1530b54338866b19f233ec1438eb703323b3c8548f0aa913065c982548787b60f02a3bc11507ce1f4c9cfd4730a554c8622c80b28fa704541f3852887634e7c0688e13032e0324012802719f233ec0ce81a11d9e3adc78581910b7616e47809329055a1a94a288eff076201b40878f05094e1f4c99084d9080251dc78443b19e16065c012819d1d9e06442dd8f01004e068475b8cf919f616e499482ad0d4a514477f837904e616ac0688e1300a20324a438f05094e03ac3ad87d10762134c08354879e16065c92b539fa90e3bb23e9c0d11c2601440cb80c9004a06740d08ecf1d6e3c2c0c885bb0b563c041bc82ad076209cc9cf87d2a90f04340cb82daa90b0374012828702ed51de013947f019203a43b287f100a21454269948105a2373c77694231e02137472780d9021a51dc74354839b9e520609a812f1c9e0364743547f893e129c1cf8efea8fb0654767407780ee024aa3dc6c10ad650f2a3cc3cb075d51de09681071c9d51d61ec83bca8e751cc784857d1e1951ce28b946aa8e301ec05d809ea8df06c480a546b826604e4a35546d81a20412a35ce4f288e3a1a395c6470e5551a60ce81991dda0a5c75b546781a64b62a32c013003601c214cd03f01e90a1e14c82870d11518e1e5843708e15186994942ea8bf0df41d0545d87c6112c27783bca8b7011c1bc9194a8b30a1c0bb54578c86170aa2ac0e102514066149901880ff01fc040860aa8a713cca23545187c20e8a98cc0312631513e01883d3263151360fc8252a89714f4a24c6a10e05511e0879272a88b02ec806544389261432a20c3e30b0e121aa1fc3c906f20ebc1cb87910fa550f6323872ca80311841fa845f261a192ca00484986160cc4424543b8ad62ad2a1cc335037a1c3289fc56b227d50de35b833b058a3f44829442186461082a1ac45508b6182a117c225045e182aa19c0cd04fa039aa18c3e10ba950be08784f302091dc60a680450e921d2c3b8877b02d209140c0542d805205daa15d3a901d150a622b911ca84f1bdc39a5425804602d296cc11325b1508e22c83bca8430084058541f833205340b5541d88b24562a0dc06500d214a2000c7d5215e00041d75419810a089405a541787aa11648db4ffb818a3feaa0ac03507a242baa09c6a302ed504668b83691a65503e102820b0182027aa06c4dd19a1502e1b5836519f120b60d9882c9a2f0dbc1b28d16996b4a5c6a3427b84f63394689827f196950267e7870ea1e343c4675540784fe4a6aa02c76101d1500e05d940180f602c29ecc03b006e082a048d3d30122349c9ec93d306de351a97fd2ff1a260dc467a52ff86de0dcc67c52cb8b464b2a876c11325fd32e687683a09963042c06880f484f709ec65c8279196109ee13d827d19d1024604892a18b3e06dc95085d0a55f0de43e147b385aa4abc16d475f8ebe1eca9ffd29d211500263a687490eae1d7400452b18eba03b2048c6250cde4f6438386030122081410581b32562044416d53eb898a108c1d252b18d0a168433782ab27ce0b7408a92b108460e82958ccbd0cde1a141558d470d0619bc2668d531aca4a5c9584091a77e0a5c13981af27b2074c9f581f3197a351c64e83651a9a4a9466880cb01ce1d843ac809100ea32bc05e93fd8456095a9fdc01900aa027a9fcc297277d4fde08893f583660b6a651c0450082328a9f9c07b01694fc66ba8650a7d74f649f553ef9ac20f4c6b253ed9a0e066c67853eb9a0e4fa61b88d46a7930f649e453e780da4f9a9a1c60f26854f9e03782dc8f8713643e153e581a603da9d7c10b275d4f8e1658b1ea77f168c9df53d9a7a64f629f0cff10f254f7e21493dd803e027a9edc0470086331a9eccd6727af1bdc6bb53d58b3e168c0c853d38b3e172a9e8c71f0e714f3e2f68536a79b06c410351518c320e548a84e8f8b420e8c89e8e8ea797168425b83a29a17167c8bc90891a154f262cf85a109de0f0244bc897113201c244ac893112a01c29e3c417278b0f741d053bb80724eea96bc3e325ad4f0e08880f89a43349c1b98d069a0b34841b98d04a783064411c53bf835e05da685cd2b06e6342a9decd591ac6137466742d3836e0b4a9ddc0d300fa41aa9dcc4bb25194ede40d90d105cd4ed60628484a76718bc3559052a1530f6c85447c387a610dc1d787c308e14ec63ea880aa75f034407953ad892e04129d5c10f09ee4e8a9d4c7650fe21452854c1ab21514e9e1bd83a2a74b1f2c40553a387b214a22dfc5bf03214e869948102a73f1d74073539d835206429cdc0d10216041289ec6a122794e66060900c8b8f069c0da85c6a72f05dc15681b10b854e5613681cf05fd4e4e2e4919b0b814e46313820aa71f044c80e538d891e) (ReplayFast.packedGroup 6 0x1fe61a287f9209952260de834505c9521635f939290930c2c1238848a9071e9415e8ddd826a04e46ee50fd862e091c87e92faa3bb47749c552d584d64b52a40c7af0e8614da4d3c693134d212619887b91091482e2ac920aa8ff434443d86e6a8ef3fc4172524f8646493a966c5570a692e0e1308b828baf175c2ee92cca8e70f9c29641278366049a2e2c6450b8907ce0d681f304b151ae27c8104857721443cf82ba8537044407c829b053151a61e9873ea8cb030c052545d87c614a2a11c6230e0d507e03d92d10c9602c29d8c4d9283e4ec428a541f89b210dc1d753ab804a04129d4c06f00d209629d2c0bf08a245629cfc5f508c94e260d9920f05b51f2601a87c90e9a001c1cb538581820e429aac0bd230d4c868d385caa63f08c4305531b8be217fc1024ffb836a3fea976c08b0112182a973c08b07fd11362da844d077d4b56134802aa5a706d42ea529b818a12028f1c15925cd16fe2df8396a24f1b7c8f15033862e0b3c886918522f5403618693549f5f09a4135908e9f4f08bc780c0bd10d93b3e1f584069d0f09248e28df9a0ca194a6c1c2470ca108fe03492d4846f08fc2ff823699f7191c324864115f133e62cc862d10311da681e86a30b7317dc38340a1814210a21d8c5a107450e4603e900c85431ae4288918e841b1a349c241419bf23ebc21c8fa68143189c80684268003083400084d30ed2393c035810680031da472780d11c2600c410681410192000478080a11e1606ac0d881b71d9e3adc776804504fa16e41068f0b03563b3c02280011e0240cc78280a10ed2393c0688e1300620364743806f0282009c1d8947f0e92360c20080dd8eaa01da050cf0b004e1da472780dd01b64bb478180d11c260364743820d00ce0504064801f035606c40db8ecf1d6e3bb413e90331e0a449c07587610eb21dcc94d941f03a60a8403b83d11b063bfc20d80a080031da4727820d00d601bc0138cf919f600041e683c91e0a3bfc969839109f24ca2000c20d00023adc0d88f0a800352046e78047041a019c00f80b326363bb421a87691c9e03447098141019209f407380010ec14c6e98d820ca5c304cc74347698ed2083403784d300d64b841c88f04a5df0ef4a2b83c081c3038497752e18ed2134c106806f004e137426d92e11e014b8e03a8092a24f08340378027094e51fc9718efe9fa70de4a3c4efd886e51e23b4c04301f6083403381410192009c0968e8701c2037c0698e1300623f4c78192ed215e1da407f813729023bf46e791870466449c98dc1b71e15083610680d301a23a1c0968e4ea5e30f6403852ed878e0f2c7858f0119f233ec1e783d31dfe3c14969931b0d1108361068f0aa5c7105c78352e1a5c23c22819c3d9004e4b8c1de903329054b8e27b84ef25834e94727503388b23c2409c8e4f09ee51aa7e9c01f027252047848dcf0b57114405f80b287670f942ea43b1893e129c77f8f0707c2108c1cf4391a73e14a2143c44f01650836709820d050d0a8620083c707220e8477f4287854203240a09319078e1752106ce13004e127c1068f05094e514477f420d893e0a1c75b8e131e0e0f9c1068e4f01b2043c743852909e604cc784420d8062032410680e704e609f477682d3822a0b4a106c04307ce05040138761215e4bc478083c907963bfc7818417073d080e10185f704190a860128fd2850f0ec41438e4f01ba384c0a08025004e0ecc77f83e128a20e84150849f02ee100413986a5263e4e246c143b39c260a1c72783b10282032400d8013004a16ac1d98f0307ca01c40878f05094e4c647e9c047008a3c042db8ece876716ac1d882871c9e03647438e131fa63c1408783e707653f4e0a080c9003e129c98c8047008204cc7808dcf26423c222d5ce13050e393c06c8e8707620504064802700d201947e98f0307663c142539319008e01040998f011b9e3c2427f94228767384c1438e4f0762050406483b3093e51cc98c852b008e13dc78043b3850e393c67c8cfb0762036c7098031028200949d585291e02134c27c84f3008e5214784873f02ee40cc21b87d10b560eca7e9c06500d2050406480bf1b9e010498c849f094e3c149718f0687630a1c727802719f233ec1e383b11e023f4c77f83d1079e3c14781810f09ee4bb4a324287804e33e467d82871e023f4c77f92c107a20f3c7828f0328ba4e9609c8f08a5830a1c78092c125e30f6c01381391e1213bc970d42329054b0667d8cf9050e3c047e98eff1c263c1425380430282032498c5199803e006c009802525813f4e1ed801f0036004c012802728a209540bb826b0d4a4b8434442879c26010c01881410192009401383b124ae3c141438eff28a2127c0bb82730b7316e40754287806200941438043028216e6857876087630f341e48f051dfe0a861f38025004e51440bb826b25e23f4a143c5b90865050601281970762393c0a08eed03423adc785828707b60f9c1f08f011e0a3bfc1508e13275216e61398176854305047768f0b03423adc0ce8ecf032e009467c8cfb0b720a82143cf0b032e17520a0cf0b0036004c012801f028209540cb8cf919f6466470993a51e020f6c2db8ecf03323adc0bb92e1050d46660779198a74b4e9413982d4a74b050424f83b11c9e01440cb80c901d61d943f893a51dfe4bc478284dd0a294bc61f08cfb022a)) (q (ReplayFast.packedGroup 6 0x3adc2d24ae38372538c571519185964dfc1ba87c110d13ade9b4853695c7127c57186a329921e0438380290c1a0e9475b8a6d0492298c50a83951e313ade5688aab0d360e542d290ef10ca5392571c99d21924ea478341b9a9c64c8c571853f1d6e099c18281b9039626745318a6d142a29449a285970c1e0fb436b863328453ade0bc8a6d232226741248eb714c6059c4e94ae3a9c62b8c13386a30b7316e418254e386121bdc18f8ae30486127c59d8b2706ea1efc3de90ef101e5394a718a6ca9cb4dfc54d4ae395c629b2a71c61514c648f44e954e18c661942733cde1026a399a9d4c24914d941e60119078a72b0df41cf519193a60c544ce50c9862a274a58bc0530fb211c2572c6af0a221b32571c2d5164e53844ce4a83962e2a0c56b42b5856a2b943978ae295cb0ad4537832d093e4e5416a8b272192127c196939515ca45ac0e5830304de1a1416a86df0c8a2c9c091808b0c161bcc1b28f3aa193172ca714f5380de14a215ac2b51ea53d7e0be90c89ebb030c1c84f53867227a27a6d03504720904730c1ad29a91fee3fd8840846f08e411b864b22b1348e2ff86030c12464268cc10f02092c5e1248245162d0ad618f872f0dee0ad416a8b27027e3d8a626cd231a3e1db2284cf5f1cc213847a942b58dee1bd439786f10afa15fc15a81cb15c90ad61968509060e0c7c16a849f16760c8436f8b2715ca09b46268f4d1a32159468d8123004e0ad49cc8427261a0e8c5d9806f0321346e045807d085d346657285731a32192c1fa85111a36182a7a6c59f0c8a267c305857301161b0c68ec0e102453136593849f06d63bd42e680f91c3a4ea41d34509863e0b5424f8b3b0642096c33d868704de03dc5728b27189a34642b28d1d056a17340818f4d0a113476593849f01ee0b5468e8f4da74e38767ae8e1d094e3d3268ec6450b92170428481890baa01b40814d1986722e42626c49f189a1abc28886cd1a3a346495b54e386ca3cfa593c2cf05962c9aa5dc48d0a6d2d560628258856b29a415a94e30c5a18dc61c42b5856a2d5412e8bb0856b52ec16582b529bd538e53686ad0b3252ec9bf886510be2074a6e89ab159153861248ef4a9772a6ca5d8b269507091c54154bb84920b3c77a4bb3847242ec1204b25a076439c286426d84da52541834ae5867a0ce45724ae3865a2ecca5d81c523aa0c0c16a8ae3213215f42b38b24a9771ccca5d909915c552ee399832d0afa159ca5d81cb29820b545928302a9772a0412994bb0a220d947824ae386722b8aa6fc6ad0c5a16bc8c686ca95c70cf457154bb867a2c120f2c61503c930dea5d89aa964b149419c8b25171e0b3c28881371cc12b065608c7b186e31a4356863729bd2b0631686910d5a16bc8278833108a21944d586c90a222b02a6fc3ad106a16caa6ec6d7091a2142a6dcd750d91536616d82a8a9af0904a6ac0bd04b10a8634882a0a9a720cc2d94bb386722eca438c3410ac221c29c5c33b271553461a0855b0e1d533e1a0855b0e21465e4d6848f0aa6465c44054cda92a5322a65c07d0145508e4d5881910811e0629f94228cab183c8778781103a4a640f284050ca9496e347860f134e4ecc121888524b60812a64c26729914e56351939504ce475418094c9a992034c7f792c9054d5326133933d02ea01ac0d780f5054d531e36d86250c16022c09154c58f121e8a9a0c66b2681530e0868104a983072c81e54bf848e269a05cd1650172021418254bd8d2a360ca5dcd7526fd52e631f824503760872a5bc5551d0152d6130811f091e3fdc90454b38ace4552a58c6b71f9e3fc482985e5218952be30b86950b4d360e3198d82a95b00ec030803900be0b6c15154ab8f660a92a54c02b009e5212a53c16f02c5527ea4f86e48bdf269c355836d27c108761f785ef04395296a4a9322a7c3219c9d9533f836e17524d3c62f0c1e4cfc9d943118616059c18893e1134d528e3178315049250daa50c3151319527e86590c4a93b0c3c372886f1fe20cd435b90c50bca46f2a3bc86f0bca51daa4dc55b023e1c4438785e50bc61984268549987b60ef2a4bc69d28b552560108025024545a61f69168a927153c3925071a0e2194285fc625038a42faa48d29d276546f68de9052a6a3156c624431184be0c449a8545b858e1ac436552498dbe4922801c6df20053f962cf8fe4a3bb18448ee45bf87a216faa1cc3c928b54876355921ca31f1ae48c748358ab220d2271c6af09c544b636f912ca25f013c89747f98d6e1fe2743c6111d0d360e3088d82a45f0c34a1c420d8d560832080c05f020117ae068922e85c717ac171548f836e4c1a988c3e72621197e2ef865ea4671af491950dd891a4372a44c261291152163209484a71718bc9c554078332501aa08c2c32821119e1e68466a50b068494242638a9e098aa46c6ad22f5055e2ce815683e703040f9546b821e51aaa45c45122894c761f2931c889b0f6c2264769863e1da28ccc0ef233151660d79458a87706c4a1845b7835616daa0fc6c128754a66307919290af18dc42b528f86424a3a91bc1ad25313ffe3088ffe908f158c91b46b38d66211a0c7c1a7031d02ee05d941ea88b01eca225419817a50629d3c3d5274d4fce05d93f2a7970f7c9e5476f8d7e1dba4d1c623134546de1ea91b6888f0f5c223504387aa410a81ac03b2069) (q (ReplayFast.packedGroup 6 0x20d442b54c78d7e529e2b4943ca907070ca5354818bea18241054d0187ea3402a07c08b1cd21cbc52786910e5e12344f48eff14c14ea6124900ca6db00ec01b8202a6771a441ca937f266e4a62910c76f0b953bfe2cb86d904c24ea276cc11f149d39a639789fe9c9f123408f83ed29023f52201c4030ca5387e186899a8257008c0954e17827a3742272c6af09c9384623d83a29823184c3078c10936f11d41fa842e8257009c095475f81c204aa15ac3951dfd0876358922081170ad4045872f0ebe08741aa89b69c170dc46d4421d843a47543978e0a936f29ac12389b68ebf1cbc10e875f06aa4754705ced105aa3c243b785cb1e91378e1b78da99bba39a409e8da89bbb04e409a8de29b9f3774731813d1b4d367609682bc8ebf393c10e872f093e382c17982fb1c3e1d7c9c4920f25be0a8c0b8825700d217546e78ed91c411d7e179871f1b3a1d7a6e7c2cb13d136761b780011b9d1d7e13982fb05e61c7c0e9872f093e38449518cfd230e1d7c70b813d1b3933f608892de8ebf0bcc16f8cfd01920004073875f0635384624f8ed91c2232c45604ed981ca0a8c1538a6b13d2059434586b126d9387e7278e0b0e3e1cbc70f93551da20b544e889e90d620974a418869292e298270fc72f0e3e3b4416a8cfd01b22b02705ce4f0e3e0874397849f200e0b547688ed9241e03e499d8e0b0266387a99dd0071da229ac4e889e926761a4435887bd06ea09fc9b6cd2514c14cee40789d113d21a44a2d5007838a099c18e83049db31cbc16a8ed11d09393e10e91d50e5e393c16a8ed11e121dbc8038ed9136e27a40bf8a66a3ab0c748ea52e1825a3972784c5791e89393e16a8ed11ddd373e6e78cfd99fa46040818ef700ca04f48c38dcc99fb2b0467e92a3230d373e1b78f09027204f47278dcf24f3040c0329186a14312342ac83ef0a7141d631890a09e5315647f44cfd99fa04e4782c13d1b49394e0bf94de9a2b0dbc782421d8e5e3454397821d06aa266c53589b713d21a44729886526fd394e31993789a0311d42324cfd9dee37548c081351ca9304e79481391ca52b0677b81391c990876560872f043a530416a899b13d2274416583151e650876560872f04a6266c53589b70c2a18cc52781bb1a0233f4397821d182628949b6947b0aaa290a7c3c3551e1f072c1814f05a5c23c22768c2cf13a134564cd824914d52b0624f872f0656345417982f7158215e4782876f04ce3b445408649156a08f411c866b010649e2782c26704a617343248ab525be19ac83a4ed18e5e2b042c185791a2a0bcc7878ed1156a1b042888a429da30bcca4a876f032a26dc53389e902fe3b42560cd1505ee0bcc397832b04ce3c143248f87048608f411c808315821dbc55a866b24f3402ca4a81230322034c0d482a89583345417b8f050c920bcc7c38243047205f411e872f0ad2159c83c9159158201a41de91a714cd3e1e78286491a2a0bdc179872f0656099c24f8f87156a19ac78885cd25be41d69fa8f4d05513e1e179872f0afa159c52185111f0d3c1668a82f30e5e094c5408f109a2b1cbc195826703722a0418489e90d224642212c413084a182a609c6d70e5e1c7c2b48cfd297228920dcc35524f1022e15a81b901161cca15dc5990d7605fc15d40df891a2cea045ca6d0122189419081c50dbe022c13391d50d460c143c081191e72059434880df1a2a034c07082a70d520b0c6098d258c1e4cea68ac0910c4a048ca63807d045a082206fc1c504ce0c1479c8171093e037c96f8f0496770fb429b40df80ca483c96d820881170c8406f8b2705aa127c59d8625038a349408c808b0af214fc83a89d3142a27ac52883ed0d62097436b848d0a6e205440d8853290608ac68a5075a92a3ce410492db00ce05da045c49f06422c9c16a8b3b012218940e2870714c619cc30782ff20ea090c126822d204e022ca72940f07ea289c318865129cf2114407937f13d55396a529412a0eb0c840e2862501221b7c83a8209055a4c9c80b90c98b963d92692c321164e0b5424f8b3b038a18949ec809126460c14181867304b609bc3838579219208b41158d25204d533603f809e9a4b232452889eb211e1b5c24686b1144e520c2ac8d250cd143269ad83711d0b3a140998ef681bf07141908625219214fca668f3901be1e660d6949502ed037e0e2820900fa048c06f8798a9c73ccc1b88eeea99b07141af8302a7531ac495b937ea6d31ac44f550c98642071431287070ce61e6279cd40f00fa082a77fc60f2532207c32841b983721cca54dc49f0a951bbe06080a486fb17c42fe842883730ad436f849f29c606e412981cb1536160c29f86ef0de60df41338ae3a99a0c121bec5cd27ea094c24f8b2701f226748648f331a263ce470d822d094e182c79a837d07492a6e15a8ae30372538c54d86a31dfd3c1616d82a69dff127ca664c1398ea304c5d38691091a0fb429b88151557203c9bf4a9b84862aac54d4e1387be0e8a555c5cd15552b8e15a81b90486538c1298a9b039617341828267155742d459390c91e752a6e5688ad715361a6c307937f10ca43bc40e92990ca20e241ca863115562ac431190b28373538c0dc811915c6160c29f86ef26d229b424f8249299a127c9f290c91c263c142538eff26ca3c2a9b4cad115ae2b245558eb78d36183c246839507da) (ReplayFast.packedGroup 6 0x1b8c437909710ee207454581551fae04cc29b41558bc626aa0a9c03f1a062684200808b0d2e1844371886f212e12340a9950f02aa2d842a787790a61055634b86110dc621bc84b8877103a123429b85330bc60fcc2a787c3135629cc54b86bf1569054e04586970c221b8c43d87c110de425c43a880f091a2b94a88878902a60464626908315c22d6453941538a6e14cc1f7854f19f6054c9a9832d0ede1cb43608b8a82a72a4c539941f151d00fe68189a101161a5c30886e310de425c0c0824b007e153c2b4910716b500fe01f950f0d2e123430886e310de21dc419881d10ea203c0a986dd16c62404320859f05a20b3c34b848d0c221b8c43788771066207443a880f02a6074c20090971fd60554883853107d2178c985864f15d2472c57341558d2e18443718875101e12343fa891510ee20740aa85130d9212a42558663079e0e4c1c580cd0c9e179408e80e70eb61d843bb873d0ee6061c0b6815682ab14bc34b86110dc621d424687f5122a21dc877886f0da61cfc02990af0e961f643db87610eea2a3436389190c622c840aa859b0732247425641558eda206406781550ea52c863698597295e1db40a8816892331a5c30886e310ea1fd443b881d21de21bc24686d308e2193c08d85df01ce1db42568753001a054448c4a8d8d2e184437188750fea1234255891d819a039a48cd4af0731092e0458697091a1844371886f10ee20cc40e8875101e00fc0a987f5122a100484b87890da2144c48c91070a62178c833864f049611c43f689010e9924665b1859f0ab21b744f7932526892456018803509591e26a87808a807f1a5c30886e310de425c24685370a6617b41f485e307e60fbc01f848d0d2e1844371886f212e14dc3bcc5e306e6419a01fc69708021f0c2a786110dc621d440787f510ee2074572877919f6419c32786cb0da2092c23586a90a2611c439687ed007e12b4018874d122a24748e48918807f189c1c48035085a1d3404c803f122a24747f289188ef31a5c30886e3048e21dc3c491ee830326843138d0301161a5c30886e310de425c43a880f10ee2074419848d038a2a3408c900702a6060416786dd1642267c3bc8b1883031a5c30886e310de425c43a880f15ca0604626c54f0ad2159c8838b74830304640e286270d2e1844371886f212e123436e908303022b844cf8add0ef3156486f41818232401c62641538da6166431686ad0b5e54446c1876d02a60b3c16880cf03021de41324a8d9342189c681840101161a5c30886e310de425c43b881d091a14dc29983e90bc60fcc1f7854f0f86360c67d9513151a409a3e1c6110dc621d44078877103a20cc35685ad0c9e1f0c364551399f6409c2cf8ae0a3df04f48f755118d5a1b2a681d51501152d66a889352951b19dc55a49a1811654544eb8b592a2a2a34a8986970c221b8c43790971fd2153c08c908304a60fb424f86e10a961a5c30886e310de1b4c4c289a1049206ec3198d031031545634b86110dc63d8e555887496c304648419344951b1a5c30886e310de425c43b848d01be14dc2f19515103a26ac5464b59893e1b842a5848d0d2e54645ac8b612a26275c08c86970c221b8c437909710ee20747f4854f2106347e6c19344989b26ec4f282cf2a2243f25b0c6110dc621bc43a86d305961ac416a8d1f189a087412d89bd02320714183871f02663d8a5acc1190d2e18443718875101e21dc877900726fe2d64a7f8b60aa331a5c30886e310de425c43a80df1556275aa8bc33d21f9544e34b86110dc621bc84b9512a6a70c649a9551590ea203c34b937eaa2753945ac5511865a1dbaa87c6970c221b8ca86c8772a1720746c150a1823e42823d8c11f01be1ec492e50f7804e00a487b550988da3b3aa83c6d904c243d435e8ff6a81f1a6c87790b68117503c0458a6caa0b53ac87a5503865e48227f5c6911fd5536ea6d89aa85d314dc2f682e895cb1a4457255018c6253a2a7fc395253153f603e81289fd71abc7f554f98cc60a0a415c06d0f0701ac2ea41e38c2a169c41587cf0f0621140f194f78bca1942413c61502ce34942d38663104d53a6236864ea6bb18c4307839508da4a6440fc81f0c9d022ea07808b13d53cce904879505c71eac29b85e710a5022ea07808b05c63cca8c8c5cd27e93cce500864da7522672171d40f13d653e4a0794f70c9a0c244e994f10f5643141718b4f891a2942326d4f729f20b54a078b270e66022c79981c1169e14fc2c286b1065e098436c869113a6294450a830b29d212341f686131a223cdc1ba82e30c9a4d725a7c6250d222d3c0b2820504860cbc4e9830b23212d3e35886911a4a2d3c1858f3a9e670cbc16a8b2706b23ccca7dc30b13a553e6a7b940f0e660c8c351878113d61a44130832f0d622854528848d023e1e5406f54f78116503c5004c378c5a30daa4bc7ab05c643129f8c60f27e2525a3dcc1bf048e1ee4172548384d2520aa7ac6410d7e170aa79c6471a0153c63488aaa85c753b4358869105c653be42f937ea9db0c2c348832f241253ae55587aa8f2b1b6440a881b10a643442f482ec89470c2c12f82cf06661a44358812d057a1e7c3d287a90f2a21a486282830d9a128c17154e98d620c2c12f82cf0db21ef43dd90f90f5217a486250f98d2243e21cfc3df073d53960998fe8a9bf19543d64835875a))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb25d1c3f3093e150c2558f7a973f1a441658ba30c3a1b8c43b90ef216e2e7a6b5cae9168934ae83d8fe898bb4ecc88794fe9777047c2ad92550a652d262b08c5c8f630ccc3d84a9f93ee384454f8a9587e62a5452b4b4587e6282a59fcb9f043a2d12594c4ab07e6127c2a28702963f2d24594831717c52b8e7178fc1094e3e7a54fc9e114b227dc3c48a4687e72b8c34883f314b6278419d8a570bde294a411c48317bd0fce5dd86230db62a7c5b182d515c62c7ca8f86d50d56278419d8b3f139235ac6958d291e960fcc17888831046414c315860b07ea30a26b5cae30e712f867a586f71e892cfe54f8b6305aa2b8c5f04b1f953e1a44a8f86ab163e0cec59f865f13ed2f8639c8f40967f2ca459f8261091a19a258fca9f163e197c5af4b93893e151c7b34a9f953e2b8c5c98bba97bf155c8834bbbaa3e1aac52394e514b12e4e3118739270d2de6429907f24812a7e5c9951f16be0cec5bc86a30c462b8c39c8be10e022f7c1918a9e9727547c5bc951914ad19a636a866896f327dc5718735093e151c6b58d6f0d560cd45dd951306b24c94a908b93174647045bc5521948e1e2452c549d8bae5272a8fcae314b5525e24594968f131a443c45409a8122172a4bd49724631b643d49230a39b154c8e65513893e1cd4a89551d8c7a414aa8dc62f0c2246f299ad33510dd216618a885897bf09244d38bdeaa330cd432f93b3110227243d4907f15c61ce431186a30e020c248008a46aa2b120c86f465f866a1aac36a82cf04be0c2c32f90f9185f1eac61746698cbe19a442990d1185f220c9a7465f8bd2197a614cc2f0ac6156c6144c2f98e2156461755138a8e3e2a5a4c30f06162d22a87c13d1bcd53c630f8319237953962ad91cc97770b7c5dd83291ef55386338850ca9b7141c2828499077d09460d38250a13f1b74324909ea92f217c5725363848e419a97ec06925f92c862538f5095c74d4c571936314ae29643488b20a7c73d9c9e18e2ea6c73844571d3530e1212ac5718a590c464e1c4fb53538d22295c30886e310ea203c9bf89e0a56f0c2c4e4524b85aa2d8c7b34a8d951a0c1a924c2f70c1548c633288508f1312343c4522ba38a1b8c30e8aa4a25b0c6456d500387ea10b2268c3ef023e0ccc2ac84d09e670f741d34eff823e037a640d2ed024512ae01f8a47007e295c255803f190212ac413803f1dfd29fe124824714fd3bfe348873b164327dc4e489e11642264c67d8a52964322cc45886dd06422c844d786491dfe340a590cb2114a53bfe86c91c898db0c7c63644ab807e12ac571ca47091a1a445714eb78db21ac419782611e651d7e976875e95c7278477f8a52895700fc523803f14ae00fc39d88270c461a8c36e8691116222cc4fb831f04ce47244d784ab0a2228ec3609003249244b438e949513c20b2c7298a550b3e404c1c2860a8957099c24684ab14a5209e01f8ae3104e38465238c81891a278470889c8904f295c50588270e7531be19091e4904f127c2a28a470d2227dc6378b631326272418a882714a531be3128321038a1c1c529867324963ada571c03f14ae00fc5714b5ba6762a8a571c73b152b127c2a2842115c62d6c54a8acba752278254acaa5152a4cec5654bbb861a264a5adcb5b17752b8e21086a3063e099c38385f715c52e863488c6f168e32045d086d7091a165c8a791fd90ba4dfa8e5d1cb07552a1e1868a8699f70b3c67d51efa8e6476e1f38782a397453c42e51c986aa45aa8a7c6b126c53fe636c82610d624adc1d54fe58c8217027d6c6af256e3faa681c625012248aa3f9c24729c112ae348860f09561b4416182a51a060a9a255c86510be43bc3f985a70956059407282aa9eeb3dd437b8fac9e130f7c1d34ef58c5a1ab4a6d4e4f837a0c341998e4e8ca7091c3294849859e2122708c30b29e2525a329c6330ca5340e07281650956453c2d34cfb862a209a636c35529813136360850297172e2c99d8acb062a2d125c5ca95062a2c7a5b1c2cf27c50eae35883aa96b72d7c99d8bde96b3373c19c871f1bb604d472e4b21848e18cc9f84ae998da2e4c99d8c6e89cb122c2724ae7859627aa570c59924611e26187832f0f112b6e19b91fc95770c5c4e94a97885e38442184a93861e1b4c19782610d7a3fe2547cff10cc92a360e2832a8ccb17a433282e49517047c5284915860e0c0c133832a81170b4477a403f81161b84399808b007e2454199830f0d2e1b9c3e189e694e718fc41249a18c921cb248ac03f0666245248cc6c909424a6248ac08b007e1a5c18786110dca1f0c437881113bd1f0e18787c29203013402785c890fb182410347f58c5a19423e1c86f1fe221d43d082cb0d6209846ce95028f131ac443e477987e621d4373477785962b923a9c2cb13cd1b1e16782cb1645198e3608567156914be2ac9106895b2b6c1228a8889532b1c1228b0887e71ac41f9403f807e279c04586971ec60e2a1f9c25d21f10e2e8ec8a5e85a30da478841878232401a0aad4e501bd00fe01f81550596277a0b6c62d0d5a16ba0aac03f011627d44ef869702aa153c38f856702da061c125c3390301061e55d923310062b920c0d1c521264d4a0b6d1d505aa0ce478441558d2e05b47b1861102aa1ba20b6d4bd1491055e8ed885e82ab0c240a9d099268900fe0458d03007e054c34b848d0c22) (ReplayFast.packedGroup 6 0x1fe401f850505c61ee416586910d622a1c56284a314492b1624f8c2d158a153c2b38c6125862b94401923a958b1a448e38c791ca60a84585915518c12a1e18782e314d51e2630990748a0b0b8c19786910ff214145a18c7e8a0b0b8c3fc878914dd128e24690a085c70fcc13086b105960cbc17187f9007e128c5628a870f721a446068a3922aa14143d482e5037e0a02282d1c705961ac43cf885f057a0eac07d850f0b221b0428283d729b530362b38a38958b0c34a93904d1321128e3fc82e3007e31f49d48ac5094653b25adc48d065e0b2c34886b104c248c43cf82bd025a3ada3dcc7b907e52c361878a6e8f730b8c3dc832f0d222c345a1c30f0f871f0c3734b0d8ff200fc348849f18fe44fc9ba8c6118f24b0c28885991ff11ee63dc83f29593267482689d2958b2b248268b428f730b8c3fc803f065e0b2c35882610f720c245438a51227e28e2543c691292d1ee63dc853f05c61fe401f82610db23eb49d48a870ad2417c33587010c4a2d6c5624a87981a31d23dcc2e30ff200fc19782cb0d221ac413086d9150e0c247d693a90f722c3489f949714712c3636d8ac918ea2c340489325181b4cec6064fad98fa31cc89f85971f5a317a543c7050e06189435182d51e820c2c54342e3865e1a44358848d05c51fe63fc86910d6247041a290592766293285cc6c329751fe61a2905921724ecc9a895252a32416485c87f90a7a3f34312855b068a41649d98c73158e1a3ca825525868a41649d98a56aa33222482c83452766546463d505991021ea487a905915561a3c4ca5059a0b22aac3478691145d2aae5558882a0b3549431287f90e121a847e690590e01549e18589c6aa4b5494444c30f11115496441880f14c2548e347937eaa430c2c4e8551f86f60e825f9c7a920fe2fca554c6131551547626584cf0a420e825f9cbf30a7154662ad90b8aa2b1a8c38154b18a1e1632a2dc69328b5527694c949b0712143c263549b8d1e1b2299ac6db266952261ef84cea8d352742ab9514a49f0ff423252098712133a8fec68f0c32169a891c5170aca1622826c625249d1fe6184834511121fe45278fe7a2463f9ca4d4c2f85960af259cc5e30a712cc682184cc91131ac434694688ff3522418487f9064622244c98345059609843588c2f0f420af438482df01fa04b409c835b024a263c2b28e9e91130d14165830904c21ac461787a1057a1fe4191948911124ecc829863b155d1fe68fe869306120d1413086b1185e1e84a588b3105960af43fc85e520a6222644087a9025a48223fcd04d0ff24344317863511122ce485c4b31a3fa1a4c184834504c21ac461787a1166222043d49209168f0b2c6ce4183829a060c0b54b398a9e2ce45a88b471682154c59e95138926145c4d8548986125224868888921720c24358834504c230bc3d082cb02720af2a58c69123fb0c241a294b123f9534e16f8324a9770eec2864b31a766414c31d8b30a93b18ec2ab8712a8d309841a2949ca79f070411d53938b1a51742c741e783ce07d430553878c9e51a436452478aca491a170c74117460b843735353815222f248cc80f0d22165c48c51bd8bae46f2708c48d1c214cd63258d02a43f1e2c8ec42ed8d6214442aa921285c7098436b811f236a0b8c17640db81b60422375c3130dd6487a850d1b521413fde2aa8ff69c2338442ec85df266a1b8a99ec5f126794d3e30886e2a67b4c3421883dd09094af613382ab01a64cf290cc5972432476292ac3b7070d41ee83d93b285631ac4827880f02da0ac436544e387de138a920c87510de214c84b9240a4974ca4084522ba9a620028eec62f23b947b6805823885db4f3c17646f98df24a628e0c55b1fef0d0c13086d9091a047c8da85390bcf17b42f38ff7109d3846369885110a6220443a8e10a36b0d0c130811f0f29458635590a4907f20fc89bc483135944b6976812896f31b5c385888316f222027d6c69109163eb285bc59f0b9635da849c561236941ee2cb86ab0daa1a44442888321de203c48cc91910a529ce1f78a729f831c9c39486470ad938be2ff82088cd3097c3344e11a57a1b8a6b5cfcf1fe24d3a643d1bf13612e8e83f874123da52ea5d0d147220d2e4e4078fea89c70eb42714b8b8c1e20925b1c15d0d112d163608688967f48bc3be4859859e1aac42c454385161a22255d09322590fce255870907e6127c2a185450e72492a574c3bb0d86190c9c94a9f867e547254ad4d10ab645822a1ca950a851eee72881351ba1150e9a98a588957296c2a18a9f07e6127c3dd831f0956151492547bb8a862d143dd82d516c612ac5c94adb860e209e33d872c8f772a7c18e8993153e0fcc18e8a470d221eec08c80df0e8621e49158a588f772a7c348830904ce06e44f082cb268a2b6c3dd8a590e8245322a1ca5b104e150c5a28a9f0d2212ac16a8b631a5234b47a08ae9091a0fb45c581c50c4a4a3c08c80df102e205487787dd226e2cfa5c5cb8b1741209e2a183f3093e1a8c41385451651086e2cc863902fe086a594c7390e05209e2a186a31651150e1f9849f0a86209c5d182d516c612ac7b34ba38e6a321c5a583171ef5209e24f83f30a862d1454f86911ad6209c39a8c871ef6187418c86e3159e21bc8039097173f046406f4827953e099c24f83f30a862d148e48b9f1746209c7b3938906e2)) (q (ReplayFast.packedGroup 6 0x19b45c086350c5e033c2b1855b1856144c06783f30ac2156c2a78c772a7a317a603cc012a7a301a336c513019e158c2ad81870cde19b490f93252a821fe45cc90eb16d955065ed90eb1771487e5bb87f917892e060c386ab23aa0cb45c051bf8d56487a1a9c0cf0a9e1aac351868b0ce219ac63c856106a62a7c8df8c60a9235244a4d53ff86764ffc9bf553f8c2e4764926c62f0d5621dc43a886f103a203c7e786510d960d9c9d950eba9fe43ac80a51bfa37e41ba289c0cf0ab6144c4d4c6a51889144e35581870d4a144c92689a9243f487c54f524da49a033c3528563142d49361a080cf0a9e1aac352868b0ce219ac926953d2a7e41bc84591bf8752220c281880f237d54fe2ad8c46aa7b192c338866b13620eec92c851d234a1722926c55b0ac230ea289c6a50d461aac345851317092e0690f905290a70684a574751890654c22edc6a51701144e19d82cb27c23162067d1c32a7a5504926953f030e1a8c345888120fe307c24685310bc6176c2cb86ab0daa220c42980cf220e3fa44078885103a43bc1398a6b2a76193c2d3851308e205443f6937f0ea1550692686a30d16470c441880f26fe2e6aa9fc6ab030e5504a9f910d10de3f3c19a870eaa8b15945d155438ff227a2aa0c30f2a7f1fe4a9c553d8d561a8c352868b249a0d04387952f1105493635581870d16185c926553b8d56458494e949aaa731a8c4f4553590ea476276fc55922bd37867838de104263b7aa99c12525b6071410454fb8676422c4fd54938c121154120536b837e29ca8afd15f220d3fde35e8ff6a45748ac27351cd8b963f228d7c6b52399450e19d91dca27346e42734e118c5e1c42646c1870c2e1a8c345866b16f6524c5d04c8b8e7620e241ac6b91069321e8a18f28986353ec8a64c27a5fa4a6a5f3c55522712f564228d82974f123430b937a895712ac8e241878d4a061c5174ba38d1619c46434187aa72061c53183f3174600fc8e34ba587b606c42ea4ba394920fcc53185670a9e54cc51e8b958d1646bc5c985db171321d43714a5d8d461cea3c3c73b238d0b86321936a830f2e24a99868b0f0e1aac31e833f153e53c44408a5d132a29241708ba3030e27e23c3c78714c50b861a486ad1c22422c17088808f0f1c24351878716f700fc39d478787e6297433591012a662e24107868b0f0e2dec5ca89e7186205fc16585591ed248047744b958c724d8a5bdc68b172a0b2c7298a5e8f0f2e2431c833d0cd64404a99868b0a9e159c5bd817f1492123443187870ffa48cc61380a926f617741104b89a68a2f54a9c868b1712322c5f38ba723aa2b4461b8c8c971354e41f9866b0c9200fc3934b7b974a2e545bd84e317112f56a9c953b2a720fcc5f386490cd654d443a87ff17ce00fc60687250a9e278c171923317a954ee1aa8a62aa73292435594e52a6554de279850aaa6b54cc34586e7061e0c2433991c913f14dbe356861126dd43fe308816d21fe1b8a8a1d143241554ce3518a60aa6318ec2ab870a90cf1aac433916097cf2e9c1718be6aa5f203c9bf8b84aa5b1c2401f552b85c6277aa94c64708bd549e31794ceaa4b18bc2b086b50e1554661ec83c0aa27091c3c451478c3a198432b91472265541633086caa9f7419432954ef9c0604d474054ed87da465aa75c2cf0d261b2aa6dc62f232d52fe1248788a97715448a454978e824762a2cc3ef0c76465a9d8c25d0d3e21429a8c46d0ab23a923cdc6b70f354b1e39791ac82af1a4430881571fd511163f38444a5870d04500524183ee4e1275fc045215d34b67938e19094e3c725abc32118fd2d3e1b58f4a8ef31de44e94abb8dee3d923c7c03f07e51e3676186f71d7d1de63bc878d06121a4416a864d14020c843c792c7118326740b38a628f1f097434882cb0d621e4c1f9803f1a5a34a45a7876c8ef3274c528878d0f1e0c2416a8a6f0dae1a441658d290ef11e363c6878f05aa0b2c7a088c1062e29ba460c78d15762d5a3c7c03f0e691e364e983f32482097432686b1007e29443488a0114c6165c24686d70f1a1e3c877874301be046494788c102ce2672920c3f3142a00fc834523d8146532c0e88304a463007c03280f2a3e30f349d851e78aaa45228e0c1cb23cd4626247855121bd42fea5790eb23b119363fc8a5b0ff2193485f869313a542fe3fc864d29f653ac528811f2a05193685f864d0ff229bc8aec68d20ea53ba326c53d08421fe43268a6ca18b0c344ce50bf85c61fe451b5075861e41d2412c3ed104942862478a92a0ef1a341d5885f20eb1ea43a0922d21893f9e1a58fe6830706640c1426d839e09b270fc30f1c3d416619f94be8203015c080503b8aca544a460c69b1181405634b914c9a071b6c6814c118c2230427fcc61b24793f9619090be82bb0574a2c4fd7a02a01c402484609f5b1b7c83b4eb78d1e46223b8c0330ee131fe3128fcc98f717c485145d9891a490437285d90bb6214c40a8fd68bd31afc7f242eb902a206c42990d10bd20baa63ac3df0a5130362b386c116851bae30f86ea96b71a8c8ae4b438e4a406c3944a8780da2a1a572c6a323590b963a382e4958b01a48f84a8780ca12023e1d1d921fe1e9a3dcc6dd0d821a24286903b0a0b043c9d042e385c60fca251c1bf05c90b8e2518b5b05960cbc3fc803f0a0a0b8c3dc86910f862b1463d44a3861e) (q (ReplayFast.packedGroup 6 0x3092289c3f302390e4e08e80cf0d462dec0c3811d23b221bc84b8875101e1a2c9bf83f3023a0014067866b22020e4c32494b3191a2dd21c9c52f15b9099608e81870d1615645d34199867a52e208ec39304ca061c0cc8617023a1a943458bcf023e0c3c1998b8323651286187907687e30984187832f20ea0ba68d9879f05d10e4e13289a886cf540c174c3330d6209845a34265823a1a941328bcd0332061c30b830f0dd221d4407868b26fe176c132c19905d2061c30b811d0d4a1a2c1b3830f0dd221bc84b830f07de0ccc08f855904ca46ca1c7c48f023e14e2174c1870332185c1c7830f0dd221d4407868b26fe0ba42ed438f85d204743528bcc85d3066408e81870d4a1a2c1748367953e2d72174c1870332185c352868b023e0ba41878333236609845b942e9823e061c0cc8617000a1a2c33594a7065a0c3c37491b310de199c84b8ff105d1052e0a5853886270c4c41e90cb22190a7e8e391cc852b091c319907084cb199c29c41998d461a9451a41698d5e0eb431b85a88297206c3b5814a823b04743528a32823b061c35186a50d16183c08e81690fe654bc4224169823a0546319868b26c504760c380050d4a19cc08e8a2b268a472414a829f2362054208ec1870c1e001435186a50cd62bfc6258355156a322c8ea8569156e05446108249023a205a0a8c0050d461a94339866b156a06e4645854f0232159c2b485350a660fbc2478c1a823b18c4998411b84864c6a002c0050d4a033c51b403387b60efa002c0cf000a1a8c5374005830e476400286b104ca0014358811b033221d44078feb00660fcc08e80cf06ce18c40678b7e823b033c5c8403390ee20740c3861702a2194487794af033e0014358868b0b4a0e4c019886f212e1b4c067859704e618ac3a58775029e20641f7811c829f067c0ea814f02d1054600286b110ee207487780cf030e1a2c48986170ca2193ca57819f0b4a0e4c0198b81162d04760678b9c800b046c0cc81870c2e1a2c43b90ef0b4a0e3c1c994af006621d44078feb103a21bc5c086d3019e165c13986c90d960fcc25088532432054408e851320ce193c00283f108e216c43f6895b0e990016a57815110a600cc002874b0eea26ac0b445b188e216c43f6924712ee1d321f8d0970da60fc4315c52f12c90fc601993870e961cf43ba83f102d2075440c45b188e2250c870451390ea203c345937f0a25047643a880f07e6046c7f5886f212e033c6358c912a8a0472289c11b10ea203c1f981991fd6033c132863116fe2e441b3d247175909960678bb0823b144c63e411b8332061c30b868b10ee43bc2d2838f295e00cc43a880f1fd621bc84b88330da6033c13986ad291a1b241f984a1243205441b385e30c5618b431b897d18d630e41fa856508ea31f422f85370752047408f811b0b62003c157826486cf1a2c369818710ea203c43b90ef0c2e1ab42d286c90942486428783f3291a0e4c7f5886f212e20744198b81019e19c433585af0b5a0abc1d483670c9e31ac2818c7d0aca144a1b3c6ad10ee20cc2d78875101e1a2c0c390ef291a214ca578273008a00cc3a687710fda419c2394199830e185c345887721de16941c994af10ea203c40e883317021b4c0678273182e0d9c60a86ad0c5a44d4a4689190ca20abc0cc8770955b185c95a91d8953f3d8c8ec49818c1210a2289c52f1871094605e822904a10d9e06785130d4a2ffc1b38bbf05c62dc2289c3670a2626045dc82e316d9260628983f3153e0d9c06781870cd6476443790970a5e20445da884f8ad200fc82f45138d4a2fe43528bfb06ce2edc08f898110ea21bc4079097155a213c1968512955b1a942aa855917ee2fbcaa286b116d126063528367176e061c9998a9e909f1a941b38bb7030e2a7c30b868b1fe2425c08f884f0bda14e43338980909f213c1308b68953f0d9c35186a517fa2ef41718b6e86cf033c35186a50cd60d9c60c8bfd0c82302c54f8aa3007e30148808b6f17ea0bb48b7852e953f1a94351836707e62ff2336c7ef10ba0eaa1b3c367019e28521b3c1870c2e1a2c3368367153e1dbc2a78b951742280ca3d8a06953f19b432080cf0cd62a7c1f98aa38ace00fc3924a9f86aa19b40c38aa315da2daca5e8c0286cf061c1b38355153d2a8e3578511030e476443a880f29352a7e5778b6d297a30221b3c66d030e1dbc8ec887517260d9a336c6a51409144e2998535091e0fbc5fb947b17dd0d9e600856707e50ad61ca86ab0c5e4a6415a882121de3f3c432905306ce1b2a1a9c6ab29210b861d486b2819f144c170863d0e120d7c06785630ab61aac351868b06a630b490f91d515590d4e1a986ab0a260b8454f8883101e061c82c80cf0ac2156c2a78ba318bd0d4e28982e1019e156c0c391bf06a5144e28980cf07e6158c2b0855b0a9e1a8c345866d173630b4630953d27fe31e2170c0cf0ac615842ad854f0d1619c43358adf15ea2c0417093ff160d19b60c380cf0ab60d042898563158e19b45bb8bf105960e5495f466d819e153c2ad85610a260fcc34586ab0cda2b1c1a08aa30c6a061c6038b81a02a503c43b4aa3a0a622043a0901529e22a8a556cb7721d62ab2563cb810cda033c2ad86ab030e1a2ca9f89e7158e43ae1a894f09703144c06783f30ac615842ad854f0c6a18bc61583f508ea31dc9218c5e8cdb) (ReplayFast.packedGroup 6 0x359a601c04b180520261e9847110121452630cbf707c217440db81b51a09316e1f98b3498733594a068d5a986b27743fc89f2986706dc81b4b8f8b420f845c79450985b22943fc889c984b1c7c2b84c099812357c21c8d58955b1a545564c19a77a306426c84db198d30666ab84e11995305e02580d90b49305637b854698171bdc2a44c09887610f46aa4c07809248fa602c11307c614aa601c0d120d53006214947108c5107e20f94649563012455849658b3e16844b24bff87e614522d2c5a30b4200dc2d24bfd83c2260a5fcc22b230d2fde9e98d5297eb07dc129409d80f6027213ccd2719d609e46a34bf19a2e50446894bbf825a04bc64f4b818ca2419448941d783ae27aa56bc59f0b462b460d381909573061c47e4ab18072168c2d0808301a600aa541c2f3064d075e16581d727a6349a460c6850b4619bc0c382a5054e48dc5c041d7a54235dc39988c1177e075c5b992a10bf2180c04882d517e200fc8c88ceb1a0e2a0c11d9445193a07745688ad715622ae25f8c5f30b4219bc82591ad0749230695481d711821ce47474bef93d6193450048c1a54223025f6c5a1278d2efe5df81af26092efe0d793f903ae1a0c2d0866f05b601b41d883a1099614ec52d4b738b3e168c9ce48c18e6e35da0ebc5a303ae06bc0ba809125421ccc6bb459583662d520ebcbbf2542354c5f68ceb0d0619bc51b81d70e66024437b88c1099e0a4c4e941d7977e4a846a98bed146e33ac64a8b731a8e1ccc531860f0b3e29a431685950122268c4ce8a1514a2075c1f6942297db4a8467586030d0a168c337849f17da351c01f87370122230486289d3140253241824bed893e2ec465e84a71aca359c2c1942697630a4c9e14b73977e1ce45df803f18b62ec42f9866f05aa2dcc326853d23d62fb25dfd2a11aed2ef60699280977303e48b6853b27b92ede1f38bb5836a17425bec5a316f92ebe64c8d37080a34f25d1ccd1025a337a5cec6ad20652e5665f813519412e4e0d081a319c52e461c484cc971f14ec1d045af8d7216ba5c6cd551aa2101464d4ab18be614f47e680910c021a0c2d0866f0526132ca8e850f0b0e15f421794451561173e03485ce971718b49bb40338b3e16840194b898c5a1a548334ab18bf21804232859f1ac235c4657843b186a2ac43478ef497070f7c1d84b8181a244a25bfc5a303e22df60d6817496e71ccc85b45cf80ce173a5b8c3e309092dbe24985170d4245d25b6c5670e512dae1f98c54935326a44404b698c223fb25aecf2d06d63e2a546ca8d06012d1e2f8939e9673123c9624b258c3a1a34811914c9047208ca984b158d1a4dba585c64707ea11a2580d13d0a592bfe32086bf12012bee1f7919695eb0f641f1845e86c71a341b0c6110c5e1aac57a8afb06c20d8c8384afb95ea1a34308862f0d564ecc9f0888506da4cc257ac6110d1a49343744aef807651ba576c1bb21992bae35b833b21e51436025804f0a192b7e2f5850695bb19ec59246b38d6627ea563c62721650ace37b873a830b0acc0c24ab7809e4bc2551c6250e0d088685394c50441087e08692728433087c2f28218953f05bc08d4a8f85aa3d2a52ec31f298126b63128321038a4a2438349a9a0fe18aa4bec0b1230e488a4bbc12f1bd525961eb83c092b7165c5c549438c2a508a172c61505ca26ca372c6d90dca21dc4378a8f26d5246643786e88ba3167c2e849138c221b92427c5c90b860e04a4c483d836205d23d3c07f01391dc66f1871f0ed739ac09a8de6843706ec122821a8e271ce438246a5a12e3f3c29a85330bc6198438946a39f9e425c2478553167226b2315c3ef2599176e07b93e5250d175e1a691048b631ce438087050d4215122d4c33721f9169603e802a8ac7477c29a434b8696158c389448b8cce198432d830f066a175c8de94770dc90a6e5868a00830f001401d8039055105460028061007600e402f94d8823b0014152829b0555046e81a85c9174a170a002c68b030e046c08e86af0a22122c08e811b0d5e1a2c28886c910ba1fbc0028555242654e2067c03f26e9001608e83f302a2047400280cf0d4619ac2d2884f1859169608d86af0d160474288818709171b24929885e82a3047408d85110d5e1a2c8c5868b030e054430b8b8882a3061c08e811b0a22122c35786a3293621743f7855f24762e6a08dc11d07e616940c391d910de425c43b881d000a05442b3811b023a033c3518b7b1b06471c89f89e70f8630cc2978c768b4b00140a8856702361a8c34585a5238e16a44f38c8f26fe46343d345a98d4600140a88567238e16a489f811b023a061c34585b117360b2c13245b18c1e1fcc1328843059641fc2978b7c8b531ab43588baa82a329042d48151023516a635192b9171e046c0c3868b0596099463442959bbe04d473242658c1e0a5208dc5a502360474002866b04ca2c0c5c6883905c62f5a132c11d07e6001489f86a329662c5457d82651611169608e80cf007e29721c9c393171d144e5d782e317d5046e08d811d000a033c351866b16f6144c1f9913f0ace52cc14f8b0b0ab22bf2289cb05171e20e41c9c2e317b1046e3458187000a04741c986a3019e2dec28985a50c624ddc307866b0b5252cc5518adf14fa1ac417182cb15d63494838831d02ca046a2d4cb01170e20e41718bd28b4b19ac8808af52966)))) (q (q (ReplayFast.packedGroup 6 0xd8c009423d80be018416c8f6a802708f4009889b126a251c488896f0d1e018403185d5007200dc01e88fd0a76325426484270b0e15ec23a8963126e3f2247ec97b12fe00e401d87311c663b2c9a78875101e326447e491180be00e401b803d00c61a842a0913d0992133c21384930b0e14aa44dc23d0026018403189230baa226c139805f007200ec030891105b20b1c7608e211ed609fc55d8f3e913708f4009889a928f08f400989469247248c11e801312fe1a348a68875101e23f44a3c6b1122123f647e8005007200f436486cb0a1e0b0c26686871571248e11e801312fe1a348a68875101e08f4009945b1221226e4ac88fc85d30ba4218487f865252b20c3c6110dd1005e08f868d0c3a45a2009c013000a005c01c803d02a21a1c266864902a219ec45885750b061c92009c89b10fe005c00988ed22ba061c47d401390fe005c64f801300be040c03082dd030e004c0088121064e22841858e5b025a3a4a0c3c53d1161005e324805f007200f403184c91246005c392894700c2017c00b82db030e004c08189230c921cb4392887f0e5e252411588a1064e4db470f8c9f1e7a04e472d49498c92248c00b87250e5e018402f82db030e21fc4a44c9f85960b3c4754187807200f4002818717671a1c267494980c2017c16d80130206373c1938de2802f00e401e84c910fe192402f805d006e004c008801700c650bc4a484cf0d0e13a429585690afa15ec0598427114205441ff8bb32896340c1924949802600e401e84c9285e21fc02f805d0022018c00286a1129214ac2b480b311422ece1938e6712e30c3ca9049498ace22c243fc05f007200f4031887f0992248c41c8ab50afa251e2958493099e2516350873a924700e401e88a78cd619e4267487f80be00e401e806310fe42ac55a866b0cf21b0426685830a5521fe1aa8039007a21fc33988a70d0e1332453c67b10720d540e5864900be004403080630b0614ac2b584ef17663f6c2ea85e890ff072c009801102460c1a3c7d3b70a65170634b861117410ba61fa8484847b08f4491823d05d2004c008812885d308f417485c1122e2524482805f002652cc082894501fa21fc4a345c191420b8c44d42e9847a1e3c48b85c1065a241413089490e5e253c4a6830f0d1a41d430882e88b83245c482805f00c20b2c19782db00c2018c2ea8f48847b229c4b88355039608f437085c1193e1b845bd45c196f649f211ec9710c920d540e5805d006e004400b803d00c61704181830715b649f43428b7b0e5e1bdc37a8ca1213e08f422b8485084e0ffa2e0c9710c920d540e5805f00ba01840318c9f0b8242643b7900904722dec650c05d00c20c8412c45c1839625c41aa8c9f0e2e23142e08c918642324264fc64900be0174030806321ae402464f82408b83192402e801500c2018c12c85d5047a08e4a0e85c10321327e009928092e3254448889590ef1248e488895105c6248a4acc91102a2193413389229033249c2a989288efb165c40c877d2235254e8c286d092831a6c8a8493b92e2157449d493992a6157449c4937926e154c2a88940926f25642ab893699370e547f14c9984fa1b2a64ac039007a145c2644c8d866a3232648c1c10c4a4f62646c30f20a61e2c9284669861619a21eac3d52a3d3186042860a987302fc1eb844f284a0efa3b1d2850ec650ca603c00505a92fe6946800505312fde36d86df064d2fb625984c10d112e3e1f98a2c955b07ac8e7426584ca27da4d2c62f0c2e1aac8528885041a219c87789a484cb099455689ff06c627f2556c2650d5600144de82cf0d161a844f889f90d96165c35589f510be1b5424693b113a909964fc89fd000a26f4307826513e21a844ff83170dd221d44078aac84cb00144de868b0b2e280424f803f0d4e27d436b848d04ca159c4f9851123962752132c005137a0b3c345866b238e1c944fd86490d5a09941404aada8b62752404c8091f2e10e47c94809887a10ec7c847d98122152a211c0370b46168460343af87ca2ed21bcc379075d0f860968cda81db4f4c5fb80ed2796359a03bd2dd24c201da1d8c3cb215d03b65fb8c6101da2e3c1d88aad14a50ec62d08bf718c203b41f08cb9171e29620c7c5a327da48dc87840ed831e065c07686030be6168c1d893bf02ea0a446a3842304120d946a692a519a22e8c09a8caf0eab02f45fc442381da063c1d885a3246e2dcc9f643b196e643c20c7c18f1ac9037606e8748831f2fdc6308bed0b3e16846b0818f20860f5480893a7086a0e84269849f080220220c7cbf718c22fb46b093ef0b42356c023818f193a00bc3a480530eaa1f6421183b1074a01a4200809325c611c40398caf086a02ca211cbf718c22fb40c78c9d27de356c023802f0e921d74076849f098a1d3c65e84d3187203a408680c90209063e6ad804717ee31845f693ef0b424fac2118cbd074a00c424f8c8c81db2fdc6308bed27de16840c780ed1aca32749f58423197a0e941d08031093e0f546ad8047191b1d3c3a48c390eba305c96e8cde819b033498c418f832e167c2d18d27033a064467840ed805e2fdc6308bed27de167c2d18d27191a127c2628cbd06d234841678d4d01da063c3b08ebf19e132365fb85a107620e949d3806900de10046ad80471fc234840e98258991706dc8584c79995604f46b14c6198c2) (ReplayFast.packedGroup 6 0x96ca3f84a2806f24d400840158e2225e4388801311ce091c009805d00c2018c2ea82570e22243c0308013002a0634473803d12fe53d44ba817f1da90046008888b006e017c498803b11ae1dfc4b5405f806e0044445871110f624cc01d88d90efe25b201dc01300ba018412b87110622206201bc01300220adc445871111ce239447088df0d3218c49bb88cb06220c9c01b40398be21c9a008c2b700260044470893d0e22225449f401180260044472846d0c621c440098b2511cd004645f805d00c60adc20084810022004c05a803b08da00e40548dc48073017c009805d0072018412b82471c29017e445801300ba018413e805f04ae091c779405f80be018416e489b8c1210b215bc2b7007a25ec445803d002623a4388897f10f7543497d42b7911622fc15b87110026091c47392fb10ea203ca2d88dc856f0adc009805d00c2095c445805f002202c443d856905ba0b3c77b813d1b9921ee3888968856f222c18b86990da6004c02e806104ae10d402f801505ba21ec47282cf19e60634486895f1d9a0cdc0bf8375056e1ef4247821c90f7018402f82dd11160c5c34c801300ba095c38892fb10ea21ec40787c1112a0b3ca888efb06ea238c39d832d298d22564458c9f2a2d222e388801311f6236c47c88eb297a23da43fc55522952066193936c8a6f123c29b4809865a435a388c71111611e3637f862506491e2e34e921a8efb20246f88df3086e37ba388c01300be01740308063112a004c02e806104ae1c4412388be8e231c4403080630baa3cc2388c03d0026017403080630e5e23a44bd82570baa00fc12389510a7a3caa30dc61b0ef900f645f803d20b222d2252c0051fdd00f6009805f00ba01840318894806f189c3088037007600f41019481048610b42358df9269d0c46009805d006e00ec0308627038a095c10342b78026005449e895715d225ca15ac78b269d08f67e8871083bb18bc328402d8c5e26aa009c02d03ba1a348e28875101e004c9bf890c8027018402f82db002600b40ee868d238a21bc7e781d30dc21c2402e862f04924e2c3998259245e3bec47f8935193d0776016868d0026077411e9143119d08f646b81dd847a004c01686e10e12017c01e80610e66077415a8627126225ac1ca82db121a0b2c7a842b583ba004c01681c1006e00ec10393d904860c244b5910d10f61f0447e890c83bb0704009802d0d1a00dc01d862f0c22077410393d904860c245c041dd802600b434686272a7e08f4009802d125a40544378fcf2716242a016c1dd056a0adc2528311005a32443c682b511ad1e36167869300261aac88593e0805b00b415b81dd056a129418888a100261fe432f89048623004c01b803b11ee233447781c10c4e081c64888f904860c4447644a5856e0ad400994ad063e0c8c48888d0856f0ad40ee8013006e00ec49988d903824e44313820712f2090c15b88fb063a25b44908311866a269a15bc013056a236401b81c103ba24cc313803b040e25e4317824327220c24a1b890e856b004c15a802d129e074c15b89210cbe21fc47d42b7856a0adc49a88fa856f0ad4016894f03a6017c0308273062a0b7419582cf0d22004c36a8039007a344479a8e1b121e129c25291ca856b22d4030805f056a09cc16e816700760adc16783151d750ade01d82cf0f190ad615a94ad06210ad615a82b70623004c34786ab11d6327c19d93e111f10ade34780130d560c7c47f82cb06764f8448f42b583a600b400987f929a6241400981510ff2096c19a907b1219077646288b5047a0e54030805f05b6004c02e82b5056e074c12c82cb006e00ec01e8ebd1b1e077477842b58d360ad448642b785c64cec48f8c9111ad08f601680130d56252c482868f0ff2245c49a88f1058e0cec9f0894c83430cd4188402d90320adc44d80130e12018403188d50e6617540168039007a251c7e385770b023f242668553092622aa016c06100c6004c40c82b711aa17543848733000a00b449182cf047900b634580130d56127c8a68b3910ea203c002868b007200b401d803d1f463b2c71986c90d960f440d0827d11161d3a46ac8190026257c1b189609033206401c803d113614f4264850f002623cc4ae895f11aa2d5c1a98335123523ce01c803d113614f4264850f0d42133c343848916de0adc4798012903300e401e889b0a7a132428786a1099e1a1c2448b6f00260adc40c88f387da23cc4b594db12a923ce009868f11e6255c2a9921d121923ce347859700261aac36a953b2936154c42e815111e6453c4834819802623d44ae42e18c5e53b215bc89b00260adc496870900be017401c8037007a0184031853b0992109c64a85870af611d42ea895512763f2215bc89b002600e401b803d00c2018c15b853b0992109c64a85870af611d42ea8fc90e1224dc49c42b78d1e165c00986ab05c2143c28b82b710ba526a15bc92700261b547e787ef1252206424790ad0e1e1db415b890285c31a3c01c803d099214f449489331672185c37189271fda21dc24989251066133481d85650cd624bc17085029137252444d892a9293226c009870900ba018403185d5090e1ce44a3c037007a24266cc8fa3080a3ef247ac9090ff2246c49a88f51ff24cdca2d493584ce0542491c0050d4223ea488c7f9119d23f619d82cb06e9226e4b3891112d2)) (q (ReplayFast.packedGroup 6 0x1adc61884e710de3f3c82a89fc89cf099c8ec89f88873099c4fb826713aa30c421c89ef13fa1a341658181130e139c648934489cf1a343428681264a27b48a689f910ea203ca914439990e1c24370826708721c7c5bd89fd13e2184413389d518621a1c33d825b0ce6139c4f9909d0a2e03ec2f584cb120214ec3d1831113d9139e13389d51862096c07e89010f4a21a421ed52313f110e6643826713aa30c4135867b04b610f49a2864929662d0c08489f30a9e27d435e80fd091e16cc27383a9075a27f44fd86110c6217240be8233214e36d43d184391ad916ce12d88050f4a240221ec26713fa099c4ea8269117a471c4fd817f0d76083c0ca863f186218441238ee90b663b9421b843d0ca6418410c45b393f60ea42d9904f17a908860bf855f075a088245ec20f13aa153c2b389f513e602a435e80fd117a0ea41d6948513f5321e13389d5190e4d144fe8c91a97a27e2643c67b0c921cb439382670e122754618826b0d0e19cc4fb8567007e15f42bc810913e627c426580fd05960a2472e4c6382fe23d2618c33304ce0ce44ea4c2f8ad21caa601c11f212e3fc48ff8fd494f3092453c4bf9926241722f6c32120d114ce24785550a65150e0028542899b124c28c84cc888b034c9414221815218fc85382210f4617b42224bf38ce61a1c2634bed83d207e4a1a4009806200225f0c3a30742127c2008076974f00148f54925924a263a5d0cdb7026a38d25b7c6bd13d51a6e34d869f139509c6010827096db05840c84b4f825a04d46df4b498be61bfa57bcaf715852d1605e8070967f27dc08f8a4695d32ba4631855518e109c600f8270961f01340d5807095f318cc318862d15f12bde2a98abc95e70bfc137812288f311e423b807095d3156c5a44ae18aa6155c50c4add961e11b457b4abb94ae282c2368a1c9573314460e8c3d106a31121a7c34f26890d164fa834513bd2ade0968eaa8f1f123c3c74a739c8204d46e044498462112430549b3800a099c18f85b892ff09a40ba497b8a4a39ca373c68d061e1b9a4bcc0fd120125d62368c8692e72fcc3cf42998e5e44f208ec11d000a01ac0d78299054d214619c825d0dae123c07e88510f3e49ba26ac6af209e203c57085ad09aa1b22365c0d30245100e34787cf101e169c365816505860a920f2c62f037a092419a830d245e07949678841080525be437932c92db06c40db82a890e7188482846358c6a21ca4b5d489099525a6148817292cf06cc0d782028bc70a94134818c8bbf178c2ef91a892c709241228af292c306b415242e78cce0b9a0f2c1bd0c5e092459f81e492bf1cbc9a685f10e491b9619886e492bb0fb49ab914c92b3059446846e5861e1b92412c6d71049255e05180a5003e498a439c30f066a414c44087a90e821b9c32e8872921f11b448749558ac203f484885611ff9254616a8be0929f034c0904773a80e09fc3b98761006d00460088c02929b004455b494b80223f5a4a4c0112951251e0088fae927f004496a41278022049a49ec0111ff524ee00891d2927300448e8493780223eb21c2c011070924d600890d8926700448474931802241f212ac01104a924be008906a925b004480f492b80224092015c011005501c6008807092531b7c09249279b123c842028f18924b262c4cb88351321248e341920901d92356a2d88d510b9248636e8b44923f08fca20467f8d0619e433f86712495246ea098700922f00441f190d2922304ec874490f8c3a30c22ecc6d30bb10ec602383b0921b044c5fc490b8d0e2b72483c60f2a01241634b8ede92071a6c5d341698d1e05a2480c6b1185d23fe34b8ba091fb1a5c8af48df8c0e237a47dc6df2381213e2fe884e869718ec1a540cf8e12033a47cc64b292520d631b883491ef155490648f58d1a43fa479c68f119d0a1e05f828686f30f241bc406387fa018a030c00500c123c63608b6c8933126492a48ef800a47e2476c005224d0a9600282a48557001415542a7800a0a9a353c0050d4d23ae36c94b491d3001475b48e7800a5322472c5fd2679238e35a909291c30dcc68a48df8bee348a0f1c68f03c5066636b819891bb001495e46f98d1e1be246dc6d714e523663498cfa91af18544d948d58d26453a10ec693043923463478d2485a30dcc16845ef8d1e17ba467c6ab27c1233601a94389197184ca8440378196039a001c4050f921d5c0498003001600da462c8c51f1a04ec70148c5827e04f46f648bd891e139c45e87e7100122fe73e81351bfd22d60978dae916304b473e48ab8d862402450d161221e4a6205dc47522ae118405d930c912b036493c476383da07fc449414d829a1d8a449c45d08ae182a445c1ff03da50d243dc32906560bd4154c005055121ae27992069097043408181070a024ca240cd0d510951f960898bed17f1037601780dc8f170c5c18c89828eff1b7c13392648e231abc31883ad087f16b43f2843e8b6b0f3c7ca43118c622074a7442c7901e516a15bc08310d5085610a82131dc508466e98dc9042237a20adc4970245054612e82c70f1502361b98b4e80c70734057808c80c30c7c7f7405f8c4a0176101820902b605da01ed0971fe2400201dc3bd25de0f042da8464806f00d420283cf232900562f885ff0415004e2b483bc8023004c4498011006e2282008c01500220c3c198868d02a2) (q (ReplayFast.packedGroup 6 0x7fc29193f482d3304457c8651108621343a087c102d20dd232bc6cf0cae1b420b4c6e91bfa3b9c10b816883ff148473385cb03fe39d600288319922469a0ffc1ff1062399c73a85210a460c9c1aa81070baa019c05b8cda9ceb14849694e6783fe394629181071ba5392e0838c86906314843b783c3264220c40f88b04906307fc7258e51064e0aa433d872d0be220c2728c1c515b617c41034e4b8ede07fc29085870a463944154826b1c9539463b781ff0a42161c2918327151a09bc725c1051c93094469241ff8a4239240ff81f90c4e392c54182f3055204ac1d08bb29c971dbc2e58b049c9337242908e4b1766229c72b876f1c92381c7284e578dba2a0c38e82f30552150c97694549c93161c29085230ede2c14a238e489c9714848db93211c9539463b79089040e0bdc0924e4b897a12c46e486dd1c961c7438c8d530ebd392e8db85e90a42161c2919273160a39261288dee9c8f3e241b48f649c7b0dcc1b48f128fbf183c3ef4e358b3e019c0d580b3016e191457847df8d1e1f7ca4d4dc79b96488211dc64904752c4e010808527812a1612482cb150929c6124824714e121f62fa887c95bb091c56e4b118962371c1d0400b80163d0c1b28f36960b37cc0454afd821e14ac03793ab02ed05a657e8b11160a05a45894aa98c2218545544e218c22408c34cc699122536de2c38955093e000c6db8e1b86e6364270ac1ad29ae094a703c3e7206135ee0188035005e35ea6cac17725d63652702c587123d3186a148c61016516d62da8fa507923e62005c36906de3db2001c00b000537ce1b583731e91372e1f385d5264201ac6e54df1a6062d526f2c5cd1bc937be3e58def1c0136467a7846f1b2137be09f81391ce1094605e8b45049a02c405b8023010e058e1e0952881bb094485d81631266117a001c0dd000537ae11583569bcf3e2409f81371cfd379611f90c30a55378e17d86889ba7374c09681331cfd374e72181391d610ba61f182e89ba311841ec8da09b9b020c2324dcb87b244ea2dac3cb0b6937263378922976719cc5d947579bee04d409e8e74890b0f8c0618757090926062fb8980925f038c4974dc78b4243da6dbcdb7025a04cc73a4dc59266182a6dfcc912641336e6e7837319b5368e09e8da29b13362479b83711de53686323846508c20fec1e047738f96372c6d08db31b8e1dcc6f24db79d4a04e471e4d638086358a6d8c12d1d4d36ae3b7864922e11a066c386809b1f38d40998e549b0f04b409b81391d3d361673181331c6d33e609681391d1a0dcc74b414d9c6a39347038e47029a392235dccf906e60daca7146818d021aec09d8da29a9b3534682813d1ca936061c480ed040207bca2f860a9aa71b7438c8ca185de1a22493c71525e91f260da8ca08eaf51ec29540dd8086395a005cd8f1e45000e49380dd006a1f248ca87570016000c0498d868007000c6a98d8081bb361406e8e8a9b2b168c3444d8f879e3c6a6c4c36f06e63c0a6c1c37306de3c2a6bec381077935b61ea837b2059358e02380451c952d8e96581ad16c605da6afc04d034e01c26adcde31b9d35666ed81371b4d355e0e583550481354e0968d7c9aa304b472c4d4d9b4a341409b871f1ba124464888ded026a39ca69ec1c9038205d25a2c049168934de1dc893e9a4b1a0435d813b026e368a691d01b263e0d5a68bc1ad03660a8a68ac9331fe5344e6ec81351cb1341609a81391ba933ee77c83691e2933e672683691ca1338e270943e99b718fc5d048eb8d7a23aa5c0c3e70a5529f6308868d17011e96124824714f9121e3d2881a85d30ba42434ccba21a1a5495a4a778492091c53b4cc7800a25b480985d294eb091c53a40ad815a031a65fc24306e2449265ccea9025a39e254fc67915fe2a7c12a4af1839a44c411d4add95ba2bc2657c16f04a932862e98aff00e1327e09a8e3c99331b7408287192651321e643863f0272390a07fc0cb01fd32560b18254992346dc1de8383099d321e31f8eb098a709244ca4c319d0604d470247cb827a04d473f40cda5ba03343b080070f960e5a5eac3d909ee043c29547358e3e1cd25a1c5f30c0210b24aac9551686066c76d4b439df225560ce81a31da9254e76e819b1df519fe27d867e91af550c4ff48bd8d6a255241ec3f318a520163468317059e254c37441df931227b40ef89d68e8f4a544de830d13051aee71d81351b751a06098812f025a36aa31fc12f025a04cc6d845b39f6e36542028f9e88df0f3c00142e58ff229b2147c2e3142d0a2e3fc89e6801300240b2843d18621fe44f389e327661a3c307932e801300244f5828b209a1cbc4f0428b8012279c0b2843d1862096c4c281bd061a0b920efc1bd061a43d43a388d6801319ec147828b02ca10f413482730ce60b8c31f85f10c1a188c312811b107a40d40ba806f00ce06b405285b30e061a04243800913123dfc79881df1b31002652b81971dd63dfc7198f311b323ef402281df08de0022340c6d90a7a28cc5158a05145e263451883ed037a47f467c88208c7f0a2c33987010b6710f4326872f0d62059452b82cb11a2294a273c64d13d510f613389f70873099c21c89ff13aa19ec33989fd09ce2804963872f13da4134880898713de18c42368873087a2112273c26713fa275461893b3110610f6407843c8873099c4ea84391402) (ReplayFast.packedGroup 6 0x1b74666c73b0d421894383807f03de408404f4b6d826204dc7214215842a08423b1c00d0e2e1c7c36e873b0d422d5c0488421024a51846fe876307ea21342288d2491bf04549f3852a8ec7003439d86a10dba1c5c048946116ae049431287070e3e1d8c0f488931a491d8e48f800d0e761a8436e871701225184312870716ae08fc38f876310fa081c99a81c70386237c579c04f07aa09542674763824a1d8c692494f957636223efc29d040d1dce101894511991d5e03e815a87ff109c1ff8abb010e1d5a2f1c1a71abe093c2f144bd834e2db21ded01d151a0c9a0ffc5f30c06082a0b0c0e105e644b2006c1ff001a15f463f873a81431f7c35786ad147d00360ff800d09822a8c39d816103fe0034260811328da12fc36e85870a421dcc2cf86bf234e23341de820325f2008c96880a1097a249e03385d5190d1df66c18f3f06e23be23b9c16103fe003426084b3022651b425f86dd0b961dcc3be92d10406251446687192016249c24280b7254636da4a2c5f30c060822466c113207e4ba43f2477da03a020c558894f038a40f438c88ec8ee7172c290858702c20034089946d03fe321c25ed01d01a64a0c10180c702e233320b0c1ff001a1304551873b001a12cc260852125a612f43b7901329ea058482044bd8a42161c006811304a2003408981ff28da4fd46ad400d801a12f48d591a7128a324225ec00d047e2dc40ff931103e60e064d1873a83e72aec7da400d801a14842c38523119a07cc968877d234e46dc1de8023004e0e0408280a12546336a050c0a1013d07ce46685210a4607fc0e980c103e64b4c6af84bd25a21dca466c5210a4607fc3be86bf0c82469c64883bd000a009c0149397020a080c96990b529ea069c5a28d5a8efb00342e58e50897b148c08343e1914e1cb20f5d2071a4900569518d5a801b148c0ff801503d649cc00685211b920f8404d84bd25f24b4466681af1ab512f682e812487c307fc00a92db28e24a8c29192731ab50e5e6c18f6483d701f42ff871d15e60492006c0150a42161c2918dc903fe127c0e986dd018207cc0f581fb1abe1f2496d85bd08020f0c1f09273084a358c5d985b505564b4466690b5032e383c3a6874b0e923ed43f687750f2211c43be8397119a00347638e29250a3d5a1f0c0c125b601f42c386dd0bfa1c5405084bd1a390056290858703fe00541018d7d1a361afc3b783e105f642648f191a720f202e401d4d1b8b0e07fc00a82031c0e35f44268d1a9afb17d49084d1b8406148429194951a3641e4041804904aa5474002817700ce456268dc203018e3ed46be849f199a065c0d78d831b21333688880708f3317c471740158a4200548d39079077900562c3852303fe00540fa81ad199a346c3cc82db054e23bc1358128999b00540d681f51b921b7466681e70dba4bb47e58122999b1c74092949523aa05da00ac5212112161c29181ff03a60054a40884d24e633346af8d7d114e1cb43aa8772999b07fc29094810b0e21342919273199a35f683c83a0999b02f45d982ab216a356a418c0910e751b3e210873a83ff07fc209c57d0ad90f0e1ec83c287c304ac1de91a683db07b48f942f5a5ea109a0ffc1ff08421cbc1f082f502264ebc295901d23564b4466642f587c207bc0ff872f047e18940488b570d421b7417a871d00fe182c968809f0826133c3678c99199a46ac4184ccd8e5e333264cc10f19310bd6397812505ea35f21f0c1ff0842024435086dd07c21c646c08dfd8226458a6c0c3e10e3a07fc397823f08421a846c08e491a060b5488e8dfd139139260ff83e116ae0d5a6fec2cf1b9d37ce397823f016e33369888c8687c30f840ff872f047e1084666811301e64ebc00f8dbf81663492666c1ff0e5e0f8411f86a1199a36046df81ed090a02dc6924dbf8c4a081c0e091d71a493606087852b275a25aa666c1ff0e5e0f8411f920715f21924681911d1a492be690792fd0a550f861f081fe890b1dbc32491ec87c32d5c09241ff83fe1cea17ac23f021e14ac24283df114e1cb42fe93df020907fe291852103fe130425982f507c203bc146831d2026172c6668d8108462be26c0c6dd0d121c64a358d7da5a2349267dcdf30b9633ea666c0ef29f90f86079901d275e009c96883bd2642321a17ac1ff0966130417a8293051a0a741f08ccd0be6180c1034ccda026172c36e86890e321b42493c1c123ad1b466f98cfa87c307fc17a86d1098212cc14685870a4203bc2918927020a0f846664927a0261b74344871928d63922368c31d02490bd625984c10a4603cc80e832701aa2a348098d53050b172c6b341ff8a4207fc17a82d5000a36fc142831d1b92148436e8d7d124e1b426bec0050a46133c96884970d9e2be60828c868d9f01f4a2a4681a5ea10a217ac2f503fe07bc1008dc90a421b742e586bf0c82182c8d2884e85eb07fc0fe8dc90a42148c36e82f505522ecc13592f325a21b44082871d1a490bd629081ff1b92148c36e83270d9e12c425e8d530da21c5497a92d105ea09bc08286808da307bc2128d808b7b1b74a7a85e91afa16f2367c1ff25a208040fb85231c96229c5d98dc91cae2c120ffc52103fe4cfc0ff8dc90a42161c36e86cf05aa0c74148828510fa1b4497a884d0742009c095946b1ba52136313842e8da3001429184cf092e04940828dd28d9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70a095c07f00061c2428781c70b06161c397812b0c4e26dc213931704160f7ca1d85bd007e28a451a8a31142e1a348c7412b80fe000c0e3941b03de150c397858708621c242878297007e28d450287630d4e04ac2f1894d022a1df2353c68d14521a9c50b47638e5a19ec4ed91e5094227c2367c72f0e1200fc50b8a29146a281434686a7a97628aa2f1c4612a524ff46be45438c92095c3cc407f800601fc2cf82e90a8620c403f45438b06359a218c003078315f428543bd87ee0e8a03fc00303de495c03f42079b9e0dcc6a6407f838e01fc2be8583288e04941798de684030f7c9ca41f1827238020f7c06f040d07ae02d80570a5101fe00181c70afa1b740f581f703de08040f883e70fa60ba4294810f00fe267c9688cda80ff07c400182e903d61b74100864100fe506c04f41f1838e15f40f841eb838e1cbc00186a703d507c69038dd283d7000c0f586bf03e20ba61f385d3040f01ac29441f18006071c0f582ad0b061c6472341eb8006071c2c181f10be217fc324871d0c8207ac1038e0722fa2c12095c12b03d50ab608a8f53260907c60e3857d0e5a326400181f1052f0f9c8ed852884ab2d3c71f41f1838e15f46e941eba5fa483c29441c78006142a0cac36b1e8905366c78139025a3a32095c227045653d46e8408185d2109a010c1f92205000e0018583004208fc040819525b502060018583032a000c2c188310042000c2c1823f013e02040e394710dba1524379860b0e3a07aa010c0030b0606540958003004246ac2c1814d0ede14ac0878115047e381439d86f303e2483c128c22b1ab507c6320859f0dba35f46c48d0315e62aea094c583032900860018583025612ec39d931300424c1402fc2a300120a9a010c0030b061cec09586f326260534988805f15f2070484c820b02ee2bf401080250252374a0cac5410e750536001814d0e2e04ac25784b90b061b740ca873b15f2024437981c10d12002410541958006160c38d8717095e12e436e8b6329021cec6818af8829b1c5c0958003095e12e42c186dd128a080c344873b262600246ca412b800602862c182b2801b24fc49a832680071b7400686470142161c290857d0006130425984bf02562b1c9fd94711b4211942cf86bf2026251c6fe412b800612cc26080a10a42148c36e81950256167c35f90130ee623346fe82890bc64b4ca7a412b832a003400180a10a4615f426085210b0e1b746d0812b0e3209443b9412b8006003405085870a4215f429181951b420534a9483c1004e03cc25f85cb28da475409582510406402c14b8db6832b0284291857d000612cc260800d0e5e14842c386dd031636840f680290e3209440ca402980521f920f6c5a10c02058a0cac5cb0c8e1cb433d83bd052633ea0c5c6dd0b3e1afc8098029851a37f2001c00d014215f436e8dc9000600a499394f28053000c00680a10afa14842c3864727f651c46d0846108ca1afc1dc83fd013e030401492f9174a515c0ac8255272e0014a8e40298006003405085870c8e15f4a38846507fa027c033852103fa17542be85870a4236843b7864708ca517c5d992a30552481c397857d1506321a001c0a1001a000c31389b6800702842be85210b0e148c006818b00060534a9480290d7e404445340298a4614840a69529005202ac5d28202815706d45a24029829a54a402486470dba0f545d98029000a0aac0b884cf225e01c40558a9e80530534a948029168a069ca7a82508053080c15692ef005205dc4b3877c829b115468d8d7c8007481c00680a10afa14842c380030d7e1e0c453400383163724050872f0afa14842c3800d0c8e1b7400185cb032a54a40f68bed0b760ee40a6832726be4bdc5d982a8829b1b743238dc903da529c0e9831d156a0bcc169934519f2091c0a6419588aa469a001c0a1001a062c6e4872f0a42148c36e80030bd20ee4a2b888b032a0c9c002951d0d0e0aa4951892c832b529c2be82f31ba5000e050800d294e062c6e4872f0afa14842c3849f0dba07c4a948bed20220f045d98029225e0014541832705aa2ad40ca800283e3062c02480a10afa14842c38523001a07c4128887c83e30ff46e4872f0a421b74a2f81f1064e32bc2a141f18b0e07c4a53849f063a0bcc15682d5000725540018e1b1f69062e00680a10afa14842c385230c8e368423084650d7e2bfc0c58d7d290206b45d2807128ae093c8f1418b814215f42c38521001a368439792070c8e1194230818b174a4b4c43e418b8c8e11941fe876f15fe1afca2b8431000a0c744a3901304aa062c1ab44318ede2a0c6e940a1801a191c3b180a10862044c602852b07b22bd423083f528e110c636e800d0c8e08fc0508dc91999070e927809e81431d8c0508113170251b4367901d1ba502863b1800d0c8e1b746e4823f01420fd4313932515ea10c4305852b073a071c0e1806b00ae1754015936129ea40444368b0a8143247c3b1800d014219ac33c86bf114e25ac3c1d01128be54a2050c0a107ce1e0c5c04af390da1192050c763001a50f439d86a10c4a1b3c48f80a115f2089c11594571ba10286323850f014221f41038af51802071c0e18af28143059415694570142294a68dd52908c252040d68b449803191c89595288ec7003432387631a3619bc2f9860101da4f244918389180a300268dc23f0c8e) (ReplayFast.packedGroup 6 0xec089807107ce4b7c9cd80f5003e02cc643403ba40e00ea05bc7cb03e236ca01dc03b002a506c8ac80b6840f0ca443d81cb090902de0018015283607bc12c8081055a081a01dc003002a506c0f7825900761c5435f87190d4e349201dc0152836020401d80b701661924011872d28ea08cc2e481f385d2374a01dc003010200540f985870e5e085c1f387d305d207bc2e88d5b0c821dbc1958329047623b42e4884f070600ea11dc32b0652099c1aa91e30551085e0408c8683e7005428541698bee226a095cb830bc504a62138023074502061e08015810200542228168802b104c0b481290a460204095927300060e44a22801482d304a42908081000605a40f99257234e019c949947483e7104c0b48003010251142f49475004e346464341698826000c04094450b9605a49cc801f1a32374a0b4c9250492375a095c1290b0637243978413010204ac00186dd06520cac133816903e6070c17b8217084a0f8210bc6dd0be217f438a868083e704a42c185210e5e000c195800519220ca413384130102511490391a7190e077e4b685d282d304a4290800308260204a2294cb014a028c00f8d19124d04a62098081000608fc1c894452626495c9038c8681df18b43188a20810303bc09480808257161c96b408181de05a4095867b0cf20204002896b198e1c6490384131bcd05a625f8772825703bc2098081000a000c36e920702560e042c3852104763244133932103bd04ae00286dd0256161c397823b04ce0ca2095cdc9000a1b7411f931311ca2dc43968427262e08ec1ef839d04d2099c39d8de5052e06441ab8623223e2bc449f40ef82d204ac9cd808101de12cc00280030dba10e42be872f03e60a24809948f0c52085c3f287150e32077c6408300842f077c84c80b92322382c68341f3825605a421c872f0afa14849cd8081022612cc702800303e6167c35f876f11da0d5c6ad822b1ab61dbc1ab86bf0b3e1b7410b8251109e18a46914251961e08cc06342178bd253d40c48233018e25320f9c12b02d210e42be8081000607cc1298649042e1c649a0900b035a34f470a421784a619249cd82510e5907ce095816908721cbc2be939b0102000c0f98e07054a10f44928e1f04924b020f9c12b02d212ec1cb4169825612cc040800503160a4c9cd800302d207cc290872f0652085c38c83c304a64224841915b1bdd0f0e2e58cfa842f07cc290812b09660204002818b078612ec36e80292642359a0f9c169025612cc040800503164e6c25d80030dba08fc98993110e76379418f81251be619246b380290e320ffc6d54169825612cc0408005031612ec36e857d0e2e4c446b38028825705a409591ab1c0a020400181f30b0614ac6f28115129d07ce32086bf2356001464885e90b920a8c951892a82d302840958081235639d2095ce050102000c0f985830afa1cbc90381690256523c2be9305035e12940efc1251ba504ae6e48005054e23bc151867b0d0e077c0958d1729aa356a095c12b1ba505a60f98523042e4fd410b800303e61cbc19485830afa1e0c33c8ab5291e0b0c184850f2546480405b9345048e05a23c1c217291e000c0f9872f0652020400285831b92481c2be8d531f120dac60942178102000c0f9872f0652099c2c192070afa0aa47038217114e2ad41298b050386374a10bc081000607cc397832904ce0aa470380050b06372436e84b125ea354c38a900b160a094c0e58e1483e74c4c98281f326260204001821683e70acc9888e0503e51dce3b1842688734c4c70280031bca4c144a742a385460a9ca1d8bb283bf094c15182a71b12059421c81df1c3e11b453b8f0685b34c1410b408180061b740408113203a03cc01380d528ea0b64290872f06561e0c3f287190ee51e0e3019321060a1d1c6a34773810212cc260811301e60354809801f275e40743b985cf1b7d1dce16c8081022640742be93af1ba50b66040811326260b6404093af0982044c0798b81003e08fc0598003203a1b7469287191bfa379469047638b0e3012353c0b707ff2c4c0594297a36e469a040c29700061a9c350872f0a82268c311823f1bca237c6e48325010212c41ef91b71aa60ffa353c29700060cac39d85830b0e14842be8427236e481c9908dd3024a426416a91651ab50ffe9908b04852f0b5435383ff00061cbc195857d0ec6094c11582968ec7481c1ff80030e5e0cac2be87630e8e2aa428792c10492260c402899a8ec70cac84c9345240e091c367c27125811a9e16a83ff0e5e000c195857d0ede14843539089240e374c8ad8d5a8d4f0ffc001872f0656160c2be85210a46481c3b78b050b9e2c3c8b980b71ab50ffe989911507fe000c6f28e05129d0ffe6058dc90ada381400186dd0e76237c19286a10dea481c353871d0e320bc41778d530c164bd424a83fe8d4f000c6f2876f26222c122f1c5f30c0210a22dec63f1bba38e210bc217054d09c63c5899b062a274211dc92305e9085e4bf82a283870bcc194412b8dba03843448121039a020c138823b20160a8a03fc2171da5000e001850b0afa160c09581c30dba01fc3238d01158e2e0c99345438dba3472218d099024901fe00182ad0006142c2be812b00fe4b4414bd2071ab5071e3428683125d070e001812b1c0a071c285857d2836070a0e3c0030d9e142a0e1d4710c8e)) (q (ReplayFast.packedGroup 6 0x4aa10bc7211bc504ae2858217097212bc04280030dba0b6439082f302550b66001850b042e12e42a48be91bca435c98886d0842f02140019313047e0b64179835504ae085a16ccf6706d23e2a113d12506e2344a110c01505f60492108c34d044104ae092854905f6459a094cabb1f6d021604282270ad215ec2ba812904221c8436e812b097e109c968939b05b104ae095890c8423089c09481130aea15ec2b4808504224b4421384bf18e908469cd8d24825304a411385690006481c10841df83ee077a094c085044e15ec2ba842707be15a41c08129283602cc1c34397884e188c1de842e870f14a408782d88707387c4c3831913fd0e0621391b707be000c1ce93211b3238cc5f08eb485f31a5c2ec42f586d23bea0f8c6dd03e24c9a16cc00303d90ab657c93251bc90a8e5df8b94838f0124993807b038d0a5e313884d096e10b2104c62704110a566cc80779c6601dc75a4215842a04bc64f42159b7a04b46d64085842a15d42b4808500063dec757837106ca04bc7968f8b051237fa10ac2150a1508c6509846d1449085610a8575044f000c6e58226842b021400182150ad2148c118920727ea072412a8289845640ba12ac29506de1dc2118c00304624d1c11dccbf224a0dbc77d42318006089e9038206842f32fc7964215800602149898f7b1d5e04b41b78e7d254a3d9a103ceb5025a3a0a0c5c4c1005102160428113040e0f9c29484c10966062c2e542078006081c2ba8fc6840f000c04281131702142c25d8fc68393072475181371c89072609891a0810b081c2ba850b096e12bc989823f00061b740f882150dfa481c2b68647042e0124449942908b221b404281c9070e08c40158fc10cf6038a10bc003240e07b210ac2070aea1522108d2d103d9081e001920701e907ce0fb86ee83db07b46e181351c8907c62cf93071aed07b6097812d1b6907ae5d0812f025a36920efc25310720ca206bc32b065223b4133859f01ad056e6a88e9081eb22c475740dd84aa2d3c45a40d783be35da03fc215042201fc78840d5922a0ca2056cead025a39ea00ac015097212bc25b8b430d1100566e482f48007000c056811325be005400180ad02264e6c07c80f5000a035c06a901303e5005600181eb015a044c00a86dd0ad21c5c5c0854703e1000e0568763002a02b425984c12736044c00186dd02b603742b485210e5e085c113871903da1a1406a8dfd005209a4133835700c6081c11d87c90456422402a8d371a2908ee21e82891c3e0e5a113c0ad02b6037400a85690ede172c103c015015a056c06e85692736374a0adc01509661304089864701a640740929111292a41e409182671266020c809951908c50376056811317024e6c6e980ad02262e0425d84c100061b7438f87170e764c4c6f280dd1f9a17cc3f28dfd05122c1206ec6dd00524acc69040ad81ba161c28580ad01ba161c14b815a815b02b409280dd0b0e142c06e8587015a005432386dd1b92056c48f83f51346188c924415b8476037606e815b0b06142a0adc0ad024a000c06e941b05b202b40f7825903d60ab40ad918706aa081c84c415b802a0b6400180dd283602b40f7825903d6511c6e8876f0d7e056c1798355000a52549a2818d1bc21e2c5408d4c82b7191c55a918708ca18041fe854281bb02b416c8015000603742c1872f1b920494113808302b60a8c38c81c306aa1d54476918705aa019c92b877c854702b400a82d901ba089c041815b0c8e160c83c876f0e5a546433591572a39089e00a864705b202b400180dd024a4444a4a85831b921cbca2384651ba20e143b786bf038623b416a8d5a81bb1cec0929079292a08fc98980dd0dee42648c3818d08c2374492b83d90d7e4bba06ec23f0d42089c38c80dc83db1b74344901303d9089e32386dd1b920384a4a9111024624cc6e640ada40e02b40f78226815b02b43979313240e089e92b838081bb191c39686790ede1a84453896b2022117ca00945e815b0b6400a8003015a08ec2e68253020e420c194821700c60374113822b1ba253d439d93f50b060a8c3a385bc81bb173412981070c8e1dbc3968dd10e7619ac33d867900923984112858301c6133c80880dc815b481c00182f9002a0b6439d8587042e160c291852107020e0c1948357015a252c0db82a30e8e0e5e4708cf91cb50e0e00182d90e760be419485210ede45e46c386ba85f3000c00a82d90e76161c10b85831b92191c84182f922ae26dc21390110c1a0e2425886bf11da05345408c530f16332a17cc2d92106005439d85831b92161c290800307020e0c17c86710ce60014071832b0b964c849918305077207444a442f98e32191c2c382170b06148436e839700920f046e4932312721a2431482f904de37121e0c32b05de25b42ea43979b92148c29086470dba031c2308465161e2bbc02785f50c120fec1fe8d6d2a3a2ecc64a4383a106191c36e876f15b637442e785f710d90e0616c8dd2860310b42a442e996da3a840968e7085b300542b482e90142372c00180150ad23794989871f05b2237c36842e9802a15a49899305002a15a46e580150ad2000c6f2871f16090a5e2a0891e8477161c39d4217a88a191c232911307fa028a0f8cd67121907ae397850a8103109c1fa83df07460dec22f403b87ea188c2174015810200540f581ef2836) (q (ReplayFast.packedGroup 6 0x24f498a84170d7614b204cc1271a9e34ba046c4f709e600341f19315276a0fd403b825306be021e36e913f0e3a008203bc22b1fe500a627c8cb1098235bc014400d850a02840064015869a337a006c00d1aee00341f38d0a801b0a140508285001a01dc00a84b90926172c36182c0802b0034142807707ce51cc03585d30d86043c2a386fb0f720b0404184e907fd003614280a1050a003404384b90a360234a388014811b0a14043851b092612e403b83e7001a43b42a085cb0d86081c06b809b0132237c05981ec810f01dca398285001a043c25781ec802b081c0f6400d80ee4bdc03b85cb125a0a1403b8927119a0f9c876800d114e1b0c28d83e7197207c40ad81ed09de2b74046823504a21722006c4b70a36124c1f3854102d210ac2e588ab0d86035c14b8627018e181404383f7001a0052466c8cd00ed24b649382850972146c103492b87e62fea493d1ef00ed248e51389ef0ff2276231fc63f14e604e46d144af895e151a3dcc9291a391cc6994890b0d11081e27984f90f964e8203bc07712464c04103407792462f54279828500ee124c25c86f70f721cc2491c28500ee02847418493097204e47e484f1124d01de03b8545050901de142807709f213b44918b8f0972249e160820680ef248c7418077040e04d409b8929264e47dc6f64077850a248c6cc892709e213a4200892b093e12e425d82c100ed24ae14284f109d2081c2a386fb0581249e4918fc902723a0a491c0a105091dc6279891f0f910ffe1ff94ee8b9f11442e742858ee2043c86d877109e60a143e4491f81b24a0a35dc4350802127c26986ba91cb44f4470c397084d1dc614280f50ee20492453d257114e172a46fc5cb161e421a466c5cb24ae4c0c453c1ab210d051e7c58e7d028e37fa103ceb5040e04cc2798fc8850b229c2cf828491831b0436e8504914f1ce44538dc7114e1ce436e86c1171e146c24985190e3e0584270873b1aa64e8437a9443118242e48bc8cdb08aa348a460c8b50b96230431f8a72918338d492b48b5943a156452348a78e722e3c453851b09261b0436e84e105824e8417448a78a361b0436e871f02c21384453471b89c21cec16086f5158a1b74a9b871b18c23492458ca5b0ab6291a453d3a11ba5226e3469066911704445dc41a7834e41ca43ec6171995213e2ac935283cb184c0f2484d8ad253ca24cc1af12d10fee1fd8498906318cc998463785f624da21fc637087d207e34989a4900b012c460421b866e086a3e9c62d164905167e28eaf028a3e2a3e5cce1026635ca3e4cfc502663aba3ddc7bb027604dc6d2478d827204f46d7478384aa0dac7c7477d8c2223f2160c2c102491dce23085bd08ca013c4a3477185e62d723b1ce171e251c5619992c28da31b6c35380288d773eaca1f8fa28d4f19bc5a446818d421bfc267945f0be20f5422f4671930e1fe44c245e3891a25022ecc66b29c11756179829e85eb023417a8f168b9f02fc5b845bd88c243ec2b6c6010bf21192270c6f10e75058639c873b0dba1b0438e86f10dea0582160c6df05810206986808086f3389c7158e311c1213841bc439787be0e5c784455d903e169a2a1caf7159d14ae7d98d93080a3e6a291c9ed109226fa285ce3d1dee0dac7a344b1896212ce5708a1b0aba28e2258ca4514a2154451344afa5a2500ca38944507ea4cd2242d05520c60772222d471158e5112095c247049229ea063c0c70255093e127824d00e110e63078615132902b60568133027238fa21bc0bf230d07c60f8812d02663a02212c5b31f6e39f47e28fa91f3e10dc671441387ce42221ffc13d027236d214fc329064e07f415440858c4a4d32001d207000602148e385cb1d0604e414f43fd8aaa156450c43e1889221b21e1c2f304750f061de86a1064d0ef63c68326877318446fc8912870f160423f43819a0a3c1472a434d826604bc70042ad8c7e07c672281391d6504ae9e68070825311fc0944085810a04ac08992df010a04ac0699281000607c49e483811aed07c60429453000607c43908910844306cc88a41f1810a04ac25981f111da04920f8c12b271e0212095c003025608849688569262607c211fd1f704750886042822102564a0c1f380271b96004c1c04227927e0aaa110c0850006514c618412b810a000c09582270442172c86b823f0aea47dc2b68125292a215422c9484847f4e941c34221810a089c04193a502561b7411085750ada0494a4a850b047e4c4c3238459096e02c42f48b4302d20d540c882ad047108860428227274a04ac001834d0e4208842b4812522ca0bcc42a42218dba0884285434d810a089c00183b90ad20494a4a834c8773021411393a50256000c21383df0106142c11f9313240614ac89e80b1052e0454092949510aa05d443d4387884e372c1c08569236d089e113808520f215ec0958575084e0494a2986dd1c260ee439083868773000c488422780060214095850b240615b4092907907720f8c295811528a62444179835515f2089a1dcc6470dba118ca8c90d70d7e0e1e17d801487030f9c99042d995760b62095c0850256049212ace59026e3c5a095c12b0ad20214a29838105e60d548b293450006091c689938904a90e060958085292a15a4a29800312220d3686b915922b64594033864903964f0216ccf83027637da095d313260a) (ReplayFast.packedGroup 6 0x27da094c9fd05ca279a093d54314dd022e16881950115037671b81351b71035606a8137026a37a206ace6d027636ba063c0c7026e04b474e40c79c7e04c4736409985960b3c58c408180360064024804b02460a8a014c55b24ed008619884a2801b0034010859f082600a40278091050a146404086f71acd0206048825316fe19dc34286a7107243b419291910551013e39d90b680531ce485b4021801a00a404080210132124c350804f018e1bfc06a88a70be217d431284f309e213bc2318253058208ac17440c78042003404080990d42124c39c947b02c2354c6f58296809f003404080990d42124c28c80290dee150425d84b703e64b4c02784f10582031a027c00d010202642a081f30dee00a436d85190d421bf425b92d3004212ec6bd851b093e10d406e804f044a08a45a280af286a065c2da80c70246436c0648d63215e1cfc3b087d101d20de2027c46109ea013a06ec00d0102026428c84b725a615040f986f7097600a41298321024a031a06ad13d0d42124c28c86ff0d0217c42fa86d109ea117a063c49f12120a5204cc02101021b6c00680990d8244fc323947b09c21bd4128835504561d7c14b40998042020436d8029001a026439c828504a207dc99280c6809f192c2de84610ee6119402783bb049e12f419282ef11f1026601080810db600341428251264a1512010c0810db600a4006809909d213cc27880d50042037428c86a10316133c160812715760e8401190bb0429049e36d8623227a04a438f87a7085e0fe485d8d2481bb026406a84f301021b6c014800d01ba2b14142825103f207a419086490c160494a148abb042903760068081013213c406a802109d21b6c014862302521e9c472871f0e35008604c84f109e613a40408029001a1bec16080210a3215049698abb1b6239da010c0810db6026427886fb01aa13a416086f7001a13cc562828504a21924010942903d903562b88099828a049c04086db01320354360818b01ba1a8424989211766146419183211621051606a86c1001a094c4d0800d01ba020404c80d50d42069c63d86fe824f020436d809901aa1b040c580dd0d42124c4908bb30a1a003428d851900520e7431181290f4e1cb421782ef07f224fc192824f06ad0356040809900521ce489e8abb01a9037604080990a3200a4006854125a62aec45a8fb881ab30a47dd4099810200a40068099050a09440fb80d50d824554324872d09c2069a06ac73911ca031e1cb822281330034142825101020c8456286f70dfa1bec36d81250132231488e822e81330a2410382ac8103003406380810a32124c28d873b028a037402480d509e2117422b8099049e0cac476832881ab0034040851b0a3203745a281ad009202f4093873b0926127c01480d524824d54980824f06560ca443d88ed28ce0d6206ac0c7001a020428d851901ba02ac02481450e7605a422a845b0132089406a41698e761f2439d84b70d76152206ec1450e76077c06e4145818e1cec89f800d255a1cec20b80dd818e1cec014846109ee0ffa040c0c7001a0374a3d87370102051422e845705b2151c0b441458102031c06e947b0e6e00340148145248224a49aa864b0402008416c420187ea08042a682238b66282a0a2c5470289020606380dd28f61cdc04081df89e62442040c0c701ba51ec39b800d00520b640fb82230a8e020206ec0c7005200341ae87370e3a077c39b86c10e3e138406e846109d60d321aec00d018e44fc95680c700520d7420bc4f307ef47dc0f6435d88c2151c27b88be813302f402492fd04a6026401041dfa55608aca2640dd800a1cdc38e86dd0ee5031e00680dd0a32146c0ef80c709e61cec48891f7018e13cc39d81ec818f037428d8519001a031c0efc049051250648ad81de818f1cec06388c505e6406c851835a818f1cec06385490f91081e27c8504818f003406e873b0a3600a406381f70656001410340c7818e428c6148e03025e3aca103c20707fd0d6625f84f5084902d61fc80b4869b2fdc650832685b30a1400640dd8e7603720efd02f01ab093c06a41a7851247dc14b41298c922fd498640dd8a8e0034014812909e613c42b881df01ba1c9c324930d205e069a06ec547051247dc06e41298a8e003401482d90d82428c0ef930d02510b6639b8c291f890a5e38f88c10c7d0a162e68ac5218614b2128d20f25fa14b2111c54d1bfe04ec7c541a78a9a0b62063c5fd0be210bc21584b70a8d0236308906c810f1b043944029801a0f8c9da931507ea00a4311808d28f6021c39c83e31601023636d808d018b088c116860a810f173499a920e805300a400683e3276a021ca3d8737018a173c48840c5801a0f8c9da808728f61cdc014931507ea03140d3844f08a6031c20982510a5a510c33a8fa708321aea128c5cd03f2409c01081250f95069e1f193b528f61cdc48840c78d86421c2e3822904ad021e00683e3262a4ed41fa80c70e6e1c642b5808704a62ad419440c7801a0f8c9da80c5034e421c01480c7082630c20b4cd6f0041035e3c68e7b026a37ea063c22b06ba114ca268f0080530f8c27684f909e6043c27b80290db61cc4350852c811b094c190808706b100a6006810f009624f41f1931508024ed4046947b0e6e031c014852d093e1dc49808294818f00341f193b528f61cdc087804b09ee)))) (q (q (ReplayFast.packedGroup 6 0x167c2d093f9040a029403483bf0a06530a03ed0b70af200549dd859f0b960a5409c8cd0802b001c30186850b3e168c1688015182e0c142a5840100fa172c91b82ab105a09ec4de89711a8d01f697f8c170cea03b45b99349031e359465e80cd19bd005600386850b4600541219237055601f413d829c80fb1a142d1923700df0aac16a4015800e4bfc0038015216e0274342807d00de0aac35185790b4a0b44399854b0802026c0718431230d038e13986830cee141c064867501da00d42cf85a30b4215b41e293db08664e740c78cbd0e9205043ae80ea80df180c9df806e813b4a8497f406fa54e218200ac6830d0a038c21182a2800f00542f590b70af21a0c33b8507002a001c16086750b3e16843688ab1203215b41e28c1900de172c56b819d1536171a037c6d10cee17e430185f30e661cb454187df038500563648007a16e15e400393bb002a07cc04e853b196218fa00ac5eb03fa0a4c2bc80150c7e4b4420086830cee141c2e7867501da00d42fc86850cfa167c2d0866f086a455ca43912f00de4f542df8b1719be04b46644015a8e218fa003d0b70af2001c0e38685182e0a7c33b859f0b961ccc55a94030029071e00390b7038e15e433b85f90d0a17543968732838f42dc2bc871a800f42dc2bc85a30932001c33b85f90e6647dc396400785a215e42a584010e362dcc33a80ed0b3e172c87892a500de0b54139873125a210d40e384d30e6e01140038cef0a2632ca39bc0ed006a1d2458b875d1976247466b47318b3e172c5b9867501da00d433b86830b4215b465183bf0e92140c65e875d2986247406480eb19b11c6e342868301c6108c31f46d18b3e172c5d146c985821b22149c293254e222a364c2d10a950676693819d19e10a762cf89cb139a27445c489ce83fb168c0fe829d02f11aee5198a5f072a2842066c4a701991ade530830f13f11ad616885468d4f502c1b88d328d47168c96446818c061a142f982ab040a1d1a33cccd5025a3312216c1ff01da0e2430085f3085a2ebc6748a0d137e059c4c445cf8b9e2e4c0cf8ce48ceb03b41e783d11ab919a62cf906f1461192e19d89da8c0b312c6108c57106a310a0e3c67d2452071a075c4a701d50a5614a8cdc8b9f2e4c67a45cd8fb2255a2e3cca301da00d43a78c788b7f01140218cc0893307f424c443381da33246aa8d5d086632ea180c0ed071218042f9830088cf17ac154443388664c2423344fb8a0213ec47645439126244225cc4b91346150a16cc2d912a516f609d81311b8516d60bb82028b6704dc0988e3681bb0374097812d1b4d16a6a4a81908abb44f4350919e801b003400145518d564dcc366454d8a7e188c4db45418d6215021dec3bd0e05133624983d707ba140c33584cc89d303042a64101820213a22a6c4152999150e07c80f700ca42a2080c493020115063568bac888b109c1be84451a0114b67168fbf094e3e7228dcb07048e31da26ac2cf09a9118e2518b2708c6026228cc6250c46532a289c4a70b7d02d682180b5085a01a4890443ba13a040205ad003016a10b20a0c141008e01046fa41418e9a2c5c3f6814128c610ec6fa450d86761adc871879a89af024426b45058a263162278c49316623132274d3af2772141a270c3d30e9d040607c80f7251a0402256ca710959135e0e286250f3235f430544d585962c6a20ac0c1155a105202ec62700b90f061e09448899f3dd47d844c1988e0b8c5cb44bd8a9e458225dc60f0ab9081e24782068973028c91880a4896f258c55344af848a2afa209c53d18fd0cde16583370825128e16782cb1639118e3a8862a88bb00fc611445b8aa21c4222bc4051f41115694e8fd888a72e1c1718c3a889f155c5ef8743110e425221fc2e316ed10be8c6951087270e4c6214417865e105a215c68d0d91105e3468416884b1b6412f869f257500863d68020882f09842508a9320ea135c3cf89008663291c34683308827433c32e8e5287f30c4440b42afaa220abc26a43a7858a16a2175c2eb0a710e5e3a188791fb90de67bc8e6b09b63df2188c61306210d761d6843e85d71b641754359871221f2198d0a113c10bbe190928a85d30c84551403b8a8200ea172d08d25550b660ce81a31dad0b463378683172203b2160c0ed07122d0a156c68516fa0aaa14bcf0f12f90a560968cce850b0a140988976850b3a7c09d8dc084a309446c38e41027e38ea128c131025a39ba127c6a310b908be441880f110a43bc4748687293908a61d383a500de50b2112c0c328ca473c2084223967230d2100c679098d07a635a86b713b9077e30886151335069e06192da83430b8c5d54127824e27fa0b4c68d24cd037e0b481a1034e07a43898623040231c46428c551906303c567824903be26cc08c80df042b503c40b41df959e320c5a5831503bd0806389862303d2088c59483f3107a001459a88d9189d068610082150341088e5668ac3157a2acc2a18aa50c5e1ad46954215954610843458b6b07e61aac6228bcf187a2cd424783350cd108064d18c7f0401081e31791370a71080610089f683432ca45b5800507e62f3c59a8c4f03422aca100ca5b14ae282c0f2899283f352844e141e98c4a1c4a0efc1671e0e439476241a782d21ce4a2441958c5e20fa0c5c36f06ca502436641698e6e15bc5748fc482c31d0c29c4145861e) (ReplayFast.packedGroup 6 0x18fc00f806502090e562928910871b285459c8a0686cb0aac51f42b393e62ce450042ab8d1a4d3c43b881d0c222c5447a87d30fea01140cd84e0807b0aac53582ab0a961a345268a1105660b048a6887710de1f9c84b8be71482124c3608c4d213a0ea42f59117000a273c52f8317173a00f453289fd1362198c511884f13690b062a7856722962902159ca6d0ab62ce48408fdf20ae29045118489217a15944d88a648557152c60882ab149e284c15982c106ca290c24986c1189a42741d485eb222e1a2c00289d1059e0a7453389b1144a08c460385591eb10d961f68555091e14c440b8815103a1e843ff880f06ca54045124365903a20cc323836514ce1afc3b7832d13d20afe35782cb01fa44e415f43658d5e18b42d7829329d626ac0be83a913a2266ca419529233224ca160ca130ad2159c5128a4307f24622159ca4f14260fb4537862f0ab61aac8b081db110241fc29a8733068216442b28a25046204bc3f442ab85561a349a78875101e277ca918a4885570abc346934f10de425c43a880f0ffe21dc4198c1105660aac1608a0709261b04626909d075217ac1499117141e00144d889bf14060b3c2ac950526f50b062aa848f0d5e46242988a0307d254a482d89d6855715a42b382aa85671a349a78875101e1e8443b8833053e0acc24986c1189a42741d480fb0bd60a4c88b80050582156418086b10672548c93789ca860327644d889e485a30ce448042c18d1a4d3c43b83ed10de425c40e8535023e09943318d1e85671a349a7886f212e2f9c1f688750f420acc346934f10de425c5f388750f4204fc09c813312ba199c48089dc856714d429886610cce277416583391b390a7e2a785690ace0a7a157c73305461642156c68d2286277a155ca032312281a14fc68d269e21bc84b88770fce0fb48a58535053e2862151c54f0d1a4d3c43b886f0fce425c7e79161142a0fb48a58535148a1594513829f8c6211b40978442853b10bc14942958d1a4d3c43a880f0da618b415788f485271ab40c74285807a25ba13dd0470a6509e62ad808c84431a349c042078aa607fe82b925e83fb27b444489d683f7277c2a989dc83ef07cc522855514a107ce2ad85611471076e5278a1329da290a0ebc8392689071e5378a15148a29448a4869514c5070e3998590833b276c3fc89f0831f18b42d64187807e28d20bcc77913d505d640e95128283061c4378fcf22c1042e0f682890391040612881331b0e38ea076c0ed027e0a12076c285026604f46dd40eb8e122dec4f889db22ba28d2066c62f0c76288a050c1fb0ddd027601f8a36813736a41c0836d1b9d024623a84448103154c103407d87c6133203dc6ab0a8101de82b91472149013e0278b7880df1af4428404f8bc2177a019c6b9245500561a188ea8023032ca1540078b3e172c6b3808100fa00cc00a807b000e19dc2fc86010d0a42dc027809116fa004404e82a50202259412987391be201dc39640118066013c0488b7d00fa4f4c00a8685002200cc9fb801480674f4c683807d27d1005603d800700de0054019807d009e02445be82ad014202441568b7d04420b4465a8c5a806703b41c486770bf21804341859f176e0ebc5da82d105820f6c1f98c511256140c22f8b8d187a0eb460e401580de168c91b80330d0a0aac04d9385288a180c34283050e8e0052019c00700f601bc0fb841f288a15b401982b31aed00ce33b86830b3e2edc01982d10a060fcc55c409b8122013a03dc07d27a601ec342809b019a02445be841f0b2a0a946a38ceb04f22ff464e409d8122165204dc09d00fa01ec04d80cd01222df49e9868500230a9456b819d097210b430187470bb6127c00840e393260c344fb40cd80fa4f4c003809b1aee1cd45f8409b813a01f403d86850cde4fe404d409d80fa4f4c03d809d009e02445be82ad083e1654050c27b1306351c67581e119390276003807b00fa02840488b7d055a027406640a1800e01ec03e85a3014248dc18040a18d0a0aac05080cd84f62722050c2210d6901f69e993d7009d01ee003804f27a64f5c2f9866f0e024f4403e404f800e013a037c06f014202442cf85cb01c61a142d1807b02f101be003806f0199038e30186850be60aac1028d071a8e33ac94b81db130501be050806f0b3e0f9c8bc92fe814301bc9e980a11aed033639d8d7680fb502c3538cfe80df01f416880070d0a168c066809100de0a9c0bc827b18b501be03e8685019a0244351806e819b0b44003854680fb42dc1688c15000f001c2c290b6800f001c2c190b680f71a8c153401599aa04bc6534007800e024429e86850b46005485b872f0af21bdc0eb807b19621b4496f93e519fa01ac0ba82a480f7167c2e580ed1a8e35946b08cbd193a35c41b284a7080a4abc33440158a7e024429e86850b46173437780a500d2019c2e88175216e1bdc91e86811a8d00460768d6108de3272003c007002217ac364400780220b0400380ed071219dc341859f0b4242dc2bc8507002a01ec03e8ab10ada0f1460c8a07143228f45c68c09071a0e546558ca923e232b204ecb7d0d0a19bc04dc1b30f6501f63018685060a0e0c33c407b83fe4fe43688ab11ab500563648011800e00549dd90b70af201f4658801102164ebc29d807b01364fd4402409b802201ec2b692ff01a219dc34186030be6)) (q (ReplayFast.packedGroup 6 0x24821fcc0070fc90f8e003890c87b7001c84243c5800e4bb21c6c007213d0d96003932486a3001c47640e1800e03821a6c00726510d2e00393268603001c98542ed800e4aaa160c00708210a5600386368497001c43641fd800e40fa0fdc0072071070e003860a81d7001c344406380ca02fc08383fe8023004429d8063149e28ac0758709007e16442b38a390a9e277c91988030eed03ae52880eb10de3f3c1a091f5211621c450d8a4b248e28e2075d1d91491018e008853b03861c240318a35030e16442b48a250a5e20543ff8709030e16442b38a43146a0bb44f44063802214ec0e1806301d6004429d81c300c6092c2c8854f0ace07f40fd910712061d0c43c86b724a1092e2b480eb0b21018e0e180110a76018c384853b049615e4346803f05290ace308829f8ab223fa14aca1714661564308923926f621dc244848f0fce28a43318c4d268a0ea4427424b8a7616442a785670496218c3fe821711fe1844131424b8b22159c50b8a2923121d0c43c91d9145d018e00386470ad242142c8870916f61a344ed898d00c628ca10bca19246627620fdc69703f507f650b8a2913e20ccc1f7848f061e047c26885dd200907ee4f78a191fee27620e1c01103fa070c29d81fb146907f6008821703fa092c0e1428594822da450c424b891a153c7ef41fd8a7607f459c8a290aca08c650b8fed0c2e28ba10bc0110a7602742c88a370a9e218c3fe8a6d042e184443788ff212e289c60f8565023229142888ab709c908869a78a6c842f48e453641fd946e28cc355868d167218449a78a291fda21d44378a171f9e491482a8a310562276a0fdc48d14de153c5359161110622043ff907f17be307c51285651486144447140a788a62f4a031c2cb049500f62ad90bd2a4e323a008c54b000e004401e8389098a12d426180630ace1b04490842d189a427412d832d075203ec0538a13149e29ac4f483ed182224043d187dd1066101c14982311362299a053c0170ace31341d4868d0dc621dc43a87dd10661e84053829312020c0446589d682170c3c14240a79202279a031c03d098612d400880a7021615e41c481250296284c5278a4313fe3b6453583ed0aaa14dc608935106663a7c40b881b144a1f74868840b24ba023c03189d08297052c0b4ca3913e6431c373414b82960fe44fa414b891e15548a589ed0d1a2a4c4eb410b871216442b4810b1426293c52189ff1db2289429988170fba232c535410b824a0e2400b810b14220b04526410b8a9e07ec0fe8631044211b40b4812f1d51029e01e84c3096a127c008810b0af2029c8db814b042e284c5278a4314d628941188a6707d6116a0a5c6410529029e1ea86472a5211841f480a7052a085c5278a4314d627a4533848f0aaa03f419b833916c2052a10bc2171482284443f8a4c842f085c4548365140d0a5635f90130bd2172455a89b8842f1a349a7886f212e0f1414a89df17ce275a085c03d098612d400883890b2215a48db82630b2215a40858a13149e290c51288cb20924622085cc110b2215a42a781fb03fa042c10b82218442282210bc631027605a20feca39053e281a085c0070dba07f4390821711da1a2416a834d01b6042c11d41fda1ae3e047c283ad08da283a0fdc56914360a7c501416987d6232c23687db0fc2110a008c0110a95005e308861d1421004601e84b5002207ec00b8bef11ae07f40b486ab0d1a42048a6892310de3f3c15942afa14a22043a09238802f153c2b2801707c6293c4ff8a250d560d2a00bc54f002e29ba0fdc01117de07ec5098a4f148627fc2a9848f066a44cc241926c83ff01dc0ff420780ee081a0b4c9f51112277a008c01102d2070a151c33b05960fb49138563110622043d0907f2266199c6ce41c78ab60aba0b4c54f038e159415186ab02d2293c51289e9108e0d444419469101e196c9bf41698a9e0a8c35583410e1e05a4440861d1ffe1d04803927b062e26fa151ca5114de0a8c53641c7838e0f6c0e381e9085e0e3444090a4840f081c52040118022070a046c08d0a4e497a217ca4d14d62ce4520438d8e8248541c642af855a2932008c03d085e0abc00384c320f215e408c86df098a004407092811222436c218c06d07410abe003803d085e046436f84c3096a131417d868900231aa42bc854f093e098c15784d30aca140423182d51eb63d847118e6507a60042157c1c70c5e076c15782ac885f00f42178007098615e483c843126be0bdc8ea86df0866212c8c887828867001c8ea84b511da15e436f8629086615942808911088b456c17a4433800e15cc292854288630b7c21e907922d64d149af833d1f1d10be83c84c523ee23bc95483a0885b1dbca3d84f080c7001c36e871906ae1a240318947127e0deca944423800e1b7438c8de2883f31f42aa8c6a87f3105c4ef40338cce00ca1d7c13b1cb9085e00386dd042d028ea6580a2868b4df450342b3886a26c41d789d50c6a0c02111c55b141107ee1598223147227d420b81fa85670e3430e8169068a3f7c24582b283e70f9c1c681f30c3a0d040b443e783ee071a1a5ced913520d2a1f1c71502d249b430e8881141227b43d4874124d5005e14d8a1514a2005c50043db9426293c521848f07da14c43a18887244e27a21c6c38d14110f1651f8a4b17ce283a1d7c88929f5028ea3880a3014a) (q (ReplayFast.packedGroup 6 0x10340e142bb89ba136c7aa42af820246740764279951628020f9c575002107be008827903e6000c0f793050aea481c4f382cb057509e600881f30aea143c90382b3055e09e215dcf69027239920f9c0110aea14ec15d920703e642ac0f883ff04424d548b292a3047e1caa0f9c6e103e50aee0088575240e0aea11bc1a9046d0aee09281f0844308840f8425184a2107a157c2af148a03f4a5b8a50855f450c15d8697145109e64f589db0d2e4d3c0f8886f02323f3c13c82ae857718bc8a1865b11790ace5368a41146646bc52642b18aaa157c61542afaa4a2e1a128c55b0ac2317a080c251027e0402151cb9b05c62f72140c005295508f612e831705f1088e18c88fc843731245ed82e31731085e21f8bc483f3156c7f48743110e38420f2c7a50951071e51989db066e28c20ddc64d137506664b18a75096d05e63268a98819f091c53c4011802205e4067815582aa27d429e952b1455055629f853d02aa28144f682e313ad055629f853d02aa06643d88eff1c9e205440d87a121a20ccc08f872f181a06ec82689bb059227120ddc333023e2614164898e83331cbc4ea8c0d13e615547f488150ffe48ca0aac9f10666047c3978c0d145205542aa904d038d033e00880cf02f1055650289c313b628a42478555246a121c89940cf82aa1cbc29e853f0296018c12980cf149a271c4ef87a50331033e29f872f0a7a06ec0a5815504a60a0403181e5019e09144df89d703330b149b841558e5e14fc42a927d21561bf483c856925ce0e32067c53f0a7a1cbc0a580630376079406783150502094c16a82cf048a0cf43108eed19e63bbc8fb819902aa3a1440a854f0ad2159c3ff8216819f1cbc4e789bb019e075c35f89cd0d2230da067c62107da1b5c10d89cd019e25d44e041e58e5e052c4c189991312261434f825d058a079414081d7296642ac35f85691249079619c848d0dae0aec4cb80cf12ea262a0ddc72f0296018c5198a051456270c4ed83ed0dae0ce416281bb06aa254442a41bb83f2263412489c3050218cc0dd861b145d071e502898d07da485c8f441959c9e26720bcc0110a7e14f40bc8125038e1c540ca857903ca27d432689de83cb1c542ad81e5023e11820f2c9ed046a27c20cac0110a7a14fc0928195141229344fa8a2b03ca2644826865f138d06560ca8a33142227f43d88e4f139e41344cc41958ab63844440907f0446047c0ca8eb3183e18ac5148565142d088e4f68fe913e1071e29f853d140228545288a37013a1ec47278ac882f3004429f853d02f21bcc04e86f7038e088c5088a0514120d04708848d0d561a44440804f20fe096c1578c1e838f0d040e381c5047a293492d8a48847b0d042ad823d07da3844440907f1fd214c433082a313b5071e1a081c7149a28ac62e8a48838f0d042ad823d07da071c7088267110241fc29a82af823247820bcc0110a7e14f40a5806302f20abc5088989137e528c4eb42af8a7a14fc0a58063055e29344c889c72946277a157c3410ab6071c11eca33046b1aac54a41c78c5e3844440907f1fd2270c4c681f9035b0b3c124823c82f3004429e853f0296018c0b4c179146d052e190814a80c70c7ca5280628297529431281c5251e3ce448d807d80ce06b4a99406391ce49fa00bca6713d20cdc535401180fa08d400880170b0a15dc0f8814b238e3034083810900c601b4035801f0ba602cc56a414b88ea44fc0b4814b149e27fc76c81c6851f276414789ee80fb005c00885770b0a42ac9a28235238e07c415882b30d8201f423d82af068a13f41df8351004e0b54081920f2232156451189d9066e28821a2c6c1238e126c907810d2232156450f8a2513b21f0c510407d950e01f42a542b38aee16149148107241e44641fe82ae8563471c855934503e244fc9148107241e44641578555148228fc19b89dc855f292c52689df18c6293a11ac23502490a164ee8a2905c627ca0b4c169148508d600885850aee005c855808d0a4a436c8c188f1241e0f0a118c493189901f62f58107020601f48bf41c78aaa3aca00bc1c7002e293a110d18707fd07fe35c835c83b7451411a842c838f005c52682ad14a1023621b83fe807b02fc8ac4017802e29bc008803d0a7611d451a844f144900f60088a6b0c5e071c26985770b0a11ac2a58a131822127c1f6803d144a155c8b0888511021f7483f808d1d9d00f6535862f08d640ec32788411f9e00f20e3ca4303b6516423a8a24811b437c7e1853509220f4408c942b03e217ac71840178022005c29d8475081e107415980cd046249dc2ab86ab191a0ac44f74017802e00442a5808d038e1aac0ff82af1421023650a8a6d011a081e513868d044205061888876811b11ac81d846e802f004400b854b08ea12c404680cd09062bec142408d946e29b42e08a26802f14ec1f3801703ee081c508834513ae02343178141025a19741b7850c85631b7c50b8a2313b21a5c91c91dd10ea0d3c15881cb144219140e142b3946e289c1598a6c8907285c8d78a1888df285453687d314d1118e1ad8ea288c30d6c74f4007800e13ea20ac0070829116e00384e888a7001c8b142e5800e0b92112c0070449031600380c48893001ca6643e1800e0f82219c0071ad910be0038bf8885b001c224411d800e0472208c0071095102e00388fa83cf001c0f34407800e) (ReplayFast.packedGroup 6 0x3a2205ec48f0d5e272434989f7064a0ccc12f88490f2a26bc9c6864907d2340a02fc323063e264c56589f680131ce452b8b8f0d42053452388b30db6268c50581af167e27dc05e83330a9e22d4100855501c6191c38c8a3b0de60e34249805f001209ac4a38357121605cc0e183b7039a089a02fc9c905aa017a0d7c73914ae2e3c0a688b312723e1c4f09345048e18cc19b8a550d7e0d444e493f114a502f64d18a0b07da02f2071c9f71546294c4c980e323d206f412494de829b04945c786a10e72295c0d7814d063e0c844e481d99326236452941af948e08042aa8423092628ea0a6cb8f1346282c52383ed023202f629a8815101e2784a918a5280bf2e3c35081af0e0202f44d1805f0c7e16c438e82ed059e05341b8935a80bf1b6c5c785eb0d4206bc38089a3017a16c438c8a5700be0d344e482cf26b64adc4fb9099268a040c123920f1d0906be31281af0bd608aa0d7c1af0de607c20d7c0bd171e3f3463f85f1045603942f581af14ae264c0ec8249029908ae02f8a5314ae264c46c89c883b308ac17240bd83b22cfc17780bd0402420c129850a817b03b40ec8b3f14b622c41a0850b1e8e02f41678297063e27220ecc1d904023a7c1b48e968403291c45a855528f628ea0ecca5b068222c474f41af8c7e17ac16441738bd64b64283415b863e529431291d5200e444414a4159881e13e490340e78cd60802068c05700b20b6a059c3d30e95025e504811f13d9024e1198159233501e60ac85b680db0f94587405d889646da01bc23f00da344c72c81391e5e056c9d28f25016609546868d0905b236348fb928120f23c3406480d31c3200dc02e8f3101d21d8403c8401080a4d7c78e403780da056c6898e5902723cbc796928101a63864064825523ee3c34a4a812505b2363411f80d1274a3c940598043215e4c643b0849f006e09cc18a827f1fc23ae420081af02e6052c2a5405d9e623c3470c80cb1b1a3434684849f00ba039c3b082d300f31d643eb809708e211cc04981d90c6201e44a142d3880210149b28f1c80bb065c7988f0d1c3209fc75c8273093e0b4c696936700ba4d9216cc06d087e344a11fc06d02b608fc12a40d19a1e00bc1a58d8c81670f4c1e583cf1e4e3c7c78e845909de46da036c06d1e5e04f4099813f1bb23a4478b80d92302020c1e1812080db01b4798882b020501b622a8027003e032406880d91d2204bc0988dd91e2e02cc22884591e4a3c7c023845b2452041c70c8f2700da0194058823305b2513c24f83a31a59116e79383d301a2386406484d30aca0fcca1540b381b23a440978dd901a23864064801f08aa3c9c02580b300ca02fc79283d3020e134ca158f2d093e00445c7445590d6043c797813321b63a4221fcd0f06950aee15d8508886700ec29e872f0ad21632111c61f044508f635e823c885b0c543c589d0885327ec5e58bcd106a2f0220fc72f11e110763248726882b159c1f3440f869a439a1fed13f0ad2000c1f3c0110b19004e2b380128143116c20a80a0877f17b40a543a1869a04221c6c4930d42101a173cff1023e0ccc1738c0280430c3c0df86e50cb2197446d802086fb27b49d489d686df0d544bd927c86bb047c4b982d0869f09244c44345859e2a12186c68d0d56546a17cc6ab049f23a49d941ad8022162a0c5c597106d050e24785551805028e308810a807714f4350803b0dfe189438185170146000c5268a411332297c357868f0b2e123c36b8309028627f418f89cf2706279a0a1c48f2a0e279a051c0a30a2e14f4350803b0dfe1894381913d0a1e07a418481f703160c7c0a1418ba386220c4078fd906ba0dbc4e58081139d050e0a182f91499050ea9d8a491fce27e2051c51703d214f4350803b0dfe18943818309227a143c536899d142a298c040c24929360d1443285e526f100ee29e85170a1e161c2be872f03d200ec18489a318fe07dc0408a6d142a298c05186f9071214aa040c50f2386220c4078fd90102297c347818a81030c2463f89a30a1e54ec51e8a49132a272c506830d069e0fb408c80808077145c397853d007604640fb81e90a1e093c5ab89b3035a29145368a51133a274c1248fd9059e217443487ef0f8242b40a18374835b0d741be81ad14990df68e188830ffe203c7ec89c5091e238a1aec98308aa470a127c11903d2143c12782f904f21c5482a8883101e047c7ec834f13790be65368fe713f900ee28b853d0afa1cbc0fb803b024a3ab2127ca4d14a20d744fa403b8a1e145c29e85870e5e15f42908b57049e188c01d8ba705f229b44e780cd06821a4c167855085f307dc0f4837d05f229421bec62f06fa1c2c441880f1fb2271c4e283ef0101093e5ab81f7049e26cc3b4907929960e84196852b142a28441a98a0c849f07dc1278a4d14a226440d6c9c7068218bc0d6424f83d20e345368a41049e273a0f4c1e916de29121c6c2f90c5e1c2c441880f06de0fb40408fd913890be652289d3091e0be47ec91770a710df60668a2313162704259834103590dbe7ec89be86bb0cd41a98a48869f143c4d989f30aa654ec4fc4345a936195443242f987d20fb450a8a630c4610a41c486f8849f093c7ec403b8db6145c23a803b227a0d2c2be853b08ea0fd405d8465168e40a42fd85ff08660df2164c2c91b3e04bc70642c9827a04cc6cd42c58832))))) (q (q (q (ReplayFast.packedGroup 6 0xb744d940cf833a033c51b41e38492183c0f18165054a0b0c1ba87bf103a53dc32a40cf945a1cbc19180cf06aa454c86b81f305aa135486440cf8e5e033a170c3f5081506760ce8a2a83ab0c7c1338402833b1a3c0ce855b05c2183c2cb862f22c254ec4508867110a0f44877881d104a14542d381dd017a202c0ea88d328290f9634886930d1e2cda1f0c38500210f0e1ea9431237505560408155078600245f143c38dc2055439d808085a3159c16d83b682ab02040aa8e68857f0ce407e82d10cce0afa0aac08102aa100434683c305b60edc4f991e713e90f0e34685690ace0f0c5eb914d02822f0a1e1c54f229627d20aac709010200fc4f8408187c202040aa89f681030f0c1f286af13e209944fc85110dfe1c0c312830913fa02044c343e588020f0c26983b91cfa03f44ea43e193fe27d443f83c387860f840068be287870f0c1f0d4b313e50f0e3468b5f1ec645321dcd39b240e042408384c9004e10c21dbc4930a2e1b042b38adf05a50e5e5b38bd9165a1a4c037859717c9038e12480e2871b0ea4359438580764a321b8d3af08750dbe82682dd084102de2e580b686db0c2c2124369833a28141b48014819f033c0714015946e270c3498a2d0e5e41a45158309145e165c46c898d064227c44249345296628a400a89da86d306745028a37000a4b1c516419d945a28140ce836d0a7e188c5d389c30d260b3c355862f06d210e4838436d849226341b4c623038a0c84517864b24b50d4e5438592869b02fc1f0401b8c5e006a1a3c421209a0cf616e8738866f1aac19a830b04be35ac42e94ea864b1fe454843238e5e018a180c317246a44247ee42efa3aa2a3a14ec6110d1a215c1d6882f209e0a743a0884512260db43fa415b800a056c82642ed81b200aa0e3c51705da28dc2b3850f038e27c41778a31060245544ed872f094228d2180ca33268a091c42489c3060228d4397904d01c50c06316830f14f90bbe1648a350942276a0e3c51705da28dc2b3850f0cc64d1451989db038e0b2c1648657146a542c43242ed8a2e192c2878a3306a628ba125c5ff0bee02fc12542e788d63f3c25e858885cb0cb463742dd8af20b6e2c2858303590b660b288dc845f0014117405580aa0c02075c247006d006600c80ea83e700640f941af803206ba12cc01907cd082e00c83fc835b00640d64205803210520f7c01903dd004600c801083b300642174121803211e2068c0191915028600c891680e30064619405b803224ea02cc0192161015e00c838480ab0064498402b803200aa026c01900e1012e81186e880930fe4153402d861e1a3412383b8803b18640ec401ba45e210401640198242013446386db00aa007402c801900361894068804b12361c1411d804904ad012e44e8121065a230c1658057268a0cdc45d8aff0095015e44e82cb1186048419682d90097232447988b680930704102820b045a028200dc89d0036232444888c32716221440e802c8037227402b80490096016416d82cb16b2016402b82db0032015412c823a8033048400d8019201e012c024863f0242016c464871f03d9016e02688c700b60c7c616405b80ae0154024804b00b2016c44b82dd059e03720f5c33b1e890486024804b22223492026c05500360064024804b00b2013446488c305ca0d0470888810e824bec44c81eb1a4a04848ea889104b209243dd41eb809a0d6c88888c305ca013446483411c2222043a092fb11320154024804b00b2401c4488259049207aa172c04d1192156c456404d91862bfc45d804d268a0cdc44e404d8d1a2bfc45d8b8b112218b402680490c9207049e7824104860d5453e830f11490b6602680490c92355c00d80190092012c0908d250e3e18fa169d30f09920f5428142c98e5e471a14bcd85027204b474b4295a4b2421c0d5925683fb02a40fe4245848a2662135c4af160509561239344847f263c9d489f284570c3c4ea40eb800a24fc0754227a5f60b1c43a42018c2653ac6ba950083fb544c40c863107d611b422141d9891a0fb43fb41cd872e2f9a0d7c56908ea06b20b9c3ef02c30c3c08f82e7066621bc42d89130f5e196c0b0414d9d3204cc7b440bd8346194202fd2711d4500e601c86fe801b017c4fb80bd1392097c95b800d066628ec5238b3f0aaa1e3a05ec05f001241344c9800d13ee28ec4f080fd04c243d43d587a105a1017e02f8a5b001a28ec00489e1067203f41b780bd0012052c4c99345048a038e1298036817b002405e405f8012017c50580bda27a2e3a02fc00d148e1c242b78009001a0fb451d85552386220483f938d025a2784165934a801b00240068a5b06822e3c89e8a0b148e22c41f686ab2386158c4418119167e1e8493f89c913c204b4937400d971e002489f913d071a096c35086c1148e28740048a57157611fc318800d03ae049459f8ea8801b002419e80a924161f8c3f587a90e8a0d1c57689f717d2264a004ca47171e1a8439c8a5700121bdc006805f0a9e08042aa87191476124c56f91fa80bf1ce45c78a5700121bdc02f89c9059e1a4c00683090d42053452386db017a096c33d909b01ca17ac0fe828322da1e4c3cb85b305ce1ef44fb8375064209244c940bd8e72295c004805f1392053452380bd167e0c840ec40bd971e0e3451d8a57017a0c840dc8253268a29fc746833d27a2) (ReplayFast.packedGroup 6 0x153c1f5815514ce1c44521856701390556324854f0d7e0c443d18801013a159c0ba8a4281c71a34071800a828300b42a781fd001500b6047802d0f0e0554016814109a6127c04e88af055629520aac02d011e002c1f581b70f0e28ec2af871114a900ce10880fd0abe0eb4019402d8282127c047800b036e00b40ad86ad02aa0ea41d68a43038e08c20adc1b70016023c0a0802d0e12184c35681552a020ea41d68845101e10ac287823107d90556309818f0ff65402016c631005a0554533868d1d0e265c346890f268a198c1aa824f23aa279418089cc82ab1afc320876f156a0cb49a280a907d618c4123951310821e143f0821923721102016c6130802055401693450c92056c35f91c705a208fc2af83110f46200443b8175061e3f720bac2bf13d1056e53389e50d1a0fc2016c63102b600b4533415b8ede0cb412381bf0db20fac31886130f1220c442187ad05ae165c35b866482ab27fc0aa868d121e4d120a0c00b011e0504188881710ee3ca480a8a4e828328d434680e382824532047c00b036e1b84071808f013a1cbca25815b145e1a443099501108a203c9bf89e282b74d74397944b002a27c40c582c724d1023e071800b036e10040068175011e06740f9853d05b63eec149855726ba2922047c17502b6078c36d83eb0c26099400d80f1110a1f7440e8409120e1e2404789950486135a0adc15b1546006c19a93431329056e00286a102b505d6030944b02e9038e07186fb0de2001400581bd058f1a84483935d108a203ca9189da837b06dc20089cb059e3d9c7db92a327ce12020c5c6d907d618c4309935d031606f44c6417594c64d7451b415b866a4d0c517865f1395038e0718401001a056c071800d03e614f437b800b036e0b1c7dd81750ab228aa0bad35d0dee0c241a394b3067e4d140ba87be868f000c2678511047e0ff48559344867f1bdc184841f29660cb49a28247006e0dd412982cf209a272a163c53d001606dc0f98fbb05264d74531935d089e2922149ca2b0aae28da100c01b1319038e370809d0103002c31881b70c260204071932b01e1078637f86251329038e1f586310c26018437f862501c626544838845101e548c4c240e38db24ea40de81e08103002c0f180610dfe18941008a01130e0204071420180c21bfc31283eb063e0804a5f80e3108a210c407907f0526298ca59927d2156292451e81190a9e4e32149c8d9051f548c4dd42018dfe18944c189850d6208020f1c01b01e2221440e890713f20ba44ca41e18316278a0cec47f02b70e1c00840ef9322006c528400b8016289c0ce800b03c62894513834703c22702005c1e3144a06dc3098401051e2764077815b13820b540058355268a194c163884480170c843848fe500c211fc00540ef93b203bc0db898b10e621144079523143d0a3e0f18a25143a27bc4ec828f275202144c540ef83c628943178a2701de1afc3199345036e10044ec82cb052631b40eb835505aa018423f83391e850a4e4ec81e3144a18bc51389ef051e4ea44c580851439078e309868d03c60d8c51382930bca18cc07793450d7e2ad44ec89ef061e527a149c1b70d1a184c3278845101e4dfc4ec41e38a9e286c03b8a2703c628642b38a1c83c7452434a8a1e836f078c2368a1b08da21dc41981b7143221bc84b8be6836f11b419f8a27036e1b842008abb08d6159c1c7829305b600fc1db8a168527159c2c491c70a9628842498c4d07520a4a1c7c401157611b419f8a270ace06dc28781c7162a00fc8e38a20867f05940f1d215036d07760b292fa836f11b451281b7138207740f0c6ab01e2220c40794ea83bb11b42008abb00c2289c0ee8085077e0a3a0eec9c11316236450f41b788da28942008abb036e0184513904d131609240718c6d02aa40344ec41b788da28942008abb06de067600d898a82cb21bc7e780f18c5e533c9c589de813b003452c401b8c2a0924355801b090a0cec19f934506c627a44ea861504921aac242832d14ba185412486ab03ba211440794eb1375018639782dd013a29b4078899d04924da4030872f15cd03c6209832117dd01865368bef05be2d5c1c7843d133a2e9c0ce831f0ed2188c28c832d14c6285446881e302ca078403082a5050203c49fa81b71b150e3e4e98b57071e298a142cd7f026a35e211fca41047e30d41f6423f9476290461a8a4513ba0a14042823e88171a4c19a82cf119d0ff651d8a41041e0ff4522872f048e00dc129904d138a21241df89f287fb290482c8a3c87b7191c1ed43ed948a290c1f68875101e2774a918a3c87db184497d86e9138a0c2418789f3087a472451e89dd297a4d12127c3ed148a093c4e28317061a0cec4ee43ed86aa47544e292fb10ea0b1c4ee424f986a28f430791d5065a0c74133870903d2093a1f3c68d062e0b3c886887d10ea0e243cb880f099253ac07294f8871f29b446c899c801f003ca0243698aaa0e3a14bc58d0b1e143c235801c82970e8490385eb261d033e14b807d85960b3c4dd401594660f9c067836906421c24312814b135a005403e414b87ce033c1b48709002a1514397814a86d3033c1f6836905ba0efa1b4c0cf06d20f9c3128321135a01f60e28f39294a01f40bb43ed819e1894190871306d215121f3c0cf02b60d1a1b4c40106d10c8e1af8eee819f033c517419da4fe)) (q (ReplayFast.packedGroup 6 0x4d1407fc0ff108a0416407828e81ff183c3f940f38c1e274c1aa81cb0c9226eca9188651066207407989cd02da3d7c3fa40f393a6072c1aa80f30d1e1dbc00489d10e762dec48982dd0afa270c1848bf305fd03ce4e589cf07124a648778865051d03a6509800b14d5039e2e494990b850316062825281971a8404086db08a6032c1ee80e681a302041c285928197020407980f9004e125c2ae40c1844a164a040d515063e2d6c21080c101020df44c44081aa2a00140a284210182020418f80cb024a1c5423180ef04f2047c00d898681970304064c20b028903062108005017e0514a8a831f0db627f452680c1025252cc4f3812502964d6411f40c1949a54542108999063e27f45ad8a111c9e28ca05fc253015600da05aca111312006c50a40aba68a095412240938ab205ca03cc12b04d501d607d82ba80e31c2438a404598720112017c4f5005d01b60e9842c80131cbc004405d8dbe135a02cc1f30a910146303824a809b16040084047a4b2421c0d583bb052a190c2348233031a1b0c24d8065284101169f980b48087189c36e884d069615a416d89b68083159c020400d8062010c00680511ef500360188f79001a39ac0298e250196352ca1580e907a60f441e680450eb63ddc7b88f7f1ee64c743b3844d01fe030477082b91ede0d343b5404380623de40068e6b00a63894065804309a60de426e8f7300b203a43b0804d289e50540238f7680b300c42888f78809b00c47bc800d1cd613747b983790ed604b409b84591d363dbc0269164806305140068e6b027200c47be404d851208cc026803680a700347358053025a3a6a029c00d177a1daa023c05d1ee100c62ba8f7a805f0f640179518801b011c00682590062056a023c031001a3df409994471d3500c60a284d300b200340368f770b2213dc28b8f73008e0f2c0388e25006201e458b805308021f1c03a4079801a01b42c8851d021e3df40cb950f02662d1474d80372306068c7a040759fa651e47b88377073d01c6036800d0b22145c27c8d4b07c501b600682590b023dea02cc435001a3df4a87813f02663dbc74d8289230608ea026c19b1dc10036435804d273601349148f7b01b60a9c006404d89a613cc27f8f791ee6011c1e685eb1c4a00c40268f411ef601443a78515100e0b349584051893e00445c7404d89e6352c20880051ef60036008800c808b0f341e88f7306f63dc2020c6c1213900d624982d2801f014401a8d35192616640208d3f07be003c01888b9196e044c25f83e3005f1b0c294400f9a92003c66181391a8635040208d3f0aea04dc698802f1a76166c2cc871f184a15bc21a845909a634e41e583b50f8e0132017c00f005e330a020cd3b07a6003c6618041196e01140078cc30062013409a8ca500b2350428787f100222ffa02cc0351a6a003c66184d309ba505c69c40418082143c02c4041971e00d40208d34806b00d40288d3a806b166c2cb8035079e0e642028c970802003c6619471005d01460078cc3025a04d409c8cd3194a4e946a14035806a003c66187cd0f8a1dec03683c700a20f441e783c91a7e34ec6a28d3900ea32dc03880bf005d01d60078cc3008616742cd80cb0e7a04d40398287194901c60078cc30b3a16640898071161e34440c28cec80db1edc01a804d801e330c021812d026a04dc6698ca51a621d5467b80530336067c6768d450126339a022c1391a8500be09a8ca4801f01b42f58cb7001e34d41e884a702ea1e443db88070eca145496e84d30a4a334a007c04519a617ac65b800f19ee00bc3b0891d06e609cc16a8d10805f013469d859b0faa00bc903886b09a613dc6a18efd1a7101162f58cb70062003c67b804d1a76460c98085251a2234fc26981a307a601d4406880b0eea0ec4857816b1a7201146738d4500f233b2036cd3f260221ac66981331a8501361ee800f19ee01b4026810d0155013602690db017e334c0978ca481830dec226931d0b6e16ec0af8447038502ae1b98d1080db01ac033800f19ee040c2f5806d1a2203446a2406d996e007c2cc85971a8a06c40368ce719da09f40c1820f042602c465240758a1e2ffc02cc0111a81003e007802e808313146a0402f9a8200440a2400f8b3a166c08783df1a8a06d40558059194a03040208c97005e01d40c581052736032465b800f093e14a20c5c4f3027a350a0b5c59d0b2e09f40b541758b36165c253839a826304c409d8db8828b295c04e8611028a246404789f7013a20445234145811e051404e415b813a28ec047833113ed0036047800d163e27244fb8a57013a1a644378ff106662cfc92e408f93c2295c006809d0d1a1cec165815b1326023c4e483a725f607749a2887514b6203c1aa951121ae29520adc2cb013a1a3452b801b186e060452d880914a9023e047934513c20b2c52b91d5065a0d5452988f314b5023e4f08a57013a52f4529402d8c621a34308802d011e539c327408f8c621a34308864f108a210c42087410fc2023c4894155901e1f3c002949d0d0e100a047c309101e1a349bf830f087a08ac8e4920b268900b6318868d0c22193c4228843101e1d049bf92fb1375002e005808f005a056c0aa90810559056e5378a4f0d5654c4442881d120e29820aac02d040d05061a8835a81c706740f982dd1f7500b6016808f001606dc0a0934501c6) (q (ReplayFast.packedGroup 6 0x40dc80db0b664b8474a407980560b52036c1e51502073403c40698ec604fc09d8dd4806b2b44120402b800200ac3b78069006a099c0368083018a034e36582a8818b47548c892a3230e072c3248239292a03cc0c8406d80d200d4133800105ba03548c18466805701a401a800123aa001416e872f0dba1c5c2b380e1005640f4940806d01a902266ac8135075d01b62f5821f10f500ae38b8351000a1b7407085670ad215fc2a7800123aa0b7439781cb01120bdc0e791d704a600ac252837f2736260403640698002475403486410d7e046a036c7bb150206640f2914b00f101a600091d5006a02b412980690ad2159c8b2852501561eea034d1d5018a17fc39686c10a4a182483c806900d903168ea8253207a0a440558eef027e3bda056c00123aa072c3248f4c806b000413383070372475400282dd0dba00d402891d70ad251ec2c5809ba40e040201ac25301da3494208813101563bba000c7190e3a1c7c397800105f60bcc1aa86dd006a500c9aa9187112a10dc02e92a3035a02ac02486ce806b0bcc17e83550dba031404d91832602436c47781ad241e01f401a805d02bd026e17983550dba01b406982d50136001407080ac81a7373c477807c818b0bec17982fd06aa1b741fc85eb01a606b401a806d015a026c02e8dcf25fa483c94d807d005e0482056d49503b101b612980ab070100d616081a680030d54196872f0e124d140008187007e1a344ed8a33059612ac87e898d200e03c2000c71f05ba127c000805b035e02b42f5803480b71cbc28781c7000629044f38a6b149a1a341d5880311ed000616e871f093e0d5438c871d0e5e1b74000850f038e000c52082b113ce29ac52686af01fa1a3433690ac800306b48a2863f0bd600d42648419073a0b1420682f1038a073c0e8805b018a02ac004802b06a201b4000415f815609c47764035806a0ee204dc35505aa4a8c9c4831d200e4b6c04d415d87c203e44158fc682b70e141f0858c82a70f5c972411580122632067c62f0d263fe40b3882105ce12ea066ca0900162932057c72f227d01fe03f9344814b06a40d282a4805f06cc4b040198db61aac38482c305aa001482680810e0245042f885f5028a512c00881f3009a143c08a8f09014a071c05f80b50d221b3442e8fcf019a119422f83fb015e00bc2758018819b0334005870b149a155c51140a5822a0204384804d03e641349d1941b08be029425880cf016904e64fc88f313f904ce194800c80bf16f402f412da672464a095c493080d042e2f591fa81e7019c11b40e38132156425140cf81c6115c6cb40bd899202de24a93c480bb02dc02e8733047602dc4b3805d0e664c1412c808e816f071404d8799017a19ec18286c10a4a1c6484c823b25460882034d18722ca10dc034816281371e6405e81c50406033c182809b0bd6460c86d88ef00d652942da409b8f321c9402e80bd038a1cec10180cf060a426436f80f3016e0fe40d68437013502de84c88ef294a05dc9cb8067230e02da079c7990e4a017405e81c50e760b7410180cf060a4264951918701ad033e17d826f04ce4bac0ae806b0206033a05ec82723c902460088592805b07bc2c740099332051405e899d01e60a644cd81df0012262c2b480910712265494c887d0f9e0c2442283830fe6054a004c12d017a267421a89250d7e02f44ce812d0006265414c899b025600241f7810b017a267407986e1005a05841f3846b130e03c41a8805b02661c7c48a903d0eae0c241ac8426826720e405f412b801202f44ce812d000604aa096c009017a267424f86c10ace071c095c95f133600b423581ac82170514004810b0ab2262a085c54f0012127c23a8555131e071c0d640bd8012156c4cc80bd1336077c31780f3132a1aac8b088a12a76207c10683890a1e03c41848bf311d102f64ca868f01e600244cc810b08722654350862f111a223c2009161114254ec433888507120f4440e91a30c9e02f44c79459162d042e4ca850f2a75041600d8a5e801304345288105149e002489e4105949a2644082810b049229f2082ca4d0d1a043452889910c6618b431893451496286c35f81050ad20512082cab5020a277a086ca4d00362642085c3090632268c52741058dd627d207fc01b144503ce29d814481e3051401080f1037626f2078c9cf01e222043a080f281e3008407889d281e703cc07f923913a103fe01082dd138e274c29f853d137e270c078801b1102260c83f8b9f251d03ce01089d3139e03cc4de80ff13a2006c4c18625038a0c8417489cb0ce60b9492d40ff8d1a273c010836113a503ce0dd80219376271c07989bd0686098401089c501fa123c2aa835c81e7273c38480fe8043051408589cf001626fc0798567238e00844e8853f0b963f1a010c9cf01e652cc9a2810b138e27043848611004203fc4de40f38d821c240a280090ace0dc416e803f13a2273c4e181c70992272c1c480f3020a21f2085c12b138e04344df89d1139e184c08589bd283e4d143198247113504ae004913e821b44fc00489c728f60cb489f89d1021a26f408f812b00860512095c9830626272a086c56b28f60fd402389cd13a20f6ca0f878b065602ac1299345137652940bf947c820b25c44de40ff939603ce4e980f301fe075c35f82d500fa172c7b540f3821a03cc0828874821b) (ReplayFast.packedGroup 6 0xb541ad807f137a275416781ea80ff01e403f840b01e101e6378800f05ba0ba44cc834100eb2654020c9a7068a23ca007c01b0106003c184831f13ce1aac0788a5f02a21e4c7e794d11499003e041801b03a60b74000800f174e26cc2f8804100ea1da452f832d174e183413386ab04a223a493640758efe1b0c08d88dc808f489c42394d10a9e09440238c2a8083010416e8083001e1da41968ba70c1a099c00d86ab00ea0b2c5d488e9211501d616e8083001e1da4196801b253e2992020c2dd0106003c3b4832d174e183400d86ab1912422c03c8882801f0b7400d82d5252201040078075059e021a03acb23169a2d44165929e80831a3c3498b4c801f006c16a8001001e010442c93448083074c1298b23095a0b2c191400f8036003c16a808303a61aac36d81cb0c8a279c020866b0ce61a84376811b060a070c08c83e9002a01d45a094d10ab61234409407585961aac36a831504ba3aec87c8167110631cc2ad9226801f165c00783151699010600d808313ce1e0416a82dd0002022400a808b0a1e010490e863b04a20a5403a8c2a81170b2c0458087165d022e165808b0d860944936921d110a14448778b3d19363192045c7070bee17c404585db1c39022600d808313ce1e0416e800100761c1c2f886d50112022c5f984c7234616e4244811904a249b44418881043a41fc5978b3b1681022e1ea83c303121722044c6c304a22aac9364087862a3cea041c01b00ff0004094407983aa297a03ac5590ab61172034c2dd006d019639980010e75018e29d847522450096083810900d6009c012818d01cd016e1df806280a30e0c09940438002021a020c33b0596154201fd30104b10006397803f008600044f3833904c20b2c3588a6b0d1a105c83a879f057a290407d80408003010c01f800105ba1cbc36e805100ea0cbc0348079000a016c0a58ed9047e01945274079808601d4165872f05ba000416a8971064e3cea03ac72f05ba00fc021807500f203c203ac72f13d20b7401f804300a2001402d830f0c221ba44378ff100ea00ac235807f0ad206b203fc333061e01fc5ba814316ed01fe04989de80eb179403a407980a20c2c34982cf04be01fc30886e910ee01e443a407f84be0b3c349830b00a20ccc5cd811f24ba1eb43d58079a1de1e5c14180e509920e2494c89e280eb43044ef4069861e1a34489886f1fe221d43d0836680871cbc000804300d201d44ea868d05960ce40c0898680d32fac5b28aa10d1a3d8c41d406581fa0192021c00113aa00044fe800113ea00fc0288069000a0b7402d8001047e0ce401f805100d2001403a868d05ba1b7402d814b000203f403291e70aaa025c02189ef13f20a74a9189fb10ba190435f879d0fde0afa03ac0011cd101a6000872f00d21a343498b2c80d300fc00082dd0e5e014435882cb00d22f741cb80410bd62f94264860f071204b2034c06910be1d0497d802080d3548c1138b2a807f1c2401f800113e21c2401f872f00d2279c5c280a3145501a6384872f22ba061a033c269290605bc15281a9050101962aa81251c761c7c720405b82160102028c5170005012e1308343091e179c1b4848f236900f618783330286123c268886f245900ae308804a80030b740008051018e014401e802b00fa1c5c36e800501c24a0400082dd01a900f6028802b05ba1cbc02d806501321d4c76886110946038c47f84d50082000c0d6803d01ad0196015805b0ea600043b782dd0c8e51eca538003035a11dca9682b70242135202dc00100560b0c16e806728f601940418069230e10dc2c5941b093e016a034c26700560b0c05680d280cb191c3b78065039601d2032d1d500c9019e000876f00d245948ad91590396192411c80670b5101a6000876f00d2072c3248075848201d4a4a8ad080d300048ea802b05860b74032c25301150146015800100a2436c044852500d601948ac86630ace095c03c91d5015601a203cc0e31c790146000872f00a21c5c2b3867f01b60d4454640518bd600ac00082dd0e5e1b740288adb060e0c0c32386730d0e099c184815909961d4c76880990946038c3be84d480a3420c00086dd0bfe1cb43358159035a014407640758c924112015c09b000201d4015807905ba373c0588dcf01b21dbc081806b241e064c03f40b18cc61492044d47b0a4901d60158079000201d42b3857d00f202c40448525022d022601580010ace01e49cd8088816301e4000802b0ace49cc044409b805601e4000807582623a540978dda805701e400082dd005601d42b4902f011501d6015800105ba01d4058858b0136147ca3d82ae816301448a2864715b501d6000802b00ea51ec8b2407580f200ac00082dd112a020c3b780b126aa10dc033858b0326000c4f3807501fa2b040628e630aaa146a062c0fd0bae398c2aa8b0880eb2c0c2eb8c668057198c0628525000203cc3b7909906122ad406280830cc601e401582dd0e5e54b408081ad08d6054c0908075187e31046218b330c5a388203ac0750a12398c26c8e5e82431b2c9874101a1320c2455a86a900021dbc331872f0a1e000c08089e71fb221743ce923518ce31a45ce8c6482032d4c34686cd10be1d048868b4c81e701e433180c50ad24564032927322b6000416e80f302020dac72e4101826e3d12079ce4d026e3bba062c66300f2)))) (q (q (ReplayFast.packedGroup 6 0x3c5274071801e266a037c00f13d101a600789fe80cb003c5124061801e29aa02dc00f14dd01460078c68809f003c5304047801e0c9a022c00f0705010e2c680a10b1d0106007832a807745142c94039a74a164a013c00f1da1008e0008014803f003c032401d8082080a00cc00f034227ea00ac00f00a1004e08a8988801f051400c801303e60b2429e853f001e0054a598043015e01a49a2832d00c2033482683bf091a008400e8a6513fa1664356836c803b002c29140158032004c29e853f0022143c0018a33142229342f18a5e8027006400786db0026005401d904b010a17c40604015802a003c00e858d00b6163a00ec013002a003c04080190db6153c2b38569003a17c431280c10a1e009a00ec015003215a400980610ace00e40239471001e1b6c00e8449013e1c8c3208023003e34942e583a51a3214b200ec0c32836164a00ac013001e00640408021235a41a489e83e50cd60c240ae9101008a153c2b380150ace008402785930006293452f801d1481013e2bd841b15c501160228019001e46b4335910100260b2496885cb15a901160078013235a19ac8348019008a47dc3944045801e44f400c8567024a0efc03a4013801e006400980390c4646b4834913d0cd641e48fb8a970bfa1c9a01cc00f0102006401c804f0a1e016c022858e809f003c040803927ca00642c680910ad23ccc0374039801e020400c803b28961a841e0843301220bcc543803901964c3a009c00f008e004c027803b0d42132c26480b70121013e0098047001e00640278f3300b616342b4806e802b28ac50b801513e228a408f848f07de097c35782ea80df2b8c030ca330016281202dc0190af60b240078f330102016c10582d500fa1aec2e58f4e80b7003c04083e50af6006402d94b3038e4d1461380cd01d6284414b8a5e80b72a1ca2e404f8026003c04080190b26163c28780458a9e159c2b48027800603345198a110d761a6c86e4013801e44f400988e10b25004e00791ad0cd6153489e8623008e006404086db0026009c02282c90e52172c0ed8ad4808b159c0834027801e07b400791ad0cd6188c00c86db004e522c0ed841c804f003c8d6866b227a188c00c82c90e4a4e4c32480450bb1004e23e866b00261c942c685fd0c92043c54b94250c7d004e16a857b0ace045c084857b0ace153c23d846b004e004c1d18a9700fa469c1f48e1d142e28a40ff8a30808f003c040815b275e03440239069227a2ec407b801f0b5601f406e40478032003c040815b0ad203441c28047001e02040ad80d1275e03dc00f85ab03d9013660d8bc305c62dd2023c083019500762cb869d00de279a00cc05b008e013c00c807101e2003c83491ad0c461aac32f8265064202fc170882301fe262a00cc07100b6018400e804d009e011c007807f00fa003407883e500321aac03c407f80b60b5200cc0191c45007600e805b001e0f8406840799a5209d413f94dd1d86217c1148b210d9901c6026804f00b6005403c4061809a013c02d806100e201e6078833713e101c60388047046a013a038c061009e016c078833713d90186184805b009a0f9402780470dae0c8400a848d00c203c44c48a0d02ce165c355920513ad0186190804f00c2013400a8215009a011c00a804f0ab63fa2027c05b02d20136044801d80b6007435081690d56016c00e86a100e203c40238015091a1a2c02686d7001e0b3c6b493e31ece0064190817b1d9209dc3b6804f10ba153ca588fd880e30074132805b003a1a840b4833701e10076007807100b600749f28ff5235a056c07c8a8708a207b200ec05b00e20f94007804d0dfe18948d6846b008e01e4287807f002a02d40b4801d020a078203fc05b001e01341de4079801e46b40388f33009a003c571800f0dfe189402d8079146d01c600791ad009a00ec03880bd099501c601d800f009a1bfc3128703235a016c0ad93af019601ac543811116aa11441fb82f480c304144ca405b801e020429e8ae506de016c038800f010214f4023805b15ca0dbc03f848d177601844fe4071940228540388a36808f011c0434089801e14f401d8592808f003c1df8625209641340234087821a2942023c04714a1020e089835280ff080451940799386263451780cf146501d67ae839128360242023c047138d01a612980ab00d101c60ca8a5080c327c450089f513da01c40fc40479456197c4fa400f801e0182020c02f0501003e16e800f008e01e463f80410daa297c5198a4d13ce165c24688d4808f0b7400784210082273a007c00f0082000416e807900ea26542cb86ab0daa2a64165833b253e2b4c0238a8904ba53ac46a885d1f9e1e74913905312022bac31d84df02fa2abc8438abe808f2a8454c833b132a0b2c94f8ad30d562e9c3b482670bea1834474804680eb003c020800102f1010616e8079001e01fc04183352766265421c88830d5601d40aa804080eb0cd49d9899508721aac03a88e904b641ec192408380fe000432682dd00f21084312833513c6416492d840b03822b6203fc2dd00f201fc551826515461a2c3398625038a31bc196925b13c60b2c467407f801e265403f8341008101fe16e8079001e265421c86ab000a1e041a093b3134e2214441822f069e43bc0ea94ff153901e603c82dd0dea2e9c1b7800f0ce101e616e800100f2) (ReplayFast.packedGroup 6 0x5c422c9257260a17143628048800f401c0028525000e172c6184007a00e0014292831d038a40f4000835f04ce405c052800724ae30c2003c31d0002037c04883b3186100161339007000a1b7c0fd8007117e00869d280910289002e104800b0056283417c8a148033007c03e82ee802301ac86d400381420112000c023268a007c0a280090042000c107802d0dbe0b7c0008011003209cc0028351074202fc00581d3063a401c00680e1093a048c3ab8073004a1ed43ac80950509009601d831a803300b400080090042000c107801105aa00640138ddf0152019200cc019065a002403e90fd01e10086107802d227e05142b38205004207c48b283fe804313b401f835105aa01f40a6400180024402004c06100660084536814500960004006801923ee279c0048047006a00dc047802d0c82471c012826301e900864f38a4d0ab6018491388810e820e2a004ca33001200a424f82b300c10026526803107e60004014849f00c2005c5208021005a00f42aa8351144612741119007001100c601480611482155411e89e6805300a40188a6c805301840148a4c80630fcc000856704b252cc00c8061007600c40308033017e0bcc18e86c705aa0532025c03b00c101067b4814d027a1d546ef40398eaa017201bc0010079005601d800c801f27ac01c805b06721a34165831d0012060453640099322012c0a280090002264401d8017131a00b4880898b120a18444cc4009802a003c55e8991007607340048aa4804700b400f8838802b124c360803b003e003400a83510081003e0238023006a0024000803b04a6003c01b40478002159c28b8258808b0104006403d805a440201dc03b062e005c0788309009a401c8ea8119065a011401e80470ab601ec53182d9217d013618c89910097267435583410ab649d4a6890570025011e01d8a51149217bc526403da3aa0cb48038119008e2944355803c808f475419690070232149c023886f23b249b45314047a3aa0cb48038119212e1a9460f807b146d01160fb81e9007a29445318a4504f6476201ec70f244a2204a4b8a4880770c5c00b80f1000a0c3c21e81450dbe0c2401680350002440405c8051074222fc028800103dd00ae308860f009d005e01c8033005600f4032803b000201d4022823f0ace52cc8e38017268901161f78019065a0da440a87a100de09844bc4015803e005201ec039006600ec000820b00c100ee019809c8073025c019c02b007200ac00f84e700761a340198145005652cc11f841713b200f44ef403b80660514015803b003e2fbca59823f082e082c4f3403b805600e61878335061a0a2c0154033828a00cc01584e700564d14187803910de49ea015c03b008e27bc0a2806913fa1a340228913009608fc43b89f507de21d4357880f21de18c436988a3113e09cc4fc949b12b645eca57885314fa00ac0a787750165012e03489fd0d1a05140238045122621bc7e7800b13da27bc308826513ea0a7c2ac89f1038e425429d8493140247ec20380010d82159c1b8828d00a5011e4fe814500d2011c50086ab009608fc2b289f50ab6539403b804d22c227c44f6833d110a40ec05d8833071901360a280690ab6539403b89f100c627b2025c9fd008e2804034868d056a5492023c04b13f90116187822b13de0b2c022871502720212022c04701e210f4184804500ce007c308804d000a1b7400c8051047e0a744fd86412026471c2a789f506ae23fc4f8849700a9014636e800502561b04046811d260a0122026c0510016013418789ec80a3012c026868d269e0594042404d8136025c025c01f0191011e1398070807703c400f804700e20032019c357006500e60df83490c7a1c3201ac35500330004019841d006a19ac8a981f311e21b7400c814b0072279c19c8e7301fa01448ae8bd680730004019841d0cd6454c0f988f100321b740a58003007600e40e44019800200cc20e803522a607cc2a790d711e2028c01d804b000600e4026808900be022c00c8081054201e2040c11f0a223aaa02fc093145501360268a2b014e085c02f8a2b0542130202fc2a113f5013641486110852055c14f804c8097020435489e7013e1a3410d805f05c6012c620405f93f62f1c5eb84e317a100ce02f800121ae23c4051934514462994520803313cd023e5118a65148200cc9a2405f800223c4001808f0146004402f8525028d00ee000803a811f0004051801103e61ca401dc05f006a0492008c011007502360008204805b023c00080350e42096401686c1240e0d5404681f0805b00d4360808f00021c8412c8003005a018201ac08f0146000433d8099037202ac222826d0396192435f8035208902ae04780990cf606e40e5864901461afc951915904da4e741204099811e1b04000867b014602641ca805e81470004617409981324594183408380b60c5c0788309010610f40178a6314da27ac14086b10596256203dc05b14c6185c3bf8267063a01ec2019534806705fc31c80328133072c8eb407181320c5c034400f801e0662036c01b00e1003e007806c8143003c138409f801e141204dc00f01d102660078970812f003c0934017801e005a049c00f0545022e00786048113003c1c94059801e0162043c00f15050216007829a8107003c5864081801e40aa03fc00f0e7501e60078bc880eb)) (q (ReplayFast.packedGroup 3 0xb5403e8f6903e63d9a003c2f30dbe0d2c01c4005803e0c7400680050002401c36f800b00ba0d2c1ff8011000d0036002831d0002099c0e2903d200e00bc3aa800b000f001c1ff400b838a0c7481e86df00b207cc1af83650ae1001e95285eb11dd001618e8267000e00bc00281c5207a401c033828103ea002c90780430289002e3aa86df045a41e41e282ed07fd001e002831d200e1b7c02e834b123e0ffa002c31d0012003400081c5207a0cb413390070dbe0d7c033800504860934116828103ce015c0a0802b01061aa42424005838a0c7481e800900020d7c1968267200e1b7c0028007069608cc010801d0016) (q (ReplayFast.packedGroup 2 0x5c002800101dd002e00994e51321001e00b800100b600140364003802e000c002c00b027e001400c8007000a0b5403e800b0a9e007c0a640078016153c0038011003e0032008c005010e0b5403e800b0a9e373c48f805d00fe0102006c00505aa01f4005854f000e00fc6ef81491cc9002e00f8145000a) (ReplayFast.packedGroup 1 0x12000400680070ab601dc00b80050d56006c0054001803e000c00b8001000e007c0078014801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33547 : (runProg 6 (evenMask 217) (s33547,get4 s33547 0) p33547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h52 h60 h64 h78 h91 h96 h109 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u80 := (R u16 Z758 16)
  have u14 := (R u32 (R u16 (R u15 Z761 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33547 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1122,(R (R Z4825 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1924,(R Z5672 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R Z7034 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3882,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1310,Z5071,Z1310,Z1310⟩,⟨(R Z2079 u120 120),(R (R (R Z5839 u48 48) u114 114) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2941 121),(R Z7291 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z523,(R Z4315 u91 91),Z523,Z523⟩,⟨Z1496,(R Z5277 u109 109),Z1496,Z1496⟩,⟨Z2234,Z6459,Z2234,Z2234⟩,⟨Z3206,Z7645,Z3206,Z3206⟩⟩,⟨⟨Z938,(R (R Z4751 u14 14) u78 78),Z938,Z938⟩,⟨(R u65 Z1698 65),(R (R Z5465 u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z6767,Z2491,Z2491⟩,⟨Z3531,(R Z7781 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,(R (R Z4854 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1966,Z5715,Z1966,Z1966⟩,⟨(R u53 Z2763 53),(R Z7126 u52 52),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,(R (R Z3994 u14 14) u78 78),Z277,Z277⟩,⟨Z1334,(R Z5111 u120 120),Z1334,Z1334⟩,⟨Z2138,Z6038,Z2138,Z2138⟩,⟨(R u121 Z2978 121),(R Z7368 u52 52),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4414,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1535,(R Z5322 u91 91),Z1535,Z1535⟩,⟨Z2279,(R Z6518 u46 46),Z2279,Z2279⟩,⟨Z3256,(R Z7674 u46 46),Z3256,Z3256⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1761 u114 114),(R (R (R Z5490 u48 48) u91 91) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6899 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,(R Z7816 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1181,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1181,Z1181⟩,⟨Z2000,(R Z5757 u120 120),Z2000,Z2000⟩,⟨(R u117 Z2843 117),Z7185,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1367,Z5163,Z1367,Z1367⟩,⟨Z2178,Z6182,Z2178,Z2178⟩,⟨(R u121 Z3037 121),(R Z7520 u52 52),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4550,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5393 u109 109) u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2391,(R Z6553 u46 46),Z2391,Z2391⟩,⟨Z3331,(R Z7696 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z4788 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨Z2660,Z6929,Z2660,Z2660⟩,⟨Z3619,(R (R Z7845 u46 46) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3860,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z4892 u14 14) u78 78) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2025,(R Z5794 u109 109),Z2025,Z2025⟩,⟨(R u57 Z2921 57),Z7243,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4210,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1453,(R Z5217 u91 91),Z1453,Z1453⟩,⟨Z2207,(R Z6292 u64 64),Z2207,Z2207⟩,⟨Z3158,(R Z7596 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z851 65),(R Z4642 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1607 32),(R (R Z5425 u91 91) u114 114),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u15 Z2420 15),(R Z6666 u52 52),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3417,(R Z7726 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1093,(R (R (R (R Z4806 u14 14) u48 48) u78 78) u91 91),Z1093,Z1093⟩,⟨(R u68 Z1860 68),(R (R Z5568 u48 48) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2727 53),(R Z6997 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1126,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1126,Z1126⟩,⟨(R Z1948 u46 46),(R (R Z5683 u109 109) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2751 117),(R Z7052 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3886,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1317,(R Z5084 u120 120),Z1317,Z1317⟩,⟨Z2083,(R (R Z5853 u114 114) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2945 121),Z7334,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4338 u91 91) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1500,(R (R Z5288 u109 109) u120 120),Z1500,Z1500⟩,⟨Z2239,(R Z6489 u64 64),Z2239,Z2239⟩,⟨Z3211,Z7649,Z3211,Z3211⟩⟩,⟨⟨Z950,(R (R Z4756 u14 14) u78 78),Z950,Z950⟩,⟨Z1712,(R (R Z5475 u91 91) u114 114),Z1712,Z1712⟩,⟨Z2501,(R Z6825 u46 46),Z2501,Z2501⟩,⟨Z3540,(R (R Z7792 u46 46) u52 52),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1161,(R (R Z4859 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1971,(R (R Z5725 u48 48) u109 109),Z1971,Z1971⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7156 u52 52),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4013 u14 14) u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1338,Z5136,Z1338,Z1338⟩,⟨(R Z2157 u46 46),Z6078,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2999,(R Z7387 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4482 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5333 u48 48),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2292 u124 124),(R Z6529 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3260,(R Z7682 u46 46),Z3260,Z3260⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4774 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R (R Z5499 u91 91) u120 120),Z1765,Z1765⟩,⟨Z2585,Z6907,Z2585,Z2585⟩,⟨Z3591,(R (R Z7829 u46 46) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1197 32),(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2007,(R (R Z5764 u109 109) u120 120),Z2007,Z2007⟩,⟨(R u117 Z2847 117),Z7215,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R (R Z4048 u14 14) u78 78),Z387,Z387⟩,⟨(R u32 Z1399 32),(R Z5171 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2184,Z6210,Z2184,Z2184⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R Z7563 u46 46) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4562 u48 48),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1568,(R Z5401 u48 48),Z1568,Z1568⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6565 u64 64),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3351,(R Z7703 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z4792 u14 14) u48 48) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z5540,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R Z6967 u46 46),Z2665,Z2665⟩,⟨Z3635,(R (R Z7852 u52 52) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3864,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R (R Z4897 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2029,(R Z5812 u120 120),Z2029,Z2029⟩,⟨(R u57 Z2929 57),Z7254,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4250,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1471,Z5226,Z1471,Z1471⟩,⟨Z2216,Z6362,Z2216,Z2216⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7631 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z885,(R Z4666 u48 48),Z885,Z885⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5444 u91 91),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2435,(R (R Z6697 u46 46) u64 64),Z2435,Z2435⟩,⟨Z3427,(R Z7731 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z1104,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1104,Z1104⟩,⟨Z1871,(R Z5577 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R Z7005 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1134,Z1134⟩,⟨Z1954,(R Z5696 u114 114),Z1954,Z1954⟩,⟨(R u53 Z2755 53),Z7107,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R (R Z3980 u14 14) u78 78),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1325,(R Z5092 u91 91),Z1325,Z1325⟩,⟨(R u57 Z2102 57),(R Z5865 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7342 u64 64),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4366 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,(R Z5301 u114 114),Z1505,Z1505⟩,⟨(R u60 Z2245 60),Z6493,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3235 u64 64),(R Z7656 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4760 u14 14) u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1724,(R Z5480 u91 91),Z1724,Z1724⟩,⟨(R Z2505 u80 80),(R Z6837 u52 52),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3559,Z7797,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1169,(R (R Z4863 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1975,(R (R Z5739 u114 114) u120 120),Z1975,Z1975⟩,⟨(R u53 Z2809 53),(R Z7171 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4022 u14 14) u48 48) u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1346,Z5147,Z1346,Z1346⟩,⟨Z2164,Z6114,Z2164,Z2164⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7395 u52 52),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u16 (R u15 Z708 15) 16),(R Z4498 u120 120),(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨(R u32 Z1555 32),(R Z5369 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2316 u46 46),Z6533,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7687 u52 52) u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1789,(R (R Z5505 u91 91) u120 120),Z1789,Z1789⟩,⟨(R Z2637 u52 52),Z6914,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3596,(R Z7836 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z4882 u14 14) u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2012,(R Z5769 u48 48),Z2012,Z2012⟩,⟨(R (R Z2881 u52 52) u64 64),Z7229,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4134,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5182 u114 114),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2188,(R Z6226 u52 52),Z2188,Z2188⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7569,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4586,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u15 Z1572 15),(R Z5408 u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2412,Z6602,Z2412,Z2412⟩,⟨Z3357,(R Z7711 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z4797 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R Z5547 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6973,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3874,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1282 u91 91),Z5057,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2052 u8 8) u48 48),(R (R Z5822 u48 48) u109 109),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u121 Z2933 121),(R Z7263 u52 52),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z482,Z4274,Z482,Z482⟩,⟨Z1475,(R Z5251 u48 48),Z1475,Z1475⟩,⟨Z2221,(R Z6442 u52 52),Z2221,Z2221⟩,⟨Z3197,Z7635,Z3197,Z3197⟩⟩,⟨⟨Z901,(R Z4692 u114 114),Z901,Z901⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5453 u91 91),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6702 u52 52),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3489,(R Z7747 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z1113,(R (R Z4816 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u53 Z1887 53),(R Z5655 u109 109),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2737 117),Z7010,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1150,(R (R Z4850 u14 14) u78 78),Z1150,Z1150⟩,⟨Z1962,Z5707,Z1962,Z1962⟩,⟨(R u53 Z2759 53),(R Z7117 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z264,(R (R Z3988 u14 14) u78 78),Z264,Z264⟩,⟨Z1329,(R (R Z5098 u91 91) u120 120),Z1329,Z1329⟩,⟨(R u121 Z2123 121),Z5990,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z7352 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z599,Z4387,Z599,Z599⟩,⟨(R u32 Z1515 32),(R Z5316 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2270,Z6513,Z2270,Z2270⟩,⟨Z3244,(R Z7663 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6883 u52 52) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,(R Z7806 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1177,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1177,Z1177⟩,⟨Z1984,(R Z5749 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z7178,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4029 u14 14) u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1358,Z5156,Z1358,Z1358⟩,⟨Z2174,Z6130,Z2174,Z2174⟩,⟨(R u57 Z3013 57),(R Z7511 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u15 Z712 15) 16),(R Z4522 u109 109),(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5378 u120 120),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2321,Z6541,Z2321,Z2321⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7692,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z1023,(R (R Z4783 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1803,(R Z5524 u109 109),Z1803,Z1803⟩,⟨Z2648,Z6921,Z2648,Z2648⟩,⟨Z3614,(R Z7840 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3841,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z4887 u14 14) u48 48) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2021,(R Z5784 u120 120),Z2021,Z2021⟩,⟨(R u57 Z2916 57),(R Z7237 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4182,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5193 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2194,Z6274,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7579,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4618,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5419 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u15 Z2416 15),Z6642,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3376,Z7720,Z3376,Z3376⟩⟩,⟨⟨Z1084,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1084,Z1084⟩,⟨(R u68 Z1853 68),Z5557,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z6981 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3878,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1299,Z5063,Z1299,Z1299⟩,⟨Z2065,(R Z5830 u109 109),Z2065,Z2065⟩,⟨(R u121 Z2937 121),(R Z7282 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4298 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1484,Z5263,Z1484,Z1484⟩,⟨Z2225,Z6454,Z2225,Z2225⟩,⟨Z3201,(R Z7641 u52 52),Z3201,Z3201⟩⟩,⟨⟨(R Z915 u114 114),(R Z4714 u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u1 Z1663 1),(R (R Z5457 u48 48) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2483,(R Z6730 u64 64),Z2483,Z2483⟩,⟨Z3503,(R Z7762 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z1117,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1117,Z1117⟩,⟨(R u117 Z1907 117),(R Z5664 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z7028,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1123,(R (R Z4838 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1928,(R Z5676 u120 120),Z1928,Z1928⟩,⟨(R u117 Z2748 117),(R Z7035 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3883,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1311,Z5072,Z1311,Z1311⟩,⟨(R Z2080 u120 120),(R (R Z5842 u48 48) u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2942 121),(R (R Z7292 u52 52) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4322 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1497,(R Z5281 u120 120),Z1497,Z1497⟩,⟨Z2236,(R Z6477 u46 46),Z2236,Z2236⟩,⟨Z3207,Z7646,Z3207,Z3207⟩⟩,⟨⟨Z940,(R (R Z4752 u14 14) u78 78),Z940,Z940⟩,⟨(R u65 Z1700 65),(R (R Z5466 u48 48) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2492,Z6819,Z2492,Z2492⟩,⟨Z3534,(R Z7783 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1157,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1157,Z1157⟩,⟨Z1968,Z5716,Z1968,Z1968⟩,⟨(R u117 Z2787 117),(R Z7127 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z3995 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1335,(R Z5130 u109 109),Z1335,Z1335⟩,⟨Z2140,Z6050,Z2140,Z2140⟩,⟨(R u121 Z2979 121),(R Z7369 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4418,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1544,(R (R Z5323 u91 91) u120 120),Z1544,Z1544⟩,⟨Z2281,(R Z6519 u46 46),Z2281,Z2281⟩,⟨Z3257,(R Z7676 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4770 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u114 114),(R (R Z5492 u48 48) u91 91),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6901,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,(R (R Z7817 u52 52) u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,(R (R Z4874 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2001,Z5759,Z2001,Z2001⟩,⟨(R u117 Z2844 117),(R Z7186 u52 52),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,(R (R Z5165 u48 48) u109 109),Z1394,Z1394⟩,⟨Z2179,Z6193,Z2179,Z2179⟩,⟨(R u121 Z3039 121),(R Z7521 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4551,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1565 15),(R Z5396 u109 109),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2395 u109 109),Z6557,(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3337,Z7699,Z3337,Z3337⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z4789 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,Z5533,Z1816,Z1816⟩,⟨Z2661,(R Z6931 u64 64),Z2661,Z2661⟩,⟨Z3620,(R Z7847 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2026,(R Z5801 u48 48),Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z7245,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,Z4234,Z436,Z436⟩,⟨Z1464,(R Z5220 u91 91),Z1464,Z1464⟩,⟨Z2210,Z6354,Z2210,Z2210⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7601 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z859,(R Z4646 u109 109),Z859,Z859⟩,⟨(R u32 Z1608 32),(R Z5426 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u15 Z2421 15),Z6678,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3418,(R Z7727 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z1098,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1098,Z1098⟩,⟨(R u68 Z1862 68),(R Z5570 u48 48),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z6998,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1127,(R (R (R Z4842 u14 14) u48 48) u78 78),Z1127,Z1127⟩,⟨(R Z1949 u46 46),(R Z5685 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2752 117),Z7057,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3911,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1319,(R Z5088 u91 91),Z1319,Z1319⟩,⟨(R u57 Z2086 57),(R Z5856 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,Z7335,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4346 u91 91) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1501 32),(R Z5290 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2240,(R Z6490 u64 64),Z2240,Z2240⟩,⟨(R Z3232 u64 64),(R Z7650 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z956,(R (R Z4757 u14 14) u78 78),Z956,Z956⟩,⟨Z1714,(R Z5476 u91 91),Z1714,Z1714⟩,⟨(R Z2502 u80 80),(R Z6827 u52 52),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3543,(R (R Z7793 u46 46) u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1163,Z1163⟩,⟨Z1972,(R (R Z5728 u109 109) u120 120),Z1972,Z1972⟩,⟨Z2806,(R Z7157 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z311,(R (R Z4014 u14 14) u78 78),Z311,Z311⟩,⟨Z1339,Z5137,Z1339,Z1339⟩,⟨(R Z2159 u46 46),Z6082,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7391 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4486 u48 48),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5334 u114 114),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2293 u124 124),(R Z6530 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3261,(R (R Z7683 u46 46) u52 52),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4775 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1776,(R Z5501 u91 91),Z1776,Z1776⟩,⟨Z2613,Z6908,Z2613,Z2613⟩,⟨Z3593,(R (R Z7832 u52 52) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3831,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2008,(R Z5766 u109 109),Z2008,Z2008⟩,⟨(R u117 Z2848 117),Z7220,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4122,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5172 u48 48) u114 114),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2185,Z6214,Z2185,Z2185⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R Z7566 u52 52) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4566 u114 114),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u15 Z1569 15),(R Z5402 u48 48),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6568 u64 64),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3352,(R Z7704 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5542,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6969 u52 52),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3866,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,(R Z5813 u120 120),Z2030,Z2030⟩,⟨(R u121 Z2930 121),(R Z7256 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4254 u91 91),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1472,(R Z5227 u109 109),Z1472,Z1472⟩,⟨Z2217,(R Z6394 u52 52),Z2217,Z2217⟩,⟨(R Z3183 u46 46),(R (R Z7632 u52 52) u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z888,(R (R Z4678 u114 114) u120 120),Z888,Z888⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5445 u91 91),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2444,(R (R Z6698 u46 46) u64 64),Z2444,Z2444⟩,⟨Z3467,(R (R Z7732 u52 52) u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1105,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1105,Z1105⟩,⟨(R u53 Z1874 53),(R Z5582 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2734 53),Z7006,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,(R (R Z4847 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1957,(R Z5697 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2756 53),Z7108,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R (R Z3982 u14 14) u78 78),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1326,(R Z5093 u91 91),Z1326,Z1326⟩,⟨(R u121 Z2112 121),Z5914,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7343,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4367 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1509,Z5305,Z1509,Z1509⟩,⟨(R u60 Z2256 60),Z6494,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3237,Z7657,Z3237,Z3237⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4761 u14 14) u48 48) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1726,(R (R (R Z5481 u48 48) u91 91) u109 109),Z1726,Z1726⟩,⟨(R Z2506 u80 80),(R Z6878 u46 46),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3563,Z7800,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1172,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1172,Z1172⟩,⟨Z1976,(R Z5743 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2810 53),(R (R Z7172 u52 52) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4024 u14 14) u48 48) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1349,(R Z5150 u48 48),Z1349,Z1349⟩,⟨Z2166,Z6118,Z2166,Z2166⟩,⟨(R u57 Z3010 57),(R Z7396 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 (R u15 Z709 15) 16),Z4506,(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5373,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2318 u46 46),Z6534,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7688,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4779 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1790,(R Z5508 u91 91),Z1790,Z1790⟩,⟨Z2639,(R Z6915 u52 52),Z2639,Z2639⟩,⟨Z3601,(R Z7837 u46 46),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3837,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R (R Z4883 u14 14) u48 48) u78 78) u114 114),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2013,(R (R Z5770 u48 48) u120 120),Z2013,Z2013⟩,⟨(R Z2883 u64 64),(R Z7234 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4151,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5183 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2189,Z6253,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7574 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4590 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u15 Z1573 15),(R Z5413 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2413,(R Z6622 u52 52),Z2413,Z2413⟩,⟨Z3359,Z7713,Z3359,Z3359⟩⟩,⟨⟨Z1076,(R (R Z4798 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u4 Z1836 4),(R Z5551 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6978 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3644⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1288,(R Z5058 u91 91),Z1288,Z1288⟩,⟨(R (R Z2056 u8 8) u48 48),(R (R (R Z5824 u109 109) u114 114) u120 120),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨(R u121 Z2934 121),(R Z7264 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4278,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1476,(R Z5254 u120 120),Z1476,Z1476⟩,⟨Z2222,Z6449,Z2222,Z2222⟩,⟨Z3198,Z7637,Z3198,Z3198⟩⟩,⟨⟨Z911,(R Z4694 u120 120),Z911,Z911⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5454 u91 91),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6708 u64 64),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3493,(R Z7753 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z1114,(R (R Z4817 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u53 Z1888 53),(R Z5659 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),Z7013,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1151,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1151,Z1151⟩,⟨Z1963,Z5708,Z1963,Z1963⟩,⟨(R u53 Z2760 53),Z7118,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z270,(R (R (R Z3990 u14 14) u78 78) u91 91),Z270,Z270⟩,⟨Z1330,(R Z5101 u91 91),Z1330,Z1330⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),(R Z7361 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4390 u109 109),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1525 u14 14),(R Z5317 u91 91),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2272,Z6514,Z2272,Z2272⟩,⟨Z3245,(R Z7665 u52 52),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4766 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1736,(R (R Z5486 u91 91) u109 109),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6885,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3570,(R Z7812 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1178,(R (R (R Z4869 u14 14) u48 48) u78 78),Z1178,Z1178⟩,⟨Z1986,(R Z5753 u109 109),Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z7179,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4032 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,(R Z5157 u109 109),Z1363,Z1363⟩,⟨Z2175,Z6146,Z2175,Z2175⟩,⟨(R u57 Z3014 57),Z7512,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u16 (R u15 Z713 15) 16),(R Z4530 u114 114),(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨(R u32 Z1560 32),Z5381,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2385,Z6545,Z2385,Z2385⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7693 u46 46),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1808,(R Z5525 u48 48),Z1808,Z1808⟩,⟨Z2649,Z6923,Z2649,Z2649⟩,⟨Z3615,(R Z7841 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,(R (R (R Z4888 u14 14) u48 48) u78 78),Z1235,Z1235⟩,⟨Z2022,(R Z5785 u120 120),Z2022,Z2022⟩,⟨(R u57 Z2917 57),Z7238,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4190,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5204 u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2196,(R Z6278 u46 46),Z2196,Z2196⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7586 u52 52),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4619,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5420 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u15 Z2417 15),(R Z6646 u52 52),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3412,(R Z7722 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z1087,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1087,Z1087⟩,⟨(R u68 Z1854 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6983,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3879,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,Z5064,Z1300,Z1300⟩,⟨Z2067,(R (R Z5833 u109 109) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2938 121),(R Z7287 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,Z4306,Z493,Z493⟩,⟨Z1485,(R Z5264 u120 120),Z1485,Z1485⟩,⟨Z2228,Z6456,Z2228,Z2228⟩,⟨Z3203,(R Z7642 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R Z916 u114 114),(R Z4718 u120 120),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1689 65),(R (R Z5458 u91 91) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z6740,Z2485,Z2485⟩,⟨Z3505,(R (R Z7765 u46 46) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1118,(R (R Z4821 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u117 Z1909 117),(R Z5665 u48 48),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),(R Z7031 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1124,(R (R Z4839 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1937,Z5678,Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R (R Z7036 u52 52) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3884,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1315,(R Z5073 u91 91),Z1315,Z1315⟩,⟨(R Z2081 u120 120),(R (R Z5849 u48 48) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2943 121),Z7332,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4330 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1498,Z5283,Z1498,Z1498⟩,⟨Z2237,(R Z6478 u46 46),Z2237,Z2237⟩,⟨Z3208,Z7647,Z3208,Z3208⟩⟩,⟨⟨Z941,(R (R (R Z4753 u14 14) u78 78) u91 91),Z941,Z941⟩,⟨(R u65 Z1703 65),(R Z5471 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2494,Z6821,Z2494,Z2494⟩,⟨Z3536,(R Z7786 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R (R Z4857 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1969,(R Z5717 u109 109),Z1969,Z1969⟩,⟨(R u117 Z2788 117),(R Z7136 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3996 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1336,(R Z5131 u48 48),Z1336,Z1336⟩,⟨Z2145,Z6061,Z2145,Z2145⟩,⟨(R u121 Z2982 121),Z7385,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4470,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5325 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2289 u124 124),Z6521,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3258,(R Z7677 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4772 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1763 u114 114),(R (R Z5494 u91 91) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2581 u52 52),Z6905,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3579,(R Z7821 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1184 32),(R (R Z4875 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2003,(R (R Z5761 u48 48) u109 109),Z2003,Z2003⟩,⟨(R u117 Z2845 117),(R Z7187 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4042 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1395 32),(R (R Z5166 u109 109) u114 114),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7527 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z721 15),Z4554,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1566,(R (R Z5397 u48 48) u114 114),Z1566,Z1566⟩,⟨(R (R Z2396 u78 78) u109 109),(R Z6561 u52 52),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3339,(R Z7701 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z4790 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,(R Z5534 u109 109),Z1817,Z1817⟩,⟨Z2662,Z6953,Z2662,Z2662⟩,⟨Z3632,(R (R Z7850 u46 46) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3862,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1256,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1256,Z1256⟩,⟨Z2027,(R (R Z5803 u114 114) u120 120),Z2027,Z2027⟩,⟨(R u57 Z2927 57),(R Z7247 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,(R Z4238 u120 120),Z440,Z440⟩,⟨Z1469,(R Z5221 u91 91),Z1469,Z1469⟩,⟨Z2212,Z6358,Z2212,Z2212⟩,⟨(R Z3180 u64 64),(R Z7617 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z864,(R Z4647 u109 109),Z864,Z864⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5427 u91 91) u120 120),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2432,(R Z6682 u52 52),Z2432,Z2432⟩,⟨Z3420,(R (R Z7728 u46 46) u52 52),Z3420,Z3420⟩⟩,⟨⟨Z1100,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1100,Z1100⟩,⟨(R u68 Z1863 68),(R Z5575 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R Z6999 u52 52),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3730,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1128,Z1128⟩,⟨Z1951,(R Z5686 u109 109),Z1951,Z1951⟩,⟨Z2753,Z7065,Z2753,Z2753⟩⟩,⟨⟨Z225,(R (R Z3977 u14 14) u78 78),Z225,Z225⟩,⟨Z1320,(R Z5090 u91 91),Z1320,Z1320⟩,⟨(R u57 Z2089 57),(R (R Z5859 u114 114) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7340,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4354 u91 91) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1502 32),(R Z5291 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2241,(R Z6491 u64 64),Z2241,Z2241⟩,⟨(R Z3233 u64 64),(R Z7651 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4758 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1718,(R (R Z5477 u91 91) u120 120),Z1718,Z1718⟩,⟨(R Z2503 u80 80),(R Z6828 u64 64),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3553,(R Z7795 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨Z1164,(R (R (R Z4861 u14 14) u48 48) u78 78),Z1164,Z1164⟩,⟨Z1973,(R Z5730 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R (R Z7168 u46 46) u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z317,(R (R (R Z4020 u14 14) u78 78) u109 109),Z317,Z317⟩,⟨Z1340,(R Z5140 u109 109),Z1340,Z1340⟩,⟨(R Z2161 u46 46),Z6090,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7392 u46 46),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u16 (R u15 Z706 15) 16),(R Z4490 u114 114),(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨Z1553,Z5338,Z1553,Z1553⟩,⟨(R Z2294 u124 124),(R Z6531 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3263,(R (R Z7684 u46 46) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R Z5502 u91 91),Z1782,Z1782⟩,⟨(R Z2634 u52 52),Z6911,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3594,(R Z7833 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1209,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1209,Z1209⟩,⟨Z2009,(R Z5767 u109 109),Z2009,Z2009⟩,⟨Z2869,Z7227,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),Z4126,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1405 32),(R (R Z5174 u48 48) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2186,(R Z6218 u46 46),Z2186,Z2186⟩,⟨(R (R u60 Z3075 60) u64 64),Z7567,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4574 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1570 15),(R (R Z5404 u114 114) u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2400 u78 78),(R Z6594 u52 52),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3353,(R Z7708 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z4794 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),(R Z5543 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6971,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3868,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,(R (R (R Z5817 u48 48) u109 109) u114 114),Z2033,Z2033⟩,⟨(R u121 Z2931 121),(R Z7261 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),Z4258,(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨Z1473,Z5249,Z1473,Z1473⟩,⟨Z2219,Z6409,Z2219,Z2219⟩,⟨Z3195,Z7633,Z3195,Z3195⟩⟩,⟨⟨Z890,(R Z4686 u114 114),Z890,Z890⟩,⟨(R u32 Z1617 32),(R (R Z5446 u91 91) u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6699 u46 46) u64 64),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3483,Z7735,Z3483,Z3483⟩⟩,⟨⟨Z1107,(R (R Z4814 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u53 Z1879 53),(R Z5583 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z7008 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R (R Z4848 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1959,Z5701,Z1959,Z1959⟩,⟨(R u53 Z2757 53),Z7112,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z3984 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1327,(R (R Z5095 u48 48) u91 91),Z1327,Z1327⟩,⟨(R u121 Z2117 121),(R Z5947 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2951 57),Z7344,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4379,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1511 32),(R Z5308 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6497,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3242,(R Z7658 u52 52),Z3242,Z3242⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4762 u14 14) u78 78) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1729,(R (R (R Z5482 u91 91) u109 109) u114 114),Z1729,Z1729⟩,⟨Z2507,(R (R Z6880 u46 46) u64 64),Z2507,Z2507⟩,⟨Z3564,(R Z7801 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3791,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1175,(R (R Z4866 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1977,Z5746,Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z7176,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,(R (R (R Z4026 u14 14) u78 78) u114 114),Z330,Z330⟩,⟨Z1352,(R Z5153 u120 120),Z1352,Z1352⟩,⟨Z2167,Z6126,Z2167,Z2167⟩,⟨(R u57 Z3011 57),(R (R Z7397 u52 52) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 (R u15 Z710 15) 16),Z4510,(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨(R u32 Z1557 32),(R Z5375 u48 48),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2319 u46 46),Z6537,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7689,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1791,Z5521,Z1791,Z1791⟩,⟨Z2645,(R Z6916 u64 64),Z2645,Z2645⟩,⟨Z3602,(R (R Z7838 u46 46) u52 52),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3839,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z4884 u14 14) u48 48) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2016,(R Z5773 u48 48),Z2016,Z2016⟩,⟨(R (R Z2885 u52 52) u64 64),Z7235,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4158 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5188 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2191,Z6254,Z2191,Z2191⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7576 u52 52),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4598 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1594,(R Z5414 u120 120),Z1594,Z1594⟩,⟨(R u15 Z2414 15),Z6630,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3373,Z7715,Z3373,Z3373⟩⟩,⟨⟨Z1077,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1077,Z1077⟩,⟨(R u68 Z1848 68),(R Z5553 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6979,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3876,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1294,Z5061,Z1294,Z1294⟩,⟨Z2058,(R (R Z5827 u109 109) u114 114),Z2058,Z2058⟩,⟨(R u121 Z2935 121),Z7280,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4282 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1479,(R Z5260 u109 109),Z1479,Z1479⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨Z3199,(R Z7639 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R Z913 u114 114),Z4702,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5455 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2481,(R (R Z6709 u52 52) u64 64),Z2481,Z2481⟩,⟨Z3495,Z7754,Z3495,Z3495⟩⟩,⟨⟨Z1115,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1115,Z1115⟩,⟨(R u117 Z1900 117),Z5661,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z7017,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1153,(R (R (R Z4852 u14 14) u48 48) u78 78),Z1153,Z1153⟩,⟨Z1964,(R Z5710 u48 48),Z1964,Z1964⟩,⟨(R u53 Z2761 53),(R Z7124 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1331,Z5105,Z1331,Z1331⟩,⟨(R Z2131 u109 109),(R Z6022 u52 52),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2955 57),(R Z7366 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4403,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1531,(R (R Z5319 u91 91) u109 109),Z1531,Z1531⟩,⟨Z2273,Z6515,Z2273,Z2273⟩,⟨Z3246,(R Z7666 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4767 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1743,(R (R Z5487 u91 91) u109 109),Z1743,Z1743⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6889,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3572,(R (R Z7813 u46 46) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3809,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1179,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1179,Z1179⟩,⟨Z1995,(R Z5754 u48 48),Z1995,Z1995⟩,⟨(R u53 Z2821 53),Z7182,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,(R Z5158 u48 48),Z1364,Z1364⟩,⟨Z2176,(R Z6162 u52 52),Z2176,Z2176⟩,⟨(R u57 Z3015 57),Z7514,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u16 (R u15 Z714 15) 16),(R Z4538 u120 120),(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5386 u120 120),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2386,Z6546,Z2386,Z2386⟩,⟨Z3317,Z7694,Z3317,Z3317⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4785 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,Z5530,Z1813,Z1813⟩,⟨Z2658,Z6926,Z2658,Z2658⟩,⟨Z3616,(R (R Z7842 u52 52) u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3858,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2023,(R (R Z5789 u48 48) u109 109),Z2023,Z2023⟩,⟨(R u57 Z2918 57),Z7239,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4194 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5211 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2198,Z6282,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4626 u109 109) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5421 u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2418,Z6654,Z2418,Z2418⟩,⟨Z3413,(R Z7723 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z1088,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R Z5564 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z6989,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3880,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,(R Z5065 u109 109),Z1302,Z1302⟩,⟨Z2071,(R (R Z5834 u109 109) u120 120),Z2071,Z2071⟩,⟨(R u121 Z2939 121),(R (R Z7289 u46 46) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4310,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1487,Z5266,Z1487,Z1487⟩,⟨Z2230,Z6457,Z2230,Z2230⟩,⟨Z3204,Z7643,Z3204,Z3204⟩⟩,⟨⟨Z917,(R Z4719 u120 120),Z917,Z917⟩,⟨(R u65 Z1692 65),(R Z5462 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2486,Z6752,Z2486,Z2486⟩,⟨Z3527,(R Z7767 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z1119,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1119,Z1119⟩,⟨(R u117 Z1913 117),Z5670,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R (R Z7032 u46 46) u52 52),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1125,(R (R Z4840 u14 14) u78 78),Z1125,Z1125⟩,⟨(R Z1945 u46 46),(R Z5682 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2750 117),Z7041,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3885,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1316,(R Z5080 u109 109),Z1316,Z1316⟩,⟨(R Z2082 u120 120),(R Z5852 u48 48),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2944 121),Z7333,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4334 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1499,(R Z5287 u109 109),Z1499,Z1499⟩,⟨Z2238,(R Z6486 u52 52),Z2238,Z2238⟩,⟨Z3209,(R Z7648 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z942,(R (R Z4754 u14 14) u78 78),Z942,Z942⟩,⟨Z1706,(R (R Z5473 u91 91) u109 109),Z1706,Z1706⟩,⟨Z2497,Z6823,Z2497,Z2497⟩,⟨Z3538,(R Z7787 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z4858 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1970,(R Z5719 u114 114),Z1970,Z1970⟩,⟨(R u117 Z2789 117),(R Z7151 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,(R (R Z4010 u14 14) u78 78),Z281,Z281⟩,⟨Z1337,(R Z5134 u120 120),Z1337,Z1337⟩,⟨Z2151,Z6062,Z2151,Z2151⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7386 u52 52),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4478,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5326 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2291 u124 124),(R Z6526 u52 52),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3259,(R Z7681 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4773 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1764 u114 114),(R (R Z5498 u91 91) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2582 u52 52),Z6906,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3589,Z7824,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1191 32),(R (R (R (R Z4876 u14 14) u48 48) u78 78) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2004,(R Z5763 u109 109),Z2004,Z2004⟩,⟨(R u117 Z2846 117),Z7203,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4044 u14 14) u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u60 Z1398 60),(R (R Z5168 u109 109) u120 120),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2183,Z6206,Z2183,Z2183⟩,⟨(R u60 Z3062 60),(R Z7550 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4558 u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1567 15),(R (R Z5399 u48 48) u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2397 u78 78) u109 109),(R Z6562 u52 52),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3341,Z7702,Z3341,Z3341⟩⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,(R Z5538 u120 120),Z1818,Z1818⟩,⟨Z2663,(R Z6957 u52 52),Z2663,Z2663⟩,⟨Z3633,(R (R (R Z7851 u46 46) u52 52) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3863,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),(R (R Z4896 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2028,(R Z5807 u120 120),Z2028,Z2028⟩,⟨(R u57 Z2928 57),(R Z7253 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4246,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1470,Z5224,Z1470,Z1470⟩,⟨Z2215,Z6361,Z2215,Z2215⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7628 u46 46) u52 52),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z882,(R (R Z4658 u48 48) u120 120),Z882,Z882⟩,⟨(R u32 Z1611 32),(R Z5429 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2433,(R (R Z6694 u46 46) u52 52),Z2433,Z2433⟩,⟨Z3422,(R (R Z7729 u46 46) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z1103,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z1103,Z1103⟩,⟨(R u68 Z1864 68),(R Z5576 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),(R Z7000 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R (R Z4844 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1952,(R Z5692 u48 48),Z1952,Z1952⟩,⟨(R u53 Z2754 53),Z7087,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,(R (R Z3979 u14 14) u78 78),Z228,Z228⟩,⟨Z1322,(R Z5091 u91 91),Z1322,Z1322⟩,⟨(R u57 Z2095 57),(R Z5864 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7341 u52 52),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4362 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1504 32),(R (R Z5294 u48 48) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2242,(R Z6492 u64 64),Z2242,Z2242⟩,⟨(R Z3234 u64 64),Z7655,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z966,(R (R Z4759 u14 14) u78 78),Z966,Z966⟩,⟨Z1720,(R Z5479 u91 91),Z1720,Z1720⟩,⟨(R Z2504 u80 80),Z6831,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3557,(R (R Z7796 u52 52) u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1165,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1165,Z1165⟩,⟨Z1974,(R Z5737 u48 48),Z1974,Z1974⟩,⟨(R u53 Z2808 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z323,(R (R (R Z4021 u14 14) u48 48) u78 78),Z323,Z323⟩,⟨Z1343,(R Z5144 u120 120),Z1343,Z1343⟩,⟨Z2163,(R Z6094 u52 52),Z2163,Z2163⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7394 u46 46) u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u16 (R u15 Z707 15) 16),Z4494,(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨(R u32 Z1554 32),(R Z5359 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2310,(R Z6532 u64 64),Z2310,Z2310⟩,⟨Z3293,(R Z7686 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4777 u14 14) u48 48) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R (R Z5504 u91 91) u120 120),Z1787,Z1787⟩,⟨(R Z2635 u52 52),(R Z6913 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3595,Z7834,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1211,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1211,Z1211⟩,⟨Z2010,(R (R Z5768 u48 48) u114 114),Z2010,Z2010⟩,⟨(R (R Z2880 u52 52) u64 64),Z7228,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4130 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5177 u48 48),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2187,Z6222,Z2187,Z2187⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7568,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4582,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1571,(R Z5407 u114 114),Z1571,Z1571⟩,⟨Z2401,(R Z6600 u64 64),Z2401,Z2401⟩,⟨Z3355,(R Z7710 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),(R Z5544 u48 48),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6972,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3873,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R (R Z4903 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,(R (R (R Z5819 u48 48) u109 109) u120 120),Z2042,Z2042⟩,⟨(R u121 Z2932 121),Z7262,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z476,Z4266,Z476,Z476⟩,⟨Z1474,(R Z5250 u109 109),Z1474,Z1474⟩,⟨Z2220,Z6430,Z2220,Z2220⟩,⟨Z3196,Z7634,Z3196,Z3196⟩⟩,⟨⟨Z895,(R Z4690 u114 114),Z895,Z895⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5452 u91 91),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6700 u46 46) u64 64),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3488,(R Z7740 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1110,(R (R Z4815 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u53 Z1885 53),Z5653,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),Z7009,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R (R Z4849 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1961,(R Z5704 u120 120),Z1961,Z1961⟩,⟨(R u53 Z2758 53),Z7115,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R (R Z3986 u14 14) u78 78),(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨Z1328,(R Z5097 u91 91),Z1328,Z1328⟩,⟨(R u121 Z2119 121),Z5989,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2952 57),Z7350,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4382,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u32 Z1513 32),(R Z5309 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2269,Z6498,Z2269,Z2269⟩,⟨Z3243,(R Z7659 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z970,(R (R Z4763 u14 14) u78 78),Z970,Z970⟩,⟨Z1734,(R (R Z5483 u91 91) u109 109),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6882 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7805,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1176,(R (R Z4867 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1982,(R Z5748 u120 120),Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z7177,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4028 u14 14) u78 78) u114 114),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1353,Z5155,Z1353,Z1353⟩,⟨Z2173,Z6129,Z2173,Z2173⟩,⟨(R u57 Z3012 57),Z7502,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u16 (R u15 Z711 15) 16),Z4518,(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨(R u32 Z1558 32),(R Z5376 u114 114),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2320 u46 46),Z6538,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7691,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4782 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1802,Z5522,Z1802,Z1802⟩,⟨Z2647,Z6920,Z2647,Z2647⟩,⟨Z3613,(R (R Z7839 u46 46) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3840,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R (R Z4885 u14 14) u48 48) u78 78) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2018,Z5781,Z2018,Z2018⟩,⟨(R u57 Z2914 57),(R Z7236 u52 52),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4174 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5189 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2193,Z6270,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z833,(R Z4606 u120 120),Z833,Z833⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5417,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2415,Z6634,Z2415,Z2415⟩,⟨Z3375,(R Z7716 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z1081,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1081,Z1081⟩,⟨(R u68 Z1851 68),(R Z5555 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R Z6980 u52 52),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3877,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1296,Z5062,Z1296,Z1296⟩,⟨Z2061,(R (R Z5828 u109 109) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2936 121),(R Z7281 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4290 u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1481,(R Z5261 u48 48),Z1481,Z1481⟩,⟨Z2224,Z6453,Z2224,Z2224⟩,⟨Z3200,Z7640,Z3200,Z3200⟩⟩,⟨⟨(R Z914 u114 114),Z4707,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1659,(R (R Z5456 u91 91) u109 109),Z1659,Z1659⟩,⟨Z2482,(R (R Z6710 u52 52) u64 64),Z2482,Z2482⟩,⟨Z3498,(R Z7758 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1116,(R (R (R Z4819 u14 14) u48 48) u78 78),Z1116,Z1116⟩,⟨(R u117 Z1903 117),Z5663,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R Z7023 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1154,Z1154⟩,⟨Z1965,(R Z5713 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2762 53),Z7125,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z3993 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1333,(R Z5108 u48 48),Z1333,Z1333⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z7367,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4406 u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1533,(R (R Z5320 u48 48) u91 91),Z1533,Z1533⟩,⟨Z2275,(R Z6517 u46 46),Z2275,Z2275⟩,⟨Z3247,(R Z7672 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4768 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1760,(R (R (R Z5488 u48 48) u91 91) u114 114),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6898,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,(R (R Z7814 u46 46) u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1180,(R (R Z4871 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1998,Z5756,Z1998,Z1998⟩,⟨(R u53 Z2822 53),(R Z7184 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1366,(R Z5161 u120 120),Z1366,Z1366⟩,⟨Z2177,Z6170,Z2177,Z2177⟩,⟨(R u121 Z3036 121),(R Z7518 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u16 (R u15 Z715 15) 16),Z4546,(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,⟨(R u32 Z1562 32),(R (R Z5390 u48 48) u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2388,Z6549,Z2388,Z2388⟩,⟨Z3323,(R Z7695 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4787 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨Z2659,(R Z6928 u46 46),Z2659,Z2659⟩,⟨Z3617,(R (R Z7844 u46 46) u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3859,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,(R (R Z5792 u109 109) u120 120),Z2024,Z2024⟩,⟨(R u57 Z2920 57),Z7241,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5214 u91 91) u109 109),Z1447,Z1447⟩,⟨Z2202,(R Z6286 u52 52),Z2202,Z2202⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7593 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4634 u109 109) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5424 u48 48) u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u15 Z2419 15),Z6662,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3415,Z7724,Z3415,Z3415⟩⟩,⟨⟨Z1090,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1090,Z1090⟩,⟨(R u68 Z1859 68),(R (R Z5566 u48 48) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),(R Z6991 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3881,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,(R Z5066 u48 48),Z1305,Z1305⟩,⟨(R Z2077 u120 120),(R Z5837 u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2940 121),(R Z7290 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4314 u91 91),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1495,Z5275,Z1495,Z1495⟩,⟨Z2233,Z6458,Z2233,Z2233⟩,⟨Z3205,Z7644,Z3205,Z3205⟩⟩,⟨⟨Z935,Z4730,Z935,Z935⟩,⟨(R u65 Z1694 65),(R Z5463 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,(R Z6763 u64 64),Z2488,Z2488⟩,⟨Z3530,(R (R Z7768 u52 52) u64 64),Z3530,Z3530⟩⟩,⟨⟨Z1120,(R (R Z4824 u14 14) u78 78),Z1120,Z1120⟩,⟨(R Z1919 u109 109),Z5671,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2745 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33547 ok33547)
