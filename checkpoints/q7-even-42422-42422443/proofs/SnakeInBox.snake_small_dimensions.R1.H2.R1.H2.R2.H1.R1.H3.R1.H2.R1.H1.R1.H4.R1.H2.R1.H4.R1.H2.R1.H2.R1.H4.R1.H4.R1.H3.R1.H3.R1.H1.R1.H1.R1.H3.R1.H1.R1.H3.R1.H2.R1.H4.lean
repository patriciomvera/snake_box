import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s29376 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144001175831429150) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 963865985822670894) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560262142083443769540) (lf 124805576917028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927759) (lf 1044956070835716132) (lf 7449927759) (lf 7449927759))) (node (node (lf 1006739467) (lf 94564040146972) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 116554675683382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 1044959922616074328) (lf 14027448465) (lf 14027448465)) (lf 8523817079)) (node (node (lf 1812127763) (lf 139646433427484) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675319459988) (lf 1135020364117262414) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 66526963769429) (lf 990888684574605326) (lf 66526963769429) (lf 66526963769429)) (lf 3195157)) (node (node (lf 33537051025429) (lf 7895990184446622285868) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033730115) (lf 1144052852273938552) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 855771900465889306) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 1597575) (lf 139646432886789) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 9371981913024715604014) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 1022425978070679588) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936145) (lf 7231970450385677025328) (lf 17248936145) (lf 17248936145))) (node (node (lf 42334217805837) (lf 1035926877187244060) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 125351037239350) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 792721504743063564) (lf 46734814781461) (lf 46734814781461)) (lf 13872496543863466164312)) (node (node (lf 46732801187861) (lf 810734797969588254) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819341467) (lf 116554675732564) (lf 12819341467) (lf 12819341467)) (node (lf 139103053717709) (lf 990876590349172756) (lf 139103053717709) (lf 139103053717709)) (lf 3195173)) (node (node (lf 88521357615255) (lf 918828888426643500) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840311491) (lf 1022435872064864268) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1153035864151556122) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260777))) (node (node (node (lf 122887) (lf 125351037239303) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 8412670159695316156468) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 846773493613166640) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362061512880) (lf 8560262124484747264048) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 81605370651179753903570950) (lf 112158239719452) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 8412670172889455689804) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 990896381021896716) (lf 121510330671253) (lf 121510330671253)) (lf 2089087)) (node (node (lf 84023517546408279848181766) (lf 918821191442595870) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8389107765) (lf 117655798022230) (lf 8389107765) (lf 8389107765)) (node (lf 8523620383) (lf 1153029266679037972) (lf 8523620383) (lf 8523620383)) (lf 3178809)) (node (node (lf 88521290481808) (lf 1035922479141044268) (lf 88521290481808) (lf 88521290481808)) (node (lf 118210990497987) (lf 1022399588717477908) (lf 118210990497987) (lf 118210990497987)) (node (lf 893003) (lf 972874287273410608) (lf 893003) (lf 893003)) (lf 3375485))) (node (node (node (lf 79791760605869320014184452) (lf 774706000279355420) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1035926878395613236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967695) (lf 1044959920871243838) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 7969930296323065118788) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 117654187327516) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 9371981929517390020684) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 990876589946519566) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 10268893333) (lf 8486466131094915432478) (lf 10268893333) (lf 10268893333)) (node (lf 4228243487) (lf 138546787582042) (lf 4228243487) (lf 4228243487)) (node (lf 1859779) (lf 140748227002390) (lf 1859779) (lf 1859779)) (lf 3211591)) (node (node (lf 88255274378863047984037892) (lf 1026916379263418414) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 1022420479572934678) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 936857584882286662) (lf 7315693645) (lf 7315693645)) (lf 98959536390151)))) (node (node (node (node (lf 286727) (lf 963865986829303854) (lf 286727) (lf 286727)) (node (lf 127004935774371) (lf 1026916379263713326) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107537483) (lf 124807321747518) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 8560081975002093977638) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 1135001672419213340) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 1135023662652096566) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 17181728988) (lf 5839167571) (lf 5839167571)) (lf 8523800679)) (node (node (lf 10403094675) (lf 774706003366477854) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 1135020364117311566) (lf 3691307031) (lf 3691307031)) (node (lf 103972048106303450790821912) (lf 990896381156114446) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326229)) (node (node (lf 10478020865789331144716) (lf 810742496966901804) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161584323) (lf 1022398488668962828) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 140748227035162) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391835))) (node (node (node (lf 1335443) (lf 112158239719429) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 954862082686631988) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 1044959919126413348) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709713) (lf 990895283926171696) (lf 15906709713) (lf 15906709713))) (node (node (lf 81000834017453136398098436) (lf 116553870131228) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 139646433230902) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 972865489838211084) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2072701)) (node (node (lf 99516071190675) (lf 9371756724247253647390) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819259563) (lf 1035944469373648980) (lf 12819259563) (lf 12819259563)) (node (lf 16913244364) (lf 855771900063236116) (lf 16913244364) (lf 16913244364)) (lf 3211559)) (node (node (lf 105014166282391) (lf 927836087681400876) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377215173) (lf 1022398488803180558) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 140752253567002) (lf 57731273498665) (lf 57731273498665)) (lf 3457387))) (node (node (node (lf 1171591) (lf 9060679776) (lf 1171591) (lf 1171591)) (node (lf 1433771) (lf 963869284357554228) (lf 1433771) (lf 1433771)) (node (lf 8707854107422429315212) (lf 1022425978875985968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 7674701321951836094524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113810124955787) (lf 113255738097692) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215841098488869093392) (lf 963882478497087564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406036) (lf 990906276626694156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140754603131118)) (node (node (lf 711652314142883974) (lf 7896134291938117009438) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570810925) (lf 1035945570093285462) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523571279) (lf 1153040261795479572) (lf 8523571279) (lf 8523571279)) (lf 3309887)) (node (node (lf 88521290481808) (lf 94566053838892) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023044291) (lf 1022413882368851988) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 855787294031331388) (lf 1958125) (lf 1958125)) (lf 3473789))) (node (node (node (lf 1646727) (lf 963857187447488540) (lf 1646727) (lf 1646727)) (node (lf 103915728511141) (lf 954875276826345526) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071971074416623758) (lf 1022435875822960708) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566565) (lf 1153035867104346182) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 6443188252) (lf 11879456911) (lf 11879456911)) (node (lf 4094074901) (lf 954876378753957966) (lf 4094074901) (lf 4094074901)) (node (lf 1108004270019068102) (lf 855771899660582926) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293449)) (node (node (lf 14563877013) (lf 86869472395294) (lf 14563877013) (lf 14563877013)) (node (lf 11732696719070564040734) (lf 125352379449440) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 107598678076773038304280644) (lf 6936768487716607623190) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357)) (node (node (lf 99517413499043) (lf 1144009971319881774) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094345) (lf 1022431474689376278) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 1044949473497514064) (lf 7315497005) (lf 7315497005)) (lf 8053293061)))) (node (node (node (node (lf 548875) (lf 98964972421172) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 1144009971320176686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 124809066578008) (lf 13758980235) (lf 13758980235)) (node (lf 1958063) (lf 990896382766727206) (lf 1958063) (lf 1958063))) (node (node (lf 11476787339) (lf 927837185984806940) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 117655797940278) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107586579) (lf 1152999579327774732) (lf 6107586579) (lf 6107586579)) (lf 7986798647)) (node (node (lf 12013723795) (lf 7600842271570151194654) (lf 12013723795) (lf 12013723795)) (node (lf 8120623157) (lf 9371981930616901648462) (lf 8120623157) (lf 8120623157)) (node (lf 119311374647496) (lf 1153035863346249742) (lf 119311374647496) (lf 119311374647496)) (lf 3277079)) (node (node (lf 2080595991) (lf 927836086473244716) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1022407284762116108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 990888685379911706) (lf 135805324288167) (lf 135805324288167)) (lf 3490145))) (node (node (node (lf 106501) (lf 117656804655190) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 1026919677798301748) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1022421580158320678) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248886993) (lf 1153025970023153712) (lf 17248886993) (lf 17248886993))) (node (node (lf 918813498284261508) (lf 125351036895260) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 1144039658134208566) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330785941) (lf 1153011673955860492) (lf 121510330785941) (lf 121510330785941)) (lf 1711436586065690684)) (node (node (lf 954846693886673028) (lf 86867458834462) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104466222563498) (lf 1035944470581657684) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510305359) (lf 140748226986004) (lf 6510305359) (lf 6510305359)) (lf 3375405)) (node (node (lf 105014032031887) (lf 954857685043019820) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 1022408384407977998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757233557544) (lf 855775199403425830) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3506547))) (node (node (node (lf 204807) (lf 1135033558995271782) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 98964100300852) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1044959919931719728) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 1153030368875036732) (lf 2007219) (lf 2007219))) (node (node (lf 7600842263877932630150) (lf 113257751363612) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702673) (lf 1144026463994593356) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 720657313769357326) (lf 1761367) (lf 1761367)) (lf 140204243271870)) (node (node (lf 963857191810515078) (lf 9298086841542593069086) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091061) (lf 126450683084890) (lf 16980091061) (lf 16980091061)) (node (lf 8523538463) (lf 1153006177068728342) (lf 8523538463) (lf 8523538463)) (lf 3424579)) (node (node (lf 11476967587) (lf 1035922480349102124) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1022431474555158548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 120958896832572) (lf 1958115) (lf 1958115)) (lf 3383707))) (node (node (node (lf 1253521) (lf 1035914782559158300) (lf 1253521) (lf 1253521)) (node (lf 130304812916909) (lf 1035940071326974006) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396644407632502292552) (lf 1022431477910601798) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 7852564533)) (node (node (lf 14026940557) (lf 139646433181724) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 8412679181188222074958) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 1044923084010487822) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3244301)) (node (node (lf 50029859676187) (lf 1035914782559698974) (lf 50029859676187) (lf 50029859676187)) (node (lf 140200551768223) (lf 1144040757645852768) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132901) (lf 1153025968278323222) (lf 130307766132901) (lf 130307766132901)) (lf 3244369)) (node (node (lf 125906229469349) (lf 927837186790375470) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270279) (lf 140752723296278) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 140751985180760) (lf 1941677) (lf 1941677)) (lf 86870478733342)))) (node (node (node (node (lf 1204357) (lf 98964099989511) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 1135002771931267118) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1022408385884373028) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 990910676418101286) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 963869282075574300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 126450683035702) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 8559964867118130970636) (lf 14430134467) (lf 14430134467)) (lf 139654554501334)) (node (node (lf 7748434236364146507923) (lf 783713203023888414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 991257) (lf 963886874932985940) (lf 991257) (lf 991257)) (node (lf 119311374549144) (lf 1153049057485979662) (lf 119311374549144) (lf 119311374549144)) (lf 3244315)) (node (node (lf 34636696838159) (lf 1026915279751790636) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681079912863791333380) (lf 1022421578413490188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 990896381961420826) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506533))) (node (node (node (lf 1155205) (lf 1144031961552699399) (lf 1155205) (lf 1155205)) (node (lf 1044931881915957412) (lf 918833286473154612) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306960629957) (lf 1022435873809694758) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153052362330144976) (lf 1153029268558086192) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1171471) (lf 139646432886812) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 927853679867445324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237781) (lf 1153018271025725452) (lf 121510599237781) (lf 121510599237781)) (lf 1153060609204256988)) (node (node (lf 47832447049751) (lf 86869472100382) (lf 47832447049751) (lf 47832447049751)) (node (lf 104465551409306) (lf 9372081013107238862932) (lf 104465551409306) (lf 104465551409306)) (node (lf 8523620439) (lf 1153018271562596372) (lf 8523620439) (lf 8523620439)) (lf 3408175)) (node (node (lf 855771900802187414) (lf 963864886311043116) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 56630687948871) (lf 1022425976594284558) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241481) (lf 1044926383753330726) (lf 15638241481) (lf 15638241481)) (lf 3424633))) (node (node (node (lf 335889) (lf 1144040758250029158) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 1144013269855109172) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300615) (lf 124809335242812) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859795) (lf 1153049060572987452) (lf 1859795) (lf 1859795))) (node (node (lf 1140973581) (lf 116554273030172) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 1135019264605683788) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 6124994650483552600078) (lf 5839052823) (lf 5839052823)) (lf 3416479)) (node (node (lf 5972893719) (lf 954849988864278558) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 125352379449434) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 855771900197453846) (lf 827491) (lf 827491)) (lf 3260741)) (node (node (lf 8338730055520019054755) (lf 9371756733043346669614) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 124805308399638) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 972881983854805054) (lf 1859755) (lf 1859755)) (lf 3539327))) (node (node (node (lf 1646745) (lf 810742494416699420) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 113256140750902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 1022435876628267088) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16443547861)) (node (node (lf 7674638256168252850316) (lf 125352379449372) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098981675319574692) (lf 9371909873022863589454) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526426882133) (lf 990883187016384526) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 10671579283) (lf 1026907584512950302) (lf 10671579283) (lf 10671579283)) (node (lf 499761) (lf 1135032458745413732) (lf 499761) (lf 499761)) (node (lf 134705543946405) (lf 140752253534230) (lf 134705543946405) (lf 134705543946405)) (lf 3490133)) (node (node (lf 8412526037914533249156) (lf 954858784554647598) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 1022424877887946778) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 6936768495413189017636) (lf 16980484301) (lf 16980484301)) (lf 1035914784774340638))))) (node (node (node (node (node (lf 155653) (lf 94566053412869) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 9298122879135705120814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 124805711134758) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 140752253648932) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 94564442800156) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1026937269984591926) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 140752723837016) (lf 14027432137) (lf 14027432137)) (lf 8121147495)) (node (node (lf 3422740499) (lf 1144052852273938460) (lf 3422740499) (lf 3422740499)) (node (lf 3691405335) (lf 1144027563506221134) (lf 3691405335) (lf 3691405335)) (node (lf 66526426865737) (lf 1153018271159943182) (lf 66526426865737) (lf 66526426865737)) (lf 3227925)) (node (node (lf 33537051025421) (lf 783720899605282860) (lf 33537051025421) (lf 33537051025421)) (node (lf 97322144410151951708749891) (lf 15235022971) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 936836693758705690) (lf 57731273252903) (lf 57731273252903)) (lf 3293529))) (node (node (node (lf 1204363) (lf 139646903238710) (lf 1204363) (lf 1204363)) (node (lf 335909) (lf 1144009971320422446) (lf 335909) (lf 335909)) (node (lf 121510062301387) (lf 1022431475628900388) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248936113) (lf 7305757426680649449520) (lf 17248936113) (lf 17248936113))) (node (node (lf 80999653353768227677749252) (lf 98964099989532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 126450683084854) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972254741) (lf 846764700271607820) (lf 48933972254741) (lf 48933972254741)) (lf 1024123)) (node (node (lf 83417800140907063963435012) (lf 7896017198347805163550) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685041835) (lf 116556286345300) (lf 12685041835) (lf 12685041835)) (node (lf 138553297895628) (lf 747685509006147604) (lf 138553297895628) (lf 138553297895628)) (lf 3260709)) (node (node (lf 88521357615247) (lf 918828890037256236) (lf 88521357615247) (lf 88521357615247)) (node (lf 125908377182403) (lf 124809334849548) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 990910675612794906) (lf 1908841) (lf 1908841)) (lf 3309929))) (node (node (node (lf 188423) (lf 8053850117) (lf 188423) (lf 188423)) (node (lf 1417387) (lf 954862085102796852) (lf 1417387) (lf 1417387)) (node (lf 8117504253868195217548) (lf 1022420481317765168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153051262549885104) (lf 1153040263674527792) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 81605370723237347941498886) (lf 1144026463994478620) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365801) (lf 8486457149184428113996) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 7969876222341210996748) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544902529086)) (node (node (lf 118207768879251) (lf 918821193455861790) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 1135024762163822678) (lf 4094009373) (lf 4094009373)) (node (lf 6107619407) (lf 990900779605344276) (lf 6107619407) (lf 6107619407)) (lf 3277113)) (node (node (lf 88521290481808) (lf 94566053789740) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023060679) (lf 124805308383252) (lf 127008023060679) (lf 127008023060679)) (node (lf 909387) (lf 120958091526192) (lf 909387) (lf 909387)) (lf 3391869))) (node (node (node (lf 1187975) (lf 86865042718748) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 9371981916323250487348) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656582) (lf 140752723623998) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389599349) (lf 8560226106682844512324) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 117655797940252) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 1144026463994839116) (lf 1466515) (lf 1466515)) (node (lf 135804250415255) (lf 1153006176531857422) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 10805780631) (lf 963857189729648670) (lf 10805780631) (lf 10805780631)) (node (lf 8523341871) (lf 139646433427546) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 6936723451720333836310) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 88255274414891845003001860) (lf 1035923578652377134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1022421579084578838) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 120959567921222) (lf 7315693613) (lf 7315693613)) (lf 113258757996572)))) (node (node (node (node (lf 548871) (lf 1135002772669693998) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 1035923578652672046) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 124807724400708) (lf 6107553867) (lf 6107553867)) (node (lf 1958119) (lf 1153018272770555942) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 1144008871808172060) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 1144030862041055286) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107603027) (lf 140753059471464) (lf 6107603027) (lf 6107603027)) (lf 8523800663)) (node (node (lf 12013707411) (lf 774706005379743774) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1144027563506270286) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 1153025967741452302) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162391)) (node (node (lf 1302559) (lf 810742497369554988) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1022399588180606988) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 990882088310046746) (lf 131407277777095) (lf 131407277777095)) (lf 3440987))) (node (node (node (lf 1597587) (lf 963883579015348302) (lf 1597587) (lf 1597587)) (node (lf 860201) (lf 963869282075590708) (lf 860201) (lf 860201)) (node (lf 121509793849485) (lf 140752723410980) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248919761) (lf 8560136023695180660784) (lf 17248919761) (lf 17248919761))) (node (node (lf 112711552835723) (lf 117653515976732) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904807) (lf 1035953265466703926) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510599237843) (lf 120957017620492) (lf 121510599237843) (lf 121510599237843)) (lf 1711436586065756268)) (node (node (lf 117110136283283) (lf 918821190502891550) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259547) (lf 116556286394452) (lf 12819259547) (lf 12819259547)) (node (lf 138553297895628) (lf 936836693356052500) (lf 138553297895628) (lf 138553297895628)) (lf 3227943)) (node (node (lf 105014166282383) (lf 8486430109994477797420) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 1022399588314824718) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 792723705108496420) (lf 66527500738633) (lf 66527500738633)) (lf 3285391))) (node (node (node (lf 1237127) (lf 138547391594592) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 9371909858729212428340) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 1022431476434206768) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 990896384243122236) (lf 2023669) (lf 2023669))) (node (node (lf 113811198828687) (lf 113256140750876) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524526737) (lf 112156629221452) (lf 97318524526737) (lf 97318524526737)) (node (lf 9002984002601856041108) (lf 990910674673270796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153061708850118846)) (node (node (lf 7895918115861830975622) (lf 927828390697353246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810909) (lf 1135024762164019286) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107553823) (lf 140752253517844) (lf 6107553823) (lf 6107553823)) (lf 3350935)) (node (node (lf 10805772432) (lf 1135001672419639340) (lf 10805772432) (lf 10805772432)) (node (lf 127008023109831) (lf 1022420479438716948) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 891816091050360892) (lf 1941731) (lf 1941731)) (lf 3506557))) (node (node (node (lf 1187973) (lf 86867458637852) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 963882476215304246) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071970524325265550) (lf 124809335308356) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566549) (lf 1153040265150922822) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940559) (lf 126450683035676) (lf 14026940559) (lf 14026940559)) (node (lf 3557072917) (lf 9371900865823608832078) (lf 3557072917) (lf 3557072917)) (node (lf 972895731106496662) (lf 936836692953399310) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326217)) (node (node (lf 14563942553) (lf 1134993975838195742) (lf 14563942553) (lf 14563942553)) (node (lf 12819226783) (lf 1135032458745249888) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 1153018271696814102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490125)) (node (node (lf 125905692565667) (lf 918829989548884014) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 1022435872735952918) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 140751448309840) (lf 1941733) (lf 1941733)) (lf 139647037456412)))) (node (node (node (node (lf 286739) (lf 954862082686615559) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 1026916379263762478) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198019) (lf 15235514528) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 1153025969352065062) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 95665565057052) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1135024762163740726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 720657313635139596) (lf 14430150867) (lf 14430150867)) (lf 17114783975)) (node (node (lf 14161207443) (lf 7822203200455068467230) (lf 14161207443) (lf 14161207443)) (node (lf 991287) (lf 1144027563506466894) (lf 991287) (lf 991287)) (node (lf 977398781112287384) (lf 1153040261392826382) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293463)) (node (node (lf 34636696870927) (lf 963864884029079596) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 1022408384273760268) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 1153018271965249562) (lf 128108608413863) (lf 128108608413863)) (lf 3514795))) (node (node (node (lf 172037) (lf 1035945571099918422) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 1035926877187260468) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 1022424878693253158) (lf 130306960662733) (lf 130306960662733)) (node (lf 17248886961) (lf 7674728336952530599984) (lf 17248886961) (lf 17248886961))) (node (node (lf 7527046280383705464964) (lf 126450682740764) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 1144040757645852726) (lf 131404458745999) (lf 131404458745999)) (node (lf 117112149942421) (lf 990883186882166796) (lf 117112149942421) (lf 117112149942421)) (lf 141304224653533)) (node (node (lf 954862087049461892) (lf 86867861487646) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104466222563482) (lf 9371981933915436531796) (lf 104466222563482) (lf 104466222563482)) (node (lf 8523620443) (lf 1153012774004375572) (lf 8523620443) (lf 8523620443)) (lf 3391789)) (node (node (lf 105014031999119) (lf 963864884297777196) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 1022413881966198798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257893) (lf 936839992696242214) (lf 15638257893) (lf 15638257893)) (lf 3252619))) (node (node (node (lf 335879) (lf 1144040757645852677) (lf 335879) (lf 335879)) (node (lf 24741897609229) (lf 1144013269855060020) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 140752723509296) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 1153035866433257532) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581174406) (lf 1135020364117164060) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879686313) (lf 1026932871938179148) (lf 11879686313) (lf 11879686313)) (node (lf 5973401671) (lf 990873291411587086) (lf 5973401671) (lf 5973401671)) (lf 17249067261)) (node (node (lf 1253401) (lf 9371873817837565493278) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 8053850202) (lf 16980091053) (lf 16980091053)) (node (lf 8523472927) (lf 747685509140365334) (lf 8523472927) (lf 8523472927)) (lf 3178821)) (node (node (lf 12013838499) (lf 9371981911925203976236) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 124809334915092) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 1044938478381236284) (lf 1958091) (lf 1958091)) (lf 3408255))) (node (node (node (lf 1384593) (lf 86869471903772) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 1144026463994478646) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 1022435875957178438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16980549861)) (node (node (lf 11879587985) (lf 8053850140) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 8486466157483194499150) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 140748226936846) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260685)) (node (node (lf 10404098780955983101962) (lf 86869472444446) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 139650795946142) (lf 138546787582048) (lf 139650795946142) (lf 139650795946142)) (node (lf 134705812644037) (lf 8560172038198548529174) (lf 134705812644037) (lf 134705812644037)) (lf 3260753)) (node (node (lf 125906229502117) (lf 927837187193028654) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 124805308432410) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 127558114082920) (lf 16980484325) (lf 16980484325)) (lf 963857190736281630)))) (node (node (node (node (lf 1138823) (lf 1144013270325116980) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1144009971320225838) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 1044956070969933862) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 98962086723612) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 8053801014) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134419) (lf 720660612170072076) (lf 14430134419) (lf 14430134419)) (lf 66528440295513)) (node (node (lf 1220629) (lf 783713204634501150) (lf 1220629) (lf 1220629)) (node (lf 11511308763640348606488) (lf 8412679184486756958292) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 119311240331416) (lf 720658413683654676) (lf 119311240331416) (lf 119311240331416)) (lf 3277083)) (node (node (lf 2080563215) (lf 1035922479140749356) (lf 2080563215) (lf 2080563215)) (node (lf 97926681115941660810297348) (lf 1022424876948422668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 1153025968546758682) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359079))) (node (node (node (lf 1220741) (lf 9060483162) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 918833288083767348) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 124809335062566) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362330144944) (lf 1153030368069730352) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 43432789811215) (lf 954875276826345500) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 927853681478058060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771141) (lf 7010609501709550452748) (lf 134704738771141) (lf 134704738771141)) (lf 1153060609204256956)) (node (node (lf 84022336846697872777953286) (lf 1134993975837900830) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 117654187360342) (lf 1548349) (lf 1548349)) (node (lf 6510272543) (lf 990895282047123476) (lf 6510272543) (lf 6510272543)) (lf 3440943)) (node (node (lf 855771900802187406) (lf 9298122878036193493036) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98530627489893313900199942) (lf 1022431474152505358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241449) (lf 846773497706807344) (lf 15638241449) (lf 15638241449)) (lf 3449251))) (node (node (node (lf 598033) (lf 138547525812344) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 8486529193584326639668) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300559) (lf 1044959920737026108) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 990910678028714046) (lf 1859763) (lf 1859763))) (node (node (lf 3288473615) (lf 116554675683356) (lf 3288473615) (lf 3288473615)) (node (lf 1482931) (lf 1144026463994642508) (lf 1482931) (lf 1482931)) (node (lf 119311441748167) (lf 7305586271203111387150) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 204821) (lf 954849990474891294) (lf 204821) (lf 204821)) (node (lf 4228309039) (lf 126451891093594) (lf 4228309039) (lf 4228309039)) (node (lf 843875) (lf 891800697216483350) (lf 843875) (lf 843875)) (lf 3293509)) (node (node (lf 1351717) (lf 963865983540707374) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022407285433204758) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 120959031050302) (lf 1663147) (lf 1663147)) (lf 116557158711303))) (node (node (node (lf 1646761) (lf 94561624227868) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 113257751363638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632368042000) (lf 124809335406672) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16443547829)) (node (node (lf 1204243) (lf 126451891093532) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574676) (lf 113256140849230) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348809) (lf 1153012773601722382) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 10671579275) (lf 9298194927933650157598) (lf 10671579275) (lf 10671579275)) (node (lf 175926021685296) (lf 1144039658134372452) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003074085041039229124) (lf 747685509408800794) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178841)) (node (node (lf 8412526040113556504708) (lf 954858784957300782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335817) (lf 1022435873004388378) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 8560081973902582349860) (lf 16980484269) (lf 16980484269)) (lf 86870479274014))))) (node (node (node (node (node (lf 90119) (lf 95666437537838) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 9371909855430677545006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 124806382223408) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 6936768496512700645414) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 1035922479140667420) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349391) (lf 1035944469373550646) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432081) (lf 127558584336488) (lf 14027432081) (lf 14027432081)) (lf 8121147479)) (node (node (lf 3422773267) (lf 774706000950558750) (lf 3422773267) (lf 3422773267)) (node (lf 4228309031) (lf 1035941170838765646) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769417) (lf 7010609502809062080526) (lf 66526963769417) (lf 66526963769417)) (lf 3277077)) (node (node (lf 33537050976269) (lf 783720901215895596) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 124805710831654) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 972865490777735194) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342681))) (node (node (node (lf 1335435) (lf 139646432886791) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 9372080992216517935150) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 1022435873675477028) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040730801) (lf 7674692308155511570480) (lf 16040730801) (lf 16040730801))) (node (node (lf 81000833945388945089052676) (lf 1135006070465789980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 8053850166) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063486623812) (lf 855771899526365196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1040507)) (node (node (lf 83418980732527781374738436) (lf 810734800385507358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685041819) (lf 1144030862041104468) (lf 12685041819) (lf 12685041819)) (node (lf 14832795852) (lf 792721505279934484) (lf 14832795852) (lf 14832795852)) (lf 3309861)) (node (node (lf 105014166282395) (lf 9371864818334892130348) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111747322053) (lf 1044959917515800588) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 1153040262198132762) (lf 66527500755045) (lf 66527500755045)) (lf 3359083))) (node (node (node (lf 319495) (lf 8926462048) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 963869282344288308) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 1022421580829409328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 140752253747248) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044590043142) (lf 954876376337989660) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3288719405) (lf 954875279242330188) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406084) (lf 8560172032700990390284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304358953151)) (node (node (lf 118208171548823) (lf 9371864810638310735902) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107757) (lf 1144031961552781398) (lf 8389107757) (lf 8389107757)) (node (lf 8523571287) (lf 990906277163565076) (lf 8523571287) (lf 8523571287)) (lf 3309881)) (node (node (lf 10805821592) (lf 1144008871808548908) (lf 10805821592) (lf 10805821592)) (node (lf 118211393151171) (lf 1022407285298987028) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 1044931881311469616) (lf 614443) (lf 614443)) (lf 3416479))) (node (node (node (lf 1253511) (lf 927828389891653660) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 1144013269855305780) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 1022425980218163268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131109) (lf 8560262135479863541828) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 1135024762163740700) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 7896161339924160348238) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 792721504877281294) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 14563877015) (lf 9371909846634584522782) (lf 14563877015) (lf 14563877015)) (node (lf 8523341855) (lf 1144052852273938522) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 990883187553255446) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 88255274414894044227608580) (lf 95665565122606) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 1022424877619511318) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 972891879459455056) (lf 8389501005) (lf 8389501005)) (lf 9060433948)))) (node (node (node (node (lf 155659) (lf 1144009971790233646) (lf 155659) (lf 155659)) (node (lf 783718705347707014) (lf 95665565417518) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893214411) (lf 124807858618438) (lf 13893214411) (lf 13893214411)) (node (lf 2089199) (lf 7010609516003201613862) (lf 2089199) (lf 2089199))) (node (node (lf 13624254603) (lf 810743593928343580) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 117653784674358) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107619411) (lf 720654015100207116) (lf 6107619411) (lf 6107619411)) (lf 8523800631)) (node (node (lf 14161191059) (lf 9371720695450234617886) (lf 14161191059) (lf 14161191059)) (node (lf 450613) (lf 1026933972792016974) (lf 450613) (lf 450613)) (node (lf 119311441764553) (lf 1153029266276384782) (lf 119311441764553) (lf 119311441764553)) (lf 3211543)) (node (node (lf 17044242358287) (lf 9297969755648862617644) (lf 17044242358287) (lf 17044242358287)) (node (lf 14161600707) (lf 1022401787203895308) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 990883187821690906) (lf 131407277777063) (lf 131407277777063)) (lf 3490139))) (node (node (node (lf 1597603) (lf 1144027563506122759) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 98962086740020) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1022413883576811558) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248919729) (lf 1153024870511509552) (lf 17248919729) (lf 17248919729))) (node (node (lf 112711552868493) (lf 6040240156) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 125352379449398) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530437) (lf 140748226920460) (lf 119311307530437) (lf 119311307530437)) (lf 14020088513050675347516)) (node (node (lf 117110136316053) (lf 927828389891850270) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819194011) (lf 1144030862041153620) (lf 12819194011) (lf 12819194011)) (node (lf 138553297895628) (lf 972865490375082004) (lf 138553297895628) (lf 138553297895628)) (lf 3260711)) (node (node (lf 87421577519247) (lf 927836089292013612) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 1022401787338113038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738601) (lf 855774099891798052) (lf 66527500738601) (lf 66527500738601)) (lf 3482023))) (node (node (node (lf 1368199) (lf 138547525812320) (lf 1368199) (lf 1368199)) (node (lf 1400995) (lf 98962489688116) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 1022435874480783408) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 1153025970828460092) (lf 2007267) (lf 2007267))) (node (node (lf 6420178585566483398790) (lf 1026933971449659420) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702701) (lf 1035940071327088716) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 1153040261258608652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140754603131070)) (node (node (lf 963853893275631750) (lf 927828391100006430) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570745373) (lf 1144031961552978006) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523571231) (lf 720660612841160726) (lf 8523571231) (lf 8523571231)) (lf 3408193)) (node (node (lf 2617548835) (lf 1144008871808598060) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1022424877485293588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941707) (lf 936852087324147772) (lf 1941707) (lf 1941707)) (lf 3539325))) (node (node (node (lf 1253509) (lf 86867861291036) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 112156226453558) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 1044959921273897028) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 8560262142076933308496) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715085) (lf 8053800988) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 963883575995449422) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068054) (lf 972865489972428814) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178765)) (node (node (lf 972865490711134356) (lf 1144001175227154462) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17114325167) (lf 126451891093600) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 7010609507207108591638) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178833)) (node (node (lf 125906229436579) (lf 9371864819434403758126) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 124809334931478) (lf 13490512069) (lf 13490512069)) (node (lf 2072813) (lf 120960775880792) (lf 2072813) (lf 2072813)) (lf 774706006386376734)))) (node (node (node (node (lf 548899) (lf 1026919677798285319) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 1035923578652721198) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197963) (lf 127558583844968) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 7969930279830390702118) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 98959670804508) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 6443188278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916739) (lf 6051198665889813790732) (lf 14295916739) (lf 14295916739)) (lf 17114783959)) (node (node (lf 12013756563) (lf 7895990176750040891422) (lf 12013756563) (lf 12013756563)) (node (lf 991285) (lf 9372081009808703979598) (lf 991285) (lf 991285)) (node (lf 119311374647448) (lf 1044956069359321102) (lf 119311374647448) (lf 119311374647448)) (lf 3326231)) (node (node (lf 2080595983) (lf 94564040228908) (lf 2080595983) (lf 2080595983)) (node (lf 55531042086981) (lf 1022413881831981068) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 990895282449776666) (lf 131407143297191) (lf 131407143297191)) (lf 3424613))) (node (node (node (lf 303109) (lf 117655797940231) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 98964100005940) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 1022425978204897318) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638077617) (lf 7969876242132420296752) (lf 15638077617) (lf 15638077617))) (node (node (lf 918828891447050372) (lf 8053506076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 139646433427510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510599237829) (lf 6936768482219049484300) (lf 121510599237829) (lf 121510599237829)) (lf 141304224522429)) (node (node (lf 954862087250813060) (lf 1026907583170396190) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 104466222497946) (lf 1135023662652391508) (lf 104466222497946) (lf 104466222497946)) (node (lf 6510305311) (lf 6936768486617095995412) (lf 6510305311) (lf 6510305311)) (lf 3457325)) (node (node (lf 7010483411371519295630) (lf 963864884700430380) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670172896167501956) (lf 1022421578547707918) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257865) (lf 972868789715271718) (lf 15638257865) (lf 15638257865)) (lf 3375481))) (node (node (node (lf 598023) (lf 1144040758115811430) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 98964100350004) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465167) (lf 1022424880169648188) (lf 5436465167) (lf 5436465167)) (node (lf 2023635) (lf 1153040264479834172) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574514024582) (lf 1144027563506122780) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686289) (lf 1035940071327137868) (lf 11879686289) (lf 11879686289)) (node (lf 5973401623) (lf 1153002877996924942) (lf 5973401623) (lf 5973401623)) (lf 17249059068)) (node (node (lf 1677910037) (lf 7896161313535881281566) (lf 1677910037) (lf 1677910037)) (node (lf 139100905971885) (lf 138546787385434) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288977) (lf 792721505414152214) (lf 6510288977) (lf 6510288977)) (lf 3195205)) (node (node (lf 11476983971) (lf 1144008871808794668) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1044959918052671508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 140750106132540) (lf 1958059) (lf 1958059)) (lf 3441023))) (node (node (node (lf 1646737) (lf 1134993975837704220) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 963883575726948406) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 124809335324742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16980549845)) (node (node (lf 14027071633) (lf 138546787385372) (lf 14027071633) (lf 14027071633)) (node (lf 134702322458773) (lf 963883578008715342) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1153011674090078222) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 1134993975838244894) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516157) (lf 139646433427552) (lf 516157) (lf 516157)) (node (lf 134705812644005) (lf 8560226081394077073430) (lf 134705812644005) (lf 134705812644005)) (lf 3342673)) (node (node (lf 6641602578041397330052) (lf 927837188803641390) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 1022408385213284378) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 17181671584) (lf 15906676941) (lf 15906676941)) (lf 86870479028254)))) (node (node (node (node (lf 1204359) (lf 8926462006) (lf 1204359) (lf 1204359)) (node (lf 335911) (lf 1026916380605972526) (lf 335911) (lf 335911)) (node (lf 12249124497688531386436) (lf 1022420480512458788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040714415) (lf 140752253665318) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 98962489376796) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 138546787336246) (lf 97318524510351) (lf 97318524510351)) (node (lf 963886882651390098) (lf 990876589812301836) (lf 963886882651390098) (lf 963886882651390098)) (lf 8121131113)) (node (node (lf 46731190509587) (lf 9297942726354516951070) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819341491) (lf 8486466160781729382484) (lf 12819341491) (lf 12819341491)) (node (lf 6107521051) (lf 990874391325884436) (lf 6107521051) (lf 6107521051)) (lf 3490077)) (node (node (lf 4228112407) (lf 1144008871808253996) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 1022425976460066828) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8781695141208057757862) (lf 990900780007997466) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424615))) (node (node (node (lf 1351813) (lf 8053800965) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 927840487338524724) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1044959919260631078) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469257216176) (lf 8560226095687728234544) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 43433863667727) (lf 1026932871938015260) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 7896161338824648720460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 990895281510252556) (lf 119311307415701) (lf 119311307415701)) (lf 1153060608667254972)) (node (node (lf 84023517438318590189256710) (lf 1144001175226859550) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074925) (lf 117655797973078) (lf 4094074925) (lf 4094074925)) (node (lf 8523620431) (lf 1153024868632461332) (lf 8523620431) (lf 8523620431)) (lf 3457327)) (node (node (lf 855771900802154638) (lf 9371909854331165917228) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 98531217821732469624815622) (lf 124809334865934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 855780696961564720) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3187075))) (node (node (node (lf 335897) (lf 139646433427461) (lf 335897) (lf 335897)) (node (lf 59926403915789) (lf 1026919679140855860) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967751) (lf 140752723607612) (lf 131405666967751) (lf 131405666967751)) (node (lf 1728691) (lf 140752253861950) (lf 1728691) (lf 1728691))) (node (node (lf 5435957263) (lf 116556286296092) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 1026932873280389196) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1153003977508569102) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 5972893717) (lf 963857187716382750) (lf 5972893717) (lf 5972893717)) (node (lf 4228309023) (lf 1135033558256894042) (lf 4228309023) (lf 4228309023)) (node (lf 1876195) (lf 972865490509299734) (lf 1876195) (lf 1876195)) (lf 3342661)) (node (node (lf 55528894341157) (lf 95663551856686) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1022408384944848918) (lf 5973286983) (lf 5973286983)) (node (lf 1071986468854513834) (lf 140750240350270) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 8926461959))) (node (node (node (lf 7379454317793767374980) (lf 954857684640038940) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 1144027563506122806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448525) (lf 1044959922079203408) (lf 14027448525) (lf 14027448525)) (lf 16443416757)) (node (node (lf 1543675923) (lf 1144040757645852700) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 1035941170838716494) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 6936768483318561112078) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 86871821664394) (lf 1134993975838441502) (lf 86871821664394) (lf 86871821664394)) (node (lf 1597507) (lf 1144040757646000230) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 792721505682587674) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211609)) (node (node (lf 8412526040113757855876) (lf 963865983809404974) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638077641) (lf 124809334964250) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1153018272636338212) (lf 15906480301) (lf 15906480301)) (lf 1134993976576671774))))) (node (node (node (node (node (lf 155655) (lf 95666571755566) (lf 155655) (lf 155655)) (node (lf 88859811120685952419553286) (lf 95663954804782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996995) (lf 124807187529788) (lf 5167996995) (lf 5167996995)) (node (lf 8523735087) (lf 990888686185218086) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 94566053412892) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 116556286296118) (lf 34637904994343) (lf 34637904994343)) (node (lf 941365585509941392) (lf 17181671523) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121147447)) (node (node (lf 10134659219) (lf 7822194193255813709854) (lf 10134659219) (lf 10134659219)) (node (lf 4228309015) (lf 113257751511118) (lf 4228309015) (lf 4228309015)) (node (lf 103971162662587912732344344) (lf 1153024868229808142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293461)) (node (node (lf 1279055281468424204) (lf 9371729710346070769708) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 13624713411) (lf 1022395190134030348) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 120957017735194) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067))) (node (node (node (lf 1597579) (lf 139647037456438) (lf 1597579) (lf 1597579)) (node (lf 401449) (lf 927840484519755828) (lf 401449) (lf 401449)) (node (lf 121509793849541) (lf 124809335046180) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248919785) (lf 7969840213335401267248) (lf 17248919785) (lf 17248919785))) (node (node (lf 81000834017446539126980612) (lf 1144013269854748700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 138546787385398) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308436063486623764) (lf 936836692819181580) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1007707)) (node (node (lf 83418980840614172431630340) (lf 810734802398773278) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12684976283) (lf 1026937269984690260) (lf 12684976283) (lf 12684976283)) (node (lf 16913244372) (lf 846764700808478740) (lf 16913244372) (lf 16913244372)) (lf 3162407)) (node (node (lf 88521357582479) (lf 927836087278747692) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840344261) (lf 140752723214348) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 1044956070164627482) (lf 57731273498697) (lf 57731273498697)) (lf 3391851))) (node (node (node (lf 581639) (lf 8053850119) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 963869282746941492) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 1022424879364341808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 7231979464182001549372) (lf 974931) (lf 974931))) (node (node (lf 113810124972175) (lf 963883575726948380) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288702993) (lf 963882476886474828) (lf 3288702993) (lf 3288702993)) (node (lf 8117540287063797563540) (lf 990900779068473356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304358887615)) (node (node (lf 118208171532435) (lf 7822347315643144585246) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 1026938370838528086) (lf 8389107741) (lf 8389107741)) (node (lf 6107619359) (lf 990910675210141716) (lf 6107619359) (lf 6107619359)) (lf 3244351)) (node (node (lf 10805821584) (lf 1035922479141093420) (lf 10805821584) (lf 10805821584)) (node (lf 127007486173379) (lf 1022408384810631188) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 140749300826160) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3441021))) (node (node (node (lf 1384583) (lf 954849988058529820) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 9372080995515052818484) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656526) (lf 1022431477776384068) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131093) (lf 1153040265016705092) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805715087) (lf 1144031961552699420) (lf 10805715087) (lf 10805715087)) (node (lf 4094074917) (lf 954876377143345230) (lf 4094074917) (lf 4094074917)) (node (lf 135804116066455) (lf 846764700405825550) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 10805780629) (lf 86867861782558) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 1035953265466703968) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 1153012774138593302) (lf 57731139018789) (lf 57731139018789)) (lf 3440973)) (node (node (lf 99517145063587) (lf 1135002771930923054) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352521) (lf 1022425977131155478) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 120960239009872) (lf 8389500973) (lf 8389500973)) (lf 9060483100)))) (node (node (node (node (lf 286731) (lf 1144009971924451374) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 1135002771931217966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 124808529707088) (lf 13758980291) (lf 13758980291)) (node (lf 1958095) (lf 1153024869840420902) (lf 1958095) (lf 1958095))) (node (node (lf 10403045515) (lf 95661135872028) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 117654187327542) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 990869992742436876) (lf 6107586627) (lf 6107586627)) (lf 7986798679)) (node (node (lf 10403111059) (lf 783713200205316126) (lf 10403111059) (lf 10403111059)) (node (lf 3691421737) (lf 1035941172046774350) (lf 3691421737) (lf 3691421737)) (node (lf 119311441764505) (lf 1153030365788028942) (lf 119311441764505) (lf 119311441764505)) (lf 3227927)) (node (node (lf 34636696870935) (lf 9371756731943835041836) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161633475) (lf 124805308317708) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 6936768489915630878746) (lf 135805324288199) (lf 135805324288199)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 116556286296071) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 98962489393204) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1022420480646676518) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906513073) (lf 990896383437815856) (lf 15906513073) (lf 15906513073))) (node (node (lf 774698310208405636) (lf 6442893340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904783) (lf 1135032458745249846) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311307530389) (lf 7231862344203410636812) (lf 119311307530389) (lf 119311307530389)) (lf 1711436586065756220)) (node (node (lf 810731505810817156) (lf 963857187447685150) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12013887643) (lf 1026937271326900308) (lf 12013887643) (lf 12013887643)) (node (lf 6510305367) (lf 120957017686036) (lf 6510305367) (lf 6510305367)) (lf 3309863)) (node (node (lf 105014032031895) (lf 9371873825534146887724) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 124805308334094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 120957286219812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424627))) (node (node (node (lf 1630343) (lf 125352379449351) (lf 1630343) (lf 1630343)) (node (lf 1400971) (lf 1026919677798596660) (lf 1400971) (lf 1400971)) (node (lf 5436465223) (lf 124809335144496) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 1153029269363392572) (lf 2007251) (lf 2007251))) (node (node (lf 7600770206283894702214) (lf 1035941170838618140) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702697) (lf 112158239834188) (lf 11879702697) (lf 11879702697)) (node (lf 9003002018649834291348) (lf 140752253452300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140754603065534)) (node (node (lf 963857191877664902) (lf 927828392710619166) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685058221) (lf 9372081014206750490710) (lf 12685058221) (lf 12685058221)) (node (lf 8523538511) (lf 990876590483390486) (lf 8523538511) (lf 8523538511)) (lf 3522881)) (node (node (lf 11208532131) (lf 1026915281094344748) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1022425976996937748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 972880884343177276) (lf 1941675) (lf 1941675)) (lf 3359103))) (node (node (node (lf 1646725) (lf 1026907583170199580) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 112156629106742) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 140752723673156) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564565) (lf 140752254074968) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879456909) (lf 138546787336220) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 963883576398102606) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 120957017636878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 1269787) (lf 1026907583170740254) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1135033558256894048) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 1153024868766679062) (lf 130307766132933) (lf 130307766132933)) (lf 3211601)) (node (node (lf 99517413531813) (lf 7896134300734210031662) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 1044959918186889238) (lf 14027399367) (lf 14027399367)) (node (lf 1941709) (lf 1044953871544025176) (lf 1941709) (lf 1941709)) (lf 810734803405406238)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972961844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 95665565466670) (lf 1384489) (lf 1384489)) (node (lf 927853687049044106) (lf 17181728928) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 1153035864956862502) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 927840484519739420) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 125351037190198) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 990874390789013516) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 14161240211) (lf 783713202621235230) (lf 14161240211) (lf 14161240211)) (node (lf 8120606761) (lf 963886874530332756) (lf 8120606761) (lf 8120606761)) (node (lf 977398781112287384) (lf 140752253468686) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162395)) (node (node (lf 4228112411) (lf 94564442882092) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1022420478901846028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 1153024869035114522) (lf 135805189808295) (lf 135805189808295)) (lf 3457381))) (node (node (node (lf 565253) (lf 1135024762902249558) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 1144013269854765108) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 1022431475763118118) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248690353) (lf 8560172052492199690288) (lf 17248690353) (lf 17248690353))) (node (node (lf 918828891648401540) (lf 138546787041308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 1144052852273938486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007239381) (lf 990888684440387596) (lf 134705007239381) (lf 134705007239381)) (lf 139104127525053)) (node (node (lf 1237015) (lf 1035914782559354910) (lf 1237015) (lf 1237015)) (node (lf 103366039781530) (lf 1144030862041350228) (lf 103366039781530) (lf 103366039781530)) (node (lf 6510272591) (lf 990888684977258516) (lf 6510272591) (lf 6510272591)) (lf 3359023)) (node (node (lf 720663361889681550) (lf 8486466138791496826924) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1630279) (lf 1022424877082640398) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 120957420437542) (lf 15638257833) (lf 15638257833)) (lf 3408249))) (node (node (node (lf 204817) (lf 1144040757645852679) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 1135006070466150452) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 1022435875286089788) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 140752253845564) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 963886874261880860) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 112158239883340) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 720658413281001486) (lf 48934106488855) (lf 48934106488855)) (lf 3260675)) (node (node (lf 204823) (lf 954849988461625374) (lf 204823) (lf 204823)) (node (lf 138551150149804) (lf 139646433230938) (lf 138551150149804) (lf 138551150149804)) (node (lf 193520556769360) (lf 846764700942696470) (lf 193520556769360) (lf 193520556769360)) (lf 3227973)) (node (node (lf 12013854883) (lf 810743598491795502) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 140752723279892) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 936853186835775550) (lf 1859787) (lf 1859787)) (lf 3473791))) (node (node (node (lf 1384601) (lf 1144001175226662940) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 113255738097718) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502292496) (lf 1044959921408114758) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16980549813)) (node (node (lf 14027202705) (lf 139646433230876) (lf 14027202705) (lf 14027202705)) (node (lf 846776247694688404) (lf 9298122896727891165262) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348821) (lf 6936723447322287325198) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 10404368996933625331722) (lf 1144001175227203614) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 516145) (lf 1144052852273938528) (lf 516145) (lf 516145)) (node (lf 128108474179749) (lf 1153035863883120662) (lf 128108474179749) (lf 128108474179749)) (lf 3424597)) (node (node (lf 8412490009117514285188) (lf 9371873826633658515502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 1022413882771505178) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 140753058922600) (lf 15906676909) (lf 15906676909)) (lf 1026907585519583262)))) (node (node (node (node (lf 1335431) (lf 138547525812278) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1035923579860729902) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 1022424878559035428) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248936169) (lf 7010609521500759752752) (lf 17248936169) (lf 17248936169))) (node (node (lf 42333143965709) (lf 1026919677798285340) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 139646433181750) (lf 105015240155303) (lf 105015240155303)) (node (lf 1744981) (lf 747685508469276684) (lf 1744981) (lf 1744981)) (lf 8121032793)) (node (node (lf 46731190542357) (lf 9371729702649489375262) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819341483) (lf 963886876543598676) (lf 12819341483) (lf 12819341483)) (node (lf 12765696388194831515674) (lf 720660612706942996) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178789)) (node (node (lf 4228112399) (lf 918828888023990316) (lf 4228112399) (lf 4228112399)) (node (lf 117111747289283) (lf 1022431474018287628) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076843046387410583718) (lf 990906277566218266) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457383))) (node (node (node (lf 1613957) (lf 138547525812314) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 954862083492184116) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 140752723427366) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153052362329948336) (lf 1153035865627951152) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 81604190059559036492267526) (lf 1035940071326973980) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 954875277631717452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 1153024868095590412) (lf 134704738771093) (lf 134704738771093)) (lf 1139544861982818492)) (node (node (lf 84023517546404981246148614) (lf 7822338308443889827870) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074909) (lf 1144031961552732246) (lf 4094074909) (lf 4094074909)) (node (lf 6510207007) (lf 990896381558767636) (lf 6510207007) (lf 6510207007)) (lf 3309873)) (node (node (lf 855771350710796430) (lf 94564443177004) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821735768226848774) (lf 140752723230734) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 936845490254381104) (lf 909421) (lf 909421)) (lf 3219847))) (node (node (node (lf 598057) (lf 1144052852877934716) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 9371972909123995729972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858267791) (lf 1022424880303865918) (lf 114912858267791) (lf 114912858267791)) (node (lf 1108019663920054450) (lf 1153030369411907652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473613) (lf 117653784674332) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1035940072535146572) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 720660612304289806) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 729113) (lf 963857188119035934) (lf 729113) (lf 729113)) (node (lf 8523341879) (lf 1144040757645852762) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 120957017702422) (lf 1892579) (lf 1892579)) (lf 3162439)) (node (node (lf 88253503491431971867082756) (lf 95663954509870) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1022413882503069718) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 120959433703492) (lf 8389501029) (lf 8389501029)) (lf 86870478536732))) (node (node (node (lf 1138699) (lf 963864884028997660) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 116554273030198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448521) (lf 124809335472216) (lf 14027448521) (lf 14027448521)) (lf 2023543)) (node (node (lf 1812111379) (lf 138546787581980) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 113257751461966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 7674638246268285353998) (lf 53332287332425) (lf 53332287332425)) (lf 3178773)) (node (node (lf 15944730714125) (lf 1144001175227400222) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9372081023002843512934) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 846764701211131930) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227993)) (node (node (lf 1368103) (lf 963865984212058158) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1044959918455324698) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 1153024869706203172) (lf 8523735143) (lf 8523735143)) (lf 1144001175697211422))))))
set_option maxRecDepth 524288 in
private def p29376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16862af85a09d1b00ec746414b8096052a0a6c04b029905460258150829f012c0a740d38092034a066c0490199033e02480ce816700e405940b7807202da0a4c04b029104d601d81348afb15742be459f8abe167a2cec55f0b39166e2af859a8b33157c2cc41f5807a07d20fec03d03f907e601e81f883f700f40fd43af807e0eba1d6c03f07590ece01f83b2876300fc1d843b5807e0ed273ec6a31cf915fe2ae857e9f1f01247c7401f807a007a7b4c5f11ed11e9602687a49d6300fc7584cb184b209546584fa78bbe19a47764fa581c60f6c23c4fa3819a024404985dc9f43018409187010dc53e7e1e88561071a197a7cec65f02323e5a7cdc5d9049e093432f8f998932126c0174f978bb2175c04c8ed49f2b38141848d689f1f03ac22d8f8e9f2711647c8c38b079d3e3e04980ce9f1b012402682b89f17178c0ee825e9f13013c2754f878ac617640fc827a9c27342c1448e129f0b124c2654f83882a032404c4f8182d6072a234c60f08d13dfe307840d08cd007e033801f03f13df66c38d5f031a33ba7bdc01b003a05f27bcc60f08fa18fa7bbc60f090218fa7bac55b0c061a4410085869ee719a42ef86ad8d461ab239ac7ad0e693dc66ff82eb1a7935ee5e18b8f1a4705fc5f946af8d461aba64fcd7b193e05fc6914d319a6232b40bf8d889edf182c31d4f6d994605fc6bf4f6b89b6197a7b4c039007a0b3411f827a9ecf175431f47378fa21cda7b2c1dd18393d8e10c8c3c9ea33d440304f61853a0a9419c4f5f80c23d440544f5d8c1a1b2a7adc60b0b351e5e3d687969eb317fc2c246e58f661b94030447988f21dc63b880609e7f018479f81de8f2b1e543dd87c69eaf0a7c1074f558ef61c2e3de870a9ea71df4380c7bf0e013d4637786e29e9f03f409e4af99e9e14bc298853315f13d3e7a78b0b0a862d127a7c5450a922bba7a6cafb0a9e2cea7a5cb3f0a6e2c0a576c5390a7a2bb27a4c16502913d1e5bb8b550a8a2d0a4c6c33f068626323d7c7bb0f5e19223bfc7b30efd1bd63de86f48edf1dbc377c7bf0ddd3d160b58f4381e601f27a0c0f500f93cfe39086e28dcf018437387808ee31dc43724f3d8efe1dc63d987709e77012415f4f3981d601f2267c6110575131e263864f099d3cde1c6838509893cd61a38dd09e67179c1a286b09e630b8c1708edc9e5f03cc0e4479f8f5a1e7a796c65b06613cae1dc85849e530d14793c2c506f53c961fc807c9e4717b473a47178f7a1c5a790c6e700c11d163c787449e3f0db43674f1d8b2616f278dc5ef0c711ea6308863e8b8f1ea42e34f198c1a1b2278bc6950d911f0e1848a348db31b643e14f1584921772789c24906da186c788c6d10cae0ce2787c40d1e1b032c2334f0b8ca219742644f0984920db430d83310cae1b423c3c7d10f0d3c1e03a807903853c1630686ce9e071a8c2f38345058a1ac43c8c37b0e9b1f0c3e2874c8db71b6c3c84f018bda177228ac5210bf239d2288c51100f2145277fc495092e00ba77ec36f0da13bee11b82d69dcf3b9c5248a510a5e2952773ca511dce249c29a8a549dcf3b9c5328ef98d2a3bde1b78ef58c1a1b42278c5f106ad13ae278865509d51b0e30386a50d1a0d9c3614ef38c1e1772778c60f08d53bbe20a8413005d3bb635286ab0f9e3bae35286890bfe1b0a773cee714a13ba611b85bc9dcf14cc52a45898ab61622772c55f0c2a0f2c34b85a09dc710347684ee1846208b42be47a58abe158c10746df8dbe1e942e347a78b8e0a4c3d387c50e713b7e2e387c10fa21e92757c5f11d5e09e4166820e8f1b1b6c3c647898f8a1e2276ec411081e00ba76dc02b02f93b6632f8ed7812e0e3c08b802e8fab0d4c2fd82788f3b1e743ea4ed58ac2158c01747698f5a1da2769c17902f600ba768c5fd1d513b3e35286c29d97032c124836b05751f3e76587ce8e771cec3cec7bb0f393b363c38ecb8fa21f0239ec7ad0e793b26106861704211b9e3d586e69d8f0e141e742a3809a1634151820e860300f411681cf03f10bde17b865106013b1607981ca815f00e413780ae9d870434085865e9d830b6c198424b8c2202dc05785ef011a092c2ee4def8cae19742744de59d8237bc1f48de49d830fac1f38de89bc30f741f38de09d7f164c1f98ea48b2b157c2ca85dc9d7b073c0fb81f51d7719ec17d4eb9839e07da75bc2fb05ee19ec11a85bc9d6b0bec33e857307613ace027838b081a0f32758c55d0ac20eba757c22f045a09e2756cc0d07b6303a755c3ed07de1102754c2430bb93a960268ea49d4f04240974ea5842200b41e84ea3809e0fcc03e4ea18abe1a4c32f4e9f9d3602c42fe82789d3b03b40e04e9b807202ba390c7bf0e413a66116804d039e084274bc29f1d2b0134117821280030044002800100c20eec370875f8f7a1d7a749c24304fe09e419b808901de02c2748c5f30ce61aea747c3fd00f93a3608381329d1718742354e49878a00ba723ce471976106c7244e73858a39ca744c1f304f53a1e16d82fe8af715742bd4e858b9e1afa741c70f0f661be23a7c7d906f61b7636e874e9d030e840174e7f8aba0eac2bf4e7d8cda179c1a486ac8edb1bd43de876c9cf71a94303823d0d86171c3e987c50f4d39e617082109cef1f443e74e758cea1afa739c34306f539c61a180a11945071e1a180a1030d07160e28071038d) (ReplayFast.packedGroup 6 0x3f426b813e80b3015c02c869f063512b625684bb0cbd42c60aa80fd0336049485680c0a15f117c06850ad8e061be2855c577076142a608a865ea14f03f409241d383a607e2852c4e10a31428e11a80291d860bd4850c57503f1427e116820ca13b12f4098509b82460034051509989c2053284bc58f0b7942560848130a12703fc0bf8124a123286c2a48a06a11f0224058508d812a05f2845c309039a0812844c0810182029437786f6a10f048c825813ca10b02040615083897204c2840c0710a3141fe2b984bb076141f604380e5019d41ee04580f1016141e611981f89e4b00fc79243b58aee0ed283bc53313f941d633e8eff099516fe2df8ece8d4b1a9c3528b62a0e71e542b4507181b636fa837c085018138d606e8ce488ef0f9c1f08e3488e311c402d8476a0db31cc61c858319011d2637185b18e9216c2835cf9909d91e6e3448eeb0f3a1e6a3dfc3ed0f7d41a60e681dea0cf09ac0fb506597aa0bb46145063854a03a416b506185b63f6e19b8fdb0665417e1a6905d8bce1ac282bc24320ae40d282dc169026941661218334a0af194419b50558f9e1ac2829c7cf0d5d414607680b6a09f058c0a7504d8246412e380870ca09318542ee5047811205f2822c18d19d1410e33b835105b61aec2e78336a0830894790503f8cc61aba2b6c5e10ad940f61248338883f102420f50379e4240da81dc16f066d40e608b849d004e05f281bc7810a1140d62fd83530d751dbe3b780a6a06717943585023868e408a818c10f029540be1b08f02a05b19dc815c5fb0d7540a633e865ea04f028420f50258c2a1a5c1e585988ce30774338856aa04719ac35750218cee1aea80fc23f04f9407611f85dca037186c1b686d08adb0e542b65019864a197a80ad0151bb9405e1a38dd4a02b0c846c450139dde17727d5c67b1f553fce7cd83368d9b1b3436786571fe53f2e30a8fcaa02319ec2bd500f810e00ba806c1610291402e16d8336a013080414950078d2e166a802c55b0d221eba801c2db06654006127833486970d2c33686ae852b02f430482949fff01ec03b851a9ffb0e142654ffb8bb609f27fcc165029d3fde07684449feb01cc03b81c29fe717541984ff18402383276cc075075d1b1e36386c51db23aa27f7c49309913fb633e82fa9fd70d1c3584fe985b60bea7f3c163029107ce0f985f70afd3f96038851a8b8317043554fe386a21afa7f0c61d0bb9122624484a49fbf090c1984fdd85b6197a7edc24906e51dc63b884749fb3177c33486aa9faf024406a4fd584863b027e9c24d1fa3093c77f4fcf81163a6a7e6c1e904f13f2e1e584629f930e241d64fc78bce0d143564fc58f9e1ab23bbc7770f953f0e1c283cc9f83124c2624fbf846208327dec3970e9601827ddc5f30ce61ae27dcc7850f690e9e2fa83a70af53ede12482be8c931e343244fb5811e03327d9c6d90f6d3ec637187270405091e15d82bd048e08427d7c24906613eb6761812e9d3f178474f4fab83e60be27d2c13f1f471c2c36b4f87811e033a7afc4a50eee1e627acc5e50d553d5e2fa8679075615ea7a7c0eb01a53cce2fc86ba9e5703d40e14ebd8a420ec275ac10f02913abe33385010d413a7e1ca85688fa313f435047c581d2034a3dfc38507a11ef60238fa48f7700c47af47b9807e3ad23d9c0491f451ec62ae8f868f5b0134757424b8072092a3d5c03d1d791e8e01c8e9e8d1f1a3c79547a180863d3a3cdc55b1eb11e4e0268f568f1f1a8c79945698ab215a2091c033024516162ad858483c300d40f041e3806a078a0efc03503bd0e6601b8398872f00dc1cb439b806e0e6a053c031014d028e01880a2814b00c405240a9806202a209fc043027d04f6021813c8283010c0a0413b808604ea093c033024d02fe02080be8187010406140c180820302062c04101890816022820484070114101439d806e0e720f2c03503c9081e0228206824b00cc09243bd808e0ef21ddc04707750efe02383be8b0f156c2c347338f8a1cca3c2c7d10f35005e3d580168eb31eac3ac472d8f561cb2391c7ab0e451bce3d586f28ef31eac3d046fb8f561bea3b9c7ab0ee51d8e3d587628eaf1ecc3ab472b8f661caa387c7b30e1d1c0e3d987028eef1e4c3bc476b8f261daa38ec7930e39171e3d685c687071eec1c147758f761ee23aec7bb0eed1d2e3a5875c8ecb1d2c3c247558e961dd23a8c74b0ec91d263c787a28e7f1e3c3a4472f8f1e1cfa393c78f0e5d1c963c787248dd71efc3aa46e98f7a1c9a324c7b10c910e0e3a8838280c31bac03046e38dd20182370c6e300c11b5e3708060802f1b5c00b4fa9872a1784337841f013609fc0ed856c8d571a8c35546b18d461ac228fc6a70a3d15ae2ac856a8adb15642b64f91809e3e427c9c04f1f253d260258f489eb7157c7ad4f7f88fa3dfa7bcc5ef1ef13c7e30d8f1e854708bc1514ec9809a3b22057c0ef015d3b862ae8ee09d8f013c76347d584861f52765c61d1d953ae61168eb89d7f08c475f4ea780763a9a106c04d0419083e026820e842301341084215809a08521e8c04f07a10f5602783d4879f013c1e743cd809e0f321e9c04f07a5084e026821283ef00f40fb4e79809a39e205ac039016902c601c80b083b3158c0ec43918ac20e42099c03b026504c601d8130825f00ec09740d18092034206ac04901a9)) (q (ReplayFast.packedGroup 6 0x1ad41aa855d0abe158c2fd8c171032165c0e5807702c6059c0fc8bf117ae30ac10882eb0f8630fa40ac3550bf62052423c30917b12106528830d1535205640a8c128b5f00ec2d748158cb215742af85630ac2193440c8597102a072c03c807702ce16f40fc84c9076221042ae8a5d18d6309c2b38c849083309c1758bd2906b30a41758bd4903301ac03681ca902b165c7c047b181e2121a3bcc6c115f23d32373cc0105d62f0a2d7c10901123b522cbc07301e603b43d8457980e6072a296c4b920b50bd63698f1883af0fcc78e40518086014466e40558dce141a029c3dd06fe128c1de85090ec61e02028cbbf008a33ec0238d0f03ae165c17a90ef00a2204c68940518a5a15940228cfb177e011c68781d70b2e0bd487785931a32160402a80530d3e16bc3bc878100a215e40a6452d8a5a011467d8bbf008e343c0eb859705ea43bc2c98d19060233d440a8d130d3e20648a182eb025e335240ac04519f62efc0238d0f03ae165c17a90ef10250bd60238d0f008a33ec0eb85931a32165c29682f5177e194433c830119ea20d468984ad097e343440a8cd48fbb0c0489f85f78bee15ea0ebc04519f6011c6878bbf0fba084401481d710821394752814c9083011c687804519f61f7410880291026344c74c8cf50a5a0bd433c88351a320fcc2de48358cf2213c34f8d0d1032130c8a0481382ca42623eec04519f63a6467a80471a1e01ec03b87dd1a2613841e8802b02991f760228cfb0462346403b852d0d3e20641758cd50fb7041c097452d85ea011c6878bbf0cfa14b416d84e48a5b15e429682f50cfa011467d80471a1e2efc8a3457982c633ca028c2f5093e011c687805100aa134427085091a2514b617a80471a1e0fc403d807900ea19f43ee42f59e86011c687883509c2344c42082f519aa14b46868385229219ec2b985791a3114b617a8cd51082011c687883509c2344c2688f43008a33ec25187db0a5a204c8a588470aca0c04746514b809615546798d1102c603d403e822d1d1b0bac67a452d8946002c003805100aa0b9433b81270e0a1d641cb84190a5a345a17ac841008e343c41a84e11a263d0c0228cfb1d1a0bd433d8cf5229234344278d191e3b08c478e484f8d3e159c4275149870a0ec2420c0471a1e20d42708d1309a23d0c0228cfb07860fcc1f783ed1d3234646888d0d19ea15542b3884709463354746867b1081211e005805100aa141c1cd87590f0120d68a48d13008e343c0228cfb1d7e346434f882f106a13dc42345799e861a7c417881909460bac6868cf50af20ec28a4c0471a1e05941f88516902b0bac2b388149e87011467d80471a1e2efc7a1816509c20fc48a3c14d005643bc2cb83d08fbb011467d80471a1e2efc3ee82110052075c272814c8fbb344c0228cfb008e343c0258bbf0b26165c68c90ef0d3e05343ee83c300f93d0e67981631a26011467d80471a1e012c5df91490b26165c68c90ef029a05241e181a91a16451c1bb869f1a061f747a15149808a33ec0238d0f177e4524015802902220844272807b07a145260b1804519f6011c6878bbf029a052427281a903ae342c1089147845e0ddc68144e589ca139c32f4ea580f201dc7525145820e05840a6514382c245061758cd4a27f073c0fa513d81de3a6a89dc28f1c09167e11782370b3d44e6170824d066144de0b3812ea26b16847df8598a26715fc11a857aa26305a4753512f81de03dc2224ff781ea3fda896c48501da111a895c0e71f6944a631786250bb93f2e0798f809127103423e8fca911f224c189888ea24f1b4c88451258abe1a5c3215123899610ec264471b8df61c6a890c5ed20530d448104643892640a2320c6430b921902347c55b0d1d447e30c8efca23b1a1427e911b8d5644667d986a0a22f0f2c812911309e616847a48231222b00a410647858f0a1f02889c3cb0d2e13a273fc6791cfd444636986baa21f0d7c767510d84660b5a2c2c6a11f721612885c5b30c1618e2884c60d1e2d441e34f84a48dbf1b7c39846b18f1a1f2c35851058da61ae2748c6d31d21440e1af888e9fa319748708fd1066d44061cf8390a1ff0eac2fa857f05e6133287ec2db05f143ee0b58f2aa1f339dc76750778a7241da87bc66b0d5543d60148023028641aa879c2eb03bd41261e883cd1d664122878c14d21df044c088865ea183021c0728e9b016241f4066840d0c3a4302876c3bb0dfb1d4437e50eb81ce068c0e050e98972437a86ed0dd0dad439e25190e581fa049a225c5c90ba61112221c44b0b9a110a871c43f08561772870c2e1049a0cda85fc3d906fe049485f8396a1bf059c098475b8e4a1d6a86ec70b0dd204ec101818b0506033286dc03101c21b5a86cc3f908b617742b7c56f085e0eba86bc58f09be0f4286ac5cf0bb6111a0fec6ef0dd6029c1ce82510aca07f2869c7510e292456251837f072d1cbe30986d085931b8c39782c89223244429f89110a6e2452868c4d512c5433e03d80770a3127be09d8013040524464f7853b122143361f983d2a197192c32a84c8a19305ac85e90c780ea072a862c61b06e21b3a861c5551c7d43062fe901ca17f1d2c38450bd82d6146285dc079039527f64fe852f0a6e27c24fec9fd0a6227ba85cc0ed1f0142de25c851aa16b0f7c37250b38bf619dc35f4437884a10dc2ee44bb82ba) (ReplayFast.packedGroup 6 0x36406051a1821e05328cfc08701ca02c28cec4d90775466e83e836b22bd200611a8ea28fff20043ff807ca3331864367519787f614628cac0890f45464e0848f62a16b011c85a51918032007403e518f9d8604c284dc6ef21354636249851aa3170e1c1d74fbd808e0dfc7de5189811602342ee51878aee0eba855c3f92155461614780bea27f08b489f518388a203028c0c18d051202fa8bfc18d20dd0e060198380a2fb00cc0ae83e7070145ee0d390c0a2f306c47da509d82124272053c0810836029a689c5f11a2545de0728e9a8edf00e4076807c88eb0f8406e841b01021dbc23a517588b611842ee516f87b20dfc1dd83970dd61d82859c6190da10aa61aa90b2853b0a7415485dca2d70f5c03a8753122a1064058516789ae04f2059c0f1084a0234059516381fe452e1758122a16f15d41805083839a1c9c39281df058a080a820c03502b2010c1f59040a0f31ad436a5005804e03427b1c16921053ba601280cc9d7b08640e681e28c93412c092451780e201d428b41038202040c324851e9d1f17bc2244bcb81ee3a3a5e3c03707c63c825c1c3f5085a13041d64b49810a02fa52ec6770ce607e252dc27904fe03bc0584a4f811e3b52520c4b913d522fe174815b02451f0e0aa878b81fa04ea34ed16318da0f8463e4597a2ce3d8c61444a185da41a21c0cf210e0a0492181c0e5010e033208ec083014502a62ae855f117e45bc77485fb0c9a1f0c05486bf22de176432d88bf14c20bec758827f01de3e045e1815b0dce30042b0855d0b2e302c5c1855f04a230541158bcb14ba2f1c1f2816f0d3a159c20c85212296079452d8a41149e2d24288851b0e3e0474250838109a20594385851f17b204fc3c5830320093ac62ae856320f12f2e32d864d05f6301c60a8bf317860604174914a94c305a485b48bf8ac215742fd864d0f861afc05485970bb2196c2b1807500f201ec53088bf04fa09e405881f90046420c17d48bf87f60fc41ff83d700f601e403a855d0ac609445988c07181630546078c0d0456011c5e39067117e2e3c25c80e1083627ac0988bd90212055c5f981830f752f1e60385d90cb6193413f82f91802423c29682e717e62f0c0c0914a94c302a41f883ff07ae01ec2b0855d0bf619343e186bf0b2e196c2b1841914c20bec0fc8b31181630343738c0106fe30545a4c2510456159c0f2875b07312cc603c90c694c315842ae85fb0c9a1f0c35f80a90b2e175c1fd844507fe01ec2e8865b0ac614b417c90670c791e4e07180db1775165e1fb8de4815317ec32687c30d7e194c32c855d0abe158c2b082510b2e2f1c6f2807500f201ec1eb83f507f20fb45e5879314c20ecc20c843b0396304460a8c03181a02a434f858313d62cc45b684ef09ee2d22530c5610aba37941f683f900f601e403a865b0abe158c32684c103960bec6088c15180630340fc8adf0d3e160c5304de59d7a0eba5e5c5fb0f86193435f8597178e176432d855d0ac6379413f8bcb04660bec0fc4bcb8aba158426083b100ea2f2a6f2c7c30bf6193435f8597178e03bc21d8eb1179701e40e58c0706ea30225e3c5d90cb615742b185610c9a09f413c843b163e3ac417d807b03f127ae0b081070261165e2fd864d0f861aec32c85d90b2e132c5e38c0722d618cc1698637059a27aa5e3d17302ce3b1413e4a3181e6275e0b381ca8b2f45bc2fd864d0f861aec32d855d0abe158c31982d30c6e0b54166820f13d6072c0b1816705f607e432d864d05f6157456f8597184a32046348c3917d6159c1848a308b2f165c4eb8a3518660c245f245978d3e165c2808c3d17de0c245144adf95be2f2c1738bc495bf0ba41758c1c93af157c5218a3514c2275c2518201178d27ae2b1855f041e175c2ae8c11181630546078de51806057c01b822b0d3e011452e906703f22e3c22282e501c2106c7908adf13d61d0c100831a94bb301c32d855d0c9a300417c82e714b945be2fd87c30bb209f48b7916d22e7059c07681caa2e301dc0f78134a2df17ec2ec87c304f2193432d855d0ac60bec0fc807300ee072c8b6cc0722d70de46025169886a02c28a5c55d0abe452c4515167844a087c60c5165806e00d460f516387d20f946334f3f839a3cfa054cc07182a2e3c5e18c0f18063044018818501c202a4022821f02ba3d4284dc701213522fe2ae855f180e30545c78bc3181e302c0c2841b118222f645f85a511792c7e260843b07652c6e58d8b1ea2c300cc01b8bcca2bf021c068515d982215546074bcf8e2204f25e0cbcf09ae2f028adc16322b306a40e04ac382ce04d2560cac5158616945605157827a3d542835155821204ca8a9c0d91e4129762b38a5c8fb705843ed4819889e1dc22cbc55d0abe158c40c8597039601e403b816703f216f441a8a2f862628ba8a8c6b51909453e01180b0a29b117c1e7514b9142169444f51478ace302a8a1c7590e21450635a8c16963b011c0218be6963715742af8b1d0b4a2c6a752c6530cb213b23e1c7c306aa15742af85fb1d4a20642cb8f81039601e403b85bd22821ad46415141990a426634f8c7e9907322c34f8c829e9b0ffc2de4f43818e119a78ec55f0ac60842752cc170d6a304a746c55d0ac608d40fc4d1998de128c6414d1385aa18fa686c55d0ac212d41d84cf585120b22427c42d102b0fd41d747c3902a))) (q (q (ReplayFast.packedGroup 6 0x5fc65a8e290ede03b474d80b1086a473c0b58251083238947108e2708ee0bac87387050e461d640ef8015072d1d4e00e810f1b1e05fc6dd8cb502c61dba384c07507ae0fcc1fe83ff07f2388c7128e271c42057423a8d690e1236ea23ac3ff1c4e05741fc8e2107e6388c1bf83fd1c4a0f5c03a80fb0046135c23a875f0e1646b48b3844d08a21ee2384c03300a6008c621810f1b1e05fc65a917b016233f420c8f2480bb34d4019805300460074621805d1ad2043c6c787091b76058c0ad8ebb0ea605fc65a8e290ede03b48bd80b1086a473c1f98cfd083238947108e231e4b03747de4ebb82c600ac24f90ab1c42128c7138eb787fe146a3a9cd3500ba35a40ad874b1b76058c384805301f6008c00e80190ea60e0471080d700fa3a8c1fe8e231c4a42fc0708419237d1d2e014874a8ea701746b48dbb02c61c2469a805301f6007462190971e4a388c06b804707011d2e02380451c464774702470980ba35a462183d72142388c84b8e2107c6389c188c16521490176621805d1c460fcc84b8e2106220f8c1f08e270aeb38946dd857182d603d48c843119886017471190971c420fcc69a8155008600cc029801d00520c442b8807101ae1b943788dbb0ede03d40738cb51c4a33f4053825103ea07dc16f8eba8ae3006485e8ea28623310c02e8e23212e38841f98d350052389c75b85650aea07d48a185710aca128c1f98155008600cc02980fb004600ac62191d9073a1d4c375874b0e161df4370870921ce478c13380b12092134409f83110a11478e65a827d01c2036411f8e25215e33f28ecc023083202c465a841b23c5450e2518155008600cc029801d01ae01843a5839d1b7601c43b780f5196a106c71245759d6e15d416f82fa9d6f310c02e8e23212e38841f98d3502aa04dc07d802903f20b9416f90e70dfe1c2c75b85931f2a135409f50758046007400c802920e9425e1f98023003a0064014802b215615dc77f81f905be19f484b865e80bb34d40aa80430066014c07d8023003a0064014802b2142017471380bb1c420fe48558577230e127c77f81f905ca19f409384c922461c142168cb51e420e6e0708e248177135c0aa80430066014c07d802300520dfc2518fed21ce0b940fc856507361d4c375875f0e1602ec3704fed89ae010c02980fb00461bfc382875f0e163c8405dc3bb22ce035c22680bb0f73062c8e0405da142017469a8155008600cc029802907fe1ee4710837f22861b5c8ec875f03f23fb416f8eb70b02428c1de51d9805204dc7ca85b3042142861ee83d91c4e1ee4710405d9a6a0554021803300a6017471383ff0f7238841bf91d9228601843a590a10aca0e6c24f8510a14300a485081f8a287007400c9142a3d310d471451e39c4a18c471651d987fe010c02980fb003a0064268813f0e223c848a1c0d700fa42f60b58dbaa1430b7c69a805d1c4e1ee4710837f07fe055407d8fed1d6e160485090a389a21442850c13f21a60ef23dcc3ff005200ac2bb81f905be1ee202ec15501f600a401584bb0e1a1c0402e8e21215615dc24f81f905ca049a02ec4bb0e1a1c040aa805d21ce159417281f888eb0554021805300460ff41fc8e251c42436c8b58cb480a700a410b805f08ea35a4111822b1bf238ac02983f307fe0fe47118e271c42428469a91d905ca0c3c0fc856500b942861158e2b044637e410e8e05042e00a462190a080a708ac71582231bf2087470282170052310c02990a1a3c6428a029c21d1c0a085c014805304210176251837f0976450c1cd40538056088c6fc822b1c5642848558e211a6a087470284751ad201742c085931c4642f471391d909ae0c5c02950bda17a08ac71582231bf200a410b81f90ae207d410e8e05003a47a413e8dbb23d705ac3b750bda1420b7c17d86770a4e38a2850d0a11fdb0b7c7f650a1803a006401480231dfe08ac71582231bf20874702821703f242842bb84cb0422088c6fc822b1c5615dc7108565093e0874702805f0b02164c711837f07361d4c3af83bd09a242f46dd51e9805208fc106458d8b1a184410751e78aee16f28ecc37f00be01748ec90e70946159438287590735479670291e38b2208428ecc4d700be017487384a30dfe1c14384875f0eb21d948ec8506a3c3068c86051df8bd615ea8eec5930421476e1068e04a3b3017c10b837f07760ef41cb858108de16f41fe8e24a3af05fc8d851d587f20ec28e9c3f307a147461ff85188bef07d42fb81f8a39f05fc65a80ed239b10ec05851cba38e32d28e4c01d00320fd47a051c78832471607680b088eb11d43d5c1631b7511d61158e2b042e00a410e8e050422164c711802b044637e4621859121de42dc33e90ab1c420dfc1728581020e34d402f805d01f611d471384a3024e1bfc3af84d3077911d601582231bf208ac7158c43042e00a410e8e050422164487790b70cfa42ac710810702221eac12885931c460ffc6dd801d003201f43b780e701ea32d467e8e2508a211d28e1c0ed1d3547060678cfca37f02c465a51bd842238128ddc49f09460eb471051b9870a0fb41d651b78862121a8dac3f70a2546ce070841b014946c604180a4a35f1a5485951ad87b60eea8d5c16b2353039c0e451a7883638a425a8e208f171d14389464982aa19243c551a581b2106c22a9088a063068481851a38102) (ReplayFast.packedGroup 6 0xac0908e2507ea1a7c714842d23760ebc28485650b621e0a0ebc4310161048600b8e2b0002389c0a18d35004604840eb8cb504bb473471441d7802e38ac0008e270d3e01e402183eb028634d4019805301f600a40158c4301c2436c7908e290e161e0409f850904ba0c1c8dd8ec9041a387c213843905561772090c04307d6014c0118e29239a32d409090da80b335a400b8e2b0002389c1f581431a6a014c02c83ef07da389471084a309aa075a140c39d05ca15942b381f91bf1075e02180331886155428380550ef6038406e870b0501048638587a10316070a02ccd690086005c71580011c4e0fac0a18d350066014c011801d003200a40eb84d11b7641ac34b8211080e1c4c38887150e8a3c843b280d700fa097402c869f02421422203c1431a6a101c3d04383831607120ebcd690706075c0c581c51b75101e0c580011c4e050c07d801d003213540c8819b033a04fc6dd8d8f19fa387c0738fb50562097403e438380560f3402180171c56000471383eb028634d4019805300461c4438a8f210eca035c26a83831c4a117c67e80d9196a47a4058438387d6155434f850a855b389406e8cfc83af35a40008e27028603ec26a813c800300046dd405d81e245a2000c1d71c4601746b48043002e38ac04e8e2507d205ac0a18d350066014c62184d9089e00041fb8e2106fe0eec3af87510dae436c38a80dd050332d43d08cfd03164302000c44f09b2010c029801d00321dbc03e8cb501ae039c86d800119fa1bd40cd918283af01746b48043002e38ac04e8e2507d205ac0a18053003a00641f8876f00fa32d406b80e721b633f437a8081033605de22a80c080bb05ac0bb805d1c4505de0878d8f002e38ac04e8e2507d205ac0a18d350066014c07d801d003200ac02381771c420fdc3a9876f00fa32d406b8083216a0e04378849f014a10641d64177808e043c6c783e90066014c0bb8cb502fe020c0708f51236505de0878d8f02d600cc0298c4301da113c0e1917b031633f406e90b50df241ba0a1c15b1a6902761fd857080bb0fc485240179a6a007400b805d02ba027202ec017003a017404ece270a0a36ea02ec0170e96027469a805301f60064015805d024a1bfc38286e90eb2050c0bb84190e1238841f18915073a0e5c7118565002a0fcc75181d70b7a38142c082051b7609760b18f9482ef34d404e874b002e00ac02e914f0287014c07d80d701e245f4712405d893e128c7108e2907f210ec1d640179a6a02743a58cb508ea005c12e8e2702ba0ab407d81250e0a192c029802b0502050c02e838122fa2f1c1ee8e251c42388c2b983cd08fa0eba02ed1911c4e057407080d91b76389467e816300ba05dc71142ad80a603ec1eb83fd07360e020a1c4d1196a11d404e80fb1a6a005c12e8e2702ba049437f870b0c9e192c1409191028635a409f84ef005247747ca428181f6057409287050e96014c01580d722fa2f1c7128e210ae612141d7425d8e96014c07d801d003200ac1ff907f1c4209746b48155217a01f406b8575070109761ff874b00a603ec00e801902ca01f406b815b07020f648528e22802f34d40ad8cb508ea027469a80fb003a00640158125002e035c07080d91b76389467e83fd0ae201f4713816302ee388c22f87a300b905de6b486ff0e1600cc07d8023005200ac621916709760a040c58f9506fe033c066858d055a4364710405d803a0064015845f21ea0f3200bccb508ea027407d8d35024a1c1437986ff0e2e1d2c02e8df90066014c011801d003200a40158c4118860e041eb87b9083228ec8be83e307ba38947108e23075a3bfc75d865f022a363c8ee80831c0a028c0e6825d002e101c20e87670706123c0bb4ebb9886195c2c783d1079e1394226845f1ad233f404090b0947734d404e8cb508ea1ee420c874b01f6014c1c083d70056389c51d8e21075a12d47144a3b87ae15d61f085748f731d2c07d805307020f5c09287050de600ac62180a50022020c0408d8f19fa043c08b81151ad2197c3dc8e2721ae388c1ed85748f7303ec029838107ae0494019802b22fa0a047128e2308be1e8e2c783ce88eb1d2c04e805d1bf234d4019805301f600ac24f84751c4e05742518e211c520fe41d6842d1c4a03841f38f210e0a452a23ac49f07fe28e46dd411f885a0eb204ec05d1bf234d404e849f023e04846dd87a3196a05fc6c78e29021e045c08a8d6908ea1ee47138a3982d6146a3dcc4750086127c0198053005200ac62184a32376388421683b11c4a15942b980e107ce197c37087211d7a47923d1c023003a03b405885051c4e128c7108709887638a2282c3ff23d511de25191bb0876388204ecdbb1a6a1c243a98d6902aa01746fc803300a6310c23b8d8f022e04543d18cb51c5202748c880d701ea38942828e270a36146425b91a7096a197c71084df07c23ef4711450581ea389406b8155008600cc02980fb07ce3c8438282eb024d027669a805d0e121d4c6b487a3196a38a40aa80431bf200cc02980fb005205ac71382f705d6049c3828723013a077c83480151c0a0a048ee8e2285030f747f6409d80a602740508f21178e0f9c7108e25085a28e42828a3a84ef09dc2e782808f4705546fc805301f6008c01480ed1d361e8c128823f05d6049c382872320d2476a23bc7531ad205540298023003a)) (q (ReplayFast.packedGroup 6 0x415a7aec23320cd3d4e06e90709c6b038c71a47a182aa1e827a8c08722ed3d060b3909480a301040284f2587da4522764c0e522bd34361fb8d0c8e5f1a4c39741f38cf607ca763c3ed1f853aee1f78f929d730fb47634e7f807a3ae2715c61d01960afa713c69322691d2616f87489c4b0b3480f43a78b720e9a711c3552041388633b8e058da640d26fccb2b15030c4c540475b89c605321cec0f1016d07861f2856701623a6c20c8251073a1d6c0f04d8f87f2479a261c4b30986197a6b4c04302b21b9269ac1f5202207da0f0c21f0ace07340f04cb5846216442de4c418c1e18f45e5c5cd08cd0ed61fc83b4978f15dc0fc4a3b845624560af86e48f7317c431e47ab81de0e023d1c0e91f691db63b684728f1717542ed846a8f0703d40e5478181e210d484747738112423c7688e9a8ecf03d47c0475981d603423a9c2371795025604b80950bb91d2e33c81208b17025c20b445d8b1611741e741d781e2075a3a4c2dd005d1c2601681f68c93073c84f45b181d6121a2c6c60f081a15e62f785dc8aeb1794204841c8ae7058c7a045718d2a3d722b2c5ef081a3dfc14ec29d0a0b03a43d944bb880a1072247c167038111de26384c50cfa3a9a15ec07521010ad615e85d5056911d676086771d0907ae0f581d888e315842ae83b0880f039c7c3439b81da0e060448e9a855b03f432442ab87c20dfc227919c85030554853425d8262449409741439e421e0428541218bd615f208bc31b0f1604ea085c117215101660408058800300046dd40bb8bea39fa000c001013b01dc2bc405981b20292029c01503c1006621b80b0800300046dd401789a21462005c3f100f90016042918280030004086810b003a00ac6218167000a389400591910ede32d400b83e907c20f9c1ed8e2b1c42389c711907f21ae197a00bc1091b1e041c6b480e719fa0634041803101ae010c02980171c46460c37c8e290dca05645308e26802f04246c781071ad20634018804300a603ec01580171c4e056436b86f50e1641bc09e844d09a20f3200bca611c51002e03a89d7000100160008167020e35a407d801d003200a404e80f52392389c03e8e2102b20f5c1fe83ef1c56388c26b837f0386062c8b387110ec60aaa000c05301f6008c00e80191a6a00cc00b8e2b0286000471383eb00b2043c6c780bb1b76058c0028e2501ea472403e8e2107de128c71180471f7a0e0420c817f237d001602c8dbb02c600047138d35000a128c710800b008e01047118cfd07da039c8c8400b804634d402c810f1b1e36ec0008e27000a128c7108e29239e02ec00b8e2b07d6050c019805300561b84377800b00ea03b48dd8cb5083246c2005cd3501f6008c02c810f1b1e36ec0008e27000a128c7108e29239e050c00b8e2b07d6014c05d80331e421c1409182e50dc21bbc01491cd196a020c051825103ea0bac6fc40059b7602ec02c810f1b1e005c71580011c4e0fac0a18d350066014c07d80230052310c002875302fe01d465a8e29238a45ec8e6841919fa38840208f210dc21c143758281024d001602c8dbb02c602ec00b8e2b0002389c1f581431a6a014c07d8023003a00641c08125008e0104002800b0e0a388c67e86f30eb2039c03e83ed1c4246cc8e58396817701640008e271a6a02ec2518e211c5236ec06b802302c647248e6825c8177035c02c801d0032048402c82ad0176388c02c810f1b1e005c71580011c4e0fac0a18d35004600a41fa8e2106fe0e6c65a916b0ebe101c155c2ab0779101e0008e270176134c711439b81ae03648498dbb19fa1bfc0d380cf0ebe113426983ba855b310c71280e101ba36ec65a917b19f902ee0008e271a6a00ac05d849f0946388471483ed237211dc216825d873632d205dc059021e363c0a18d3501f6310c05d812521261d4c6dd8cb522f60fbc15641218f5601f205dcdbb0e0a1dcc02c80d70002389c011816323220fbc71280e101ba155465a8cfd238e069c83e844d08e1016600b8e2b0002389c0a18d3501f635a402c80bb1c42128c26a83eb0d3e048205dcd690002389c26a8dbb004602ec65a80ed04b902ee05d80591ad2005c71580011c4e050c69a8e2307da0fac019805301f600ac34f8121093e46ec1d88565080e38942168e28880f010c0708748824304947a98508817701646b48043002e38ac0008e2707d6050c69a805301f6008c01580bb024212ec386870b0e02049471491cd196a436c71283f5085a46ea090cd35002e38ac0a180011c4e35a4021805901760fac019805300520aac0908cb5080e33f423a8e2508a203741df875100c111d601181d6880f3e546b48029080e0832090c029002e38ac15580591ad2000471381431a6a3e54106812101b233f4203c2b1060e387a090c04301760fac019805301f6008c85a86d707021bc43af870b093e0efc3d08e29089a062c09091c0855716042c191bc8243020405284190a4902ee1f5803300a603ec015807501ae03b407390b5070232d467e86f12376020420c80a480b335a402180171c56000471383eb028634d401980530052016471184d71b7602ec710812101ae03b407380f5216a1b5c65a8cfd1c4a1be43af8451210a0efc141858323b502ee0008e27002e38ac1f581431a6a00cc1bf80bb1fda37e417590e68243005c71580011c4e0fac0a18d3500a6) (ReplayFast.packedGroup 6 0x4996425926386262aa2930c60f08fa18f292fc0cb1efd49763038ecea43b11f490e91dca1f343e43e05257868e1aba57dd2570aa749742a9854d15f549765ab854b1615496e0de81b9011e034292cd25914ae0cf44e5525986820d144c550538c0e0d8c1a390531d9d495e4bb89670a92253292ac6111e29494e72a8e4f094634f2928c3f70a35492e27684eb09320f3a91ec22f05ad15962b28f78909728bc91e924b109617bc3069029249e25d291ed24b109617bc0c5925124a6071424f923ca4a740a4517525190964422925c84b0c1a492c884849f0a221aa42938e6f09f2257c927c36f0d9d49360e28df4913b0d1c1a0889ca497212c0c581c5093e1aa4924c5271be945de683819b1add212e8bb86d30c1a212c4ba9237168613e424f851106de149c5aa8e5b154e150c1ad8b091e1e2862425c6d322ee212c923c31514ad212e0c581c50da645dc24f884b247b14445a184f92303149c6f6484ba2ee0b6c34a818b038a1b4c47a884d109617bc306849f0a4e2d548c08c13214202547cc817d1fba043c084867b1a5e48f419d8343030a48944e58cab243641f48df523da41a0d745535215a42a0ce28bbca2f093e1b4c293923d22ee48fc920836f1faa0c4c87a9234a4870c4c547523f86262a528bbd23d093e1b4c29385ef0c1a062c0e29243091648fc3e0878722ee0d1c0b8851f1b0e37446098403248b0c9c2ee5177893e1444369852722ee2382921c18b038a127c2889177167548f63069237247a49061898932a47b1a5424f86d30a4e18340c581c5247a1b441ac923102e2361c1a3920ca1eb11f487a523f8cce1abc1a39230a47b062c0e288e9068e37441a789bf247a40bc503523d831607141b68ddb06ba2a5291dc315149948e62d9863ca46f1a5477e51dd8bde11f48ee5235951e150c53c4f0f8c1a11f478749a19f8e1aac2f289a0a4670c4c5375231862622ba8fec7c10f0e47f48d8521b88fa486a917c47d15b3103422245c189161e2436c91b10a3e170456c504d81fa05548264fa39f4604f2916c3712165489e1a892269937061464d5135879244d2915cf8102d601d428d522982d60722912c36d1f5d40762fd80a9203919ce34a92248be719cc2f9857e925714d4495522786da436a517c315145d489630d83710da1488e031802e9ba71a7c6e942618bce3f1c162823d04c21f22883ce9f072a441a34dc75d0cd61a8c2ac8e9f072a1ebc34d84a4a44318441b9521b881a183c2f784631efe3c9490d8444a43f0d041a388a6a43b3d44232521b815602b4066521984ae36ba8e7c23d058a473a4f6d18901691cee3e087872362122c3e3875d0f921da439d841e934b269416289eca42f028465e8321198148561218356a4270ce419a82db06ad48462fa84448733159c1cc520f87d21b92906d2091bb5482e0bf8caaa4130c846e8520786e63f52902c24906d60cd2901c2db21fd48060b791e28c131f0435745c78c12171a8ffc04d009e1682396c2030e5a1c427f8c35b1fe1083e03d820ea3fb05bc8de51fb82de3c4a8fcc1cf041d47de1bb8ddaa09b413409d51f5806600dc25451f38c161ee28f8c02d074244ca8f7c3b1088547b61bc8dd284c31cd4130473b82fe12a22c3c2930e76161a85fc2dd217d47a630986930b35479e11d85c6a3cb0fdc1d651e38916102c28f50bf848242fa8eec40d088d476e2e6863ca3b31a5c7ad51cf814217a413051cb80ee01c416b51c98bd2171a8e3cce70336355a8e0c1851ba10e1e1c38416a37f33bc0cd8d5ea37b090c16d834f066d3f561a78fd4a3770c4c54e4d3786da092419a457b8cf615ea21ecd371b2205fc65b4429885210f42ee503d86da40f28d8c48b235b102428f51a7a31202c28ceca5b011209fa8c1c49f0a553a1607780b69d033a1419b457da3060d0c19f898e8af717d42bd8e810af93b6e0138edaa3370e1c1d6518786d6436a6becd7d030632828c1c8a7067a222a8c0c1711b0d459e8b38a6522fb0c3455a43c9809e0f24017517789f237b28b5c165029545a604b8089088d459e18a8313146d458e245851ea2bf012c02481bc871f0e3c24e514b96c62c4c2a18b4c9bdf37bc7a484f2a2930b848508338a28701dc09882fc9d0307b474051338afe44cc0fa510b8bde183c2068f7f08c63d4479284449e1b187478650ff84920dac19c50f5881a17bc7bf8f51088d43ce04480b4a1cf0b6c873810905f5439e16d90fd03ee01dc09882fa9f9b09047e650db84923b0286cc0c708d1435e083814a8ad7177c334856a9c4f00b41c68e26a17f07a40ec50bd8be242c61218278a15342848704f8b867a0b1411e8f8aa14f16947ba50a587e60f32850c025005205f27e2c0250482296a248cfc51d9d040e2488102a107088c8414fbd87b23ef208bc157022d3e7e0278f9e94770fac51d44898cd6122284fc0852301427603690f4a12f041c80650898cf643fa713c6131c4d15ce0258572a10b056c8b1400581ba0012840c15922cd029e06e80a689430864250507f81b2422283ac1671e5541c60ac90e6a0d3088c879475b82ca1d6a6c7c2351b1d2f1e11a8bc68adf0ff42b7445d87e6117223ac35108e9419e0b59196a0af04ac83a40e581ca466a810c1692139407e1fc9186a02308c48ee4fed8d2a406a7e1c21920d11a3e300868e9f6b17ac8854f9386a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e04306867d166a25f45b9836f246e149c5a5851109ee396a597c67712f22e04306864b155b0d643684a1d89160e5425449798cee2d842998b728f2b0d7c54d46ada40246f2338c6710f2a1ab2304c6a30ab2171c3e48fd88b8719ec9498aad0cf64a4c5bc85c3068e23e22e1c67d0cf64a4c33b864b0b864a543e686dd0c1a3bf44bc860906ba0dec50e836d038a149c8fb4609a52619ec5bc867d165e170c94a87c10f0e1834326835b1e06273c12191bd0be217740b7840322c62d622e1c67b25262de43308b7b0c121a341af867d0cf64a4c59786510f0e39dc3618ecf143a170c5ac91630a9a05bc87f8978a52b2de433086aea52719f433d929306262a0a889c64b20353ade81291131d6e47228d8c615222d3b368d88ecd0cd54a4e0c392950cf6192c94981870c1a14d41898efd12694a661fe85bca52f17bc92a52958cf64a541898ab0a52b14cc949c67b06262a5a948d1cb1e5d4a3e3258ef696f319ec33b8b7906262aba946c3f107a14a2e2938440a21f1a3488752898c7a19042f686d49e7f086479f49ef8e1e1cac4f75287810202fa942c26f0f554a0e134913ea50303a4282860f01a549fe7218d39094638e2938c35324e149f61ae89289d4f059c753527b8daa18ea93cc33f120549de206847d088149d616d8249230e0cdc04a817c94b702d4879824f066d1f5612180a906a617b43ea8a5b04fe188c8c4527386e63b02917c3c70d3147c62f790ff0cb63cc492a4f1b88fa183c78d4fe184923f828e7c56b0f2a3f6230bc611047e0b3430b827c8007455c0018054a2930d0c8e7439987ca0e622fac5f523e1427e1269148a13b036c84f4f5980ca42723dac5eb0f6915b6337856c8cd719ac7ac4e9f8bde48ba338c66f1d3d178e2f186709d473a8c03e804908d1437602290dca4e317ec73a526fa4b603a40de526d8c960bd2935c3fb090d49a67a887bf245d499e23e8462a4cb08d417b4e6f8a0239ba92cc1d504293abe7578fd889770e5425d524780e2121a757c5a51d5d3f9603a8fe49d17032c74544bb88de12ea7d9c0a119813abe7d98eae8f0b3f643c290a69f733ee4757508781fa421a8e4c697239148e61c283ae8f6f031c07c47b58c1648e22dfc7b70f6a1b6473b85bea027183c809515782b2455a919c67d098a13241d29232978f073c5e34fc583d23f1291dc3f7099948ce096807ca43b0e4c2664e238bf6388a8f3c4ed0d2e3ae2813c4090bd2409a8f1c501030d47261e584f28c2f467c15c45b58d2e185c2cd426d84c609b42ee459d830632b22ccc60b0b390f0e2da86970c160f0c2cc51c584860b5a643c40d190d407630e901c8f9f1f3c7ec4b778c162dda1e4c3c90b41442e1e28390a20f43bc0a84eb7828a3ada5bbc5eb16ed441674c82b6a1af0d4476085cf2051101620291c8a01308c41094fbb88fa442a793c0892389321e307847d243a3c942204b778b6618ea2e3c40b0b8d272e06581bc8d57175413e45bf8b7e1aaa4d0c5f104f9260e2a2895e91eb039c06748af873a3a1431f47af8d2a197a3c6c5ed22091e2627983f11f21199e11e82c52011181e73b87308bcb058486b4187830e28ba2e0c35f06c6277a248c36324b9061e0c38789093e0b661a88fba830f0b640c3834f145d061e16c835723ce061c36086d5093e1e24291849113961ebc47a449185b20b6c19d91e70f1a061c36086d5093e1e2429186810cce17947ac87c10f0e46c40b7924d21fe17044cb898306be181c24845c1867622ba16cc78d23ce127c3c48523030e1b0436a8c870d02199c72b85c124b2090c16c8f59248d17063c691e7093e1e2429181870d821b5464386810cce26841218fd5237a0b641ac816f1eb217043e9854d1d9e25d43039187143126863c4849f0a46061c36086d51cae220e79388828f1b479c24f87890a46061c36086d516aa1e3491d8e57069e23a44df87af8142333c8288df48f1b0d1c47441878f5e061c3c6835122cd1e368f3818716ae1ebc3338b771eb21f243e087350f0e46c4883816f06760d3c16d89cd11ee473c0b88a1b21fe25da0c3c7af030e0d4451741878f5e479c517834f030e0c4c4cb418786761e241a781870cce478c0b791b10f1a1f2c4d091fd86262a9a8f1c66706760b6c81e88af86262a9c4ef88af014209820c3c2db0cce2d544df88e91eb202843e582610e3a281c81e816f030d441e18a8a588f5f28bc8f187ae8f4f156c30182010f4d40ee2f686be8f5f441c51742d989161a9c3e387c10f5e1e1c16c903b2361441e24f87890a46479c333923f220e1b545bb8e570bca0d1435591fd1399220e4e583471105441e8f3923f05b6489424582db0cce0c4c55389df0bca1aac3e487c70f821e5c39a875d0f0e441c8d88aa102de19ec7d5833705f2265c11d81db068a0b1412f51e78f1248ca7d4c7690f2e15642f091e71f513eee33b85ed1f752cee24f85248aa3154459d51e38bda1e2424f86771f77149435f4a578a4a3eea39dc3950e75227644e8a57067e23d23c4c789145d3c9e1a2834311e91e261898788909708042c44789a4ca1a0454a88af0a9a24cc4258351230e277c1b186071d9e1f4c3c48f27132e0d0c3ec4f27848602a48de858d02de478c53c47d986c6181c76787d90dba3c9a425d265152a22bc425849f0daa149c55383470a92395c53c834f21e9) (ReplayFast.packedGroup 6 0x14bc29b8a7689f314bc29b8b0088a70a5c18985c3052e12ec0c3867108a61804330810509f22d6429885350c8e24aa27cc1050b860a5c25d81870ce2114c30084f9050624c429f8a99165e29da082d28f020919de20692668ce319c433b8a9d0cee041425d8297030e19c43258ef70a6a24ea338c1050c963bdc2e18297097613e40c386710d0e16947dc90a68ce30a5c25d81870cee19c433d89510a6a2c0233dc2970976061c33b853f0a6225aa338c2970976061c30084f9050619dc597897b0a6a2d72300c60106260a5a300c10509760a5c3258601223e061c335ca8d0a6229d2300c4bb052e24bc0c38535151913e627c8297020a192c189901b13b513e630084f88c8f24b444989368c030414325901b0b8612ec14b818708a6041430692370c021826189890e8c03193c325853f0a6a27c48d88a0a89f312ec08282970cee13e4501860d030e48dc48e8535141d171e2d2868e8aeb1a141dc86010b09155e7e3874d1e5112ee082867d0c9612ec30684f913f227ec29a8efd122512ee25d81050b8619ec33b867d0c961834293855711b23bf40e289571e6a0d84781834f1361155e30685df0ab23f643e485570aea447c91b88c50a86235a2bac8db0a6a219a2abc60d068e3bf40e2855706c205c49068d868aaf1cd43518f35069e37d4483823d058a45242e38dc3127e251c3168c8689f3444c08244bb8cfa19dc14b831315110416082867d09f2094c14b44a78d0a1f42252c3f3079d12262f88e2488a71a0c75744058bbe41cc7ec4105852e061c8f184530b86177c87b81050f921e5c33087c70eba1dd42b5856907261a843238687094e076c08d82f70676101433b86d5091213e453e8531153d1226326858d1d3e3de404580ae88a713e433b829706262ada20fc265227910162e185df020a13e4330867114e5041625d8b150aae198433e85c3052e13e436d897905ca0414129c313151504162ef86a30b5a16ac2d1855909160e5433584891d9a1f243e3873b0f2e1da43ae856d0d3615d420f8a1d094a47d408280e101060574304812310721c1481286f3105a028c229825308091b6e2d685a50b560b94570885710a62ccc304c3950916177c3358ecd0f921f1c39d87970ed21d7434d8575083e2874252810501c205747d044bb8b860a5c2d284f916be18242ab8979162a168c27c82970b8612ec8128489167d12ee3048b150aae25e427c84bb1605182627c867d1649155e2e18b150bbe0a5c2d285a309f219dc33e8609164a2d7c30590f70f961b6c36a85568d5b176c22046098cfa13e42d1860916723c6c596853115d518262e18b15052e169427c8b4f0c1e182c3088b111442177c7ec86090f8208f43c386ad13a52d3e14b85a3162a170c7ec87cb0db6155c59cc6770da9155e2f78639030e478c2368556962b0a5c33e84f90cee2ce40c385c30b4a2dfc2d18b65169e14c458a4b4fa04a14bc5a74a6b81d20a8491e44078346101a25dc2970b86177c7ec87c90ed212ec0c34a698a7e2c0a4bcc4f914d225e414b4a698e5e29ac534829706de24aa597c64f0c9646c2495c187062624aa535c297062629b2534c2970cfa0c4c5344979862629ca30ac615079647240d6846a8eef0c4c53544f9852e25e427c8541030d13e6597829716f60c4c498448989f20e543358777091116162d28584965f0a5c5bd8b2f0cee46ea5bdc97916f60a5a597c29712f22cbc5bdc533030d2cbe14b89790d02170c33e864f030e14f429c8313151a3abc53b8eb7153125e614b867d12f214cc5404979852e19f41898a7e8f2b16943cd44a9878a118a14bc4a9052e14e4299853d12f2170c7ec87c11cee19f43278b2f15fe2cf475b8b5b0f2a3baa597c4a9052e14cc2a08968852f25e433e8297166e170c2ef90f7052e2cbc57185ef0cfa12a433b8b7b07262d8c2988b1308fa10349454b7b852e198425489790f921e5c2e185df0ad2168c5978ae30cee1b5478d8b79962614c45b14b2f8cfa0a5c59b85c3095225e43308b5916c52ab65978a16929f423c421c24304f91f3e077908e8953170c4bc87cf16a625e442185c30bbe19ec33e86610c9a2ab44a7860f0a9a256c7ec87c10f0e12a44ad88731f761cec4a1494f8a9a15244a74b2f8d862a92556caa516a6210c33e864f06be15247758545160e2db475b8b4090870a5c5ba44a98be246f4754816f0806458a14bc4a9108625e414b860d0b86177c351867b0cfa193c326864b16462bfc87b911f0f9225a429d8b3d1fda2834597902f222e2b3c4e18b5b0be20d3c3018ea908063ea2421c29716a512a614b8b53052e1834325853f1dfa25a214bc2970c1a192c298854b1dfa25ca14bc84309520a5c33e89790b8619ec3308aad12e6256c5ac8b2f12852d667ec87c70eba1f243b4848b072a15d42aa84a4955b192c88f8843852e18343258efd129d12a614b84a9160e253c33987bd8a5e2bd2254c64b245a0db414b8973235e14bc4b142978cfa0a5c29a8b2a852f192c5568ef506da122c59a818b0cfa25e430685c30bbe19ec330864f0c9614d44218b07142e2a9459791171fb22b5c5b687c90f8e0e5476686030d2208043cb87690e7a1e7c3ae85690aea12a425281950b120a5c2d4815d0f792ab63068aac966b14d42a38b4092f319dc5b089790a6a2dca597d21b1f7525e6597867712f2)) (q (ReplayFast.packedGroup 6 0x203c100885515ae0dcc1848c0917c6058c79742858506157c142880f040221541468ad706e63024622912b05122ed2146c2830bb2196c19c8373051a0c245ef81a918090a362af8201058a274c8de830d14c50a162af8563050608546188c2d06e62cd419d83210abe158c141821517ea2e142ae8313061a0b1460181ab17620a1414689d5015246f452f8a6714a614742e24b3586f230ba599cbe1061230ba597ca8b18a12cae5be8ab50402288a592cb251819213e2ae8561109d2c96601858318292c561f283eb18d12c4660f8ebd18652c1e632856718412c0661284a317892bae56b90fe955b16bc19b4859955a217a407c82710b208044074ae1a2a2316a4abc95718292b5e0bc817b1da92ab61a387ea928f251c626491f93d20d7448f480d8bb2196c2b18561101a203c7698338954b0ffc54cc2370a092a2e2ae8563121d2a267628c1694eb448c1d74a559a322f5a527cb8f180a095c600406b8ac6158403592229443348c5e14a1d80ea01cc2824a178446089c60d4a0b8ebe0eea4fdc393099527e621883ae84c30d1413049c98abe158427083d0936330642b38c3292f71a7c62b491d897a24724bcc163038125ce2d185cb0ba249ea1a4c3491ec9255e8a38c0081930324233495198e2319420d8b9c928f2f242518c46927f30ac6298257174d24de61582eb17ad24b611887a49257194c32c865b0c9a06a40d28f9c894b157c2b084a4923b0fdc23848578cb6193417e855d0abe322c6158bd705d6215a489c55d0ac609a4487c23303ed241e613856718d523ce2eb86590aba172c2b0864d07ea0fdc22384c90765236e0878a4e91b31694645489390920002433c3fd0a09215e5328a5f0b4a298a429c5cf0baa18ea424c187165921161fd851a90730fec79c482d8cc6414a409cdaf1b86095c6554739830e0002399c7330e71200690a83328fa317245e547a79a22115c73447a380ca01a428c8695231a1cc23aec06500d21462309c6130d2647fa3a7c03d10011cee1f8881309c200ac1e64737868a179c1b1905524b91cc6025804f09e51b6e3e08e770d630d7c77546a38cae37ba34dc5551bad1a3e05880b70be2462233ec45520fd002e027800a8ce719cc4b4854116c519ce299853512fd19861a890da8beb19e42fa461587de0f4220ac415019211aa2e2c5590bbe3b7c7b945058abe15742de434d8b42166c1c590a4852b041432482f884bf08d40fb40bd85c2093419c40018002097c05e867321fd097e12f8a170d360d445b9866113921b6c781425f942e000405e8aa504be0dbc1a6833284bf2a9433e80bd05b60ccc5ba80010d1e19844e482c50db61d3c35140018d1e02f42e286151a6e19cc552830d14aa041417c864903b63fa419b85db0bb217542e786611392285c162823d21c225cc36d80010a0a08cc16b81f701ee3a445b985e704be1cc439b829508ce2c1a000c001201a3e52347c66113920d0c4794673869a2a9230acaa50cfa17144b980bd05b60d4481e8b73142e198481789c88b8b07144b986db0b8a1a3c52a835111e61b5480a817116a5171655280bd1fb60d3616d867c817b02f45a94291820a0bea05ec34d16ea19844e488f306860a44196832106de0db44b981c5142e301c1628dbb0f561e8c6518ce7014202f456b858d160d0a461a68b7505222dcc55286d30bda40a433e429191e60d345ba816f0d52185456b8ef50cc227242f383430d621a545a0848d154a1a4c5b686a90db619844e485430a3e2c1c2a385c512e619cc3c78a171efe1f24162820101721cf4148461588321b6c33089c911e643cc2948fb2869b1a9c33089c90a9a15242a28973160e2d04479834d0c2a1cec56b90f30a4a17a405084090cea124c4798845109205e40bd8ed50db619844e483430eba0cac1928cba8ebb2a9436d86611392197c34b8b6d0e9a285c1b58faf06a219f23a6c23d058a1e9a39dc845109205e40bd8ed5081a183c2c6847d049a392423146158a922c1c4798661139218541a1873a8c2b198487a434d8a9a25cc479854516821524583866113922dcc1a6861521ea1cee47986db0cc2272456b90f3242d18565b986db0cc214a4293840d092618545b685ff0d1243e4479905f13911b6e552835f16ea1b6c50b835d12e62d4c33089c90e76295416d9227207a05bc339cb730ce62d04246878f0f821e1c2a191ad160e3c3c56b473b954a0d744b9835f16ea1b6c50b873b0cc20b941ab86d321891cee36d8a17154a0d7c7848b748db70d6c55246a386d62ab234dca550d1f0c3455246858d761af433a85248cc32a94330867d861a295233dc34f05b63eaa338c089005d19867ea867b16ea0dbc4b982db069e489450b8aa50cc219c45a98ad7237a05bc59a8f170d2a1b4c5b98ecd165644943218b6d0ac6080410a8529187519ee42485f1069e21143388b53237a090c8ce81e90a921534583897302f205ec76a90128cc32d4c3068b750c1e1982338c34f1faa090c4798b530ce22dd41b781c50cf602a4603834716e519ee4b9858d0a962c1a338c67b16e602a4338467b9faa0d64338855f0aba2db47d38b688ce32d4c121858d0cc31524583464795f23d2a300c105007a00ec17e44bb820a0be2229c22d22850a5e0b791ac820b0a5c22984bb020a14bc0c34105852e12ec2298105030e0c4c29d89308b87) (ReplayFast.packedGroup 6 0x3c2d280a3068e2aba2b5c045183e45940e68fb083ff07fc1848be5020e15ac605474198de18cc31b869c8e57169463641ff83fe302a394c3d7162a0f7c38fc9c918c907fe2d581ff060a317c1848be50d4303cc8ad45ab8cb6193448982fb1d6107fe5e6815b22c208740ff8045183e073417582030e521ba4390874116220c6c14685e30dae16ac63645e38c6631ba18cc3d715321a72146c21d01ae0c6460f81cd05ce311c1468c0b0dd20a141018be5060a058c8ac8c5e85cf036c1bb8c0b176e0b1e42a8c5e851b1c7c16387410632307c02b821d18160a345db80d917360b9c89e80230ad60c6c17282eb226e2f322b5c309060a2f9462f816303520522173c25104de3f0c1738c54851b302c38f8319183e073406b85d90cb60124146825120d22f340b38a630ad307040d58338851b0124605871f058e1d0418c8c1f00ae08742ec865b0ad2317c182831b05d60a345e6456983560a9494842c7858e0c6618c8c4701b6037c1bc8bb71736315413a8f508633196c2ae85630c9a244c7ae8eb118aa2e6c17d837501b2302c62f8bb702ce06ac79742c7862a307c7e18251058e311c18c8c6701c22e6c24780dd176d123e043913c863318dc63740af810e02ba0edc09b03b60c640d28c0a86933e7c632431981f62fe407f8101179a2f9401d804b1f2d0a1610e83090405076e2e885d903b60afc4ec82ba83b72edc62f8171010203640c581db0df21cac009855f0ac60854619828517ca0c2c10e8202850b2edc62f817101f6026c025828517f23e5c07f803b17990a160258c5f0ca61744368806f15ae0d7c40241718abe158c141828f02e1076e2af8563017e46141418171842a30ca037c06f03b60a140b8835d061a24a20edc31900de0d64406828503b6176432d8331108e3da41ab431982e20d6c037428582e201bc1ad828500de0d64406891e850b01bc1ac85d10bb2157c1428e99056e0b3454542858cb6193417e806f06b217442ec8285009a276415d828d94c60ce2142c65b0c9a0bf403783590ba2176415b82bf00920c620edc1db06a20a140b8806f06b62162142c17100de196c142881b108e49f2142c30d02e1076e03783590bb23cb20b8c28d156e01bc1ac85d10bb2076c4ec817113d20afc41382cd133a2a2c1a283490aba2ac432d864d05f20a121a4ca8b0cb61934575865b0633298c7b0428d83b60a34319864d03b602a4545899d0aba2ac432d8c2b182e077451b8a3105f90a36146806f06ea2b84645428d8abe2acc2ae880f1561076e2af8ab30aba2ac403781db101e0ddc62841db80de0d642e885d905960adc4f481719046209c03783590bb2196c1b0833915ae24f2037c1db015215742b185cb02e2193435c834904be01bc2478c17133a174431f893f086a41420edc06f02e20a342478c170abe2acc41088250aba2ac42e8865b0b96193455b8a650bbe19a42d182cb18c630fc7b98c53044e1f243e387970eea15ac2b481db156a459c3418319062a1a8431f82fd21060f8c07a81670dc6070406d81ab177d15f60d581c0851b05c403785cb0c9a0cec35d828d156d123e0b88349153201e4544434982e201bc2af8ab30aba2ac446c8ab482e30d240b8834f22cd0d2603788270aba2ac42be8ab70692168c0b8833b1ee61f243cb856b03b6196c326899d0bc628dc17e85d90ba218cc1658791058a27a415c8a6321fe123c49e47918aba01bc558857d156e05c419d87911ee515f61a480a90aba158c12f806f133a05c435a8ab1184e07741a88a3682e30d24037855d1562196c2b1864d02e22adc054899d04be0be451b857d1ec905c62d1855d1562473c0ed863302e10d262af806f156615745588349101f169455a434980de0d2455b80a922a2196c3268c5b0afa0de459782f886931aa436a428d868e22e20b8c55d1562176432d85cb0c9a05c2142cf65146d05c613c82f9133a0d2451b406f901e05c44ec828d12260a140378857187e0c4c01d830914be288a575c2fd06ad01be407817113b20a3448982850cb6193454c806f187e0c4c8b3830914460bf452fcbf1108e425a4ecc55f0ac625ce1178210908f2bac02685d10bb20dac79d8aea901f211c36a4171851a0c34407834f13b225cc52f83210bb217447c6865b10362bac189865b0aba158c326890112fe27545b1848f02e20bf412f8bfe95d7196c5754973908e25ca40dc6011035123e179909716663d4452780e7091d2cce2e885d90abe158c15c821100e601dc0e08b2b97e6299e5ec818d175d29962e885cb0c75298e01d85630ac2023c084802e94bf17442ec82b7059631824ecc2850626288a42cc30d13b1211e1468351108d21560d581c4908f0c3440742cb8abe158c1188210851b0b2c186828d101f0c4c532428d8cb6176419b880f0abe193430082f905f62b5c74c828c901f012c0268b3285970b2c2bec80f015215f2407d21f24f2299a165c64d0cb60be42ae85630596019c0fb80a910b10b2e32d85d9066e196c30085d905960cc456b83728597196c300864d05f6042476a808f0abe0be474c85d10bb20ae415f8a8b05960dac84b848f0b8b211c601428da12e2cca142c2850abe0a0c1898b2a850b0a3414291bd22cd0a1614282830abe158c10a8c030a3b472c762428d8abe158c1418215051a30c41b981a518050a3614282830abe))) (q (q (ReplayFast.packedGroup 6 0xb1e238807902610a3648e86590ca6157c75c84e9021200fc2ae85cb0ac6158463f8c7509a62bcc4158ed522d20ebc03d83f9190a160c1088c3a840f06840e1420388aa115c63841ff8616201a0f2c049201d078e0b4919683bf041c76a41778aba157c45e41718972149a091c435073904767fb81ca800f001c63540cd815214a2004c3fb14c1001e0048007179a302c064c1670f0501fe0248a628077157c2b08614803f10d429240099816007c6338007179a194c2e885d70cb2157c2b08167038a072c0c5807501ce00245db846717f211541e7803b18ca13cc5f284d915dd007e6338007179a1554605801f18d100ee6338007179a00ec2e885d70096236c0d08bb708ce11544a64009800e2f34633803b02de007c634815f00121dec37a870b019a2f94025810701923b54043807f176e03740bb40cd82020a3409e40c982ce00ec02581071f2e00f60d391a8803f175c2e584b921d2149c2928023015211147fb8e9a8013319c0038bcd07ce004c1468009020e2f92009c50723c6142a004c007179a00ec2e885d70abe1584268828d09a62f94632804b0bca0f540648ed4800f302c0098c47003e001c5cd80ed0026311c0ad855f0ac607140c581a5035206ac5fc8be5176e03fc146813d0e22072c37d80770422427461940078012001c0bf8bf9181600f4051c1a5038900f60098c47003f0ddc62f401382b6157c2b18c0b040625cc61940098236089c1118c470b56307a003c00918ce056c0038be501fa007c5cd803d02461c14009872303c900f62ae856305ca0bac1748c1f18aa09d40fd401f800e2f9407e800918ce056c08d85d10b960384009812305ca0bac60f85ab1d1a18f2009c0fd0086319c0ad80330abe158437f87050e163c841eb869d07b631941e884d1027e0c241658c32800f0024633815b023600cc32d855f0c9a012c00f81710e861c140668007176e01043708721007a307c17e82eb210a048c5fc80fb0026077c0f1806d1736095c62388a103fe0c6c2f1872a80db158c2b080390ce100f60048c67019a00cc00f815b000e2edc02086e10dde05c4382804b023617442ae85cb0ac6158401e85ab00da0b9409180fb001a03fc0178bf901122e6c051825104be18f2036c11b0b56311c020815b006615742b1830103f630cc1288cf4800f002463380cd02e21c1400f804b02b600cc2ae856300da311c0038c1f007a236c5fc80ff02460b9417483011d1a07ec62a8c3318da094413a820717361bbc08e400782e21c140368c470012319c066801f0096056c01982eb210a048c5fc80070026236c37080390e422e6c12b81de80db012c0ad811b0b56307c175908502462fe407d806d11b503360ad80d701c603740708c47176e2e6c6058203010e069c61982a1019905c60048c670e4605c40f2c0e301ba123c6238bb71866076e11782a10f4905c6019800918ce007c0ad8f21008a30cc2ae81710602307c17587e082e3046c32d855f0c9a3a6417e401f87ae0f9c1ed871f18d100260ad811b0066196c32686e902e22fe407f800905ca0bf409185ab0e0a311c00f8bb70082036c7908c0b01ea072c0b581630691007e08d865b0c9a002417e85ab188e0ddc1638c0a8013302c0ad800904062764619400983b6307c0b88bf901fe056c00f81230e0a1bcc62380091736095c08e400980120e7421a8c6a8013311c0ed8c1f02e22fe407f815b003e048c38287230e021ba42af825103ca3f0c8348c330012228417382cb18d90b9e0ad80330b4e0b9c37041db82e22fe407f815b003e048c38286f3023615742b185ab03f6311c128811d173609d41bc8c54823b020c06f80a2803f05c45fc86e902b6046c01986530cb2196c2ae855f0ac6158432682eb05d2307c62a803d0b5607e4746801f03f60c0413a8c4700f631b41288c331736037c022811d0de21b9485a872918ca45347ce41718aba158c60580f502e20b941758c1f03f201dc0e541718236196c326817105fa15ac0ed81ff1129076e60f8b9b0bb2172c623827b04ae21e20b8cc0b0ad62e6c3a086e902b600cc2ae855f0ac605c474681fb060231b41288c332136011437088a10b4e227a0b8cc0b0ad62e6c3a0815b0f222edc3ba81a518be05c40ed47758f222edc32d811b0c9a0bec605879717ca066c82683070ee91e5e07a89788f23196c08d864d05f600f40ad804911b62f941469087033a1dd61908c5e8e83056c06f80d9188e2edc10181a318660a8489546e98456089c6368635188d15ae3c08c6a80db01b40d6814889430a948bc448f98ce15742b180e301ba03846238bb7173602bc7ae848f18aa307c12884a086930f5c329865b0abe193463483dd1d4a0d22146c4d10abe158426a84d918d24a346324207808a087c37041db976e062c0ed9287215a048a0ffcbcd13b230cc32d855f0c9a07fc2d58201183e0bf417588a0840707fc079820306122f940b1828d0381080e10385e318da1a7c101428d8352069c62f8171176d081e1038ec5183e196c3268167179a0bf41758a34840f0874022855d0ac63d747588b9b05ca0c6c3a18c6f006218cc31b8c670d3a038479041ff98de07fc0af8c0b04073f2c63441ff8c6631b414681ff0e820874022855d0ac615ac4898a8b1eba3ac462a825101522e6c17280310dc21b5c79086ef0dd21d0c10182070636) (ReplayFast.packedGroup 6 0x97c527406b800e1bd4101806a8deb001c4278c888de3175c2e5912c8dd3158c2b08049010e00bc32c865b034e068c08c420387f2080a1a4c0e70ca619642af87bf09da069c4bc42038ba2172c374406b8ba2172c31c4059800e0164035800704062cc42384203800e0d2410146ed8b96174431c86e9953218fa34ec6530cb2196c326806301da3e72101c55f089a3ae41014349800e032442780f50691123e0aa9086869319643268f8109910b2e226853d15f50316226853d0ef1030e22b8b9c80d7157c2268eb908ae303202cc06b000e01640618c0d018a157c75c80b9058f17442eb8466851b10ec60940c58aba158460683ed075e106479286590c9a213c1a48b8f20fe066c0c58bd91392425c26440c3800e15742b080c307ea213c07a8349075e10640628b9d0dea41fa062c55d0ac20fd41d7855f08fa3ae2061c0b9000e17442eb855f0d3a175c2e880b908ca157400380c307f2157c2de80b90ba2176411b8231189230d415c82891121030e05c85d10bae1ba42328c770aba157c062405980d602e400385d10bae15742af83b7051a123c02c80c308ca31f4062c8cf05962332061c6590aba158432683f5109e03d423883af0832030c83f818b018a48a426440c582ce030c2ae856107ea0ebc20c907f03163caa061c349109e2e8a02cc3b700b2036406d82c7069218d45ca40598aba15841fc83af08320edc06186f10df20164163884f01ea0d2431a8b950dda031437ac18b0e451bb61418289125a2e4a163c55d0ac20fe41d780b90ba2175c16340c38aba15841fc83af08320edc05c85d10bae030c0c5907f0dda0b1e2328b9f087604bc3f1876f046e08c41638c4b051230da376c3490c622e9a061c3b701721bb437a80c301020b1c42780f50e45030e05c83b70dea1bb42ae856107f20ebc20c855f01861bdc37780a5058e03d40e480770b791c8e09781c2858f15742b083f9075e17442eb85d908ca2e7c21d87e3025e2244163876e8deb0fe454c46ed87f20a0c49686ed186e0a2454c8c4a8ddb0a0c49683490c6a1bb40188b9305122e52376c6f501ea0a0c4968041185a089c376922918711bd607a8041051218d410e86ed24523132376c3dd1229123e2ae8561181e0fd41a483af171e1064018808101b2029437886ed0dea030c141848f125a300c14486351809123e0208c1507be123c608891d1786056c11586e4891f010451d428d876e01ac05c85d10bae11b4232828d000e304c1db855d0ac2233424785a307f2379420288d2891f157c46785d10b962c944ec863c851b001c14680ed091e04bc0e544ef88762cc41d7428d800e01ac2eb83b70ba202e4236846509de0a3468686530cb213a42b585a7118d19c62608f40851b175c2e58447051a19c2277c5d7076e174405c846d08ca001c3f1803f0b963e5c2778723088e19c2391c007076e175c2e880b908da11943f1803f1f2e13bc32986591a1a1c8c5fd84e91192231c0ca854510ca01bc49586d08e47001c68683b70ca6196427484d3118d13be1db86530cb215742b0891d020e13bc463871f098211c41d988c511963c1c20c84f7031641fc5d0471f98fe135c5f646718cb215742b0864d0766178e1d783f709910b2e2d288d0858f08c415c406b800e0b1c0358bf30596304c1a485d10aba15846868b1f08760b9c5e183af030201d460380b704de1ee2165c041017217442eb855d0ac22e3c0188a2101b224746098c11109e1c7c2608de1181e119460683b323aa114420c8c1502be1a7c165406b858e001c2f1867100d61304238807513ad01ae00380b90bae176404c803f0ca6196432d864d0e4604647ce806b0e5301940e54723817200fc02586710e46176432d904f12560ce2391c71f1a1a194c32c84e88e3f213c374c5d10bae157c34ec4671d7119c609790c70bae15742e58561075e111c07a8f810cb211c432684c90b96175c2ae8561075e0324223412f807e19642ae856100f201dc032807102d611c409783ae8bc70b1c00380ed0aba15842f1843b21760eba2f1c0ed1f0203b42f181cb007e196403c807700ca11c4097d2330cb219341d284c902ce464409745e38cb203b42ae85610c9a0ecc1d780b70162132403c8023237a04ba247c0ed0876033405b43498aba15841fa89f8858f02e400385d10bae157c163848f0bc602240eb84671d72080c32985e300da19642af80070ba2175c05c808903ae119c75c84f3069200fc3388c7509b22fb2338c5d10bae02e4233882b17da066c56b89488bc7001c2eb86590aba172c2b0864d0bc623cc23883af09921d9c223466980de194c32c855f1d7213cc57c861595da1de22f1c0b9000e17442eb855f109e119c75c82030b53001c686855f1d72196432984e90ad6169c2ae8af115e62bbc17480071a1a1964329855f1d7213a42ae8af1109e15842d483f91bca2bdc202c669080916a663e85551901169e2d384d309aa2f9a2d3cc7309b22faa2b5c1632061123e05c80070ca617442eb86590abe0c042338c0f1d7211546068c131a1a30448ae84e909a62bba1a4c55d0ac2022421d8ed9239901b6025810f00d90c064278c1285d3169457a42e78cb215742b0864d07f229d48ea42cb8aba157c5878b0d0b521dc2163c00702120b1c2608c1301920a362eb8109058e130405c85d10abe119c75c82030519)) (q (ReplayFast.packedGroup 6 0x14a2057cc4f01b62ef204fc057013e001c1c985d70b9611048cf8c7b01ba2ef204fc0af00fe035c00383930cb2193404f8f810995027e03f80d70396027c02b807f007203140e288472395027e02b809f1ea203160548526815f031403f409f8f262ecc06e8c4a80ff015c2ec865b00fe027c03f80af17e6015c00383930aba158c0378baf14ce036c6028f5d0c6a255c4ec81b70b8a24d203fc05700fe0724607407f80ae035c06e80e3175e3014037807f09420cc20e4c781182502be02b802300ba304a04fcc0f01ba038c5d78c05015e0cda037c0390ac615840f2405780ae037c10181c91d4a00ec2398c4917be037c62684d7000e0dfc06c8bb3180a035c32985d1013e01fc0b38bf7038604040c581ab00de0eca04fc0df01b22ecc60280d7000e0e4c32c864d09962f244a388d702fe027c5fb916f034611347c344738392080c23986351d4a00ec31b8c830b4e2a42239c9d90c6e2fc41848c3e85d70bac00383930aba0c2461a8c3d1362135c34f8b4688d7001c2ae8b010946478c5ea8bc10ace2d1a175c30918710ba632c800707261934265855d0abe0bac58082e920da11ac64042eb8cb6193417e855d0abe2a0c5428a2908e620d2174c0070946478c5e08a908393080c02b80df01b2038406b80070726196432d864d181e2fa45dd8c4b18f2076c61b83090392059c2658bd10b560bf42518c2305d628a20e4c5d90cb60ba40e4420380ae080c0708c0f01be3f2c625446b8ace2aaa101c0d71f02015c06f8c05018718dc60b40578186015c5ce8b8b171e194c32c820309da11ac5c380db1f962e52235cb8f0bb2196c174c1ab03460ce2101c6530ba2175c32d855f0ac2193401d83d51f3e2e7c2338f0d00f60fc40d587a517422e645c984d50aaa0c2c54740c582ce035c0e540c380ae2e745c780d70ca61964061922909d9030e329865b0abe19347838f9e80af2e2c00386530cb20edc1bf8203171203f426c84f30186031402b8b870336115c1d9405789b2001c1bf8b8f00ae016c06b912b1f0e11341d983bb033a1d445cc8715056204fc1848b92818b030c26c800706fe2e340c883b312be14c44ae40c389b2001c1bf83b7171e194c2e8818b0766030c5c381ab00df1b44062806e84072e2c26c800706fe2e2c1018b9f01ba2e1c03f8b8d0202113c0c883b28407080c5c380db172a18d45d28b87076e194c2e885d70cb215742af845709e611ac57882e915e5080e5c78167000e0dfc1db8b8b01ae194c2e8865900fe2e3408084ef076613cc06281c3040601ba277c07f03222e321d9c05700b60eca239c00707262c1c2c189b087670ecc09e447186fe0eea202c72d02750ece388876307750ebe1ef8f2086933a0c3e1430181d21282173c631191105de0bb88c083bf012c0ef42bb80ee1412156c3e708e63cf4283412f80ce141207dc2170f4a165a035cb290b4a2c9a01fc187147d001e00380fb007e01ac097828d81ce072a035c0fb007e01ac00386530ba215742b08b311bca1b540e2820383561b4202cc5d90aba172c2b181f903f63fd4374827c807f001c02c80fb040600fc5de855d0ac213bc02c800701f62ef44278bbb05762ea42e885d70abe2e1c0bf8bad08ce16a475c844f177100fe5de884f1a1a0aec5d4803f0cb215742b0864d166211c41d7849f22460a345da81c503160b9c0b18bab060e0ab2173c5d10b96072c079863c8577059c5de84c1039601d4238420381f6001c2ae856107f247541d7820309821bc44eb42318202455a101c00700b201ac07d820304620fe43198bb30aba15848ea85a3007e174432c85d90c9a0b9c2648de5051a2ed415d892d17620a1c18289e7080a2782146c1c503520694495869d0e5108c66868bbc8407001c1fc855d0ac20ebc07d803f0bae172c073820304620a34686816b088e1ba40e4428d800e03ec10186530ba2175c1808ff50356069c368834905190c0600383f90a090a3623186688463039c2ec865b02ce01fc2b442038c6201aa07dc06b00b2001c5d7828d0c660c040038059175e0ecc14683f90a0a30141138c0f01c62f0c0ad80330ac215748ea849f07f20ebc024803f0bae172c2b18231046a300c60086e7008a080c6088d0d088e021c01780fb024e1c143838f2121063ab418489c917b1080e0228c0501c62f0c01984f507ce0b9c1018f3e876715842ae828d0e824752146c3010e460a34607855d0ac20ecc0708b8f163e304a1d9c72b1802076c60181cd01d20a3448e8c11182a303c1f48225006a012401f85630ac20ecc5c78087005e03ec0838bd902b20c2486e43b39806011460a8c0f07d2300411280350aba15843ba86e30e4e0ecc04d8c03182a08942eb855d0b96111c2608f2513d62c948458bd88eeb24743a1c15f18210ece1d987418982304a146cc15181e0fa45e1828d171e0384391815b0e5630040ed8c03039a011460a8225006a00fc2ae85610dc21bbc380874317e6475c3a090928e87076c60180e90092158c2b0808f11b600bc5ec80fb21ba0c2c2508c088e83127c20c83b2866319642ec865b02324a14198428d851a467a395cc13182a08ac1808c0f07d215742b185611a1a30440af87230b563d744898a8b098201fc5c78c0704a20ecc7928bf301c210646068183008e1eea391c5d10b9618f237ac2f31d19080e2ae856304a2) (q (ReplayFast.packedGroup 6 0x88c1138dfc89431284658883488e711cc65c4a4f8a66237a525c39f005d291e42c8444948b216476848cda23e18643298ee28f131e2446646018cb6180251fc4930a1a132a41cc109208d142e024883883eb07440fa43f982020f9c11891e30a150a8e07883f5236d09b60e782a3009a0fe42bb8e7f04da21648c5451382d6144a51bc1051fc528d66758db3051236fa510c15b1a3527be36089b313de26fa503c8e113ff151447449bd93fe151450349b3937a14cc29c89b2937b271429789bc92274364489497782fe34a24aec0e900f915464ae855112ee2d142a38b5693f33ccc29249ef8a8a26d24c1c9830a6614e45224983949a1514523496794b2294c2978a4a8aa3260c2a88966930715344c149e786ce223a4b6c25b12cb159c4cc495d92ba150429d8535167d25764ae896d0a5e25924aec5390a6625724d4c037006a00c4657494b9dd2083230acaf90c29191e299854913510b2e16585330a82252a30ac6150c8e2d5a4f0c2af1f1e17724e7c10505b60d4474049c985ba07da4ccc9cf06262662425c65f098a0e4c0034799820a01dc8c782908ed70b8c0bc83328adb180c425448b821205f220ec53512890e562458409072a15b44e487990aaa1dac20e49c9872a3d7c2b642059dc2083200ac015040926c673f89731d3125e611a82fc92e716cc8ef4241a47613220f5c24103d50ec61fc83890761256e25d82dd0419099e07882670033462400c450b82b2142c7aa8594880b0cdc870865b05c623ca007c101031a05d2006c21b13de1be405f800d001e10124acc169097a46d24abc233097516c61f7845f0b61255611691f8929b182c780494989023d0a2c8c5911d31251e1d1812b005d24d62078390925b00ac016839110ae04c2495c031006e331434f8cc283c3084c10a807b005a0f3a0efc1e103bd20e60f08838908f0784423491f83c22b5a48ec1e112551ba60f086e880170784005491583c247c2489c1e11d4523ce0f0901291b7078489a43c983c20f222bdc1e10af515ce0f085728e9307843a4475383c21d4a46cc1e11fa5235e0f08fd0919f07847f948cd83c241aa463c1e11f311b1e0f086c6918b07847cd48bf83c23e5a45ec1e11dad22460f08f4490cb0784777485983c23b7242bc1e11dfd21560f08ed4909f0784749402f83c200ba03ec1e100f920d665f82571bfd20ae3069220904f196490e8006904b05140de48238cb2195432791068aff297435d413b82ae04ea112c3e70afd014e11280528d47197435145758cca15d230bc5f10c2d114e0828452840f058c10342cb8d820b2a1a6c5d306991dd607f87748e4703ac391447187b211c22c2c1050b09208624c910a903b0364943481b820a3fa240bc1051fb90bfe08282fe9023068c895480f820a439a3b9c0ed0ee5040e3538102901b47dc6e14807806e3ef2402c10521f91f8e0f083ff046e3d123f0c2f325051f1e0d090968f77041485b47b98336055407e84d900222f3a2bfc5550afd1e966ee819f19e51d061a387408f2735e40c68d168f231a5c8ff478185123452232c5c90b9a11923bcc41b1bbd159678d8f79046e11f4307840d08c615941f985048eeb060445f45b786ae0c9417ec10505f915e62bc91e3000213dc4b1457992b2255427e895a819f16dc7b740919f1e034c0678487012218442bc407f889a0b2c57d853112d901660b4805900fd1d061a0834510f1004637d8763018200441dd472d81fa4202395c1cd1d7a169410244c78062036436b41d783ae0174263472388be033a38fc4bd02d24942383cebb22511bc61ce80b104e6462230ec2db22491056065861d06d63eda1e5c1e10c3a1a5c1e585a11d1610541058eef1f32051c27944af82d212bc03f46e785160a24708469d9a0233e41438d088cd3125c0be460183c23cc478a45c586ee37722d4c0eb215d165e1f183968b2b056409e458586a23a1a2bfc15d09aa066c0098f550f4115a667882891b71147e2ed844489df123428f44a19c5a32e412d8dfc88e705fc6c942fb829a06f20f0c1e105f511ae0218fa4876717ac2bf43999a5a32a40bf8d848663064466b42fb85f6205c186881c85f70c4c18a881085d7192c32a84cc85d3197426542bb9b0241146ac420f9a5e482c6c342038cc644720f2c6650b09078616d860080a7159c029839883b70fb491c40cd81a2009c01280910126165410783ce818b03ac1f7845f200a0f3a04fc0310082454a03fd05b020a463a02cc4af097e197a02bc2651f9d00e602b803917b2035c0e580790575015e01c805701ae001c1c985d70aba172c2b18bef00b22fa406e80e317562f7c043919f1ea2076c7ae844117ba2f6c0f0849f0189016601c8bd900ae016421a80cd20a101665f6803980fe035c7c08057013e00e41ce843501ae3a6c011807f000e0e4c32c855d0ac619342628ea521be00ec0e5807900ee07dc78e850505d60ba201cc07f01ae3e040f2809f00fe015c00383930cb2196c2ae85630c9a1314752803b040631fc63a871f00723d7431a82f9190a2b0c2358b1a807301fc0f28203013e015c05785cb0bb209e401c865b0c9a032417d80588407027c752803b03ca001c1c9864d0cb2131403f805704de313c63f8c7501b61c7c5de919f0832080c25180c917a5080e0038b19162e14c48b741e58152027c02b81c9886a) (ReplayFast.packedGroup 6 0xffc1fd864097970fdc5e54a2786260c545134c218bde3082619c35f13bd30c6024804f08d10c8e17082e3064623ca16ac2cf05a201f2169c2d305aa01f25fccbf91b7930be30791db08c530b60de8321036d309e211863e984b17bc9304c23929217347bb4c21889618fa153c2a7088d307e2948df4878b0f140174c1b88220342153c40f23dd0a6e14d82a70bb930660ca8ce8981b012c0a381b3117d27ce4fb89f288e7384c143828b19f5064e2398d38831f303460c818f0326337260ccce303323542606cd0b1ae206346cd4bdb8002061c55f48e999ae0a246a940118f420044388486b95f621aa465c0ed245114fe29f88cb0a9623a229fc5350a7e232257dc95311ee153447449538a6a1504478491d96ea016203fc07f15f60b2c4a94683835624720f2c68303c92dd63288b749293183c4a44b1781e64432263c041098d086610c908a929b055487248db81da2f6a43bc155162d20860b38e9c8e57157c4a646778c1e19da257c655095d1b1e209882086570cac363400382b2000a10fc21f0e551d361ad874c90db1a5c46d43c98d2e0f22435c86b10ee14cc4364a6995f60b2c5344c0b9a8636740bf8cc69813218422a8be2980738c41838d6a8b8b17146e341e18b2607825ffc4e303792fee90c8caa864b0c9448f865e97f3329412b8dac93ef27dc29e853313e127de508853113ed2fde5fb8bf911aa14cc4644bf98a6214f44784bf791ee232c2a488e8801f02140074bf5860e0c146b24bf186a60e02379c0e10de52fbe2ed81d910c92dd632d8b7497db39741bb8e4497d727bc4d989cc97d3089c1118daa97cf41f4181919f1ea2103480e454fa296153c2a4854515e9153e57f854f16792b1e56d8acb0a8a2b1a57cc75b036d281e50388f715f2239a503ca0715f2293a5f2c649042a0b7425d47798ef232aa5f1ccd3191e05fc6704be19b0e06446af4bdf9b1206446b04bdba29e437a599c1a51295297617585108f4f29743d3400d966600325e4c0dd01c6340a006cbc900192f564f087b297a3378c22b8cee979f43c40db4bcd9b52352c0bf8cce96f7360c5bd8d2a97970fec2214bc99aee0c2470b45e38bc60baa5e2ce2709392f06170802e977f07541064ba782fe060465f4b6d8ca6438c5b6400d9c7e385c6bb8d1101b6055c0064b339a2236840c68d768f271e4c6d447c59b52060c66742a5854a1f124a5cb331b8d21d68158528897f12fc5ba486984de3a12373c2b112951a76373869d174e38ba430cd45199205fc6cf4203840621842f38874840721cc4368869040621d2266c323049e09342664bbb888a14a25dccdbb194206146924bb78c920bf25cec1571739147e2e7851e8133104404c4a5b85b6296a5dace991cf20bf25d9c24f01a12ec62e585d708812ebe1bb8dba975b172c2eb84489393272414848898e82222419e88a4949721645258b64951344e43b58a889757093c01749c993920bda5d4c3771c512e9e1478e069713042c5c44aef8cb62bba5d0c74905212e7e651837919412e76184800c973705a484a4b1b80862c6a5ccc2dd05f92a0e02380431ab529d653a8a831936347a5bac05905de2dd25cacdd11956060c6c34b939abe376c0c78d868dcf1b9c34e4b8d845e39e213fc5cb0bb209fa5c5cca70306360a139c26504e617725c4c36f02f92e1e2e68ffa8d5717243554b859a5e47046554b8186de06f25bfc3f107a52dee0bf8ca696eb05a47d6461b8e5e186c8824b73861a29ea5b6c42905d52da68d081bc96cb00bc42b83908bef05948d041d38bee074c5b24b1b808e2c6a5b1c21704262ad23eec2270fb92d7e02280431aa52d165a280e301be329a01ac033006a00c464a497188d20fc45af4277800e09dc5ca8c4318a225b460d4933945e0002413c64d104d2466000891912ea24cc3c289708d5b173c3564b5980862d625afc61914cf119c234841307a10aee15d8a6719be06646a64b39860a354a597cb3901c62cba142cb6305091f763ee8b5e96cb158c32f47dd842e1f7455a4b6387c20fa471b4b5f844608ac6fd4b5d83b60e148244a338b0628ca5acc045008233625abc22304563802382c04d045e01f2379c7050de6475a4aec04912b92d4e026807c850b38f41f28e32839b07341424b4f86120c6a5a3c23305ed2d1665080e11b7d2d065a080e101ba32325a0cca701b233aa59fc1e705f9133642b84cd0232292a1b8c37103792ce67a98e3519fd2cd611982fc833733940cd8d549443055c5104b3386f23752597c0db19d52c9e218901e963f1a5c74c4b11809a2c4258dc04119b5259612b8964962f03f409f4b15871a1332588c749005e073c17f4b0d8ac6172c32d8b079a6a0bf21d7c047075d2c062f7927695f314e429788f0930710648eb49679306259a57bc5190a36134424f8af38f42412c140431187e20c42578c1650a3129a629a8a6895df176419b4aed8b96175c22246fd88a2001437e847095d706cc84b4ae1835e425a56bcdcf1952060c6c24ab7820a0bc432f4ab5843a08ac1138e08956313944114aaf8456483a555c22f04192a26800802e8d470b8c3514a8590e602844854a838302060c6494a759eda349a533c2bb0326063c66b400d851200323dcc4570f71298e1578fd68663298c0ca833094c7337c0cd8d4c94bf0f6c22787b894bb11542278d0e906b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201ac311006a0c8c1a88380864700d4188868b0c2a497c7bf84131faa06c48de403586221a2c01a8351230e0e1c4f78ac7137a0c8c8a4438786a217b416d80a9048646f4427817903d218541c388f2806b00d41888529078e0b6c3458883082643fc0b78f4713de2b1c82e87cb0e3a071a209cf4713de1cdc4de43c79faa46f41a781a506790e1e418854510750e0639c851516590c461888966865f03743b6906e8647181c2484311862a0002175ce5509aa35ba15bd1490e66199a0f5c5ef1efe49a433b41b58ca6212a01ac035016f48c40004035806a02dc0c4c36f0da63c1205bc035057a433c864818906de07ac30680b72426173c124824f04ca034461d8af1036907ae01a836f031202f415e875d2192090c82c83390cae196c1718b750c1a2914294868f041d02de28890b30372192c32a81650622451428c86770a520902046c0b71d360e7487184290bde02342204189806a0dbc3ae90cf0bee144415e90c91dea07ac0c48c5113960b5c4064189a192433c3ae82bd0a2200d42fb816f06de3bd40f5860d0d9e0004397817b02f2247c27a925b1e1209241ab81890176490c15b8b0916de15d45b540bb805a17ac0f685dd0176105a15bc66324ae1f243cf8313154229e42e38aa283132dfc4418a4b042214a415b862d0bba0e1c175811b064606245a1432383120cbc5aa4189a07e1f2c38e83130312265c0508a6e83d7195432b864b06de1cbc3068179123e17c41218fd51d5244c41c0832324b6084c46688650826312c0f585e287032db4847432f8a862c22191c5f1059a08fc30d827a816323844ff88f6806b281c28882bd219200d4191832f0bda1aec0588e74865f0c8c01a90c907010c8e01a82bd0eba433c86483c7065e17b430a835305ae211c19190fe865f144419782bd0eba433c434826f122a0b5a1e3c035219210542f68353078e18543078c3b0a3205940b48d7b179e18fc0dc831f22ea06da1e3c5ed0a220af43ae83c6882b00d428890c9065e1b5460b85c5063e0c746fa84b7095614a421f865f188e182c34c43c7816e3a6c7e78521004a008c4ac882711e618521c0c6d5113a3752197c6d51a6212e46fa420b8cc6446481f40358a22000401a820b0bda39d425c881b145d099612491c48417082c86486d5194e1d7448f82bd211e0e04132858d0c29082e0bd81790eba247c01a85112192082c0fa86750bda39d425a84b9177218543078ecb18760cbc196827d17d60b144de432fa27200bc4798ca1078e0cbc34c8f9e8417144415e90c9211e14540fac6d5129500d628882bd0eba433c8648cb10cea17b448f817906a60d44193832117e244c422d82d70f521ae430a86370c6611344798415019607d45a08de71be6082c01a83e90bee2c545108b1b16ae11e23d4c5ed0eba247c86782bd06a60b5c19381790a2219d425590190c2a23cc20a820b0d31116e6588321064e1d7448f90c9101a17b428882bd0a421ad461a851902ca1ea4307863f0bba116c61647a9a4d61ea492d4cb1a1921b5419085c5250a329e30a8c4b1be932962118c4292b3078c4ac8169194e1102058c6750972148435a8a75233e02c40b281b6913b22748de888297972f2c0b48518979f083c35a8a7495f30d4c82c40b18a4202c405b919f004602a457c8bce92ef36044bb8ca4995f12e472b4b6996d206ea654c24d05c207625d7c65d175d329e8e88c7c973b036c5ce4ca38b9a174c31c4ca190ca2d9235dc6750d752c5694687bf1629326e26a84d31ab52b165628d81033a353264acd5506ee3562572cae50a022bd2649c21d044e382a648c0d919e5323e082910693f7193432c89fb000d2bb6003839315d9323618a830d12712ebe46c83389097193432d865910952ba657484fd15c92af632d8a8b05fd1c6e38d8abd0a022b222ddcbaf1be116e62dd85b900f9322e0e8890e990f0fd47e44c8187ea466a041c083010a324214ecf8f0c5e189414e4c7d8b9a174c31e4c739d8e3acc7474c718b9e175431e4baf8aaa37aa562c191032e356238dc4fd09ee2b121bac375175e3722007c00f0e3645fa637c307027526f64de8a1a965b2c64596854516411bc628084f711c510de07b86f0873b03c421b839c98d331a46e08ced1aba2e746da46f18de209cc21bcfcf086d31ae6c38ded1abe31ac6f18ddf020211c4869859483eb44fc0fa8e2a98d3370406d8cec9367055c6ae489387ea0fbc1c846bd8b9e0ae219ec33d0c9a172c35f8870867b0cf463486bc8d171a2c3468a8e8d7b224c39c8b210a8a2c6219ec8710bda1af451b8dd118ce188431b8c6f13660cf44b34c6f848642f4133827c98db0d0c5f54c6b9abe378c26b8dec98d33c8c4384c679bda15546f34c65890a120c03e4c6380f2491a1bac37506f236f2630c1e9097521c636a8df490df21bc43985a510e1317e075926a988718846214c578be23bca62acd8f05f9314e7a880b5073a02342334c518a52312c7a88f7e989b03ac211929701a12cfe16e8b3e9897149c29484b51d3d0a961528f4f0c7d25264328948989302ac5254c47886e18fa622cd3f1b3205fc66046ad99aa0a2469944498bde176c12786ad0892121474d4bab823202f45d58338812303ac04840b38166310e31585dc987f361c0ca8cee98770ffc1fd863c987333741448d66986f370c06f8caa986b) (ReplayFast.packedGroup 6 0x196c17e8653182e1ad436a8ef50c620c8435c901b06060b1c51448418bb2172c13d85d10ca61b2449b893f108122364fd80070726295434547858aba157c45288a3113e228444a8785059a223212dcc2904b62e92586c26f0bf9285e00383930cb60d5c59a8b0c93b31d9c31e47558cb615742b1829103f51bd60e4863c8a0b2cc404e85048a57069c84b447b8ba218f2176cb6b00722bb45b78007006e14ac24f86f50c66276402282ed00c21d546078b8f083611ea45fc55d0abe22fc19881b70256294443746f596de17442e5863d0cb2194c2768b6b0072001c01b855f0ac21bd48e98a17163a169c02a8c108ddb01e43764b2b8ba2172c31f4567800e30742b38c5a85db08ac10e8c3c84b331745eb82ed1855052e0c5814b1655095612a82591721257e13f80070aba257a4b2c0070aba2e5c60e896518b52dce60280df171d2dbe00383e107c631e25b6c4ef038909d613a825e92db08d425d495f9802301c5c7896d1829077e329865912be077c2f2808709d20b1c252495fa2ba194c2e885d70cb2157c2b084ed23a6118c2d3907d0662257a341c6830da11c86251812680a71c84375805296d730440ac8bd8808b01140218bdc96af301c5f9818117852ce627781c0965b07a413188f280d700040c3806a81df03bc02b868e90e304144384b218bda4442540c001030e2a02438d03b10e1084603e83c3042104be034812e9637001c1c985d70b962eea2adcccd0ab6352258ac64917320832577c42d0a512ba690982db21fe2eca572d0971a612b66825894c958f17bc61385dc9547130c8c74729897214422a2c54515c915d666585751b4517f629485270bfa1ca2544c4230a512a1e18989e894a313bc490482d8d0220b249ec93d060e2ce249eca511ab1249e6be8dba924332344908313124d1ade2f591328d0f1adc343868d12fd1ade49c8681127913c635b84f0950b2e3c6038185178529be2198423248929461848db0848b009400d8023048a23ca00cd07b003129261f787b0948717c430691a701e2344a3d8c4350f6125be31f86410c1616f248cc91912dd26ce0af89b2945b149c51685288b3b16746ea4943950a250a3c9c793131909863258260947f3aac1e74a3d8a4e27ec8714a2f8d3e40da516ce9f09824772413ca8902f600ba357c8270d5d28ae01980371a8128a620989330a621cca2cec59d1b11133e12484ce944f190431f83f30c160f3a4ffc2431f9d116622c84ea9317262c6b683091c1927ce6488cac93df124c1f783f509d2192c51f49df892623847fe84ea93970eac33c84ca937b14f42998afe9347268c71f447388e638c4705828f1a051aee2f686ba934738ec6818e390dfa364a067c0cf0419263e2e78f66847308e463247d18c1e1f4431f40cf819e08524c6cd791c3a39145ce8d168a5b0f741f18e5e826704cc296498b860e0c146b149898f562bba00cc5ed0031259e4f989f7212125664708fee923f3efc8f9821480331884078801889df13bc48f42ad88360ab248fc41322ce14cc4994133892604ca48ac09d166203b4282868e8e731ce4209853322cd1ce639c868a904f0a1c41348319062387a3c3c7871b9d23de2f78c7d0889046624d82e302310f1661883c508d104d62aa813491c3192c32784ec8dbf32f436f8d948f031e0470d476d9a9e33846c88b9d1b191a2e345876d1485000e0218002908f137c7b547338e66289c5b943e98aaa37021f2c3e9108e39b41f28e608f531ea46e643e987ce0fa2466cdc10d3e3712425ceb91096111403a8f90913b0854109802500e60342425cad9183611121f4c3e107d23992423c3e307d6398a420c98f131614cc4c4483b8e822632418cd051ada2e747064827851633da333cb8b0ccd1aae05486aa8f53360c0c08d2a89df3be4277403f807e0002296c7db0a5a13b209ac3e700a904ce09a813320b63d623c3c5551b991dc61bb843c8d57090c2fd86ab170e17723b6c31314511abe89d8cfc89df00d435784ef0e6f28ac1898a488e67289c51e47298982111202bc0ef00ae438a36fc17f1a75109e264842709951b3e06481671d8a18fa357c6af00691ae61ab860d06de090c78846af89de181a345c30d062a2a1a236c66708da319c35a85551b9d199e6f386b51b99186e1b78f048c0f0c3418a8a908bc7038c3b845c780c61ca22bac17f1a8d101612184048ab705fc6d2454589ee2ba221fcb7f087d13be297841288b7116c4e24491841e0c846ed448d88120e2e2f4855b047a180c1c544798c1e3d447bf8c5288b702845684413882628b41898a5088830d8c1af89dc887f3cdc1ea442986b6180c3334413862a21021e3d05d207e40cc4d1438b8dbe45221c3c46907e6328a191cccf1cae06146a542618caa132a0c4c0b7006b00d40c48260856f0d6c30182b6852f0e2c2c5426184c247f40004261806a0e1c32b826106760dbc7ef888284c300049218387006a000433183c706de466435787c10f0e1f2439a83230c1a104c1308f1301963b2c0b7863709de100c2334261891a000418980010cc618344ef8297132e09848a4809b14de105e74f87bf0ced0a5e32982431dc63c4414b8a6e882b00041898aa2882748fc00043c7800248fc1899234870f3bdc01a43818cf2477a191c0350d263bda058cb191642150c5734035816200d455483118626)) (q (ReplayFast.packedGroup 6 0x42a195c007231d0c9600391288633001c27242ff800e190a176c00721dd0b9e00390c0858f001c871427f800e12b213bc007065509d600387b284df001c761424b800e092a131c0071da1096e0038ea884b3001c2ee4255800e197a128ca230716275211cc10503da0eca0fdc3632205077e340868d1169074e2e785d50c7107261d181f6836b2c542d0419fa272209a0cdc347068626ea0cbc5f1080905b6096816c830f0c4c45c417782ee065c0cf8cde82ef30646c0414ba37a296a099d1c706f2066a097c6070e6d033e55580ce82332aac48f40fba3ba31ca061c063129102c61218448808b009c02240af87f627ba01dc157007502a62108c8080df098c645406d823629d2035c3270999014e3988788808b0084496403f8cde0e5201dc21d169d00e6518863c800f01bc00385d10b9600e47e589d88073001c0378a1d1f01001e01c806f000e0e4c01d8bb1008a032401c8c85000e0e4c5d68bb1083231fc03785d70b96157c2b08bd3094605745808a3f18ea00fc31b806d015e1ba404388f4808b001c1c9803900a500ee01c81b500de001c0588c850076236c5d180a90836032463d403b807232140038c7f07c606d4037803717a6128c0ae804500d62e8c20d8c7b01ea00fc31b8c4f0456426406f882f11ba40dc0bf84d117fa00ec10385a680d700e464281b518fe001c5e984a302ba157c2ae806b07c600dc8cf8bbd0082030c01f8637189e02bc84c8229164614bc81b40c380de3c9c2e885d90cb6172c31e8869066d02c601c81b500de28740588bd321be2b0c09481ca816300e40588ba3000e030c20d82e718f5030e01c8c7f000e128c0588ba3143a06d403786530cb22afc45d871b02fe2ff410384ec816301bc2e88914815300e40da806f1e822ff45618007072615740bb818318b20bcc84c890715b901be01c8c1280db00e400388070c6e08a4627405385ce2ec2022c55d0abe2b0201fcc89007300fc2e38038807f00e4097804f009a012c32986590abe1cc43ae85a7164a20ca01cc03f007228c401f8c170c6e00fc02280a9151601b402980390ca6196c8ae84bb0266062417a8550808b305c01f863700da0114029915d000201bc441897b18b501be01f80390bae15742b1806f1eba17f2037c06d0072176432d8aad04fd01b601f8039146200fc061803f0072011402986530ba219642ae855f22ba000464186b50daa1b44036835706423bf480d8527212e472c09584ed05da01bc0a5891880db00fc01c804500a645740008c830d6a175c586404580a600fc32985d10bae1964319863515321b241f98044807f00e401f80c90b9611ec282803e80a700e432986590e5229841f88a4109e500fe01f916c808b13a42318614807f450401c8045019200fc58d4045a2da00e42e585d1008a299431e8009007e2dcc00383930ca619642ae85630c9a1b543a186d100a60bcc3ed813303f6074c3ee8321007645c477e901b093e14a451684191e9e201c45f8c7680a7194c2e8803f0072172c31e85d90abe158c13d83572036149c10a8529025a08e2022c03f030e305a01fc03922e600e40b88527039217442e5863d22ba00e42d786530cb2077c0c4813309d204ac252806f058d00e601c803f008a01b40548a8b0cb6141417e805315be2db40584053807e01140548a8b0cb600e417e806d0ca6174432c864d0d6a071436484ef064a014a036c0a90bb2196c09187ab066e3b1435a86ec808b011401c803f000e0e4c2eb85cb0a52111431b865b0b560bf47e5888c808b00e401f85d10bb214a47e58a3c807f00e42ae804500da02a401f80fb0eaa09dc4b282550cb602a4128403f8b9602a42e88123007d01b602280390bb215742e5811904fa01b43aa827712ca095432d82518eaa0bfc5b6888480db046403681878c622c6a036c5cb00721744036863e823317442e581c90c7a011432d82911d1a1ae2022c5d10b96011435a863b008a1ad408c80a90cb615742b1825f05fa210208cc6b50152048c59540458072194c2e8804501f6299483c8683038903ee282803880db027443340458ba2172c0e4803f8a0a18f201cc2750072011401f8a8500da02a45458abd15be02c62ae855f113e228445188790ace169412d406d84ea00e460b86371635014e2ec865b06722fdc4358a071f06303408c8854807f09d401f80392282285c022c0070726194c2e885d70cb2157c5528635153227ec8ae8aed07e600040c38b2917b613a4231895116320ee4573403f84ea030c0548b1b007309d4058898904ea15742b18f5d0162196c17f80a915be1e1413a855d0ac63d7405880a9039200fc16680fb0abe17643d6800707260c64128803716ae1f3c0368a21083200e40228c151802014c370403f8cb60bfc55286330c6a27ec8ae8259007d02c613a855d0ac63d742e8865b0b9609bc0918f51058e02c431c86b505fa0d5a058c6530cb22a9425289fb22ba13a40008187016109d62ec85cb04ea14fc37a827d0eaa257a442c55d1332157c43c8887110a169483246f58a7e09d42e885cb114a1d5405486f4914b14fc13a85d10bb2172c13c81230c7914fe3298c170d6a1b5477a82750b96174431e81c90aba157c1908efd1af614a46128c150a7e21ba13ac27522d91ae62ec865b143a465419b4275982e1ad43188b1b0d7215742b182748d73) (ReplayFast.packedGroup 6 0x192c3978283024213c46ed835b09a5031e247836f233214a430c923703123f5431b847718ce031c86782d689e30624864809d166213c428584c509921efc064812d1462244c617450b91ba21f4454866306b6155a278c6f11cb6386418284d3915a14bc455448f86de3f543978619246e07aa246cecb019611de1b791990e5e186491b8637031214a453389711662319a229c619246e0624229818908ee14bc1898b6088ef0c4c5a54453953a14bc549421384021232090d2590c9208541099009242600b4014807708a60274867812108ee2054633448d86b6384223dc1c5202d11ae29980008863062c5f091bf0cde319c54083bd89d6238424991e71f8100561ef8583002a0ef21dac1111e910c763aa86b5063a15c21d8c5ed09590bc61a8906085db39c456541958662425c0ca42b5959602844df42a38cea0d44590428f9fce413c34a82ec85031e142718ff8848b0bb426e916a844b1a9c24641ffa48200020ccc679005e0e8c35b41938aee0bc42fe847b076104d610e830908d5002e6e3800b03890336876906e8017002c6e340a581d616c422f85ef0199003e2168524801719f46b5843103160294721816b026a364c080800f1a060124073850b0356002c03e8e3f1c6238ec1fb8e3905561d4438a8c6e801f04d46c980a51c8605ac33e8d6b0862066426884d91c76013c1f8800b23d6144c06b81890a5e14dc722800f0972064a0ccc0b9026a0294721818b03320fec1fb83f11345066633e8d6b026a364c0528e4302d610c40c5819900fa1d9c06b8e3f08aa41bc37c8e450e1e1e843904199826a19f46b58d930202062c0278e3b08ae066438887ce83331bec3b191a3000a11c465c8e3f054638e209ac0a51c8604d469c91931c8904d60d18d03026a38fc22a8bc9034a38c40528e430cfa35ac218818b01fa297c71d804f07e247ac65c91a30df21c3c6374135834a38c40d18d03014a390c0b5867d1ad610c407a83fb16a601f470582b5051e07fa052c67d1ad6062c26a82451b26068c0d28d03026a059c69c87a1044a1c343888e3f0dde1bec05287ad1971029669c8e311ad610c40c5808101b2468c40e8199089a0a0c7058c630832029458a84ee826b2cc42e382451b2619f46b584d502b2010c21884d30fba072c3b78f410192035c65c849f1c7e00c409a42458cfa35ac26a818b07f238fc33e8d6b02021654386870101ea05bc27a81cb166203241228d390eea0a0424790851c8a38b424f927f05ca37f421683b518c6183c278863a87f313542aa83f88fbb017c0d2867d1ad613540ac818b09a6300c0a087150eca0324861801289a7069471881a31a0619f46b584d509ea10c469c80fd044a38fc07a84d300fa2d4c3b98e0b056a0a3c40447cf8cfa35ac0ab818b09b204f2218c09d1b8d0a8e151860f08611c865308d38848b09140c944d39a720f5c1fd83f507de390c71c927f1c7605741bf845709a60eec3b08701024a1c843d9c2e509dd1ec629a8a528cfb00f46818163038a072c3d88d390342364c0c580d701da03d465c81931c7e11548d2867d20de391471c84190a4a1be424f84b50e06390c0ae9092807b058c01e47b18f8e364c08381631c8a43a486f84c11c86425c71c818b034e0f8c68181cb019203b471f8cb908aa106c2aa832e875f08ac1d747af821e06847f3475b8eb61eba0a1c05523c6050a3d7c4dd04a910c6078843109c91eb603c82459c8a017602e81230f6217c4122439b9faa0e6a1c3c47f070d01fe534807e869348247be430b86e620ac15c42738bde10343078f79076609cc89e419983320c2c1a491848f330ffc932807c8f1302540be45878c0608042c3420390de080a3c2c2ed1e910bde11782f68eef2b643d0477380963e223aec75d0a76151c5aa475d92ea14bc4b5415185da05423aac4930cea13a23a1d26d16410d861b085568e6f19d43c6442f834a46f206ac7771591024e7eb809301a90bde324895a80df01bc638406b849a01ac0fb82f6832b33440ca8d1e884310bc21082588e63198c88d47298c1e119a38dc10b02f91c1e2f8825a8deb243c25d46ed8b7a18e2254c865095200ba049c09304b119663068659115d15fe1a9857e8dd3425440d46e189e60dca2bfd0a90bf6090c7c9919d0afe01cc119894e8d93023c3ac46b99db6162a347cc9b07311a0e132832485673d3c159855e8cdf03ac7c34007800e29ba00cc00700310916003824481df001c077465f800e2b1a32dc007165919660038a428ca7001c551464d800e3292321c0072489181e003884680af001c02b40bb800e02ea046c00701190a76003829c8bfb001c55b45dd800e323a21bc007086d09ce0038272873b001c1ce45d9800e310a2ebc00718ad1746003891c8b97001c626429b800e0a6a059c007016512fe00384be8b5f001c80c45ab800e2f522d3c00713d916360038b5c8acf001c5c44563800e2ac22b0c0071489157e00389e084db001c136455d800e1e62133c00704cd14fe00387068a0b001c8f044f3800e3f82276c007252d0246003809089d3001c3d744af800e12ba02cc00700b11396003868e899b001c93a44c3800e4a02256c00711e512960038ee28947001c92a4095800e025223dc00709851126003858c880b001c3b943b9800e205a1d9c00723110e5600391748717001c8bd410b800e))) (q (q (ReplayFast.packedGroup 6 0x18342f786550d8a013c40d8057057a3e0434982db05fa3a640318fd503d624f42e1866a80af006c16d81050996109c1cf8643175500e600d804f007200843628fd50d261a540f5804905b617bc30686c1228a12e409684c100ae00b40129139049a02ec84f83d505e60b1c0c589a903b2019c31e840105aa3a52033d0090c6632d414183d716622a0c5a2806b17d226cc37180670e7e0da2035ca83168a2fa44d98067060e3252033cdbd17f20b2202bc01b025617bc0348057076618f48668a4a80c7013c01c804900421b1434a85ef0c1a06240ff81c5213e018c8a2812b00d22b1484682c680c7013c01c80210d8a1a540c4909f038a07fc7ea869303d619fc32a82db0c1a018c0334069803613040958a4680cf04142f78427103613b412c83271fae05da031c18900021b4c44185ef09ea433c25c84b505fa34d42d1820b0eba2d0a01cc0210d8a3f543498695009e07ac02486550da60b6c082860d087e00e486782bd00ce3b04046806321122f2c0c482fd213e07da033c9ff21a9018e02780210d2a183436986c500923f5434981eb020a10fc01c90cf057a3e0432a82db0bde1b047609213011a42242fb8bcb1e9a2ed417e863d03ee0b5c84f8283031628846ed8bf506d21d1c38785c30282357a01cc01b1faa195416d81050bde131426483ab074a04ac0338ec104b2484c179841110b205f40ec8189196a00e4633404f8036012401086c51faa1a4c34a86d305b617bc30685111502018c12c92130a4e1044633804f038a2cc47a082a7088605e462a857a80c7008434a8a810a22012436286d30bde149c12785db088e319c027cfd52385012601086c51faa1a4c34a86550da6183423e86310c6e120c1e980690092419c03580630c6e11f47ea9213013a03242038247176a013a035c1051eae1314033842080d3006c31882db0bde10b4211864d0722093c126802f0a4e04ac82b90cf160d019e00d8105049e0934525812b0992433c578806a80c7093c12492590eb2013e540869d13f9012601086370d8a2032010c5ef0c1a0084024804f00c63c12032c1e314b9018e18f8259084637d2027c61b03890126010834f0c1a17bc31f8639046e01240798f1f05ad0126884860d0bde18e402483ff0c7e00841a78f0506da472c28c40498b760122026c69505fe149a025c8e3062622aa024c5ef0c1a18fc31c823700420d3c782836f03fe44241b6832120c6472c0a78330804300848848f050c1a3de42f7863b0c7e0b6c912810506de0a940248ea1219a006c1fe82db0bde0a4425d82351b1e31942de81f3126a04a40f6802f073a025412780988093195478c402180360b6c912860d0bde008487091bd066e033c8e586f50bb6123425d823305ae31948978d8f0c71008678281050bde183404a80210d26159a010c01b0c1a17bc1968259081e025416d922517ca008485f856102122e82010c01b0bde472c14884bb021208cc01782d718ca07b403a86ec803b0fa46df401b8b8e00840268557003600740be85710d5201240258c2d0daa405a026c04900961bc4026833103fd013637885710042155c03280630092012c0338069009a013c1ac83310ffe1fec77586630fa63bb436c85e706961fb48de87ee809f1bc4024804b05760194033806300d215c43ff804f094e1a8c19c878b0595129e29c87f2809b0084378857100ca018c027804d0092012c0338069094e0aec3ff87f90fe2166430c860b0f221a343fd85a30fee1fcc2ef84fc894f0084378857100ca018c027804d0092012c033806906b20cc434387ff0ff21fec2cc860b0f22198c2d187f30b7e129a2b8c06500c6072c3d187730092012c2c181b7066215c40ff852f0fe9160e00e801b0092012c5c0817c86e300d40ff40218092012c01085c706e2160c3fe4371804221341b8885f0a6620fa1b8c0210b8e0134024804b0c260dc43d187730bfa19f46da46f1809601240db46918c1a0962010c5ed0aae0194027801d0042012402586f109de04141a88a3722422c842e381b722be0cb440d81311ec61454258877307721a6439586910e5f11a42c546f18de20d440828b21003a006c0be82f08e430d4c19b46f180ca018c0e0804900963dec19889208ae3012402585708d6f0a6c1b94691809e013431885988c33013c026861889fb13f4398467d909a20dc27e885a8c3316cc2cc413582ae04d22fec80b10a2080440f4571836e0cc43f945578aae1fac2b887e68b073dec19845718a661f922abc55700ca018c0e5804900962e022abc06500c6072c3ef8f7b0092012c198451395ca2f7a269c6910ad9123e08a8bc084c7103430c8262891b16cc8f4447786260c347734453a19e0af416b43c79c7a15547204287818e1b4c30c924e842704143a48254833714bc506412191da14bc47140c7818e186491b8188818f031c30c9237082614bc09740c786de447c32a86570c96186439792371faa114c2478c53031214a42468121018e11dc269819b04260d1c1e387c90e7a14bc14380a10a17270c1898994850f2b344cf842914d9084e6608cb7050e32ca0cdc19b01aa0f1c3e48735229226dc109899289a7134c4ed84f186262802269c52f13ba0c4c5064477891a11dc44740c7891a0dbc7ea91cb1d8a031a246c48f091911de30c923706de114c24781891faa14a488f86550cae) (ReplayFast.packedGroup 6 0x9ac1ea86351ca50f5665f8d3d0f76106c1ea8d970b22042a1eac6f321250e5e1bf83d9072d0f4e1d584791d3d0f2e27182fe876308d42bb8709215501661198058839300b40e4436581e201220eac38508ba15bc808859303aa3aec12c40cd88ae03321b1c36506ba2aa21afca8109261a541dc8932836b48942f781b483d704148ef81ed03d50cd629788c8854b0d7c45a419f8ed6067a0efc351230d06fe2b2807e80f701ec43c4197832e0062068c1bf0372039c0684199892e0b8c12a419786a2030e27782248033094c33a90e1240a2c8400c8af920060cd43b584ef049e223c05b819922ce077c1b1819680f70c3443d401984a601ec00c83590bda39d435d86751642438404980c309de0b6c1dc83370baa176c12783e9070225cc2d186310d320a44095820305760edc3cd84150a7a14cc57e40c384a619d42f690e100f6006473a8b21040a0b6c1f48381052204b4095827701862fda102c205016d089623b8895062a22d2102c477029714cc456407b8032481403d84ef029501ee1e9807a82970d6444781df016e19d4590814b032f065c92e87d70e6a07e47c5830d116107e62998880832f14cc44d414b832e2fda03dc5ed1cea19d459090e10126145416d91bd07720f2c19b824f100a31c40fb807b00e6121c14884c102560a941d8802e803317b473a86751642481487086bb0a2a081411283d5003213bc16d91bd0296269440281f7013a0a4473884b923da275434f8ad680330b04870888f016e230c162888b237a065c3ea86ab11aa07e432480e5003211bc04e8a3487ab19d459083cb09de0eca1e5d0e1237a097c4024225840a19d4590920521c2024c35d82250c3e18c42d983b309de0b6c8de83b9066e1a64127829102560aec11d82c513ee286a11dc9cd138a14c44d742258cea17b45908e7507020ecc1f484ee840b19d4590920507960f548b386750bda43841028b2106b239d4049851505b646f41dc83370cfe08ec2ed824f07d20e044b985a30d320a44095820309ce0ff41ff8a9f13d22674539822515650ffe7ca834313a6161c4c343fd911e22e42c388fc87d30b6c19b824f0746130410443d58cea17b473a8b210d7618cc1c084c11036459a1e5c67516420f2c8b383d3a1c20b6c8de86f4879719d459090e10a2a459c8de814b100a07dc04e89270767061c48043b18d8e48ba129c34b07621a2c1a881051642094c59b43b18a6637e21d2c40d09e50e7e0bd8113101d0e66299854d03fd0d361a6855084f317cc2608584847f2f9474c823f04f22e3425d438980ae40721b4c5330a922ae21b3c0eb0b550d362778a0685ab183416a42998c1a1c1a149c539031108f630890db05b6041412485f10e0e0b3424490b11f9a015c03180e504aa2c7c15c42018f3e1cf430786890bfe08f41b382010ada3dd414c8293076e168c05c82c108ca18f21a5ca7f06262c8a1a4c5d50b9e03ac13a430386e62be216acfd5237a04142f882d3812a159a165c863062621ca00dc01b091d084e00d82128593006c3cc41998036066215ec01b07610aee00d84a8832f006c0cb419f8036067a153c01b0cb5084600d8210854b006c650428f80362eba13bc01b0b7109be00d8c48848f006c632423780360b4a105c01b17dd082600d8ba08407006c5b241f38036292a0f5c01b128d06d600d860082db006c1e5416580361f8a0a0c01b0959044e00d857a819f006c3a440bb80361dba059c01b0ea502c600d88d88127006c46b407d8036233a037c01b118d01ae00d827680cf006c4624063803622f202cc01b1121015e00d8864809f006c42c402f803600ba024c01b00f900e61cc855516f500860248039203618343688efd00421b4c027805700b23dfc181841680b3018c1dc81050bde024c033826f00d601641c48527016101ae2f7838f04b1019e288881b038a0c8419885792301018e00d83b905b617bc46c8495092e112412c8859038a024c1ea8411017642848548331237a080c03182fd167e3a6403382bd095602341074067803617bc2248093066207fc0b68c6518ce28f43478c9f122224bc100896080c7071425f84b309620cc45e88c6a80af006c02780490072406c30686d107723bf416d81050bde389c02c844904b2024c02b8411069a215c2b386490412071485482fd066212fc09684b103fe3194633405980360b6c082824f049a0c7c017826f0521015e08285ef0c1a09645e2834d04de2eda027c01b009200e480d860d0da20ee477e80210da60b6c08285ef118a0bfc24d844904b2024c2088859009e159c8de805700b2136c7ff81b480af07142938a810862319c318863701663d6c32480571bda204c34f890a80af07146f9404f85b60bfc082804f00ae492c03c832a80af0b6c02c404f95020b6c40d82fd167e0cec1a781c5064207b42938349009e3f947a68e9b041e21bc6f9404fa49613ac1f78c668093006c01c901b0c1a1b441dc8efd00421b4c16d81050bde425c0a881130ac60a3c46282ff029219dc12c807900ee01c440d82fd0126104442c8b15069e0c842938e9b03da16848e5820f0b7a370c4478781187e21ba01cc0210da60b6c082860d0caa1a5436286931faa012402781eb0072015c17e8067057a3e0414085f702ca018a033c5ef0996109c4e58d8f00de0962031cae916d1015e01c80210d2a)) (q (ReplayFast.packedGroup 6 0x17e00b8e55000a35bc0098d3d01fa055402f83e707c60fac1ee818f1ca6393c72c8e51010a04fc389870d0e8a1c040538f71129a140c18d40a7a03e2c9c2168322810b00146b7830903aa383a00bc0051ade004c69e80fd02aa02bc00b8d97014e3754042812511962e9a042c0051ade005c6cb81911baa05ac0098d3d0dfe1c2c04287a0814f00146b780171b2e064405780131a7a37540b580a709de021457940a782d600146b780171b2e064405780131a7a0b943bb808589a21364728808387e2146200bc0af010a394c0098d3d000a35bc053818b1baa05ac0d18d0701ba297c72883f1010613bc17280170eed020e0098d3d000a35bc0428e53014e37540d18d0701ba297c72883f102d6020a053cdd5235602bc0428e53000a35bc0098d3d01fa0554683917701ba297c22a8e511baa395c0b58e9d245232fc7fa80f30102468c16f86f90dee12d438186ef1c9e049c05383e108360b940fe84a0815f37541c1849f010a00146b780131a7a02bc1fb83f11ca2037c85187a081bf393c72980051ade1c443b182aa815f127c51c8dd4810b1d9c6ea408383162bda011c18b000a35bc203881108c2157c0ce8e4c8027375406f80131baa00146b780231b2e021406b80f301ce03b40058d07197e063401880af1caa05641f380e3089a11447288ec71c9e020c38687110dde1bec04f80a705862d22041c0130046365c04280d71baa03cc00580e71a0e03b465f8031015e39541f380e3089a01d42288e51079a00b40028d6f031a01cc080859501062d2484e8283041a383a041cdd5010a03b465f80130046365c06b80f30016039c6838031015e39541f380e3089a11447288ec71c9e106c03a83cd06fa00146b7818d01061be437b87570dde165c8d984f706e1038e0028d6f031a04048bf86f90e1e35a484082290436394472c8ebf1c1d02be042807514c2395a042c9d71ba9008e72b81091baa004c8748e550046375408490e9000a0bac6ea81670386039c6838f410982393c4108cbf000a35bc08490e91caa056424f80fe802737540e28dd5002602140578f4101c632fc24f80051ade39540ac8e4f09a2068c68380df01ff03642aa84550559038e0848ea7208e06941cd4013810a393c0578e5507c600146b7815909a2365c08081910b2a1c543b28013015e39546ea855501bd02be65780ae81bf032472940af810a393c2688dd5000a35bc7a08d97020202bc1f883fb1ca2394c0c882ab0ea21c540ab813c815f02bc6ea40859baa021425e83f7015f059c28d40859baa00146b78e5509d60e1472b8b830ce2394c6cb819107f101860c481fe808f011c0829154808f27e42934005800a375200fc6351295001600f8e53008e001422a852b1a0d00160239097008e1f1c6cb8107000a395400f8e5307ce155403084d10316069c68380dd20de1be43bf90df093e057c2834047800a395400f8e5307ce155469e815d008e021468380dd08aa02bc0c581a109de365c72b82e501fe2e9c197906f08321be482887031c46460c0934085808e34f41c58084815f011c69e8163038203b4042cba701bd011e0028e55003e394c2aa80b6803f01840028e5501ea02146cb80af1cae1e5c0d3814721be34f402c815d01fe37e407181250e06011c00f8cbe81c72e9c2778527205a048a066c3f5023d02be0648061093e02146cb80051caa34f4057815d01fe395c0668125016e1c0c071411188be3942023c18b034e011a071c0851b2e058c795805d0316069c65f8047808e341a066c05d174d021607a820680c3413c2b58d97000a39540d38d07228a34f472b80231ca603d402c8061174e13bc21a8123020a21d2030cd3d01fe39540ae80850316049437f871702e5016624f925301520fd4216848723723bc2023c0850df21c648d1853102e9008e2aa8188800b058c13680050046051c7954023800a0fec2b987af1b2e09b427184e102c605240d381a91a0e393410e80231a7a43a472b40239a0e02140c580f507f6394408d804700160a2c06d80bf00461be41ef87031cb20b2411a84ef210a37fa023ce5102ca2d1c38280590b3e39647078f71060a28ca011c0331a0e021410b804701821be40ad86e4800b1ebc6cb826d09c239442688e5307b6008c0c581a7028e341c06e80050dfa033437b8e4f06fa1bbc72b90e9217212d469e8cbf13064792011c26d09c23944729844f07b61ebc02384e309a2058c7a49097022234f401983330d42002c071827f1c9e11c43a8802302b6018213fc3f704fe146a136c163029a3fe40d4876a843b113422b873b1ca1008e10e82270456088c0158e0f1c5a39646ff80231c9d037e3d78d968057088c0158dfe802b467c65f803108be394426c84610202064409e8711002a0a74005826d01be39341d783670c52396200ac44d08be394426c8101032204f4388876308e2393c38987270356032c726830704da18d472c822b07be00541dd83bf1c1e0df42c08955072509b61bb800a8413013c908402b843a089c1158e0f1c5a3964136802b04110e4e1fa88150e960eb216fc3f1147108ce16f84ba84132f1c855826d05be04ac148418f87ba0f8c72883851c9d008e01181651caa03cc1198167020e04243a780b31ade365c88a8e511ca60a8414f84d71a0e063c37e402382ca39540af802300560e4c1049253227e) (q (ReplayFast.packedGroup 6 0x17e0078be2806719e4019405d86de1b32009c64f002500fe2f0803e80b7103c880405380de014a02ccec91095010e23685ba80830fb42c6403d84ce0e72019c3a904ee477a018cfcf011900ae32882e8805327240988029121e08ca00ac0cf04263184037400f801e3d441738011a37a13ba007c00f0056361a007c059002a00f46f6815f0022003c5758d5f02022e545f0804309aa04f46f38711006600c41f7804080672bac27583ef08be13446f6815f0122062c27781b305e6357c275924b1b5e040409e85810e261c9c0198219014a36da02cc015007a37b4007801115d6010c02c8de700b613ac34b845f1d723aec747405b802a00440078aeb007a37b402c80431bce37d4362847d0c29016600a8011001e2bac6af8101007a37b40af8be10086135409e8de70e2216c4018cde302be37d465586370c6200c46f98c37075d010e6af8be107f100f600a8b95001e00440b485d10e3e2bac6af810102ae377c01e83fb0a36127c0218de306fe0f6402c84d117c204f438687110dd61d8c1cb83bb0832113462f4059802a00445ca871f00ca1742021c3fb09be010607d85b0807b004400a8b950ba205a401e8de309be020a01ec0150022003c5758d5f09b2379c5ca871f1bbe0f8401b81570202010c655877901c204d46db8059103100ce14182b1039a36da011c4610abe0d241ca4015801e004407381670af9003e007803d0022003c00a8023101a1f6c02082a914d5003e00a800f0056357c40682a114d609c401984c280b3088c1138daf0fc2370a015c02b0021003e0088b9501ce059c59c8015001e0a8417b400f801e060c5d48e4a802b004400a802b82ce0a3200ac02b002200545ca80230066357c1a8804182c2041c36a8ef50d2a0532019c137037100ae0088015172a0bcc6d782231b6e0b9401190971726357c49e81010276045c389880d0e4e1c9410f86331be5005600880150fb62e4c5284015802a0042011c0111bea059c00bcec517d900560b380e71671004e32a84930655004610781c5041e00f40738bcd0022004c7c085751a3a062c0d58d3f07f221841bb86370879004e5e6820f007a0044073817f1f0215d464b8017031606ac1fc88610c6e003a008c20f01ce327469080150382069c6a78011002500566908c9d041e058c0b58d4f0aea0714008c15d0236026c1078011030a1b7c0bf818b035613bc3e18c4505ca1c4c26a87450eee478c1bb831b007636441118d8d1b1609a453540118236026c0bf8011002a311401183071a9d008e08d809b002200f41074015841e06ac01140118236026c107802b17c605fc02c915b1a9e004437c801500273e042ba40118236026c015820f006613bc0bf805922b6353c1848d8d17c6020406c8013017e468c1418c09162a00441178d908067026c08d8016802b05fc1848d8d01b20104009809b023600cc3878a3b0f421cb400a8da680b3026c08d820f01ea2184079807302b600ac5f1808101b20104009817f0066071427781a91812353c3b680c114be2ed437c8c0b155e164c6d3402b8236026c107817f188a0c1c6a781630056046c04d81cb041d00ae07987708047083c0738ff50382058c6a78309060e36343738c44802f071410740159816134475f40118236026c10787670aea0e0c0bf80111b1a020406c809b02aa046c00a87110e161bec05f91a3050611343248d8b044241042638da707ba0784605401589aa1e82008c11b01360042009c09b02360e0c1074011841e0e0c5ce400f996e0ddc66040059baa004406b80051a0e037406c80db1ca632fc716862509ca109421b40058022016c06b80171caa00146b78013001e141404382e7233e365c0c582eb1cae10d48e68e5324a61554118400f8022005c0028d6f002634f465f80e11ca60bac0e2818b0346365c5d38e5715e6127c00792528023005c72a8085002215547294011802a341c04280171caa00146b780131a7a03f40aa80110046394417591770b2a375472b870d0e221c5407a805914921c043b28777197e029c2848317013d008e00a8d07002e39540028d6f002634f41ee87b88023005468380171caa00146b780131a7a1134011802b1ca2135c8bb80108057113400a8d07002e39540028d6f002634f407e83ef05d645dc2ca8e570e221bec8d1805d197d008e00a8085002e39540098d3d000a35bc27d84ff00be45dc5794015810a005c72a85551ca602bc00a83d707ba04440484015815e005c72a80850aaa394c72b800505d635bc0098d3d02aa00cc0218015093e494c1fa842d019a00ac04891b906fa1b5c2268a0b1ca1005600b8e55010a155472980af1cae375400282eb1ade004c69e80fd02aa00cc02180df089a117c72880e3077611c41be8e4f085a00ac40a80150dae17ac6cb870b00461652071c017000a0bac72a8d6f002634f407e81550066010c3b0875f0e021dec0938509062e1b5a06fc0131a7a00146b7840720fa365c5d3819115e502be00b8e55010a00141758d6f002634f407e81550066010c0c585950e1a1c4438080a71e4200ac727925320e21ecc09240a7802e39540028d6f002634f407e815509fe017c0924085802e001417580b700be005c72a80051ade004c69e81550066010c0a180171caa00146b780131a7a05540158e4f24a6141c3bd877d0e161c0443b830f20e1) (ReplayFast.packedGroup 6 0x3ec40d403d9bea0024890881b05b612ec01e91bd0be207a4135804700d214a201ec009224200142dd8882803f0b6c4ab80e920c60994760400985b6002400f803d010a448405980d701ee255c3418a890679035e05980851295006624f8018810b02cc31586310c6e007c004881b01ba1794042813301ae37046aa88cd21a1035e1bc8dcf1aae035c86840859f1e03ac251808481bb02cc01e801f0012037423e86d5067a03c459d819681e300f400480b3003e037419e847f08fa120416d84bb103618ac31b81790a4a04b402481e702820cb41ba40dd807a007c30a40c797d60b1406740b385b60172039c13d005d00f616d803d00bb0324148403d807a01743628ec1049e176c89c90031faa18ac318863705b64894349865500420414590801f01660d24039847f0f163b6c1e8407380e6046c01740739126121c03984bb027a148c40640b3818e1dac3648c6305f5017602e8021020a037202ec2db00ba41d4148403d85b6041412a803d012602c476080b31e3103765908c1e81670414306862b05a500f608282db04aa18340108c87007a0dbc7ea8ec122721b2c2ae88050b9e18c469a403d820a0b6c12a801f007a173c81c833680ef07dc25d403d820a0b6c12a8021003e206c086849d071e0e34348803d18c604c201ed22506921e2a00fc00905b6041400f80211df213a434a849900ce01f440d9097007a1a4422c858a807b0b6c082801f09d2038c34a807d0c1a00a4402922510363d0407f862b129500a616d81050e0e018c0f482f8803f007c16d8077066e00f40148325217a26840f780f1048e423a014c01f0cf60b6c03b83371d8200242e98097103612ec08481ef047a0dcc0d7813503d219241e49298803f0b6c03b83371d8200f4004801f0902121401485d9052e13ac0d78eb48053007c07b80f5224207d200fc2db0976050c00f80dd00120b6c03b8337007a3ad409f8029224a049a014cec106e620ac16d8105015226c415c80b312ae00a206ec077064a0b6c19b8ec1007a002441583731d6a096409f80dd022204ec25d401f828601dc00f8ec082870b6c03b83371d82002431086310bb2050c8c381af026a20120a1c07705b60cdc01e862b0bb2041436a86bf0c9a1ae423f80490222046c10581e7057901de0a1807704920dcc03b803d1e560dd208dc109052101de01e878300ee1dac0cf900305b600f408d86d50286214c4b68247183d050e16d80f712ae099208dc24f049a01bc2ed8893020a090c2e791210d7e18c408d8525100a04f4039848710361304363413d839234d208dc1050b9e1afc12682430a420e7a03bc2db020a0924121824f0b9e0cb440d84bb01fe03240fa86bf032e127c29289eb00ca06da01ec07704920b6c121803d103612ec0b3811a80ef04f416d83371d8200f4890800900ee0694924812d12b20bfc577826080ef01dc939413d82c2206a03bc2db066e00f403b80090c22461c25d813b027a0a440b0813f057214fc275413f811e1c8c275413d8c223b942da866f0c6a0ae209dc2db066e3b04082829f039e3a645bb869703ee042c11e41358c92401c093412982820496127802e807b18c403b800905b6206c25d8161025a04a401e8c63204a04940e885d9024f3aec27541258c5618c4310807700ae1c1c69a91b909d500f63158621007a18c431b81050daa1afc355864d085a093469a40cfa0ee033a004c2db00120a4208bc1c9072101162ed824f049a080a004c2db02d2041400485db049e093408b8845025612f4101400985b605a41fd81050012047c28c4009808a0024939411f81c6146a004c2db008a48940044111845a12ea004d0fb001221c2022c2db020a04447609003033e176c40d81692042011408bc607232d044616d829102220cb41fd8169022e17c411b90b104fa07bc1b241178222464c0b4832d02f21d9c08b81e306de461c16d810504ba2f9481d81d90daa046e07f894a822f044481082db095e464c0bc817b035e06c41b791870316041414a802f03c6181c3638935207649ac36a80f7131904461fd82db020a0cdc87085db049e0a440b4851b025612f410186070a3104062dd8188803f0b6c25d836b01fe2ccc19b82db097603fc40d88530192007a07fc0f7221903f644781fb06b622e207dca311be9039e277839881c7124c27440e189de02ba06fc7770f662bca06ec5c90d79036e49087330a96104a06cd1870c91035e6e98dce8053477c01440d38d363762067ca110a5e281205fc02106ad01ee03d80bf11e222b40108476818b0a1c165407b80f602fc1d9407b804201ec06280af1cfa1f2439a80cf0a420d5c06b888f205e3e2c16580d306de17d40cf40d78c1a06d2069c4771161033e2908357018a1d0436a8004818b148405f8903018a03361658535016d03160628ef911c90316063854311a502fe05f80c1829602da05fc0b703f21a3405f85e70182223c4f386c30fa61b647ec8fc70c8a198c73d88ed11f2102c1e988d081831b045fb925f10d502fe05b85210a6623ba057c89b014a229c053c533016d029605b80a5113214bc44d40a5816e029444b85311135029634a82f5016e226c063809f8a6a0b2a04dc5a1214a166a048c1a303890236316829a810f14b473383d91cd50216069860f04e9020e4748d5480b3031402c408189222e12032c47d0b95))))) (q (q (q (ReplayFast.packedGroup 6 0x21b4029852501ba0a5c25c803a81bb0d5432b8290802b00b4012801481b324a418a897e81af27347388ada817b02f40928338802f05141ac80171be901ae0828fd500d646f2049c5311679020e2fd927106a6090c290919c80f3039c4b44077833a358202ac2dd18c1011e0388eb4808b041c3ad9144807b14a403d8526806f1e1c3d48083030215546c240338b762b5c2aa8666805314543598fc5057a1852001c3b70a2a127c03b86b3036206bc0bd817906de0d64277918705b604140c5805d09a24494249860717ca0024019867b1f8a213c0ed802f03de132c1e085bd005200dc1f28b63000600f434f8c68806713bc004810505b6181c28a81b100ba43cc069803301f200dc25d403380ba06bc019851521e6034c26084ef025a06c40048b41230e0b6c8928be516b2041430384d1093e062c25d89b3005200dc3a7892b18d20a140228b6300a9010627781af065a0dbc16d8525089201f404984ef100a036403b804706de14940d881af065a05ec0bc80410e563acc8ec863300f100ce2778077036206bc196817b02f20dbc16d82c100661494402844901b2011c03e8093008201e4759872a812713ac30a407d97360a4203cc52508922a0412984ef05b604140c5805d0c0e31a428080a08083112402083cf005a203a023c0790dd101062248105074e044c7c8804080670b042778009036206bc0bd817906de0d648c382db0316017428a90f301f201f40008371224a035c27583b7008e09e401981ed025a277c0174047808e0b1404989cd0f2a271a06bc4b9052101f628a82c109de002403b86b303620cb41b782db00ba01f406b83b90d32182c39587b50c7a12ec12f858f005a1cba06bc4ab18da1e1a03ec51521e60b04277800900ee06c4196817b02f20dbc8c382db00ba44945f280d3025a464c260803b00fa1e1c14b8041070227dc05083430ad226642d289ab0a622702069c81b09dd01f61e2807d03b102c66368dba80ef4484277405d838a13bc03b805d2086069486b407788ea06944e7405d838a13bc16d805d230e1acc03b81a5066e46f400c85db049e14948e1844509760ec458b8c7080ef071427782db013a44e47ea8077038a13bc76082db00ba3f5480185db0baa1dac2029139033e02cc05883b90122119c0d09187013a2efc359818b04f20e8c69a81170b460edc2c7829114621b4c06b80d30b821e6c5a885491609035e11d8343131620c435789e881a726f429e8533062629da059c80f0a4a0e84104403f83ba00fa056ce5d0516345a050c001137a2de2046c5370669020e2aa8d2c80eb076c2248eb8808b31a434f85551bd1010630f862704b100f68f683c680072cbc0c5804718d2000c041403b898204ac0228ec115c213aa014c10505b6038c00f80290a2a1b52014c2db006e00a401e84c1025600ec03a86c700820cdc87085cf025101060048037007a296c08282db01c60dd409691251d32007c020807d8c1e0dcc94481b10f6e1d3c2344041865a04ac8c3804102f901d652d8abb11a226b40508b9e8077002401b803d14b62d1416d802906ea0d64260812d0256449474c844d00ea2b8401d4075866e31c4022874f01f214a400c8a628077041416d80e300022d7c892849f001200ec19680d28077000400f800905ca13ac22684d10076187c31383f31f22096201dc9b3007500f601e8029000200dc260812d02560b6c8928e99020a038c00482e50cf63f5412191bd0be207bc4d0823d03d22b84044802f02823b245ac8b2f015a423c03a85bd18fa080c1db808d00f902b6056826f07820122046c9b309a2127c84780750b7a00ee1f28ab5007501f64fa8a7b16261b0c3ce84d2807714f442e8ae3206e00ec2378e14807b000409582db224a0414071800911f62df43c3834313a2090c2f881e9028214f458740378052130409582db224a3a6417f867f020a038c268849f003e0024172862d0c66188c077803d23be0f9412c8ec1066e100c04b835906022b840be84cd0daa2d645a089b309d614541db8297089a0a9c03e8787011a00dc47d834313a100de35280371202094457140378f3617fc775822b0fae1da43cf8589007600dc41487e91006409c41e403ba06e1b8c3a2803b1ab9023604680d7133202cc77585330fae2a5c1008a0881af1e54059c313133629c473888b2811b0c4c539899d1ce222e203ec18b07ca000405b892b008e024c2ac807d011a180c2d281e51ae632641568d74812726645508b67056e2b4a03ec55900fa02343cd9262811b271c5b88ad50bd239ea03ec6650ab216942d68b5102063e8a023ca1b142a1e545094029803e002416d810500523fbc7e080e3224a04ac4028e991b1e00f4760833715c20104023862d146e1b52023c047036205f2023cc4107790106047817b012e20ac1b9808d057100ce0f88033009100f6121804080530b6c25d803d003e0024082833d1642183402384c5012600a463388831ba1011e16d8009020a206c09686530d8a3f547608041849e093463881eb121d00f600f800905b6041430f8627097600f42628093012a19a46338188807b007c313861f1b1e15dc01e81930d260cf201ec105219613240cc80930162125404a80411622168200fc94b10360b6c4ab8105007a05a40239193097246f419b801f04ca01d428b811f00fa138c0db8fda808f) (ReplayFast.packedGroup 6 0xc2499248802b0bcc40940038bda000c369860d05ea1d0c782864b063e1e3400a82c70cb1005601f80030da644847828743064213bc0e285131241000e01f807b09de020c40d8083007e01ec277800905b6007400a801b08f204142f686bf00ba000c0198019011a0cda001c083007e01ec2778009003a005408285ed0d7e01748c9878718da01ec0bd803f09de04142f680830d7e005400d8479008204248c980090c1e000a00ec01b0c1e00fc03d84ef020a17b404186bf150200d40048019003a464c084817b000700ec15d80032271006e03d808300360076069803e803700fc03d80830036007400a80930a2a2a04042803f150213bc340853d0a66077c0374093807e006c03d84ef020a17b404186bf0c2a149424f84b9012602941a184c1002a077c0048a5b032e00ec2e080031976391c1b482b4814b005432389be812700fc03d84ef0106006c02e809300121e1a049c03f002a02161a1853d0a66269a041c03f00f60d442774041821200fc03d84ef002a010400491390166067a03dc01b00ba007418a85ed007e005403d8a8103fe01fc2a68479149a26fc51b83510a420bb203dc01d00361a0402e83150bda00fc00a854100fe14cc23c892512120d0c3ec8917002a242401f8351074a39c44a0401b80f6021400e83150bda006c51b80828037007403d8085062a006c041c7b101b1006e01f8015010a01ec02e8093068601fc23c844d0036041416d8351001239c43c386070cee10740414097938a14d44864085810a024e00a899d06260072042c07b007e13bc082801b00ba00742f6834305b628dc1a880090f0e37343038dcb089e021433b831314f9021601f84ef06a2149425c80d28107017400a8b0308f219dc041401b80f601741a68351001215440ef8351007e0054636803f002a1e1c063801b0161020e01f801515a2116c73886b5195901ee00a801d10920c5452c805d0bda00fc51b83510a42296c06b405d807e071402e84ee80df00544d387d913e1007600e806f00bb00fc1a8805c80df020c000803f00f61b4c0378343003a17b400a80a108f202140b78bcf05b628dc1a8800900320cdc3c3808d8a4a1c7c28f4085800200fc0378343010600742f68a3706a200243c38d7f2326034a041c00100f61b4c339407ba242007203cc0570f7a2bfa00ec03f09de01ec03c803f09de01ec0ff80d912d2449c297801c80f700fc27780010ce6449c027406f80de00fc27780150002270c29a890a80df005489086d313aa005423589c280a714cc540403f80a600fc00a8887062a02942f686d32051014e05b806f0a66014a037c03f002a2202029c03f002a222a01fc03f04a601ec057831500de238c02986750e6e0c74590405380f602bc18a8053120101ee00a80830bf201ec51b40838546014c03788e7117223c435388c3081217a416d912511fa1d3444781df10d5014e10280b700de293c060808305b61b040299125016e029c4758eeb0fae1cf4214888f03be1504165408384a600fe04180b700fa00fc2998315015e00840c3408380de238c03e9127014e240203ec8ed062622b201fc03f11da0c54041403f807e0b94041403f816e14cc057807d016e00fc18a808511f21b4c24f8a56810b0c548be407d80fa020e24f82d9015d01f618a88c080df02dc2688a07011a14ec062405386b203f402983150cc202ba029c2a51201010e29788ec8047008c15940298a760b2a00dc453002b006c2fd801506a61b4c342401580520054503402980a6006c02183550552149471180151c42090c8de81790051014e02185fb020a3f548de882b012a1c6c24580dc8087006c2778043002a0d32021c6d30afd006e1a9801a803b258c18a89228037006c02e801500860c5400e8e210486112430a4043802a1454288801b0086014c773833f1b9d014e00a8e21048611242a74043803614540298a81002a1444021805708fa151202bc5370125014e540833f1dce014c27b825280a72a0400a8b3d1c4214cc5a6404f8a7614d459e401d81c200542a8826301b5006e00d8315015e005471186d3016e0074478853911bd007600d8315015e388c36980b70a66007429888d4803b17ec206860f04b5006e476801511c614bc05b4015802a006c070831509de02dc00e828711a214c4476401d80360054070831509de014c05b401b803a197432b86510bf6013c76d81150b5e090c81a801b0f120224311827c809f007402782e305c20c0c1c4807e809f00743288e04803b449c00e801500ad007600e80150e71007600a84ef003a126c33a82550d2e01fc30783531fbe013c04184a506e63a6430b4057816e02bc18a8053920214cc476401d802a007427780e1062a23b400a80e1062a13bc480801509de029a00ec01d009f090c390401d8bf605f404b83531fbe022435b8842802b0d5400a84891c461b4c00e9206802b005416d804e802b0d5415486550936124c24c8015005e02ac292404f803a2f9c71186d306aa04142fd82550d2e08fc17888391faa090c2c2826b061500760278e2306aa0aa42fd8e2105b6077c7ea8243237a096c02a817902f606c40d280850bae0464311802f00de014c2908a8104a601f4050896723c636d400e828919d9014e292881b09820e440018bf6809f0d5415485d303be3f548de805502f205ec0d78057009e)) (q (ReplayFast.packedGroup 6 0x25c1308439085a020c01c807f06c60e941b98976810701ac84b806d00be01ec037809704c210e432584270cae000c8de825b105603ba03dc64b219609042718af080bf00dc17380b900d6425c00a80a500be01ec00d8afa80f701b41dc804a80db00dc17380b9038a01ac84b80150c9e197432a801900da029402f80b7048a008e6338df50c56008a036c06d00d500de03d803700e30134001406d8926208a01bc07b002a0714059817700d600dc0a7882300e2020c18f89ff00d900de03d80a5038a00540bb8493010601ec052806b012e00540e280b302ee425c18f8329049e3f6c03681d7006e0d7a041c0a500d6025c03781c5212e005403184cb2246109c21c842d04b200e430686e10aa5018e328810500c60cda03dc1c5187e0052035c015038a01ec0358021009501ee0378be080d7039c5ef4063809a00ea030c5d50bb63f5c1a48462809b012c02685f1069e01847e6806b01cd01860268243069e3b04166806106de039a030c243069e3b0406b8372809b013408681c4809f17c44b7404d869e007a01fc43500dd00a6062804e802b012c0268063007e0b2c0e28f351bea0d3c02a878f0f961f3438e86dd005201fc00a816f064e071c224894107322512014c2cb00c601340e28f35069e01543c787cd0dba006c03080291dea0d647398608802b0d3c0e2807f0c1e43d400a85cd0bb6169c074820f06b20bcc5fd837a802b003c0e2807f21ea183c6298467041e18dc00a404d80f6044c16d804c80f701bc010855080530184014404b80f6062c025841280f7030c490404b924214d4499401d803a019c5438a22803b007461985330881007600e888f09de0b6c03d818b010626142f389e5019e062402591251fd61b6c50f40cf8a662832041c01d006601ec44786630bce3bb436084ef00f6062c0258083019e0622041c61d0626278a00ec6c1111e13bc073801c80f7020c03380d9052601ea041cef9010601ec29980da803303bc1dc828f0031035e00d82d480bb0e1c02e40d58316037a062c0f90205016e24a805a8167062c0ca409f81ee1a0a04bc4b70501024e4c7860b0cbd01e6219802280ef13847fc406780363bda031c0c50626035a029c7a5011e05f408780771bb9012e0258a810d8214cc07380a51bea0d2c9158e6e8097014c1a5896920461f0473b8063031214e4025406395361ac488786c316b61814506816d15fd015602a80630a1614d42a3835f1369018e02a80630a82025c031c0330001015e1dc803a80ab242c019c3130065013e01d8004807f0d041a28347007e02bc05b806f009e2204297887f00aa3be404f4055807e0d041a380af016e01bc0278345110214cc445404f8676013c073801d2499013e8de801b077201540318298807f0d1c027803f0042039c00e886a807f013c1a28347016e2204299802111150026004803e809f0d041a380ae803304140c582db038a0294540804f17c2254c00d8151187e006c0e284e900ce137400c8c671f1e1762027c18b038a003c61f404b8002012c027828700ae2bd2027c001009e258a030c01b2035012e5a685331679010e17284ef016500fe4c78efb03a500a601489388037006c0258547007d006e00d8a9500360c4201fc01b0d2a018200dc01b009614ec297893100960a1c2e14029921600fc48d401b8626006c0148093068e045423b401b8096006c29789c28037024c014801b24ae1f3436e804306b63ca2021c04b0cae010c0b7903d0335010e04980290036495c3e5871d0096195c29781c7141a2b3c05f922480531a54090401b8126012c33180430126198c3368ee7004200a406a804b003643cc03c81c50a76250c65540798126198c34a80788037024c331866d1dce037406a804b0d2a003c00d8079850e01e200dc1c5003614bc4b440dd81aa3c141b7924c8053024c331866d1dce012c7ea834f0d8a0dbc23d802881ab024c331866d1dce031e010806e8127012c29d852f01260a1c078404b8d2a012c063831301b9012e0258695025d012e08b804b0d26195c06a922517ca1a541a38115000a046436289b71fe2260206ac695069e012c06a83131371012e34a804a81ab1a543c7803b0f961c7408c8f1302de00840e380d482331e3c3e487350d2a008406a914909e1045e34a8a9101ba22ac331834724ae1f243e587350e3a045401981170d2a45240e391fb13b5045e01080d4822b3f541a786c50009044e03780e7037d04460738df4821b10bc7ea410780de37d201ec0e70009005e6bc80171cba06a46fa4003800600f205fc003017d040e001888881ff000c924404d8006013207ec003145903ee001817081f3000c41d40f1800613e2077c003100103ae00185b681d3000c90940e780061b52070c003153903760018a9281b7000c50740d98006280a06bc0031275034e00188fe818f000c5a540c5800625f2060c00311dd02ce00188b68163000c47240ab8006234a052c0030a4d024e001896a811b000c553408b8006240a042c0031611020e0018a1880f7000c512406f800614a202ec47f0e5101064c7808b083d00fe001835b1e0625f201dc00306ad00d60078f7c8067265c4ca803b132200d430680330a9648dc482403b806a0a1c4828535132900d64ca8533133900ce4ca852f132500767ea91bd069e069400f401b866205dc36285dc8033) (ReplayFast.packedGroup 5 0x1340158033004600d6007801900ce039c5e64023806a0924127802b004600f401f4041966a0b5a01fc01903961474033806f02c641e47bc80d0807b00ac07980f5131e018400c403580560714011900309dd00ce0768fce8057008c007804d005629d47a881bb003100ae02685d5049e00ac05a839d017e039c020402b801e0064033802981ce34c2011c013001e039c011831f1035003e00c800f09de029425883b9007a195c00784ef00de17bc01480fb020a039c019803f085609cc02081010056096400086110672007407281b706321e9c585882d010900ce01e80e70cae003c05284c109de04ac24f806f005203ec08280fd1be21674179803302be26a430a84d1224a00d40db81bb13e6014418f83190132021c0f981d91d2e402441a8a2f1bed00d62778657224a00cc179812b0bde003c44e80590086016c2758423006a06cc02a80e8807b13bc063800e805313bc0078167166202740648ec5017600f403780a50bde01a425884c1005a009411c8c21089623dc10985bd196a039c34b8028807b03f40074035863e02f2007c00f22e60444009c0670031003e0079097002a071401a400f80262e5400784ef05de04140db813713d6451400b80e301cd00ce90184ee802701ac0b381cb0192027459880131d8a00cc77c80e70f8a00f2019c4ef020a0bcc17784e901ce308c0058ccf009e380c12b8033014101ae00781671d8a032403580670c2901ae3e8828701cd018e239801c80bf02b400e404f8be2263c744804e80ab17c4192827a8087130428f81d900d100ae2dd80fb1be9000e02a80c100aa000c053808a8007015400180af0056034c18980428057000c057830d0055000e026800300aa017c058801b0772018c00a81c5005604e44118d5e80c7015406080b7050e14c4055405f9df2015406680c080ab01f4053822500be21ac0e2801501ae00ac001805506ba40bc6ed836d111d017e02f806180ce039a02fc61b1172186c1898900800b001400f80c48073008c190801e806f2cd44bc8640805700ac00a8535006d00ae0158039002a2a6c331804d1fda01541b089dc8073005401b80390a762a3201cc535002900de00a8a9506be151c547402b802a023429a80e080531a4c04d4023809a00a200cc06b002a00dc03d8023076a0a0403b801900c60abc030402380d6425c01b82e7038a00ac10780b700f6017c00a8f0b00460062015c06b00be025c0359097006e017c036807b077201bc01582e7038a01fc01c8070805710b403c802b01dd01fe03d806d006e0b9c0e2806b212e02dc53a804d00ad01ee02f806d006e0b9c0e2806b212e005400d807b00de))) (q (q (ReplayFast.packedGroup 4 0x4c004801d01e602440e2809d09de043413282d705b60bf430882bf1d323ed473f400981ea004c005800d003a18d4312862f012a013404881c5013a147427780190012027c132810501d602a44d882be803b004c005800d0122071404e84cf09de2c54031401981e6002c00684ef021a05e40d182db1036010417e8b35064e0afc0e78072802701840e2400b801a059c87581c500ce004c76280e7099e017c0054013838a019c07380130b9a174c3674013801a04240b38131098201bc2f7811c80133f548c380091d8100160738004802300341ac8015010246fc04480471d350016026800d00220c840024011801a014c00a400f801a464c7ea82db003e3d4401b895d01d619040498d8f184100360068011003100360158023001e00a401d80e905b6004c00e8f5120a203b48e18031049610642f7844922b6010401380250c1608545ac803320f2048c21d8a272172072c5158087001a002c64987a702a6178a019c0e70f250076015801300760b6c01180e90052003c00c803501ce2cc404e90ff035206ac58a851d003a002c3568c39007a156c8648a3909a200ca01ec4d5014a00ce24f80d48053003c0098029002604447a8802b0076006461684790032019c16d8105001e01bc21d8615014a0f2c7c2402b8046402c27780188047) (ReplayFast.packedGroup 3 0x1c31285c4802301bc00b4007801a0c9c21080071f810006234800080170034004800500ce039c00f832700720b6c082861100160b441678011104a06f415f804904220c6402e83c3005a2ed40228001064a091c2c540018012039c2dd87a700020c4c53c4011801600343d586110012001403380e7003e0c9c01c82db020a06b40658a6b002203fc27583bd0c3a14fc75c806f1f0a17bc1798042802300246fa8009003e0034052806f0a1e1434003800e80170034004800500ce039c01c800901ce1712002c1050012003400a8005003600848508edb021601bc017808f1dea004457091be80130034051800d0016)) (q (ReplayFast.packedGroup 2 0x37d4265806f075601d2007c009003e00340bc817b05e6171474a926f1952183c15d400780020034002800900ce039c01c817b1bea0024052806f0a1e1434032800e80030034004800500ce039c01c801f037a000426e8bff00ad000600280670012039c0068039037a04dc00880ff05b6041418c801f0002) (q (ReplayFast.packedGroup 1 0x4006800901ce007c193806700121854224810680030034004800500ce039c00f8327007205ec082800b000206b400380ff09d6124c30e85a9001e) (ReplayFast.packedGroup 0 0x6012c026800500ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29376 : (runProg 6 (evenMask 217) (s29376,get4 s29376 0) p29376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h28 h32 h46 h47 h64 h78 h91 h93 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s29376 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4120,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R Z5282 u124 124),Z935,Z935⟩,⟨Z1865,(R Z6294 u16 16),Z1865,Z1865⟩,⟨(R u53 Z2818 53),(R Z7562 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4760 u78 78) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R Z5466 u91 91) u112 112),Z1128,Z1128⟩,⟨(R u120 Z2066 120),Z6682,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4902 u78 78) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1340 u92 92),(R Z5730 u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2254,(R Z6978 u46 46),Z2254,Z2254⟩,Z3413⟩,⟨⟨Z658,Z5064,Z658,Z658⟩,⟨(R u1 Z1666 1),(R Z5872 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z7298 u16 16),Z2613,Z2613⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4365 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5306,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,Z6374,Z1951,Z1951⟩,⟨(R u120 Z2893 120),Z7644,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z248,(R Z4794 u78 78),Z248,Z248⟩,⟨Z1161,(R (R Z5488 u91 91) u112 112),Z1161,Z1161⟩,⟨Z2145,(R Z6781 u16 16),Z2145,Z2145⟩,(R Z3073 u64 64)⟩,⟨⟨Z459,(R Z4937 u91 91),Z459,Z459⟩,⟨(R u93 Z1476 93),(R (R Z5761 u109 109) u112 112),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2391,(R Z7064 u46 46),Z2391,Z2391⟩,Z3489⟩,⟨⟨Z732,(R Z5131 u112 112),Z732,Z732⟩,⟨Z1744,Z6010,Z1744,Z1744⟩,⟨Z2665,(R Z7387 u64 64),Z2665,Z2665⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4651 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5376,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,Z6453,Z1971,Z1971⟩,⟨(R u120 Z2910 120),Z7680,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z303,(R (R Z4846 u78 78) u124 124),Z303,Z303⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨Z2180,(R Z6852 u46 46),Z2180,Z2180⟩,Z3211⟩,⟨⟨Z518,(R Z4994 u109 109),Z518,Z518⟩,⟨(R u32 Z1513 32),(R (R Z5799 u112 112) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 Z2411 47),(R Z7151 u64 64),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3581⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5167 u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1793,Z6102,Z1793,Z1793⟩,⟨(R u53 Z2724 53),(R Z7429 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4733 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R Z5409 u124 124),Z1100,Z1100⟩,⟨Z2013,Z6594,Z2013,Z2013⟩,⟨Z2946,Z7803,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4869 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5701,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2224,(R Z6928 u46 46),Z2224,Z2224⟩,Z3351⟩,⟨⟨(R u68 Z574 68),Z5024,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1561 32),(R (R Z5835 u109 109) u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7201 u16 16) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩,⟨⟨Z887,(R Z5216 u91 91),Z887,Z887⟩,⟨(R u4 Z1831 4),Z6194,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),(R Z7468 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4220,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z947,(R Z5286 u109 109),Z947,Z947⟩,⟨(R u53 Z1879 53),(R Z6314 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),Z7576,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4766 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,(R Z5471 u91 91),Z1135,Z1135⟩,⟨(R u57 Z2086 57),(R (R Z6698 u46 46) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z418 65),(R Z4913 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R Z5736 u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2266,(R Z7005 u46 46),Z2266,Z2266⟩,Z3420⟩,⟨⟨(R Z677 u46 46),(R Z5080 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1694 65),Z5958,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R (R Z7306 u16 16) u64 64),Z2639,Z2639⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4501 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R Z5317 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,Z6394,Z1957,Z1957⟩,⟨(R u120 Z2897 120),(R Z7648 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z254,(R (R Z4803 u78 78) u91 91),Z254,Z254⟩,⟨Z1165,(R (R Z5493 u91 91) u112 112),Z1165,Z1165⟩,⟨(R Z2161 u46 46),(R Z6788 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3158⟩,⟨⟨Z469,Z4951,Z469,Z469⟩,⟨(R u93 Z1484 93),(R Z5769 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7073 u16 16),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3500⟩,⟨⟨Z737,(R Z5141 u112 112),Z737,Z737⟩,⟨Z1752,Z6030,Z1752,Z1752⟩,⟨Z2670,(R (R Z7394 u46 46) u64 64),Z2670,Z2670⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4664 u112 112) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z5387 u124 124),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1975,Z6466,Z1975,Z1975⟩,⟨(R u57 Z2929 57),Z7735,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z322,(R (R Z4851 u78 78) u109 109),Z322,Z322⟩,⟨(R Z1205 u56 56),(R Z5677 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2185,(R Z6870 u46 46),Z2185,Z2185⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R Z540 u91 91),Z5003,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1518,(R Z5808 u124 124),Z1518,Z1518⟩,⟨(R u47 Z2415 47),(R Z7166 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3611⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5175 u112 112) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1805,Z6122,Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z7444 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4742 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1113,(R Z5444 u91 91),Z1113,Z1113⟩,⟨(R Z2028 u111 111),Z6610,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2951 57),(R Z7822 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u28 Z1300 28),(R Z5714 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2236 u111 111),(R Z6937 u16 16),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3357⟩,⟨⟨(R u68 Z587 68),(R (R Z5033 u109 109) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1579 u29 29),(R (R Z5840 u112 112) u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2581,Z7228,Z2581,Z2581⟩,Z3675⟩,⟨⟨Z895,(R Z5221 u91 91),Z895,Z895⟩,⟨(R u4 Z1837 4),Z6210,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),(R Z7477 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4037 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4254 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R Z5291 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),(R Z6330 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7601 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4773 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1150,(R (R Z5478 u91 91) u124 124),Z1150,Z1150⟩,⟨(R u57 Z2102 57),(R Z6730 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z427 65),Z4926,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1398 28),Z5746,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7026 u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3427⟩,⟨⟨(R u47 Z718 47),(R Z5091 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1706,Z5974,Z1706,Z1706⟩,⟨Z2648,(R Z7339 u46 46),Z2648,Z2648⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4596 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5321 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,Z6414,Z1963,Z1963⟩,⟨(R u120 Z2902 120),(R Z7659 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4807 u78 78) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,(R Z5498 u91 91),Z1172,Z1172⟩,⟨Z2169,(R Z6805 u64 64),Z2169,Z2169⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z488 u78 78),(R (R Z4958 u91 91) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5780 u124 124),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u47 Z2403 47),(R (R Z7081 u16 16) u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3527⟩,⟨⟨Z745,(R Z5149 u109 109),Z745,Z745⟩,⟨Z1762,Z6050,Z1762,Z1762⟩,⟨(R Z2692 u56 56),(R Z7414 u16 16),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4704,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R (R Z5394 u109 109) u124 124),Z1076,Z1076⟩,⟨Z1984,Z6486,Z1984,Z1984⟩,⟨(R u121 Z2934 121),(R Z7753 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z330,(R (R Z4856 u78 78) u124 124),Z330,Z330⟩,⟨(R u120 Z1218 120),(R Z5686 u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2189,(R Z6886 u16 16),Z2189,Z2189⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R Z545 u91 91),Z5010,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u93 Z1533 93),(R (R Z5818 u109 109) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u47 Z2420 47),(R Z7187 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3625⟩,⟨⟨(R u65 Z843 65),(R Z5184 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z6146,Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R (R Z7449 u16 16) u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4746 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1117,(R Z5449 u91 91),Z1117,Z1117⟩,⟨(R Z2051 u56 56),Z6630,(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z4882 u78 78) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1322,Z5719,Z1322,Z1322⟩,⟨(R Z2240 u111 111),(R Z6944 u16 16),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3375⟩,⟨⟨Z603,(R Z5037 u112 112),Z603,Z603⟩,⟨Z1599,(R Z5846 u112 112),Z1599,Z1599⟩,⟨Z2599,(R Z7264 u64 64),Z2599,Z2599⟩,Z3691⟩,⟨⟨Z905,(R Z5260 u109 109),Z905,Z905⟩,⟨(R u68 Z1853 68),(R Z6230 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7482 u16 16) u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4303 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z5296 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u117 Z2846 117),(R Z7623 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R Z4790 u78 78),Z225,Z225⟩,⟨Z1155,(R (R Z5483 u91 91) u109 109),Z1155,Z1155⟩,⟨(R u121 Z2123 121),Z6762,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨Z436,(R Z4930 u112 112),Z436,Z436⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5754 u112 112),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7036 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3445⟩,⟨⟨Z722,(R Z5096 u91 91),Z722,Z722⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨Z2660,(R Z7366 u46 46),Z2660,Z2660⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4619,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1018 u92 92),(R Z5356 u112 112),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1967,Z6430,Z1967,Z1967⟩,⟨(R u120 Z2906 120),(R Z7666 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z281,(R (R Z4812 u78 78) u91 91),Z281,Z281⟩,⟨Z1178,(R Z5656 u112 112),Z1178,Z1178⟩,⟨Z2175,(R Z6828 u64 64),Z2175,Z2175⟩,(R Z3205 u125 125)⟩,⟨⟨Z512,(R (R Z4963 u91 91) u124 124),Z512,Z512⟩,⟨(R (R u93 Z1499 93) u125 125),Z5788,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u47 Z2407 47),(R Z7117 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3538⟩,⟨⟨(R Z754 u111 111),(R Z5162 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1782,Z6074,Z1782,Z1782⟩,⟨(R u120 Z2704 120),(R Z7421 u16 16),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4708,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R Z5402 u112 112),Z1090,Z1090⟩,⟨Z2004,(R Z6554 u46 46),Z2004,Z2004⟩,⟨(R u121 Z2942 121),(R Z7768 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4860 u78 78) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R Z5691 u112 112),Z1235,Z1235⟩,⟨(R u47 Z2207 47),Z6904,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3331⟩,⟨⟨(R u4 Z555 4),(R Z5014 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,(R (R Z5825 u109 109) u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7193 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3637⟩,⟨⟨Z859,Z5207,Z859,Z859⟩,⟨(R u4 Z1822 4),(R Z6174 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R Z7456 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4752 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z5457 u91 91) u112 112),Z1124,Z1124⟩,⟨(R Z2055 u56 56),Z6654,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2980 121)⟩,⟨⟨Z384,(R (R Z4891 u78 78) u124 124),Z384,Z384⟩,⟨(R Z1336 u92 92),Z5724,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2245,(R Z6967 u46 46),Z2245,Z2245⟩,Z3385⟩,⟨⟨(R u93 Z637 93),(R Z5044 u124 124),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5860 u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2606,(R (R Z7289 u46 46) u64 64),Z2606,Z2606⟩,Z3713⟩,⟨⟨Z914,(R Z5269 u109 109),Z914,Z914⟩,⟨(R u68 Z1860 68),Z6262,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),Z7502,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4177 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,Z5283,Z938,Z938⟩,⟨Z1871,(R Z6298 u16 16),Z1871,Z1871⟩,⟨(R u53 Z2819 53),(R (R Z7563 u46 46) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4761 u78 78) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z5467 u91 91),Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R Z6686 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z401 1),(R Z4903 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 Z1344 28),(R Z5731 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2256,(R Z6981 u64 64),Z2256,Z2256⟩,Z3415⟩,⟨⟨Z660,(R Z5066 u112 112),Z660,Z660⟩,⟨Z1680,(R Z5895 u16 16),Z1680,Z1680⟩,⟨Z2623,(R Z7301 u16 16),Z2623,Z2623⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4366 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 (R u4 Z984 4) 28),(R Z5311 u124 124),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨Z1952,Z6378,Z1952,Z1952⟩,⟨(R u120 Z2894 120),Z7645,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z249,(R (R Z4796 u78 78) u124 124),Z249,Z249⟩,⟨Z1162,(R (R Z5489 u91 91) u112 112),Z1162,Z1162⟩,⟨Z2151,(R Z6783 u16 16),Z2151,Z2151⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z461,Z4943,Z461,Z461⟩,⟨(R u93 Z1478 93),(R (R Z5765 u109 109) u124 124),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z7069 u16 16),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3493⟩,⟨⟨Z733,(R Z5135 u124 124),Z733,Z733⟩,⟨Z1746,(R Z6014 u46 46),Z1746,Z1746⟩,⟨Z2666,(R Z7388 u46 46),Z2666,Z2666⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4661 u112 112) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5379 u124 124),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1972,Z6454,Z1972,Z1972⟩,⟨(R u120 Z2911 120),(R Z7681 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z304,(R Z4848 u78 78),Z304,Z304⟩,⟨Z1183,Z5667,Z1183,Z1183⟩,⟨Z2182,Z6858,Z2182,Z2182⟩,(R Z3233 u64 64)⟩,⟨⟨Z523,(R Z4999 u124 124),Z523,Z523⟩,⟨(R u32 Z1514 32),(R Z5800 u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u47 Z2412 47),(R Z7154 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3585⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5169 u109 109) u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1799,(R Z6110 u16 16),Z1799,Z1799⟩,⟨(R u53 Z2728 53),(R (R Z7430 u16 16) u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4736 u78 78) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,Z5411,Z1103,Z1103⟩,⟨(R Z2024 u111 111),(R Z6598 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2947 57),Z7806,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4873 u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5706 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2225,(R Z6931 u64 64),Z2225,Z2225⟩,Z3352⟩,⟨⟨(R u68 Z577 68),(R Z5026 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1562 32),(R (R Z5836 u109 109) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7217,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩,⟨⟨Z888,(R Z5217 u91 91),Z888,Z888⟩,⟨(R u4 Z1833 4),Z6198,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R (R Z7470 u16 16) u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4248,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R Z5287 u109 109),Z956,Z956⟩,⟨(R u53 Z1885 53),(R Z6318 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7577 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4767 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R Z5472 u91 91),Z1137,Z1137⟩,⟨(R u57 Z2089 57),(R Z6710 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z421 65),(R Z4918 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5737 u112 112),Z1358,Z1358⟩,⟨Z2267,(R Z7008 u64 64),Z2267,Z2267⟩,Z3422⟩,⟨⟨Z705,(R Z5081 u112 112),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5962,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z7316 u46 46),Z2645,Z2645⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4520,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 (R u4 Z990 4) 28),(R Z5318 u91 91),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨Z1959,(R Z6398 u64 64),Z1959,Z1959⟩,⟨(R u120 Z2899 120),Z7650,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z264,(R (R Z4804 u78 78) u91 91),Z264,Z264⟩,⟨Z1166,(R Z5494 u91 91),Z1166,Z1166⟩,⟨Z2163,(R (R Z6789 u16 16) u46 46),Z2163,Z2163⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z476,(R Z4954 u91 91),Z476,Z476⟩,⟨(R u93 Z1485 93),(R (R Z5771 u112 112) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z7076 u16 16),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,Z3501⟩,⟨⟨Z739,Z5143,Z739,Z739⟩,⟨Z1755,Z6034,Z1755,Z1755⟩,⟨Z2680,(R Z7399 u16 16),Z2680,Z2680⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4666 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z5389,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,Z6470,Z1976,Z1976⟩,⟨(R u121 Z2930 121),(R Z7737 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z327,(R (R Z4852 u78 78) u112 112),Z327,Z327⟩,⟨Z1211,(R (R Z5680 u109 109) u112 112),Z1211,Z1211⟩,⟨Z2186,(R Z6874 u46 46),Z2186,Z2186⟩,(R Z3259 u125 125)⟩,⟨⟨Z541,(R Z5004 u109 109),Z541,Z541⟩,⟨Z1519,(R Z5814 u124 124),Z1519,Z1519⟩,⟨(R u47 Z2416 47),(R (R Z7169 u46 46) u64 64),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3613⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5176 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1808,Z6130,Z1808,Z1808⟩,⟨(R u117 Z2738 117),(R Z7446 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4743 u78 78) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R Z5445 u91 91),Z1114,Z1114⟩,⟨(R Z2029 u111 111),(R Z6614 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2952 57),(R Z7826 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4878 u78 78) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u28 Z1302 28),Z5716,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2237 u111 111),(R Z6940 u16 16),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3359⟩,⟨⟨(R u68 Z590 68),(R Z5034 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u93 Z1593 93),(R Z5841 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2582,(R Z7237 u64 64),Z2582,Z2582⟩,Z3677⟩,⟨⟨Z897,(R Z5255 u124 124),Z897,Z897⟩,⟨(R u4 Z1838 4),Z6214,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7478 u16 16) u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4275,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R Z5292 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z6334 u16 16) u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),(R Z7604 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4781 u78 78) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5479 u91 91),Z1151,Z1151⟩,⟨(R u121 Z2112 121),(R Z6733 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z428 65),Z4927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5751 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2290 u112 112),(R Z7030 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3428⟩,⟨⟨Z719,(R Z5093 u91 91),Z719,Z719⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨Z2649,(R Z7342 u64 64),Z2649,Z2649⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4604,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5322 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,Z6418,Z1964,Z1964⟩,⟨(R u120 Z2903 120),Z7661,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z277,(R (R Z4808 u78 78) u91 91),Z277,Z277⟩,⟨Z1175,(R Z5502 u91 91),Z1175,Z1175⟩,⟨Z2171,(R Z6814 u46 46),Z2171,Z2171⟩,Z3198⟩,⟨⟨(R Z491 u78 78),(R (R Z4959 u91 91) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5782,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u47 Z2404 47),(R Z7106 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3528⟩,⟨⟨Z748,(R Z5157 u109 109),Z748,Z748⟩,⟨Z1763,Z6054,Z1763,Z1763⟩,⟨(R u120 Z2693 120),(R Z7417 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4705,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1082,(R Z5396 u109 109),Z1082,Z1082⟩,⟨(R u47 Z1985 47),(R Z6490 u64 64),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u121 Z2936 121),(R Z7758 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z332,(R Z4857 u78 78),Z332,Z332⟩,⟨(R u120 Z1221 120),(R Z5687 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u47 Z2194 47),(R Z6897 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u120 Z3292 120)⟩,⟨⟨Z546,Z5011,Z546,Z546⟩,⟨(R u93 Z1535 93),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u47 Z2421 47),(R Z7189 u16 16),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3632⟩,⟨⟨(R u65 Z845 65),Z5186,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z6154 u46 46),Z1816,Z1816⟩,⟨(R u117 Z2744 117),(R Z7451 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4748 u78 78) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R Z5453 u91 91),Z1118,Z1118⟩,⟨Z2052,Z6634,Z2052,Z2052⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,Z5720,Z1331,Z1331⟩,⟨(R Z2241 u111 111),(R (R Z6945 u16 16) u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3376⟩,⟨⟨(R Z620 u29 29),(R (R Z5039 u112 112) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5850 u112 112) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2600,Z7270,Z2600,Z2600⟩,Z3692⟩,⟨⟨Z908,(R Z5261 u112 112),Z908,Z908⟩,⟨(R u68 Z1854 68),(R Z6234 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R (R Z7484 u16 16) u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4310,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5297 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u117 Z2847 117),(R Z7628 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R (R Z4791 u78 78) u109 109),Z228,Z228⟩,⟨Z1157,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1157,Z1157⟩,⟨(R u121 Z2125 121),(R Z6764 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3060⟩,⟨⟨Z440,(R Z4934 u124 124),Z440,Z440⟩,⟨(R u28 Z1418 28),Z5755,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7038 u16 16),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3446⟩,⟨⟨(R u47 Z723 47),(R Z5097 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1736,Z5998,Z1736,Z1736⟩,⟨Z2661,(R Z7369 u64 64),Z2661,Z2661⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4624 u109 109) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z5360 u124 124),Z1023,Z1023⟩,⟨Z1968,(R Z6434 u46 46),Z1968,Z1968⟩,⟨(R u120 Z2907 120),(R Z7672 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z290,(R Z4839 u78 78),Z290,Z290⟩,⟨Z1179,(R Z5660 u124 124),Z1179,Z1179⟩,⟨Z2176,Z6839,Z2176,Z2176⟩,(R Z3206 u125 125)⟩,⟨⟨Z514,(R Z4964 u91 91),Z514,Z514⟩,⟨Z1500,(R (R Z5789 u109 109) u112 112),Z1500,Z1500⟩,⟨(R u47 Z2408 47),(R Z7133 u46 46),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3539⟩,⟨⟨(R Z755 u111 111),Z5163,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1787,Z6078,Z1787,Z1787⟩,⟨(R u120 Z2705 120),(R Z7424 u16 16),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4724 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,Z5403,Z1093,Z1093⟩,⟨Z2007,Z6562,Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R Z7787 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4861 u78 78) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5692 u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2217,Z6910,Z2217,Z2217⟩,Z3337⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R Z5018 u124 124),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨(R u32 Z1558 32),(R (R Z5829 u109 109) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7195 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3639⟩,⟨⟨Z864,(R Z5213 u91 91),Z864,Z864⟩,⟨(R u4 Z1825 4),Z6178,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),(R (R Z7457 u16 16) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3935⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4753 u78 78) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z5461 u91 91) u124 124),Z1125,Z1125⟩,⟨(R Z2056 u56 56),(R Z6658 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2981 121)⟩,⟨⟨Z387,(R (R Z4895 u78 78) u124 124),Z387,Z387⟩,⟨(R Z1337 u92 92),(R (R Z5725 u109 109) u112 112),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2247,(R Z6970 u64 64),Z2247,Z2247⟩,Z3386⟩,⟨⟨(R u93 Z639 93),Z5049,(R u93 Z639 93),(R u93 Z639 93)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5861 u124 124),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2607,(R Z7294 u16 16),Z2607,Z2607⟩,Z3725⟩,⟨⟨Z915,(R Z5270 u112 112),Z915,Z915⟩,⟨(R u68 Z1862 68),Z6274,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),Z7510,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4112 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4194 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,Z5284,Z941,Z941⟩,⟨(R u53 Z1874 53),(R Z6302 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z7568,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4763 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1132,(R Z5468 u91 91),Z1132,Z1132⟩,⟨(R u120 Z2072 120),(R Z6694 u46 46),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z404 1),(R Z4906 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1346 28),(R Z5733 u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2259,Z6992,Z2259,Z2259⟩,Z3417⟩,⟨⟨Z669,(R Z5070 u124 124),Z669,Z669⟩,⟨(R u65 Z1689 65),Z5903,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z7302 u16 16),Z2634,Z2634⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4367 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5312,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z6382,Z1954,Z1954⟩,⟨(R u120 Z2895 120),Z7646,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z250,(R Z4797 u78 78),Z250,Z250⟩,⟨Z1163,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1163,Z1163⟩,⟨(R Z2157 u46 46),(R Z6784 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z462,(R Z4944 u109 109),Z462,Z462⟩,⟨(R u93 Z1479 93),(R Z5767 u109 109),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z7070 u16 16),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3495⟩,⟨⟨Z734,Z5137,Z734,Z734⟩,⟨Z1749,Z6022,Z1749,Z1749⟩,⟨Z2668,(R Z7391 u64 64),Z2668,Z2668⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4662 u112 112) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5382 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,Z6458,Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R (R Z7684 u46 46) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z306,(R Z4849 u78 78),Z306,Z306⟩,⟨(R u32 Z1184 32),(R Z5669 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2183,Z6861,Z2183,Z2183⟩,Z3244⟩,⟨⟨Z526,Z5001,Z526,Z526⟩,⟨(R u32 Z1515 32),(R Z5801 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 Z2413 47),(R Z7159 u46 46),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3586⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5171 u109 109),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1802,Z6114,Z1802,Z1802⟩,⟨(R u53 Z2735 53),(R Z7432 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4740 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R Z5416 u124 124),Z1105,Z1105⟩,⟨Z2026,Z6602,Z2026,Z2026⟩,⟨(R u57 Z2948 57),Z7810,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4874 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,Z5708,Z1288,Z1288⟩,⟨Z2230,(R Z6934 u16 16),Z2230,Z2230⟩,Z3353⟩,⟨⟨(R u68 Z581 68),Z5028,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1563 32),(R Z5837 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2560,(R Z7223 u46 46),Z2560,Z2560⟩,Z3651⟩,⟨⟨Z890,(R (R Z5219 u91 91) u124 124),Z890,Z890⟩,⟨(R u4 Z1834 4),Z6202,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z7474 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4250,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R (R Z5289 u109 109) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1900 117),(R Z6322 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7588,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4768 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1139,(R (R Z5473 u91 91) u109 109),Z1139,Z1139⟩,⟨(R u57 Z2095 57),(R Z6716 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z422 65),Z4920,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5740 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2270,(R Z7015 u64 64),Z2270,Z2270⟩,Z3424⟩,⟨⟨Z716,Z5086,Z716,Z716⟩,⟨(R u65 Z1700 65),Z5966,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z7328 u46 46),Z2646,Z2646⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4551,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R (R Z5319 u91 91) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z6402,Z1961,Z1961⟩,⟨(R u120 Z2900 120),(R Z7651 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z270,(R (R (R Z4805 u78 78) u91 91) u109 109),Z270,Z270⟩,⟨Z1167,(R (R Z5496 u91 91) u124 124),Z1167,Z1167⟩,⟨Z2164,(R (R Z6792 u16 16) u64 64),Z2164,Z2164⟩,(R Z3180 u64 64)⟩,⟨⟨Z482,(R Z4955 u91 91),Z482,Z482⟩,⟨(R u93 Z1487 93),(R Z5773 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z7077 u16 16),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3503⟩,⟨⟨Z742,(R Z5145 u124 124),Z742,Z742⟩,⟨Z1760,Z6038,Z1760,Z1760⟩,⟨Z2681,(R Z7402 u16 16),Z2681,Z2681⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4668 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R (R Z5390 u109 109) u112 112),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1977,Z6474,Z1977,Z1977⟩,⟨(R u121 Z2932 121),(R Z7740 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z328,(R Z4853 u78 78),Z328,Z328⟩,⟨(R u120 Z1212 120),(R Z5682 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,(R Z6877 u64 64),Z2187,Z2187⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R Z543 u91 91),(R Z5005 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1520,(R Z5815 u124 124),Z1520,Z1520⟩,⟨(R u47 Z2417 47),(R Z7173 u16 16),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3615⟩,⟨⟨(R u1 Z814 1),(R Z5177 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z6138,Z1813,Z1813⟩,⟨(R u117 Z2740 117),(R Z7447 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4744 u78 78) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,(R (R Z5446 u91 91) u109 109),Z1115,Z1115⟩,⟨Z2030,Z6622,Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z7835,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R Z5717 u109 109),Z1305,Z1305⟩,⟨(R Z2238 u111 111),(R Z6941 u16 16),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3372⟩,⟨⟨(R Z595 u92 92),(R Z5035 u109 109),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u93 Z1594 93),(R (R Z5844 u112 112) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2585,Z7248,Z2585,Z2585⟩,Z3689⟩,⟨⟨Z899,Z5257,Z899,Z899⟩,⟨(R u68 Z1848 68),(R Z6218 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7479 u16 16) u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4291,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5293 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1913 117),(R Z6342 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z7618,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4784 u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1153,Z1153⟩,⟨(R u121 Z2117 121),Z6734,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z430 65),Z4928,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5752,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7032 u46 46),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3430⟩,⟨⟨(R u47 Z720 47),(R (R Z5094 u91 91) u109 109),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1729,Z5982,Z1729,Z1729⟩,⟨Z2658,(R Z7358 u46 46),Z2658,Z2658⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4611 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5324 u91 91) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z6422,Z1965,Z1965⟩,⟨(R u120 Z2904 120),Z7662,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,(R (R Z5507 u91 91) u124 124),Z1176,Z1176⟩,⟨Z2173,Z6819,Z2173,Z2173⟩,Z3200⟩,⟨⟨(R Z492 u78 78),(R Z4960 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5786 u124 124),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u47 Z2405 47),Z7108,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3531⟩,⟨⟨Z752,(R Z5158 u112 112),Z752,Z752⟩,⟨Z1764,Z6066,Z1764,Z1764⟩,⟨(R u120 Z2698 120),(R Z7418 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4706,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R (R Z5400 u112 112) u124 124),Z1087,Z1087⟩,⟨(R u47 Z1986 47),Z6538,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2937 121),(R Z7762 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z333,(R Z4858 u78 78),Z333,Z333⟩,⟨(R u120 Z1224 120),(R Z5688 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u47 Z2196 47),(R Z6900 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z548 4),Z5012,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1544,(R (R Z5821 u109 109) u112 112),Z1544,Z1544⟩,⟨(R u47 Z2459 47),(R Z7190 u16 16),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3633⟩,⟨⟨(R u65 Z849 65),(R Z5191 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z6162,Z1817,Z1817⟩,⟨(R u117 Z2745 117),(R (R Z7452 u16 16) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4749 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,(R Z5455 u91 91),Z1119,Z1119⟩,⟨(R Z2053 u56 56),(R Z6638 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z4887 u78 78) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1334,(R Z5722 u124 124),Z1334,Z1334⟩,⟨Z2242,(R Z6958 u64 64),Z2242,Z2242⟩,Z3382⟩,⟨⟨Z621,(R Z5040 u112 112),Z621,Z621⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5851 u112 112) u124 124),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2601,Z7281,Z2601,Z2601⟩,Z3696⟩,⟨⟨Z911,(R Z5265 u124 124),Z911,Z911⟩,⟨(R u68 Z1857 68),Z6242,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4358 u91 91) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u4 Z978 4) 28),(R Z5300 u124 124),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨(R Z1945 u46 46),Z6362,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2848 117),(R (R Z7629 u46 46) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z242,(R (R Z4792 u78 78) u112 112),Z242,Z242⟩,⟨Z1158,(R (R Z5486 u91 91) u109 109),Z1158,Z1158⟩,⟨(R Z2131 u109 109),(R Z6775 u46 46),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u28 Z3067 28)⟩,⟨⟨Z447,Z4935,Z447,Z447⟩,⟨(R u93 Z1474 93),Z5756,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u47 Z2310 47),(R Z7049 u46 46),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3456⟩,⟨⟨(R u47 Z724 47),(R Z5101 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1738,Z6002,Z1738,Z1738⟩,⟨Z2662,(R Z7379 u46 46),Z2662,Z2662⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4637 u109 109) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5370 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,Z6442,Z1969,Z1969⟩,⟨(R u120 Z2908 120),Z7676,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z301,(R Z4843 u78 78),Z301,Z301⟩,⟨Z1180,Z5663,Z1180,Z1180⟩,⟨Z2177,(R Z6844 u46 46),Z2177,Z2177⟩,(R Z3208 u125 125)⟩,⟨⟨Z515,(R Z4965 u91 91),Z515,Z515⟩,⟨(R u32 Z1511 32),(R (R Z5793 u109 109) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u47 Z2409 47),(R Z7136 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3540⟩,⟨⟨(R Z756 u111 111),Z5164,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1789,(R Z6086 u46 46),Z1789,Z1789⟩,⟨(R Z2716 u124 124),(R Z7425 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4725 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1095,(R Z5405 u124 124),Z1095,Z1095⟩,⟨Z2009,(R Z6566 u64 64),Z2009,Z2009⟩,⟨(R u121 Z2944 121),(R (R Z7793 u46 46) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4865 u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R Z5695 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z6916 u64 64),Z2219,Z2219⟩,Z3339⟩,⟨⟨(R u4 Z561 4),(R Z5021 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1559 32),(R Z5830 u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7197 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3641⟩,⟨⟨Z882,(R (R Z5214 u91 91) u109 109),Z882,Z882⟩,⟨(R u4 Z1827 4),Z6182,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7460 u16 16) u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z3963 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4758 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R Z5463 u91 91),Z1126,Z1126⟩,⟨(R u120 Z2059 120),Z6666,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u1 Z389 1),(R Z4897 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1338 u92 92),(R Z5727 u109 109),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2248,Z6972,Z2248,Z2248⟩,Z3390⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5054 u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1659,(R Z5867 u124 124),Z1659,Z1659⟩,⟨Z2608,(R Z7295 u16 16),Z2608,Z2608⟩,Z3726⟩,⟨⟨Z916,(R Z5277 u109 109),Z916,Z916⟩,⟨(R u68 Z1863 68),(R Z6278 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z7511 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4196 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z942,(R (R Z5285 u109 109) u112 112),Z942,Z942⟩,⟨(R u53 Z1877 53),(R Z6310 u16 16),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2821 53),(R Z7574 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4765 u78 78) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,(R (R Z5470 u91 91) u124 124),Z1134,Z1134⟩,⟨(R Z2078 u112 112),(R (R Z6697 u46 46) u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z415 65),Z4911,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),(R (R Z5735 u112 112) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2264,(R Z7000 u64 64),Z2264,Z2264⟩,Z3418⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5072,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u65 Z1692 65),Z5954,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R (R Z7303 u16 16) u46 46),Z2635,Z2635⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4368 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 (R u4 Z987 4) 28),(R Z5316 u91 91),(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨Z1955,(R Z6386 u46 46),Z1955,Z1955⟩,⟨(R u120 Z2896 120),Z7647,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z251,(R Z4798 u78 78),Z251,Z251⟩,⟨Z1164,(R (R Z5492 u91 91) u112 112),Z1164,Z1164⟩,⟨(R Z2159 u46 46),(R Z6787 u16 16),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z464,(R Z4949 u124 124),Z464,Z464⟩,⟨(R u93 Z1481 93),(R Z5768 u112 112),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7072 u16 16),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3498⟩,⟨⟨Z736,(R Z5140 u109 109),Z736,Z736⟩,⟨Z1750,(R Z6026 u64 64),Z1750,Z1750⟩,⟨Z2669,(R Z7393 u46 46),Z2669,Z2669⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4663 u112 112) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5383 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z6462,Z1974,Z1974⟩,⟨(R u57 Z2921 57),Z7733,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z316,(R Z4850 u78 78),Z316,Z316⟩,⟨(R u32 Z1196 32),(R Z5673 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2184,(R Z6865 u46 46),Z2184,Z2184⟩,Z3246⟩,⟨⟨Z532,Z5002,Z532,Z532⟩,⟨(R u32 Z1516 32),(R Z5804 u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u47 Z2414 47),(R Z7163 u46 46),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3609⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5173 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1803,Z6118,Z1803,Z1803⟩,⟨(R u53 Z2736 53),(R (R Z7433 u16 16) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4741 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,Z5417,Z1108,Z1108⟩,⟨(R Z2027 u111 111),Z6606,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2949 57),(R Z7811 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4875 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u28 Z1299 28),(R Z5710 u112 112),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2235,(R Z6936 u16 16),Z2235,Z2235⟩,Z3355⟩,⟨⟨(R u68 Z583 68),(R (R Z5029 u109 109) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,(R Z5838 u112 112),Z1571,Z1571⟩,⟨Z2576,(R Z7226 u64 64),Z2576,Z2576⟩,Z3674⟩,⟨⟨Z892,(R Z5220 u91 91),Z892,Z892⟩,⟨(R u4 Z1836 4),Z6206,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),(R (R Z7475 u16 16) u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4252,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,(R Z5290 u109 109),Z966,Z966⟩,⟨(R u117 Z1903 117),(R Z6326 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7596 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4769 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,(R (R Z5474 u91 91) u112 112),Z1146,Z1146⟩,⟨(R u57 Z2100 57),(R Z6727 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z424 65),(R Z4922 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1396 28),(R Z5744 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2272,(R Z7021 u64 64),Z2272,Z2272⟩,Z3425⟩,⟨⟨Z717,Z5087,Z717,Z717⟩,⟨(R u65 Z1703 65),(R Z5970 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z7333,Z2647,Z2647⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4579 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R (R Z5320 u91 91) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6410,Z1962,Z1962⟩,⟨(R u120 Z2901 120),(R Z7656 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1169,(R Z5497 u91 91),Z1169,Z1169⟩,⟨Z2166,Z6798,Z2166,Z2166⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z487 u78 78),(R Z4957 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u93 Z1490 93),(R Z5776 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u47 Z2402 47),(R (R Z7078 u16 16) u46 46),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3505⟩,⟨⟨Z743,Z5147,Z743,Z743⟩,⟨Z1761,(R Z6042 u16 16),Z1761,Z1761⟩,⟨Z2690,(R (R Z7407 u16 16) u46 46),Z2690,Z2690⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4683 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u93 Z1069 93) 117),(R Z5391 u109 109),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨(R u47 Z1982 47),(R Z6478 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2933 121),(R Z7747 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z329,(R Z4854 u78 78),Z329,Z329⟩,⟨(R u120 Z1215 120),(R (R Z5684 u109 109) u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2188,(R (R Z6880 u46 46) u64 64),Z2188,Z2188⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R Z544 u91 91),(R Z5009 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u93 Z1531 93),Z5816,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u47 Z2418 47),(R Z7184 u46 46),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3619⟩,⟨⟨(R u65 Z840 65),(R Z5180 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6142,Z1814,Z1814⟩,⟨(R u117 Z2741 117),(R Z7448 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4745 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R (R Z5447 u91 91) u112 112),Z1116,Z1116⟩,⟨Z2032,(R Z6626 u64 64),Z2032,Z2032⟩,⟨(R u57 Z2954 57),(R (R Z7845 u46 46) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4881 u78 78) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,(R Z5718 u112 112),Z1320,Z1320⟩,⟨Z2239,(R (R Z6942 u16 16) u46 46),Z2239,Z2239⟩,Z3373⟩,⟨⟨Z599,(R Z5036 u112 112),Z599,Z599⟩,⟨(R u93 Z1595 93),(R Z5845 u112 112),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2598,(R Z7256 u64 64),Z2598,Z2598⟩,Z3690⟩,⟨⟨Z901,Z5259,Z901,Z901⟩,⟨(R u68 Z1851 68),Z6226,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7481 u16 16),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4302 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R Z5295 u112 112) u124 124),Z970,Z970⟩,⟨(R Z1919 u109 109),(R (R Z6346 u16 16) u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2845 117),(R Z7622 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4788 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1154,(R (R Z5482 u91 91) u109 109),Z1154,Z1154⟩,⟨(R u121 Z2119 121),(R Z6760 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z431 65),(R Z4929 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1409 28),(R Z5753 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2292 u124 124),(R (R Z7033 u46 46) u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3441⟩,⟨⟨(R u47 Z721 47),(R (R Z5095 u91 91) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1734,Z5990,Z1734,Z1734⟩,⟨Z2659,(R Z7361 u64 64),Z2659,Z2659⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4616,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5326 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,Z6426,Z1966,Z1966⟩,⟨(R u120 Z2905 120),Z7665,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4811 u78 78) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,(R Z5508 u91 91),Z1177,Z1177⟩,⟨Z2174,(R Z6825 u46 46),Z2174,Z2174⟩,Z3204⟩,⟨⟨Z493,(R Z4961 u91 91),Z493,Z493⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5787 u124 124),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u47 Z2406 47),(R Z7114 u46 46),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3536⟩,⟨⟨(R Z753 u111 111),Z5160,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u120 Z2699 120),(R (R Z7419 u16 16) u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4707,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R Z5401 u112 112),Z1088,Z1088⟩,⟨(R u47 Z1995 47),Z6550,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2938 121),(R (R Z7765 u46 46) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R Z4859 u78 78),Z334,Z334⟩,⟨(R Z1229 u96 96),(R (R Z5690 u112 112) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2198,(R Z6902 u16 16),Z2198,Z2198⟩,Z3323⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R Z5013 u109 109),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5822 u109 109) u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7192 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3635⟩,⟨⟨(R u65 Z851 65),(R Z5205 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z6166 u64 64),Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R Z7455 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4750 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R Z5456 u91 91) u109 109),Z1123,Z1123⟩,⟨(R Z2054 u56 56),Z6646,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4888 u78 78) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1335 u92 92),Z5723,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2243,Z6961,Z2243,Z2243⟩,Z3384⟩,⟨⟨(R Z624 u29 29),(R Z5041 u112 112),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5852 u112 112),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2602,(R Z7282 u64 64),Z2602,Z2602⟩,Z3710⟩,⟨⟨Z913,Z5267,Z913,Z913⟩,⟨(R u68 Z1859 68),Z6246,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R (R Z7488 u16 16) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4364 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5304 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),Z6370,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2890 120),Z7643,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z243,(R Z4793 u78 78),Z243,Z243⟩,⟨Z1160,(R (R Z5487 u91 91) u109 109),Z1160,Z1160⟩,⟨Z2136,(R Z6780 u16 16),Z2136,Z2136⟩,(R u28 Z3072 28)⟩,⟨⟨Z453,Z4936,Z453,Z453⟩,⟨(R u93 Z1475 93),(R Z5758 u124 124),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2320 u46 46),(R Z7053 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3488⟩,⟨⟨(R u47 Z725 47),(R Z5130 u109 109),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1743,Z6006,Z1743,Z1743⟩,⟨Z2663,(R Z7384 u46 46),Z2663,Z2663⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4644 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5375 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1970,(R Z6446 u64 64),Z1970,Z1970⟩,⟨(R u120 Z2909 120),(R Z7677 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z302,(R Z4844 u78 78),Z302,Z302⟩,⟨Z1181,(R Z5665 u112 112),Z1181,Z1181⟩,⟨Z2178,(R Z6847 u64 64),Z2178,Z2178⟩,(R Z3209 u125 125)⟩,⟨⟨Z517,Z4992,Z517,Z517⟩,⟨(R u32 Z1512 32),(R Z5795 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u47 Z2410 47),(R Z7141 u46 46),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3550⟩,⟨⟨(R Z757 u111 111),(R (R Z5165 u109 109) u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1790,(R Z6098 u64 64),Z1790,Z1790⟩,⟨(R u53 Z2721 53),(R Z7428 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4732,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,Z5407,Z1098,Z1098⟩,⟨Z2010,Z6570,Z2010,Z2010⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7802 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4868 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R Z5699 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z6917 u16 16),Z2223,Z2223⟩,Z3341⟩,⟨⟨(R u28 (R u4 Z566 4) 28),(R Z5022 u112 112),(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨(R u32 Z1560 32),(R Z5831 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7198 u16 16) u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3642⟩,⟨⟨Z885,(R (R Z5215 u91 91) u112 112),Z885,Z885⟩,⟨(R u4 Z1828 4),Z6186,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R (R Z7464 u16 16) u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4759 u78 78),Z175,Z175⟩,⟨Z1127,(R (R Z5465 u91 91) u109 109),Z1127,Z1127⟩,⟨(R u120 Z2062 120),(R Z6674 u46 46),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z2999⟩,⟨⟨(R u1 Z392 1),(R (R Z4901 u78 78) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,(R (R Z5729 u109 109) u124 124),Z1339,Z1339⟩,⟨Z2253,Z6976,Z2253,Z2253⟩,Z3412⟩,⟨⟨Z657,(R Z5055 u124 124),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z7297 u16 16),Z2611,Z2611⟩,Z3727⟩,⟨⟨Z917,(R Z5278 u112 112),Z917,Z917⟩,⟨(R u68 Z1864 68),Z6286,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z7530 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29376 ok29376)
