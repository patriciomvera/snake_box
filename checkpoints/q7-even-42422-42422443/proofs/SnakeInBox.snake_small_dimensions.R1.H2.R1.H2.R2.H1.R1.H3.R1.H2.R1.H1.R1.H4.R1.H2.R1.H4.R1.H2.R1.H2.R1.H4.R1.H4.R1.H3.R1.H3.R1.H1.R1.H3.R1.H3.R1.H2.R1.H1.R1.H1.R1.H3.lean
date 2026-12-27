import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34244 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211625) (lf 1153030369411907652) (lf 155653)) (node (lf 1351717) (lf 6442876956) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9371873833230728282170) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023323630321834) (lf 882793497290637324) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1384593) (lf 139647037456412) (lf 1384593) (lf 1384593)) (node (lf 11068532859376786292772) (lf 86865713987614) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12322920481182758551622) (lf 1035945568885276758) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811091) (lf 855771900063236116) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 117656804573236) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 9371783753541599313964) (lf 11879702697) (lf 11879702697)) (node (lf 103367511405016791359471638) (lf 137999447932950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3547567) (lf 140748227035162) (lf 3547567) (lf 3547567))) (node (node (lf 3959644179) (lf 1135024762768031830) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198956) (lf 8486466139891008454702) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876195) (lf 140752723509296) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 127558248300648) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 117653516058652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 112156629106752) (lf 14027399365) (lf 14027399365)) (node (lf 16980484269) (lf 122058408296460) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 1035914784774340638) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 927828389891932190) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 9372081023002843512934) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798679) (lf 1153029266679037972) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 102263507648570) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 963864884700430380) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 140752723329050) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 140752387784730) (lf 3260687) (lf 3260687))) (node (node (lf 1279072873654468620) (lf 1144039658604183652) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325179) (lf 1144016568389681204) (lf 17114325179) (lf 17114325179)) (node (lf 1062975421309026468) (lf 127558584074344) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178821) (lf 1153029267886997542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 8925904903) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 1035941170838618140) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 126450683084864) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 792721504877281294) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891648401540) (lf 1026915281966759980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 963857188119035934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 124809469067276) (lf 14027448465) (lf 14027448465)) (node (lf 208915598835820) (lf 1044923084547358742) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10256777031044749778950) (lf 113254932676615) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 101167016493206) (lf 95663954493486) (lf 101167016493206) (lf 101167016493206)) (node (lf 190221015138330) (lf 15235530912) (lf 190221015138330) (lf 190221015138330)) (node (lf 3375389) (lf 122057603153968) (lf 3375389) (lf 3375389))) (node (node (lf 122606352326807) (lf 1026907583170199580) (lf 122606352326807) (lf 122606352326807)) (node (lf 4765294659) (lf 1144027563506122804) (lf 4765294659) (lf 4765294659)) (node (lf 1621353596925313064) (lf 1022435875957178438) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3260753) (lf 1153049059767681072) (lf 3260753) (lf 3260753)))) (node (node (node (lf 204817) (lf 8926003228) (lf 204817) (lf 204817)) (node (lf 3154468899) (lf 1144040757645852700) (lf 3154468899) (lf 3154468899)) (node (lf 121509793849541) (lf 9371909871923351961676) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248886961) (lf 122058408312846) (lf 17248886961) (lf 17248886961))) (node (node (lf 7600770206283894702214) (lf 963865986829303854) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 7600842279266732589100) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832787653) (lf 1022438071222370318) (lf 14832787653) (lf 14832787653)) (node (lf 1720444884563640382) (lf 999913476552523798) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268893333) (lf 112159246516300) (lf 10268893333) (lf 10268893333)) (node (lf 11584834533905444192282) (lf 1026916379263500334) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202699579551) (lf 1022413883576811558) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309863) (lf 140750240350270) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 95661001654300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 963872580610555962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 614443) (lf 17181687907) (lf 614443) (lf 614443)) (node (lf 3539291) (lf 140750643232836) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286727) (lf 3391851) (lf 999920078051573848) (lf 286727)) (node (lf 88255274378863047984037892) (lf 139646432870428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 9371909862027747311674) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 140748226920460) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646761) (lf 86864908500999) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 1035914782559338526) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945547) (lf 9371972927815693402198) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056419) (lf 122056529313812) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 126452763508788) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 1026915279751872556) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881991) (lf 1022424877619511318) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227913) (lf 846777895350632474) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776331) (lf 125353251864672) (lf 102815008776331) (lf 102815008776331)) (node (lf 35738356244527) (lf 1035923578652721198) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 1022431476971077688) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 846773497975144484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 138546787123228) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 1144026463994478656) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 999907978323214348) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 1144001175697211422) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1035914782559436830) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 1022401787203895308) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15638143161) (lf 1153042460818767892) (lf 15638143161) (lf 15638143161))) (node (node (lf 83417800140907063963435012) (lf 1035930177937129530) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741415444) (lf 1026915279752134700) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1549287205854838808) (lf 124806919094328) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3195157) (lf 990882088713158692) (lf 3195157) (lf 3195157))) (node (node (lf 34636696870935) (lf 1144040758115811430) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 6442975284) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1022431477373730878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 140750106263600) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 94566925828124) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 1026938369496236060) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1144039658134208576) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927441) (lf 936836692953399310) (lf 16040927441) (lf 16040927441))) (node (node (lf 81604190059559036492267526) (lf 1135001673023848492) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155307) (lf 9371909846634584522782) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 1022398488803180558) (lf 1728595) (lf 1728595)) (node (lf 141304224653501) (lf 999890386807996438) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671546515) (lf 8926265408) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542185) (lf 7527109347266800336942) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 1022408385884373028) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 122058140024888) (lf 3408159) (lf 3408159))) (node (node (lf 87421577519247) (lf 783720896249823260) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161600707) (lf 1135024762163740724) (lf 14161600707) (lf 14161600707)) (node (lf 1908965) (lf 1022435876628267088) (lf 1908965) (lf 1908965)) (node (lf 3490135) (lf 7231979461982978293816) (lf 3490135) (lf 3490135)))) (node (node (node (lf 598057) (lf 112159246352412) (lf 598057) (lf 598057)) (node (lf 11611234467) (lf 774706003769131038) (lf 11611234467) (lf 11611234467)) (node (lf 130306960662733) (lf 9372081008709192351820) (lf 130306960662733) (lf 130306960662733)) (node (lf 1153052362330144944) (lf 999917874062229518) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1187857) (lf 1035923580733145134) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 8486285994806401679404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836757) (lf 140752723230734) (lf 14832836757) (lf 14832836757)) (node (lf 1153061709118423230) (lf 140752387751958) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10805780629) (lf 1135019265209892940) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648939) (lf 7600977388355065577518) (lf 103916399648939) (lf 103916399648939)) (node (lf 139652943757470) (lf 1022425978204897318) (lf 139652943757470) (lf 139652943757470)) (node (lf 3506477) (lf 122058945331268) (lf 3506477) (lf 3506477))) (node (node (lf 88521290481808) (lf 927837185984806940) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 1144016568389730362) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 846754804666581004) (lf 2056429) (lf 2056429)) (node (lf 3440993) (lf 122060556173404) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 963872580610506780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1144016568389992506) (lf 7047028805) (lf 7047028805)) (node (lf 1941733) (lf 999895883695128588) (lf 1941733) (lf 1941733))) (node (node (lf 1812062219) (lf 837756401169678366) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059277) (lf 7527109338470707314718) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 1135032458745249888) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 1153018271562596372) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 139646432870407) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 7600977387255553949740) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631447) (lf 124809469149206) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178765) (lf 990895282450038810) (lf 3178765) (lf 3178765))) (node (node (lf 102265185853578) (lf 138547391594592) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823350956079) (lf 9298194936729743179822) (lf 69823350956079) (lf 69823350956079)) (node (lf 107598678076773038304280644) (lf 138001461510206) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 1153025969217847332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 112156629106716) (lf 1384489) (lf 1384489)) (node (lf 5167996995) (lf 1135020364117164096) (lf 5167996995) (lf 5167996995)) (node (lf 7449731119) (lf 140752387670028) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136196747268) (lf 94566925893676) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 918821191845249054) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1022413881831981068) (lf 1712209) (lf 1712209)) (node (lf 15571026104) (lf 738678309885607958) (lf 15571026104) (lf 15571026104))) (node (node (lf 10268876947) (lf 1135009369739460666) (lf 10268876947) (lf 10268876947)) (node (lf 12819308695) (lf 8486529189186280128556) (lf 12819308695) (lf 12819308695)) (node (lf 14564384921) (lf 124807724400708) (lf 14564384921) (lf 14564384921)) (node (lf 3326229) (lf 103365234393126) (lf 3326229) (lf 3326229))) (node (node (lf 1288063580369010702) (lf 783713199668314140) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1144019321196232862) (lf 139646432968756) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407143297191) (lf 140752723623998) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 999907980739133488) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 95660598853639) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 125351037239324) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 927853679867445324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 999889286759481358) (lf 16040730801) (lf 16040730801))) (node (node (lf 81605370723245044522893318) (lf 95666571739182) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221927) (lf 1144001175227203614) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761491) (lf 137999447867406) (lf 1761491) (lf 1761491)) (node (lf 1153060609606910140) (lf 1153022669743390742) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7895918115861830975622) (lf 126452897726528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937216536) (lf 8412553062806469427246) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 68725987057741) (lf 1022421580024102948) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195173) (lf 118759873577048) (lf 3195173) (lf 3195173))) (node (node (lf 122606218076303) (lf 918828887084204060) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953832472922519257092) (lf 138546787385396) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908905) (lf 1022438076188426328) (lf 1908905) (lf 1908905)) (node (lf 3277145) (lf 1153040264211398712) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253511) (lf 9060483100) (lf 1253511) (lf 1253511)) (node (lf 12550791339) (lf 9371720695450234617886) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 9298122896727891165262) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153051262549885104) (lf 7010438369321756573716) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 3288473613) (lf 1144009971924451374) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 1026915279751774252) (lf 35737416622125) (lf 35737416622125)) (node (lf 120960776290452) (lf 1022424877485293588) (lf 120960776290452) (lf 120960776290452)) (node (lf 2105599) (lf 828750302701617178) (lf 2105599) (lf 2105599))) (node (node (lf 14563942553) (lf 1035941172919189582) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 9298077843139431333934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401323098192) (lf 1044959919260631078) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457327) (lf 140750777221190) (lf 3457327) (lf 3457327))) (node (node (lf 88521290481808) (lf 1035923578652311580) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023060679) (lf 8412634134196832010298) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 999881590043754508) (lf 2056431) (lf 2056431)) (node (lf 3424613) (lf 140753059151976) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1135009369000722460) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9371981919621785370682) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 999900281741705228) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 86870479077406) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 8486340030305348829214) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 1144052852273938528) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 990895282047385620) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 102263641604154) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 9371864818334892130348) (lf 12550824099) (lf 12550824099)) (node (lf 999917878962176150) (lf 124805308432410) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326221) (lf 999907979262738458) (lf 3326221) (lf 3326221))) (node (node (lf 51129237069845) (lf 139647037456480) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216705567) (lf 963872580610506804) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474179749) (lf 124809335242844) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 999895885439959078) (lf 3408193) (lf 3408193)))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 1144026463994478620) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 1035945568885194816) (lf 13893214411) (lf 13893214411)) (node (lf 1958063) (lf 999881590177972238) (lf 1958063) (lf 1958063))) (node (node (lf 774698310208405636) (lf 94567060209708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 25841409253391) (lf 7896134291938117009438) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502259728) (lf 1022424876948422668) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056379) (lf 103364831658006) (lf 2056379) (lf 2056379))) (node (node (lf 47830836371475) (lf 112159112134720) (lf 47830836371475) (lf 47830836371475)) (node (lf 12013854871) (lf 9372080991117006307372) (lf 12013854871) (lf 12013854871)) (node (lf 190221686292554) (lf 138002669240400) (lf 190221686292554) (lf 190221686292554)) (node (lf 3277079) (lf 140748629737510) (lf 3277079) (lf 3277079))) (node (node (lf 105014166282395) (lf 918821190502694940) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028280) (lf 1144026463994478644) (lf 175926223028280) (lf 175926223028280)) (node (lf 1908841) (lf 124809469526084) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 1153040263674527792) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204807) (lf 3489890311) (lf 204807) (lf 204807)) (node (lf 15637881001) (lf 1035953265466703900) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947084) (lf 963882476886474828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248919761) (lf 999895883829346318) (lf 17248919761) (lf 17248919761))) (node (node (lf 113810124955787) (lf 95666571837486) (lf 113810124955787) (lf 113810124955787)) (node (lf 96218744414351) (lf 9298194927933650157598) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 1022424877082640398) (lf 14430134419) (lf 14430134419)) (node (lf 210015244697710) (lf 140750106050582) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 5972893719) (lf 139647037456448) (lf 5972893719) (lf 5972893719)) (node (lf 1414164371814629418) (lf 918829986595995694) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16980353229) (lf 1022435873675477028) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 882809991307231294) (lf 3162407) (lf 3162407))) (node (node (lf 122608365592727) (lf 1026915279751708700) (lf 122608365592727) (lf 122608365592727)) (node (lf 13758963909) (lf 1144040757645852724) (lf 13758963909) (lf 13758963909)) (node (lf 909411) (lf 124809469722716) (lf 909411) (lf 909411)) (node (lf 3391835) (lf 990896384243367998) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253509) (lf 126452897726492) (lf 1253509) (lf 1253509)) (node (lf 6862972516324592599178) (lf 783713203023888414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 9371972923417646891086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 846761402273316884) (lf 958515) (lf 958515))) (node (node (lf 10805715087) (lf 112159112134708) (lf 10805715087) (lf 10805715087)) (node (lf 11215908654132681310224) (lf 837764095133827116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1761367) (lf 138003608666132) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 891800697484918810) (lf 3260675) (lf 3260675))) (node (node (lf 2080612379) (lf 117656804655190) (lf 2080612379) (lf 2080612379)) (node (lf 139100906021037) (lf 8486430111093989425198) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401323098192) (lf 1022431476434206768) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309873) (lf 122060287508568) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 4295393308) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 7896134307331279798330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859755) (lf 999883789067042828) (lf 1859755) (lf 1859755)) (node (lf 3424615) (lf 1153040264614051902) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 548869) (lf 3228009) (lf 140752388145222) (lf 548869)) (node (lf 55528357437477) (lf 125351036878876) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 963872581281824826) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 936836692819181580) (lf 1941613) (lf 1941613))) (node (node (lf 1646737) (lf 783713205506916382) (lf 1646737) (lf 1646737)) (node (lf 11068532859376786292748) (lf 927828389891833886) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12322920481182758551566) (lf 1135024762163822678) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811059) (lf 882793497827508244) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 8926265396) (lf 14026940557) (lf 14026940557)) (node (lf 11879702673) (lf 918828887084367916) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419007622332438) (lf 1022407285433204758) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 999889287564787738) (lf 3383707) (lf 3383707))) (node (node (lf 3959644171) (lf 1135024762902249558) (lf 3959644171) (lf 3959644171)) (node (lf 138551150198956) (lf 9298122879135705120814) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 140754334122032) (lf 1892579) (lf 1892579)) (node (lf 3227961) (lf 17181687968) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 6442975260) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270277) (lf 1026932871938015296) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 140750105968652) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476885643) (lf 1134993976442454046) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 963857187447767070) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491791) (lf 1022395190134030348) (lf 131406606491791) (lf 131406606491791)) (node (lf 17248887001) (lf 999907978860085268) (lf 17248887001) (lf 17248887001))) (node (node (lf 14161240211) (lf 102263641866298) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 8412679162496524402732) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348809) (lf 124805576917028) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 747687708834709540) (lf 3293455) (lf 3293455))) (node (node (lf 1279072873654419468) (lf 1144039658738401380) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105015911243935) (lf 112155286831156) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 17181728956) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 999907980068044838) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 138547391594503) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 1135020364117164060) (lf 7046832169) (lf 7046832169)) (node (lf 927853687049044106) (lf 138546787385408) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718383) (lf 103364831592462) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 1026915279751708679) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 8412679154799943008286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 138003608600588) (lf 14027432137) (lf 14027432137)) (node (lf 208915598835804) (lf 140748227002390) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 10256777031044682629126) (lf 117656670355520) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465954029718) (lf 1135002771930906670) (lf 104465954029718) (lf 104465954029718)) (node (lf 1810525) (lf 16846143648) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 140749300826160) (lf 3391773) (lf 3391773))) (node (node (lf 105014166282383) (lf 1035914782559158300) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 117654187327540) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 124809469542470) (lf 15638257893) (lf 15638257893)) (node (lf 3342673) (lf 990895284463304760) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335889) (lf 4295196679) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 1144052852273938460) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 1135019264605683788) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638077617) (lf 140750105985038) (lf 15638077617) (lf 15638077617))) (node (node (lf 7600842263877932630150) (lf 95666437881902) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 7895990184446622285868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832787605) (lf 124809469083662) (lf 14832787605) (lf 14832787605)) (node (lf 141304358756543) (lf 999920073622388758) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805780631) (lf 1026932874152804428) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 1035923578652459054) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699514015) (lf 1022418281623388198) (lf 140202699514015) (lf 140202699514015)) (node (lf 3375405) (lf 891820489096872004) (lf 3375405) (lf 3375405))) (node (node (lf 8191210140627843104910) (lf 837765192095219740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 102261024358458) (lf 1630279) (lf 1630279)) (node (lf 13355938164704931299370) (lf 17181728990) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3318163) (lf 140750777450566) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 1044957174105440348) (lf 155659)) (node (lf 125905692565667) (lf 102258876825628) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 1026922976333529146) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 999889286625263628) (lf 8389501005) (lf 8389501005))) (node (node (lf 7379454317793767374980) (lf 86870478716958) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 1134993975837884446) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 9298194958719975735382) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 140748226986004) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 138547391594548) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1035922479140831276) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1022425977131155478) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 8117396139432208695322) (lf 3260681) (lf 3260681))) (node (node (lf 837756402512576650) (lf 125353386082400) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244511) (lf 1135002771931267118) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731139018789) (lf 138003608961080) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 1153018272636338212) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 139646432968732) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 963883575726948416) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 999917873928011788) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 1144001175226662919) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1134993975837982750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 124805308317708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17181769944) (lf 140752387735572) (lf 17181769944) (lf 17181769944))) (node (node (lf 10182728842672787832836) (lf 1135009369000722437) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819308723) (lf 1035922479141093420) (lf 12819308723) (lf 12819308723)) (node (lf 1549291054346862616) (lf 15235252384) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3227925) (lf 122056797847588) (lf 3227925) (lf 3227925))) (node (node (lf 34636696870927) (lf 1144052852743716988) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 125351036977204) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 1022438074443595838) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 999903582692556848) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 94567060045852) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 1035945568885194780) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688581) (lf 1135033558256894016) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040927409) (lf 122056529264654) (lf 16040927409) (lf 16040927409))) (node (node (lf 81605370651179753903570950) (lf 1144008872278605868) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 1026907583170740254) (lf 97318524510351) (lf 97318524510351)) (node (lf 712787) (lf 1022399588314824718) (lf 712787) (lf 712787)) (node (lf 141304224522429) (lf 1153012774138593302) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 118208171532435) (lf 9060483136) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 7600896323561772761134) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369933) (lf 1022413883442593828) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 140749837697080) (lf 3490079) (lf 3490079))) (node (node (lf 105014032031895) (lf 94561490010140) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161633475) (lf 1144031961552699444) (lf 14161633475) (lf 14161633475)) (node (lf 15638241481) (lf 124809469624400) (lf 15638241481) (lf 15638241481)) (node (lf 3178841) (lf 999907981276004408) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 8412490003615593103390) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 963883576398102606) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469257216176) (lf 1153042460416114702) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1140973581) (lf 1135002772535476270) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 94562295382060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564237461) (lf 140754333843470) (lf 14564237461) (lf 14564237461)) (node (lf 1148555359906676926) (lf 738678310154043418) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416393365) (lf 1144026464464650316) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 7896125293534955274286) (lf 103916399648923) (lf 103916399648923)) (node (lf 139652943691934) (lf 1022431475763118118) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522861) (lf 140750643003460) (lf 3522861) (lf 3522861))) (node (node (lf 88521290481808) (lf 963865983540641820) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 7600977394952135344186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 720657313635139596) (lf 1941707) (lf 1941707)) (node (lf 3490145) (lf 1044956072446328924) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 1026913085091496068) (lf 102261024309276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 8486529196882861523002) (lf 5973352521) (lf 5973352521)) (node (lf 2072813) (lf 1153018271025725452) (lf 2072813) (lf 2072813))) (node (node (lf 2885902347) (lf 86870344597534) (lf 2885902347) (lf 2885902347)) (node (lf 103915728511141) (lf 7600896314765679738910) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945487) (lf 1144039658134208608) (lf 122609573945487) (lf 122609573945487)) (node (lf 1728691) (lf 846777894947979284) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 139647037456436) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 7896125292435443646508) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 138003608682518) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 122058408411162) (lf 3195149) (lf 3195149))) (node (node (lf 102264984453258) (lf 138547525812320) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823350956063) (lf 9371981913024715604014) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280612) (lf 124807724630084) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 999907979933827108) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1026932871938015260) (lf 2751782949) (lf 2751782949)) (node (lf 630859) (lf 1144027563506122816) (lf 630859) (lf 630859)) (node (lf 1958119) (lf 720657313769357326) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017453136398098436) (lf 837764097616855084) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 8486421095098641645598) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 1022418279878557708) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753059381432) (lf 747685509140365334) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 83572884127876) (lf 1144016568860000314) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416508055) (lf 9298185928430976794668) (lf 12416508055) (lf 12416508055)) (node (lf 1777865) (lf 138001863934020) (lf 1777865) (lf 1777865)) (node (lf 3162391) (lf 855775199403425830) (lf 3162391) (lf 3162391))) (node (node (lf 1288063580368977934) (lf 86864908501020) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 35738356228145) (lf 963882476215304244) (lf 35738356228145) (lf 35738356228145)) (node (lf 1071984270166999238) (lf 1022425980218163268) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3457357) (lf 1153030368069730352) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 95666571690012) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 126450683084828) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 8486430127586663841868) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248919785) (lf 999890386271125518) (lf 17248919785) (lf 17248919785))) (node (node (lf 96217938927759) (lf 837765197128482862) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 8486529181489698734110) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728707) (lf 1022408384407977998) (lf 1728707) (lf 1728707)) (node (lf 1153060609606779068) (lf 855787293360242710) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1253401) (lf 138547391594560) (lf 1253401) (lf 1253401)) (node (lf 1515689) (lf 8486340039101441851438) (lf 1515689) (lf 1515689)) (node (lf 53332555702301) (lf 1022424878559035428) (lf 53332555702301) (lf 53332555702301)) (node (lf 3227941) (lf 120958896832604) (lf 3227941) (lf 3227941))) (node (node (lf 122608365592731) (lf 927836086473162780) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940561512800755716) (lf 139646433230900) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909421) (lf 124809469689944) (lf 909421) (lf 909421)) (node (lf 3293529) (lf 140752388030520) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1384583) (lf 125353251864604) (lf 1384583) (lf 1384583)) (node (lf 11745452171) (lf 6862972508620426952734) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 9371909873022863589454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 1153003977911222292) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 102263507337268) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 1135001672419278892) (lf 35737416622121) (lf 35737416622121)) (node (lf 118761350267028) (lf 1022425976996937748) (lf 118761350267028) (lf 118761350267028)) (node (lf 2105597) (lf 103364831690778) (lf 2105597) (lf 2105597))) (node (node (lf 14564139161) (lf 1135020364721520718) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 9371864819434403758126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556802136) (lf 1022418282294476848) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178801) (lf 972891879459455056) (lf 3178801) (lf 3178801))) (node (node (lf 10805772432) (lf 1135002771930857500) (lf 10805772432) (lf 10805772432)) (node (lf 118211393151171) (lf 8486421110491804434490) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 720660612170072076) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 1153029269497610302) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 1144016568389681180) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 9372080998813587701818) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 855787292689154060) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 1026907585385365534) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 9297996769550045495326) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439694991) (lf 9298194966416557129828) (lf 122609439694991) (lf 122609439694991)) (node (lf 7852564533) (lf 122058408362004) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 918836587491065914) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 927836087681400876) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 1022424877887946778) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162383) (lf 999917874867535898) (lf 3162383) (lf 3162383))) (node (node (lf 51129237069837) (lf 1035953267547095140) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216607263) (lf 102261024309300) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062977070778040516) (lf 138003474776156) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506497) (lf 1153018272770555942) (lf 3506497) (lf 3506497)))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 963883575726948380) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1135024762163740736) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 1153003977508569102) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 918828890909671468) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770743823) (lf 927828391100006430) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448525) (lf 1022425976460066828) (lf 14027448525) (lf 14027448525)) (node (lf 2072701) (lf 855771900197453846) (lf 2072701) (lf 2072701))) (node (node (lf 10256524826167014998022) (lf 112155286831111) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819161239) (lf 837765192095268910) (lf 12819161239) (lf 12819161239)) (node (lf 190221686292506) (lf 124809066578008) (lf 190221686292506) (lf 190221686292506)) (node (lf 3293463) (lf 103365905481776) (lf 3293463) (lf 3293463))) (node (node (lf 122606352326811) (lf 927828389891653660) (lf 122606352326811) (lf 122606352326811)) (node (lf 175926223028272) (lf 963883575726948404) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498697) (lf 1044959921273897028) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490127) (lf 999920075367219248) (lf 3490127) (lf 3490127)))) (node (node (node (lf 335879) (lf 9060122652) (lf 335879) (lf 335879)) (node (lf 1400875) (lf 1135032458745249820) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 8412679180088710447180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919729) (lf 1153018271159943182) (lf 17248919729) (lf 17248919729))) (node (node (lf 113811198697611) (lf 918829990421299246) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105904783) (lf 9372080983420424912926) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832836819) (lf 1022425976594284558) (lf 14832836819) (lf 14832836819)) (node (lf 1720444884563640382) (lf 999906879482658838) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3825410069) (lf 963882479369502796) (lf 3825410069) (lf 3825410069)) (node (lf 1414164371814629402) (lf 927837185984954414) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16913244364) (lf 124809469263908) (lf 16913244364) (lf 16913244364)) (node (lf 3211559) (lf 990896382364319806) (lf 3211559) (lf 3211559))) (node (node (lf 122608365592719) (lf 1035922479140667420) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907840344261) (lf 1144052852273938484) (lf 125907840344261) (lf 125907840344261)) (node (lf 909387) (lf 1044959922884509788) (lf 909387) (lf 909387)) (node (lf 3440987) (lf 122058542907454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384581) (lf 138547525812252) (lf 1384581) (lf 1384581)) (node (lf 1417261) (lf 8486285987109820284958) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 9298194954321929224270) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 999883789603913748) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 113258623778868) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526761) (lf 8412553061706957799468) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 1044959918052671508) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 990879889287249946) (lf 3326211) (lf 3326211))) (node (node (lf 3959660571) (lf 1026938371710943318) (lf 3959660571) (lf 3959660571)) (node (lf 12685099180) (lf 9298086850338686091310) (lf 12685099180) (lf 12685099180)) (node (lf 1859683) (lf 1022435874480783408) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 140751985180760) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 112155286732828) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 927843784262795322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056395) (lf 792721504743063564) (lf 2056395) (lf 2056395)) (node (lf 3457383) (lf 999920076306743358) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 1153042464845299792) (lf 90119)) (node (lf 55528894341157) (lf 126450682724380) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 8486466146488078221370) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 990879888347725836) (lf 8389501029) (lf 8389501029))) (node (node (lf 1384601) (lf 783713205641134110) (lf 1384601) (lf 1384601)) (node (lf 11068532857727317475340) (lf 86867861471262) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12322920480632667160590) (lf 1144031961552781398) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 679987) (lf 972865490375082004) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 9060483124) (lf 11879587985) (lf 11879587985)) (node (lf 11879686313) (lf 963864884029161516) (lf 11879686313) (lf 11879686313)) (node (lf 122610110882003) (lf 1022408384944848918) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178761) (lf 846773497304055834) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 1144031962022789206) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16912982188) (lf 9371909855430677545006) (lf 16912982188) (lf 16912982188)) (node (lf 1859779) (lf 124807187726392) (lf 1859779) (lf 1859779)) (node (lf 3277113) (lf 140753058922600) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 125351036977180) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 1035940071326974016) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 7231979437793722482700) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 1134993975837704199) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 86867861569566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 1022398488668962828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248886969) (lf 999917874464882708) (lf 17248886969) (lf 17248886969))) (node (node (lf 7748434236364146507923) (lf 1026922978548154426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 9298122878036193493036) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348761) (lf 124805711134758) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326223) (lf 103365100175396) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1135033558861054054) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 113254932676660) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 17181925564) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293509) (lf 990895283926433840) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1613957) (lf 86870344319004) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 1144027563506122780) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 139646433230912) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 855771899660582926) (lf 16040714415) (lf 16040714415))) (node (node (lf 43433863553039) (lf 1026915282100977708) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 8486466131094915432478) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432081) (lf 1044959917515800588) (lf 14027432081) (lf 14027432081)) (node (lf 208915598770268) (lf 999889287296352278) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 10671562903) (lf 117653516058631) (lf 10671562903) (lf 10671562903)) (node (lf 104465551376534) (lf 1144009971319865390) (lf 104465551376534) (lf 104465551376534)) (node (lf 6510321741) (lf 127558583844968) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 972878685319921720) (lf 3490077) (lf 3490077))) (node (node (lf 122606352326799) (lf 1134993975837704220) (lf 122606352326799) (lf 122606352326799)) (node (lf 13624713411) (lf 1026938369496236084) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 138003609075782) (lf 15638257893) (lf 15638257893)) (node (lf 3424599) (lf 122058408656952) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598033) (lf 9060220956) (lf 598033) (lf 598033)) (node (lf 3959775267) (lf 6862963501421172195358) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301381) (lf 1144026463994642508) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248690353) (lf 999903580410855438) (lf 17248690353) (lf 17248690353))) (node (node (lf 7600842271574581174406) (lf 95666572099630) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 783720899605282860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14161584277) (lf 138003608616974) (lf 14161584277) (lf 14161584277)) (node (lf 1153061709118554334) (lf 1153042460952985622) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12416393367) (lf 1026932871938015239) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 1135002771931004974) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943757518) (lf 124807187578918) (lf 139652943757518) (lf 139652943757518)) (node (lf 3440941) (lf 936856485370658884) (lf 3440941) (lf 3440941))) (node (node (lf 8191210140627843072142) (lf 95661806960668) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 56630687899719) (lf 1035930175722225722) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 17181925598) (lf 1958125) (lf 1958125)) (node (lf 3375457) (lf 140751448539216) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 140752388325468) (lf 286731)) (node (lf 125905692598437) (lf 918836583665713180) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416069) (lf 1035930175722487866) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 1153011673955860492) (lf 8389500973) (lf 8389500973))) (node (node (lf 1006739467) (lf 837756401035460638) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 1144001175226843166) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 9371981935014948159574) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056371) (lf 846773496901402644) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 138547525812276) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1135001672419377196) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1022431474689376278) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 999900282681229338) (lf 3293449) (lf 3293449))) (node (node (lf 86871821664394) (lf 126452763508832) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823350956091) (lf 1144009971320225838) (lf 69823350956091) (lf 69823350956091)) (node (lf 59930162274341) (lf 140752723574840) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 122058408493092) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 927853678659469340) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 113256140750912) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 999920072951300108) (lf 8523735119) (lf 8523735119))) (node (node (lf 80999653353768227677749252) (lf 1144001175831429150) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1144001175226941470) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 1022407284762116108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17181769912) (lf 1153049057888632852) (lf 17181769912) (lf 17181769912))) (node (node (lf 10182836929063844724740) (lf 1135009369605242938) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606359) (lf 1135001672419639340) (lf 12416606359) (lf 12416606359)) (node (lf 1777879) (lf 16845865120) (lf 1777879) (lf 1777879)) (node (lf 3277077) (lf 1044925284241702948) (lf 3277077) (lf 3277077))) (node (node (lf 34636696838159) (lf 1144052852877934716) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 126450682822708) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 124809469476926) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 1153025970023153712) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 95660598853637) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 1135024762163740700) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1144040757645852736) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936145) (lf 1044923084010487822) (lf 17248936145) (lf 17248936145))) (node (node (lf 81605370723237347941498886) (lf 1144008872412823596) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 1035914782559698974) (lf 105015240155303) (lf 105015240155303)) (node (lf 680003) (lf 1022401787338113038) (lf 680003) (lf 680003)) (node (lf 139104127525053) (lf 999895884366217238) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429642899) (lf 125353251864640) (lf 14429642899) (lf 14429642899)) (node (lf 11511056563710483300376) (lf 7896044228741662457902) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6241755165) (lf 1022418281489170468) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 104466222415934) (lf 3522847) (lf 3522847))) (node (node (lf 122606218076311) (lf 837764092583575580) (lf 122606218076311) (lf 122606218076311)) (node (lf 8338874188302428700867) (lf 125351037239348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241449) (lf 138003609157712) (lf 15638241449) (lf 15638241449)) (node (lf 3211609) (lf 1153030368606601272) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1106053) (lf 117656670355484) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 8486276979910565527582) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 8412679181188222074958) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362329948336) (lf 140752387686414) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 3288473615) (lf 1135002772669693998) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 963864884029063212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672917) (lf 124805308383252) (lf 14832672917) (lf 14832672917)) (node (lf 17249067261) (lf 747685509408800794) (lf 17249067261) (lf 17249067261))) (node (node (lf 14563877013) (lf 1144026464598868044) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276715) (lf 918829987938271278) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144036915261587614) (lf 1022435873809694758) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3359023) (lf 936857584882286662) (lf 3359023) (lf 3359023))) (node (node (lf 10805821592) (lf 95663954444316) (lf 10805821592) (lf 10805821592)) (node (lf 98531217821732469624815622) (lf 7896125300132025040954) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 6789068428839538032652) (lf 1941675) (lf 1941675)) (node (lf 3514795) (lf 140752253845596) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 1026922976333217820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047094345) (lf 9371972912422530613306) (lf 7047094345) (lf 7047094345)) (node (lf 1941709) (lf 846777894411108364) (lf 1941709) (lf 1941709))) (node (node (lf 9597722763) (lf 86870478815262) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 837756398552432670) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 1135033558256894048) (lf 131405666967695) (lf 131405666967695)) (node (lf 137454121795762) (lf 8117396136133673811988) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10403094675) (lf 102263507386426) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 918828888426643500) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 1044959918186889238) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 140750106083354) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 139646903238752) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576082975) (lf 9372080992216517935150) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 124807858847814) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 999917875538624548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 1035940071326973980) (lf 3288670247) (lf 3288670247)) (node (lf 5167996939) (lf 117654187327552) (lf 5167996939) (lf 5167996939)) (node (lf 2089199) (lf 999880490666328078) (lf 2089199) (lf 2089199))) (node (node (lf 112711552835723) (lf 94566925991980) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 9298077834343338311710) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 124807187365900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2072827) (lf 792721505414152214) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 1144016568389681159) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 9371972904725949218860) (lf 12819259559) (lf 12819259559)) (node (lf 1777817) (lf 124807858618438) (lf 1777817) (lf 1777817)) (node (lf 3211543) (lf 122056932065318) (lf 3211543) (lf 3211543))) (node (node (lf 88521357615255) (lf 837756396002066460) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441187619047669808) (lf 112156629106740) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1071984270166999206) (lf 1022431477776384068) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539277) (lf 1153035865627951152) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1630343) (lf 3489890309) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 138546787385372) (lf 12416589993) (lf 12416589993)) (node (lf 59928820162573) (lf 9298086866831360507980) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906709713) (lf 1153012773601722382) (lf 15906709713) (lf 15906709713))) (node (node (lf 113810124972175) (lf 95666437619758) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458762415) (lf 9298185920734395400222) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728659) (lf 1022413881966198798) (lf 1728659) (lf 1728659)) (node (lf 1139548160517701820) (lf 990895282181603350) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1677910037) (lf 139646903238720) (lf 1677910037) (lf 1677910037)) (node (lf 1515673) (lf 9297996778346138517550) (lf 1515673) (lf 1515673)) (node (lf 68725987057693) (lf 1022425978070679588) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260709) (lf 14899708064) (lf 3260709) (lf 3260709))) (node (node (lf 105014031999119) (lf 963864884028997660) (lf 105014031999119) (lf 105014031999119)) (node (lf 13758931139) (lf 1144039658134208564) (lf 13758931139) (lf 13758931139)) (node (lf 893003) (lf 138003609223256) (lf 893003) (lf 893003)) (node (lf 3342681) (lf 882809993186279486) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646727) (lf 125353386082332) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 783713200876404766) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1135020364117311566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 720660612706942996) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 8926003252) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1144008871808237612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960373522580) (lf 1022431474555158548) (lf 120960373522580) (lf 120960373522580)) (node (lf 3162371) (lf 855771900465889306) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1144027563976278094) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 7896134300734210031662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556802128) (lf 1022424879364341808) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211569) (lf 122059750637648) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 1144009971319816220) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 9298077849736501100602) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 6789095450437302304780) (lf 1958059) (lf 1958059)) (node (lf 3359079) (lf 999907981678657598) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 112155286831132) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 927853678659469376) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 936852085981970444) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403045515) (lf 1035914784640122910) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 9371783745845017919518) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491847) (lf 9371981942711529554020) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523800679) (lf 140750106034196) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 963872580610506759) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 8412643133699505373228) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917878962077846) (lf 1022431474957811738) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211535) (lf 999920073890824218) (lf 3211535) (lf 3211535))) (node (node (lf 51129237020685) (lf 1035953267681312868) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 1035930175722176564) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 15235530940) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522881) (lf 140750106181670) (lf 3522881) (lf 3522881)))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 113256140750876) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1144031961552699456) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 720660612304289806) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046280383705464964) (lf 918828887084204039) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 9298086841542593069086) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 1022431474018287628) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329366109) (lf 891800697216483350) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84023517438318590189256710) (lf 112159246352448) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104465954128038) (lf 95661807009838) (lf 104465954128038) (lf 104465954128038)) (node (lf 190221686226970) (lf 138003206111320) (lf 190221686226970) (lf 190221686226970)) (node (lf 3326231) (lf 936845490254381104) (lf 3326231) (lf 3326231))) (node (node (lf 88521357582479) (lf 963857187447488540) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926222979120) (lf 1035941170838618164) (lf 175926222979120) (lf 175926222979120)) (node (lf 57731273498665) (lf 140752723673156) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178833) (lf 1153042462697816112) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598023) (lf 102263507337244) (lf 598023) (lf 598023)) (node (lf 3154485291) (lf 1144039658134208540) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 8486466156383682871372) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906513073) (lf 999900281875922958) (lf 15906513073) (lf 15906513073))) (node (node (lf 113811198828687) (lf 927837189676056622) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 6862972516317008347180) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352197) (lf 1022431474152505358) (lf 14564352197) (lf 14564352197)) (node (lf 210015244697662) (lf 1153029266813255702) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5972893717) (lf 963882479503720524) (lf 5972893717) (lf 5972893717)) (node (lf 1414164371814563866) (lf 963865983540789294) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202699579599) (lf 1044959919126413348) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227943) (lf 122058542678078) (lf 3227943) (lf 3227943))) (node (node (lf 7010483411371519295630) (lf 1135001672419213340) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15369576645) (lf 918836583665762362) (lf 15369576645) (lf 15369576645)) (node (lf 909355) (lf 140752723869788) (lf 909355) (lf 909355)) (node (lf 3473755) (lf 1044939579771912254) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646725) (lf 139646903238684) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 9297942726354516951070) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9372081009808703979598) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 828750302298963988) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 113258757996596) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526737) (lf 8486340038001930223660) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104419557713788998) (lf 140752723279892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3416479) (lf 122056529362970) (lf 3416479) (lf 3416479))) (node (node (lf 2080595987) (lf 1035945570965700694) (lf 2080595987) (lf 2080595987)) (node (lf 138551150198956) (lf 9371873826633658515502) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 124809469362224) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 122060555944028) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 113254932578332) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 8486430117691059191866) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 103364831576076) (lf 2056363) (lf 2056363)) (node (lf 3506535) (lf 140752388079678) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 155655) (lf 3359083) (lf 140752388227152) (lf 155655)) (node (lf 88253503491431971867082756) (lf 138546787024924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 9298122885732774887482) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 122056529248268) (lf 7315693645) (lf 7315693645))) (node (node (lf 1646745) (lf 86870344499230) (lf 1646745) (lf 1646745)) (node (lf 11068532859376786243596) (lf 1026907583170379806) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858300615) (lf 8486529212276024311894) (lf 114912858300615) (lf 114912858300615)) (node (lf 13651122103079349665842) (lf 990879888884596756) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027071633) (lf 125353251864628) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 94564442964012) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 1022413882503069718) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 1153018271965249562) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 1144031962157006934) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 1026916379263762478) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1022424879901212728) (lf 1859747) (lf 1859747)) (node (lf 3309881) (lf 1153012775078117412) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 126450682822684) (lf 15503532199) (lf 15503532199)) (node (lf 14564335817) (lf 1135019264605519936) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 8117423153333391573004) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 1134993976576671774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 1026907583170478110) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 1022399588180606988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248755897) (lf 999920073488171028) (lf 17248755897) (lf 17248755897))) (node (node (lf 1220629) (lf 1035930177802911802) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 9371909854331165917228) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691792317210438467608) (lf 124806382223408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178773) (lf 882795697656070180) (lf 3178773) (lf 3178773))) (node (node (lf 17044242358287) (lf 1135033558995271782) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866527) (lf 117653516058676) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 1022424880303865918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342661) (lf 122058408591408) (lf 3342661) (lf 3342661)))) (node (node (node (lf 122887) (lf 86870478536732) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 117654187327516) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 1035953265466703936) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248936169) (lf 891800696679612430) (lf 17248936169) (lf 17248936169))) (node (node (lf 43433863667727) (lf 1035922481221517356) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 9298122870339612098590) (lf 97318524510375) (lf 97318524510375)) (node (lf 941365585509941392) (lf 140752723214348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436585663037532) (lf 1153011674626949142) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14429659287) (lf 117656804573248) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 837765192497971246) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 17181728928) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 990893083829436472) (lf 3522845) (lf 3522845))) (node (node (lf 122608365609119) (lf 1144001175226662940) (lf 122608365609119) (lf 122608365609119)) (node (lf 13624729795) (lf 1035945568885194804) (lf 13624729795) (lf 13624729795)) (node (lf 1908967) (lf 1044959921408114758) (lf 1908967) (lf 1908967)) (node (lf 3473751) (lf 140750106329144) (lf 3473751) (lf 3473751)))) (node (node (node (lf 335897) (lf 112159112134684) (lf 335897) (lf 335897)) (node (lf 11745468587) (lf 7895981169550786134046) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 9371972922318135263308) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153052362330144976) (lf 1153030365788028942) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7600842271574514024582) (lf 1026916381478387758) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 8412499018511429255212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836805) (lf 1044959917650018318) (lf 14832836805) (lf 14832836805)) (node (lf 1153061709118554302) (lf 1044957169407819798) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14563877015) (lf 1035940073407561804) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 1144009971319963694) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609909481630) (lf 1022424878693253158) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457325) (lf 972885282389688388) (lf 3457325) (lf 3457325))) (node (node (lf 8191210140077751713934) (lf 918829986595848220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630687948871) (lf 1135009369000771642) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 720654015100207116) (lf 1941731) (lf 1941731)) (node (lf 3408225) (lf 140751985410136) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 774711505958748292) (lf 927843783054671900) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286981) (lf 1135009369001033786) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 846773496364531724) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812045835) (lf 837756396002066439) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 837756396404949022) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 9372081014206750490710) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859795) (lf 999895884231999508) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 139646903238708) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 1144008871808335916) (lf 3959840803) (lf 3959840803)) (node (lf 122609976631495) (lf 1022438071759241238) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 855787293628678170) (lf 3326217) (lf 3326217))) (node (node (lf 102265185853586) (lf 126452897726560) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738356146207) (lf 9371972905825460846638) (lf 35738356146207) (lf 35738356146207)) (node (lf 64328208785445) (lf 124807321976894) (lf 64328208785445) (lf 64328208785445)) (node (lf 3473723) (lf 140750106165284) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 963882476215304220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 1035941170838618176) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 1153042460281896972) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 783720902088310828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 7896125284738862252062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 1022408384273760268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181638840) (lf 720660612841160726) (lf 17181638840) (lf 17181638840))) (node (node (lf 10182836931263069331460) (lf 1135009369000722439) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819308711) (lf 1144008871808598060) (lf 12819308711) (lf 12819308711)) (node (lf 14564384969) (lf 124807321747518) (lf 14564384969) (lf 14564384969)) (node (lf 3293461) (lf 140748495519780) (lf 3293461) (lf 3293461))) (node (node (lf 1288063580369010710) (lf 774706000279355420) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 140200551768223) (lf 138546787123252) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608413863) (lf 138003609010238) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 1153029268558086192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171591) (lf 95666437472284) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 1144031961552699420) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688525) (lf 1144052852273938496) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248936113) (lf 140748226936846) (lf 17248936113) (lf 17248936113))) (node (node (lf 81605370723245044590043142) (lf 95666437521454) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 1134993975838244894) (lf 97318524477583) (lf 97318524477583)) (node (lf 679955) (lf 124805308334094) (lf 679955) (lf 679955)) (node (lf 1153060609606910172) (lf 1153018271696814102) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429708439) (lf 126452763508800) (lf 14429708439) (lf 14429708439)) (node (lf 1405154423310975000) (lf 837765194645454894) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8389369885) (lf 124807187562532) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 114361827065936) (lf 3178789) (lf 3178789))) (node (node (lf 105014032031887) (lf 94562295316508) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 126450683084852) (lf 1613893) (lf 1613893)) (node (lf 1908937) (lf 1044959922079203408) (lf 1908937) (lf 1908937)) (node (lf 3227993) (lf 999917876880801848) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187975) (lf 8926265372) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 9297933719155262193694) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 8486466157483194499150) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362061512880) (lf 720658413683654676) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 5435957263) (lf 1144009971790233646) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 94564442865708) (lf 1450033) (lf 1450033)) (node (lf 120960776290500) (lf 124807187431444) (lf 120960776290500) (lf 120960776290500)) (node (lf 17249067261) (lf 792721505682587674) (lf 17249067261) (lf 17249067261))) (node (node (lf 12416458905) (lf 963883579015348302) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 8486421103894734667822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 138003608813606) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408175) (lf 122059079548998) (lf 3408175) (lf 3408175))) (node (node (lf 10805821584) (lf 1026916379263352860) (lf 10805821584) (lf 10805821584)) (node (lf 118211393167559) (lf 918836585008037946) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958115) (lf 999880490532110348) (lf 1958115) (lf 1958115)) (node (lf 3375461) (lf 17181687996) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284316102788) (lf 1035930175722176540) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047159881) (lf 9298194943326812946490) (lf 7047159881) (lf 7047159881)) (node (lf 1941677) (lf 8117396131735627300876) (lf 1941677) (lf 1941677))) (node (node (lf 10403029131) (lf 963857187447488519) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 8412553054010376405022) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439695047) (lf 1144040757645852768) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389566565) (lf 855787293226024980) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013707411) (lf 102258876825607) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 8412634126500250615852) (lf 1466515) (lf 1466515)) (node (lf 999917878962176198) (lf 140752723296278) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260685) (lf 999903581216161818) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 139646433230855) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 102258876825652) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132901) (lf 124808529936464) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375425) (lf 140752387866660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 1135019264605519900) (lf 3825541159) (lf 3825541159)) (node (lf 647243) (lf 1026938369496236096) (lf 647243) (lf 647243)) (node (lf 1958095) (lf 720658413281001486) (lf 1958095) (lf 1958095))) (node (node (lf 112711552868493) (lf 94562295316487) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 9371864810638310735902) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 1022421578413490188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089211) (lf 828750302433181718) (lf 2089211) (lf 2089211))) (node (node (lf 47830836387863) (lf 1144016568994218042) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819259543) (lf 9371981911925203976236) (lf 12819259543) (lf 12819259543)) (node (lf 5570650139) (lf 124808529707088) (lf 5570650139) (lf 5570650139)) (node (lf 3227927) (lf 1044926383753330726) (lf 3227927) (lf 3227927))) (node (node (lf 88521357615247) (lf 86865713807388) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441187619047669808) (lf 1135019264605519924) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1071983720075411622) (lf 1022435875822960708) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359055) (lf 999917876343930928) (lf 3359055) (lf 3359055)))) (node (node (node (lf 139271) (lf 8925904924) (lf 139271) (lf 139271)) (node (lf 15637815465) (lf 139646433230876) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 9371873843126332932172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906709681) (lf 7674638246268285353998) (lf 15906709681) (lf 15906709681))) (node (node (lf 113811198713999) (lf 95661806960647) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221903) (lf 9371972897029367824414) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 124807187382286) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 122058408378390) (lf 2089087) (lf 2089087))) (node (node (lf 3825410071) (lf 139646432968711) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 9371783754641110941742) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 1022431475628900388) (lf 68725718491165) (lf 68725718491165)) (node (lf 3309861) (lf 17181409440) (lf 3309861) (lf 3309861))) (node (node (lf 122606218043535) (lf 94564442800156) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369543875) (lf 1135033558256894004) (lf 15369543875) (lf 15369543875)) (node (lf 892971) (lf 1044959922616074328) (lf 892971) (lf 892971)) (node (lf 3359067) (lf 972881985733853246) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187973) (lf 126452763508764) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 7895990176750040891422) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1144027563506270286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 6789095454835348815892) (lf 958547) (lf 958547))) (node (node (lf 9731956877) (lf 9060220980) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 7896044227642150830124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960776175764) (lf 124809469132820) (lf 120960776175764) (lf 120960776175764)) (node (lf 3195139) (lf 882793498230161434) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 1144027564110495822) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 927837187193028654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556769360) (lf 1022425978875985968) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244337) (lf 140751448309840) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 102258474123292) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 9371864826031473524794) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859787) (lf 846761401736445964) (lf 1859787) (lf 1859787)) (node (lf 3408231) (lf 999917877283455038) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 113254932676636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 963882476215304256) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 990895281510514700) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 1035914782559158279) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 918821190502973470) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 9372081021903331885156) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523800663) (lf 7231979442191768993812) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 963872583899070522) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 9371873825534146887724) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 138003608715290) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244303) (lf 1153042461221421082) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873654468628) (lf 1135032459349426276) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12819325087) (lf 1135009369000722484) (lf 12819325087) (lf 12819325087)) (node (lf 1044961022799544484) (lf 16846143676) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3547567) (lf 999903582021468198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 1026933971449659420) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 125351037239360) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 747685508603494414) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 963864887183458348) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 9371873817837565493278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448521) (lf 1022435872064864268) (lf 14027448521) (lf 14027448521)) (node (lf 1711436585663037532) (lf 122056529330198) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10256777027746147745798) (lf 113258623778880) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 104465954128022) (lf 963865983540690990) (lf 104465954128022) (lf 104465954128022)) (node (lf 1558296054108602394) (lf 124809335013468) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3277083) (lf 990888685782925360) (lf 3277083) (lf 3277083))) (node (node (lf 105014166282391) (lf 86867861291036) (lf 105014166282391) (lf 105014166282391)) (node (lf 1597507) (lf 1135020364117164084) (lf 1597507) (lf 1597507)) (node (lf 1621353597059530792) (lf 1022431477910601798) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3244369) (lf 140752387964976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 139269) (lf 102263641554972) (lf 139269) (lf 139269)) (node (lf 3959791659) (lf 1135033558256893980) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 9298122895628379537484) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248886993) (lf 990895281644732430) (lf 17248886993) (lf 17248886993))) (node (node (lf 6420178585566483398790) (lf 963865986695086126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 783720897457799212) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352149) (lf 1022435872199081998) (lf 14564352149) (lf 14564352149)) (node (lf 210015244632126) (lf 999907978994302998) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 5973155865) (lf 112159112298572) (lf 5973155865) (lf 5973155865)) (node (lf 1414162721943142426) (lf 95663954591790) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122609976598687) (lf 140752723410980) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260711) (lf 1044939577892864062) (lf 3260711) (lf 3260711))) (node (node (lf 8191075032088930599054) (lf 1144008871808172060) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15369609413) (lf 927843783054721082) (lf 15369609413) (lf 15369609413)) (node (lf 811083) (lf 138004280361064) (lf 811083) (lf 811083)) (node (lf 3490139) (lf 140750240579646) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253521) (lf 139646432673799) (lf 1253521) (lf 1253521)) (node (lf 11068262641749675245580) (lf 9371729702649489375262) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535523106831) (lf 1026938369496318038) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 103364831641620) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 117656670355508) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 9297996777246626889772) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788950) (lf 124805308399638) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 1044923084815794202) (lf 3514795) (lf 3514795))) (node (node (lf 3959676955) (lf 1035945571099918422) (lf 3959676955) (lf 3959676955)) (node (lf 16912982202) (lf 963865984212058158) (lf 16912982202) (lf 16912982202)) (node (lf 843875) (lf 138003608895536) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 140752253616220) (lf 3473717) (lf 3473717))) (node (node (lf 8338730055520019054755) (lf 117653515960348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 9298086856935755857978) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1663147) (lf 855771899526365196) (lf 1663147) (lf 1663147)) (node (lf 3178857) (lf 1153049060707205182) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p34244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470607e808aa37f405c1db51bd82e6022a8ddc52d0a311f7e34f84cb0a761f7c3f68791107a0d740c8c5dd0dc1063e0c88027031d46e617f91b78c720ba28dac35d235a15028d9c345067a046c0b28150a363183436251af86360c6421d43a58d6e190c1d251ad8f261e7c3f051ab8d6e18ec37350698aea41a43eb51a9820a07c23e2c81f0f89469e3f687baa34b05cc12a8109011541e60bd854d20f1468e3cf87928ff720443fd50d38bc6434c3c751a185e20b028cfc437232546761fb85b2a33720cc3c491998db6465e33f8358a32b41b44125077871605fc8c7835b0bc241da8c9c4cb0a7146460bf853ca31f0e2c80e518d837607b28c5c1ed1a8d462641487e6a30f20943dbc8350f6d436e2bf90daa30b1a7431386d8a30703ec070518185de0eea8bfc3e70b4d43e63f590f8a2fb0c6427783d5006545ee2a9860f015641928bcc4bb095145de87086dea2eb1094045470b8e1601aa3c1c81d0f0545ce265869f0a76419c37051718fa61e1e3f1878689ff132c27f47038e061d8a8b7c6150ccd45b686786d8a2d718e433651699016178a8b3c6350dc9459631c82e4a2c702ac71851618d3e1b7237ec6fd104d433e2a78833106e1c0c37e88250fb2433c8afc5d50d8945760ba912ea1db10cc30590eca2b709c43005159887618028abc0dd095545561ef8472a0ff1fac83f90f8a2a70f64277515184d643428a7c4d10a31453634984f0a0ff1f5c36c87030ce641fa8a5c8350fad43e629e853b0bb643e28a4c083010e07aa8a3c3f703dd451631686dea28707b47c15141877644fe41388290f3141ee83487b68fd720cc41b87030dfa20943ec907a8dff1bfc3f550318d7240c289ec1ed1ea944ee08d818ca27309dc0c49137873e43d289ac6130c0144ce3658ffca1a31ae418990d0a2631c0c3eb853aa25f1ae4189839f06e1408e35c9022a22f183488b86d8a25b134c26a8032a2571ae41d086eaa253053c1a25127829e1472892c6370c01448e220843f0065448635f911fa1ca447634e86270db516ae2bf85aaa237160c31e83f70b6d446621c90eea22f439436243a5874a1b9a88ac3ab0dcd444e2c18587045d407e80f86d8a223116486687b10d02201e38188070bc5443e2f18825106a201a886c6ff0fbd442e2a79106a213182c2a59107a2061afc882c8250e061f5c4199058a20710dc31686730cee1b64880d0670a7143fe41487d8887710f421d8032a0cf419c3ec50fd805e06321e5c0a50796048c01950fb8ff220e287cc67d0db143de2c28587006543d635c831306ed43ce34f86d88f6720443d950f189a2146a877c623213143b641b86fd0fb220cc38188250a961afc33b8538a1d7160430c859ca1d3037413883a305d1439e0a7833ea1cb431441950e38db6438641990df8e06209436050dd8d26147a86bc25d21ad1fe640f87f8a1b70f9c2d550d982fe3bf286bc39105e21b8486082bea1ab178c3ee90d39022202a868c39f06dd417e82f86e0a19f153c29c86770d85433629c845921971f5c41a87b0a1931b14863c7d7218b20d441250c390221dc2860c771102220ea85fc0e701ca009c03f8150a17b0d4403587850e17203c38550bb87860fea85cc043048e07dc10950b7820a07ca05cc03f053202e208cc119022e1a5285ac639018202e430a809b04e61802859c041062e04ca858c6930a2d42be2828694a15b01040b5808aa157160c2d88600a15307dc10750a783ee0842852c055078e10e41fc50a38b0216141f04f6d8492091c1534f639ec6101c2028f649ec73db42068f62a14334d42038d36a13f125c1e383f8a13b404484d83ff07fa12341e18472a137106420d8472a023125c80850998d7209ac3004f3782e610ac84b4f2d9e463cdc1198f2c9e4708e411f8f22a12f014c125808aa12b04540b58132a127143c34a509180aa107c045508f9d161b8c744508d822a04ca845d0850176188c153508986ce062a843c0ff03d1421601f80b890131a0c33f85e30b52202441487f68ea3208c3a8508382de07c23d4c8210f51420683e853d06b61f5c33c870320ff2094363507d8f121e4438186ff104a1f7c83dc53b0a7a19dc2ea86c683630e5406381b0a0f30d7c83bc6850a7d41d6214808aa0e71a1c1ac8817103e1e32838d0350bc2116a837c5210ae541b641a8788a0d707241a25069906a1f92833c6fd106d079e0a781e6a0cb12cc2178458a0c712cc2ba506185e20eea81ac60f2069417e81d835ca05f15f434d8609205d41762c0859aa0b70bbc14150598c5a10dc36c867d0a71415e1c69032a0ab0e640bb905384be0d72828c83f07761c06380879ca09f108c355504d82fe0d82825c3130d29412636290478bae0d62822c58107be1682821c69920831834360503f8d720c4c1b7503d8dba1b7c33985d30d8140b61ad8679205940ee41b903990521e2a81bc35b0cfe1b7281ac0ab050940ce1868358a0630c4c138836ea05f08142ca502d86ba175c360502b8fae1f6438186fd104a20dc814c6bf0ba61b62813c4330a79409636e88370dfa1f64219860f20421a0429c502386260dc2810c62f04ba1b6c80fc5e3106e20a4404501d82fe0d7280dc2f10c5e0e4480cc3b70db6405e3cb9015906a20ca809c0ab034107be2c1863f045a16da0f6c1ed00fe07ba808c3c70801403e21783e70901) (ReplayFast.packedGroup 6 0x20cc34e86270b52086470e82e504b609c482b892c9c3b0e1c88e458d861a0c8a1dad223057323ac15c804323b6254c91a83b51f2201148c0899f132216e4475895312164064464803f00861fcc2c68079216d0ed60229181133e26442e389a523b623ac4a99235121608144648e1d00f601b400e822f057201dc01f80431d3e24b41da8263061a0aa41ac85f50f261b9c3cf89ab245320fc88e4e9f862609ac1a28377067a06d48414e1d808a46044cf890b040a232415c803f00861fcc1da858d86fe0aba1dad1db11d6254c91a892d04c6242c18683590f1e20444058789106a1e5c0229181133e0814464869b1322171c4d2862b00f601b400e822f0b7215f401f82ef0c96198c1da83471d3e163470e47f380f201dc1cf81e88f770c8c3f988110efd0ae69148953057241cc31c8991008a46044cf91db0eca0bbc33691151356490c138839d0c020ba424587baa487010c3f8c37d1f1d1d9646486090b7215f4485869b0b261fc440f87650502096c12f892d24830c4c1ce838506dd48a615c9223a0e623240229181133e08144855073807e010c17f826705510ae615c902180863cba80cc69b0afa1824178825d0b263f26140881b8fe2207c3b2458f85e2488a15cc81b008a46044cf92430b1e163401f8043121608144648fc905724912799c5f50cd90ae64a98fc923b623ac91a89910b8e2694315807b00da007411780452302267c2be803f05de192c15c924706160c4c496826306b21e3c408880b1c3b178c21684750c0225a4145844d088e387215cc90b12a626942be834720320ae23cec69309e50ae637389ab134a1a74475862b00f601b400e822f204218042168f33076a0ae43ce85e30f3e203280cc34712a623ac315922913561a7480c4fc99216476c4758953246a26442e389a50c5601148c0899f0afa00fc02186490cc64904154878f04b6204440585e320e623ac7e488a3018e25cc25d843312d141ce37389ab0d3a408240dc0452302267c01f804312160814464907310364916917866c903701148c0899f2486163c8ed88eb12a648d44c885c7134a18ac03d806d003a08bc2be82ef2496491c7b088eb0c56242c9258695099201dc020801900da491491480df135638cc34e923b063a1e74343879f1035491e48586af248e0cf2925c30b062624b413183590582430c3c75245865649142648694a0e701148c0899f121608144648991007e010c33182a9055e09ac1bf4fc984b618ac1d69073135619f48104e9f9216010402286af24963a7c18f8fc8a497242c2be803f00860114923830b062624b413183590f1220d43f785910c0e25a423a85ff24930dfc156524780f2006c0368695068213242838151248b0e7c8398263125941ce1cf83ad125a26ac186869d20e5490e0228f6a8edb20d43b65241807e010c154825b04d624b41ac830d121548fe1198d70a47b0b2c1698376a3ff01ac8ff80b2a4770c7c1da52398c7209c41ce82eca46f01dc03d8308a46b0e1c1c889ab246718d43735231807e010c334922f8bea0aa2916d1672356142419786b2a45718cc2da4991a3b626444d586350d5a19a437382ef12a648a61c3834707420eac49688eb12164896131830d076a0d648368796a447097415f4991a44625cc31b8667096212ec355852d130214844b489910866132c2a285390fae20d43f28570a44711f491186390cce1eec4a9522391d611f43568953068e0e448a28833106a1e5c3dd867123cb0bbc1db47bb80ee01f43dd84c6a30316048c0502184b609ac496839723c91eee4c884bb12e618b436b84b1008a488c21685ff0be617dc3dd89a5230a20cc41d883510221e5c3dc8483018648a4810899f230317242cd5021934a1a7401f80430afa4894475839123020aa44648609204148961d48043008a0ba433192251ffe3fcc2c58f90a45301e403b81f1244f15ac7c1522587260e341c888a3125a23ac86882ff07091eee31685c70b6616d41f184810f761fb441e86df072208b447552238c5a00fc02291db08f2488c8c286df134a0e442c185c70c6616d44758669058e1802911c543244320cc41a87e50ae9487e2968516a43b20443f9471b808e208438d80caa4371adc35c82d30761486602380cb073603322d3c6270b4d1c2640e870900d5472e8e5806a94eb29d41cb8a8ea3af01ac8eb8206a42f42e41a052158fe2207c415521382ca022a908c2cd045d483e8f591e90d5d48363e5873390421cca905c7fb0fb9480635b9200a3d305bc8f448159052205434352098a8e441a903c47f09f625ba902c3550115480e3e6872990461ca2900c5651b8947fe38987069adf014c6b751fd8a96151c4b051fb821a04f23c1c2f906a21e0c3bb51f9a3f20e5c1c68b64a3f32e541c48c4ea3ef01440298344a3eb1a6c40bc81f102e1a1a3e7c81d0f9d47ce410871aa3df1a7431391ef0a3547c634e8627095247be1f186e121f6169a389c8230e2547b60ec8340a3d705c48f4c1050115479e02880530681479618691e386b247863c9879f107e1b828efc4270d554776083808aa3b747446d251d98a6a1aba4c5c9891316022a8ebc7510e0d47560b791d3820e07ca8e8c6b906fd472e8e58708a39f04148e6c16f03e5472e40e87bea3930c1c04551c7929a0e4447351c5809e0bb23a9c81d0ea5470e4d089a30115)) (q (ReplayFast.packedGroup 6 0x7340e4898507fa12bc4ba83e71b853f563f98d46863b23bc03b804300f60c24465820505e2352a161c2b9008a46048ed831d21a60b0c47a8771a002241c46788f30c0a1a5c7ea42c391ea434c022918100ee01b400f807b00fa0c4c48388cf0c0a1a5c1c8862f246a24242e386330b6a11ec2d9866704320bbc1849099090e0fe447d86c1105a209c40888290ee21e6416183b7018e0d1c443839f21cd48d686988cf072201148c08907245b1a5c8cd50d3808a4604483890f11ea181434b9233070e0eb491690d3246148b631a916700da007c03e85c70b6a16cc333922d091a0fe2918c01900ee01b406f88cf003a01ec11786c11c9e209c41487991e720ad41dd5223a02e0ee28f8c5551291466e3028990a283098c81951319d16065c704510b8b8e48aa405c6051016081402183851f1d434e03c807722ce48cc0e381e8a11f0a2c300431d863a3fce03c896980ee07ca18ec2b90d3201148c0807700f6476c18e894d11ce25a44d08391211e24947f98309118211ec862c60d1322266a847c62f008a4604131830d06b21e3c3c988110f3e1dc441f911d1336171c915847b1fff086417782be9fe700fc021826b055a21cc7b08041007e0d9c750ce8b1c12065c78049698082010c919844b070e2494131830d06b21e2441a8797211e0ee418f8f2e863b0ae403b804300f6476c302831d061211ec227837d12d2202c1028f2492d318142be804312d238961028f8e92d3007400c8279119622cc45a88af118e18d4131830d071218ac3008359085a434a227c6050896113c40582052041202e34c88b5115e231c3fac391132111ee2e386330cd1113e03b807b0612010c4aa88ef11960bc41028f8a88970e84919431da0420ae4302857d0d3200fc02291db063a48cc3fa895511aa18bc23d891504c60c341cb83590f121e3c41a8811104a202c36385e30a8610b423c8939089e112c712447b8c0a00fc021831304d60ddc154817510c225a43258663213211ec21686c7104a1a5441a84c90fae14fa4b4c31306ee05d446a860500da007403d89690736224c2a786c7104a20d43eb887d128644a411786330b6642ac216853c90fb132c29d47f5a466181434c87f510fa3a842e389a911d2249c1c88fd58c5e098c7c2c6c1218a466a750c0451f0a40047504f85a4620bbc919804511de24cc1c48f8505163f547ee487da46621f42e389a911d20e447b0487d84d61814022887d1d420e44474884f0c6616cc91590ab0cce121c7c8d10b11b93a867ff858b1fe521f6135831306ee48cc30289a911de3a8443e86330b6642ac33383e3090e10b425889750c62153c363918709011ee640887b88feb48cc30286991f22437c47789330fea0e2491885b90ec9437e4c8900187220e3446947f58c0a15f402288ef12660e243fa876505163f562c58fd49f2301ec036801d0b4608bc302803f00860c4c1358377055205d47af887d1d42192c34a9099099210b42a786c7218e14fa7afc69d0c4e3d663608ef7904a20d441986d89d4305d4189860511de21f44b4838f115244a44c284cb0a9e1b1c898882492d325a42c58f5e92d301147ac431d8572181434c838712d2171c18e88e9129e3a8486f89269d430e1c34c803f008609ac15482ef22821b0218ec9690b720e1c15c86050afa1a6401f8045063a235431586e1122a098c1868f9106b11b8646a862b070e181401f804304d60e8415489550cc61a74430847b0d8e209435fc83510661b8223dc03f008a150c2ab847b12710c764b485b9070e0ae4302869913221afc3b283ad06fe010401f8043008a0abc156866304b617fc23a8e7f003600640c5803f063a3a84756cdfd032e3bca750c85d108a219c1ac817f0a9641f23b2c6050afa1a6401f804512661d944778263061a0d642168789106a1fbc41285910d8e150c225847912d51afe1c38699007e010c13583a1073e0aa415688a905de0d9c43e8ea124761e644ca88290aaa209c35f4ea1808205e473a4e83808200fc0228e831c02065c77b4969857225a48f88ea10b1648c417783870c0a010434c90011d593a8675091f1929e48ac88fc32f0d59437e131830d06b2406686f87889d4348c417783870c0a010402286991d424006360831f1f4320c438083b69f0b24cc4d488ef04c60c341ac86330b6648ac855878f0cce121c10c881112ea1dc431882be92d325a47c24f918f121e3c41a88110fde209440585910d8e178c2a1844b085a11e449c4991a23e1b023fac03f008a1d9421686010c6e19444ba84750fe925a603d806d003a168c11783b48feb10bc4b54765926623bc131830d06b218ac86943b58b16168c036801f008a01f4355852d07fa3e842d2900085730ae40229181133e0ed483988c90086242c10283851a9d0ed64a982b91322171c4d285b9008a46044cf806d003a01ec8ed88eb045e48d448583b51192111e1029018876b23ac31585f70bf216e42be8077007e010c02282a90cc611d44b48447125a0ed43f98e9e876b0ed469744478c0e1a6c2be8263061a0d643c4878f106a20443f7880b0b22178c226844719790ed647585ef0bee01dc00c806d07420e7c4d588a301be47c44b980c7199d0ae60229181133e0ae483986391322171c4d291db076a242c4a988c90c1216e42be869b0b261fbc88a8765106a26ac17787890fea) (ReplayFast.packedGroup 6 0xf4e01e83d28447012c111412b807204aa1f5c04d07d50fb602683ec87d301341f445a98afe16a23a1c8290e851c3641a870c8df3203c37c475f901e1d7a3aac80f0ea91c5e40787168e43203c39047c1901e1f023d5c80f0f551e7e40e88028ebb20743ae4737903a1cda395c81d0e551e063cf87808ed71e7c3b5474d8f3e1d323a3c79f0e8d1f263f687c88e971fb43a547458fda1d123d3c81122d11df640f877c8f2b1e543d347d58f2a1f523e1c7950f851ebe3ca87ae8f471f8c40247798fc61de23b0c7e30ec11d5e3f187568def208c37b475990461e8a37ac8210de91c3e41087588d0f2064343470d90261a1a2f1c80d0bc501ae387806a8e0f1c3403547058e0e01aa37dc70500d5005e37d80168df31be400b46f78dee005a923c39720bf18bc0bd826320bd1f661cc817f06b61a141ae85e10cfe177436d883710521f642a045938afa164a2cac57d0b29442e02a910aa31301548c450df809e437a6c6c6171b1948ce35b9232a307013c8c1522b8b0648aa413c4bb104d1e4e30a8792a3b71ad48ed51b984ce46e28b3c6b722cd02e608080b8a177015485d50e98c8a43a2922c62d21e5404602a9010a13f015484f50a7848e429a84ac04121294236020908c845f014c11743fd80aa0ff2200c05508010fee02a83fa87f301541fc43ff80aa0ffa374c6b70dd11b9e35b86e68dcb1adc37246eb8d6e1baa108c04304210dde35c83768da71ad436940bf807e02fa05dc03f017507fe2c381fe879b16141e64133808204ca071c04f01c5039e02780e68b6f160c2db415180a20542072c04f01c9037e02780de81c3013c07040bd807e02f2060c03f018116762c0859c8b3f16042cf45b58b0616d22d9c5830b65083e021820e842f010c10b42138086084a10ac04304290f8602283e086df1ae41b743718d720dc21b9c6b906e50dd635c83748b4316042d046d58d6a1b52368c6b50da11b3e35a86cea337013c8cd51818c224602839c61720e5444e0299112a147011485146f58dea005a921c0df013e4906050860087930ff42c283c90d2948d634a812523e148c62fc827704ea1a54914c4d709b200ca8f8c5f90bee029c87b51eda3da0cf28cec6270b51466e07e848b21bd4626243910b878e0fea86fc0a101c1434e138839d05d14316027805305cd42f62c1822d2215413e2e486aa9fab182410282809d3f18dc2c185c7233926464c880550a3938ce2c385f904260aa2712c42f0966120a6c6c3070f15361634e869f1915202e1aa880a8b37413c2cd4d518a5a1aba67ec62f0c4e2e424c8c51d0a320f241fd492582e207ca474c16702ca1aba44ec5310a3520ce2708694904f18dc21c84aa90170d4c04547f58ba20d4c35647f39e563a2418f8f488fe338f46f381971c651f5e010802303191e4e31b84bb0cd91e2e31b84c10cd91e261aa8145067d1dfe31b85cf097e199a3bdc7930f3e48a23b8c34706451d9e8c488268e07056c85e444f8e061e221dac5070d5d0b362be87ef0ef6164c19185b9068e1ab2161c6970c0a1b0215cc583221501b61da88f5076a01148c089070572181434b86c1104a20d4419844f00da41cc16183b511e60df41c682cd1fbd113e03683b523b618e488a890e859b0e1c88e89090b060b321dac06d20e601148c08043076a253445a820505861fc21dac06d20e60ed4161837d1b450ed615c806d20e6476c161837d20e618e40229181222a0ed422789a1124a0e347ef444f8086113c7c78fdf040a0e3445947658efe1b864088766876b1a64839804523020e1c16683b50d32010c302844f13223e3c10288c6889f010c71288ca876b268486288c0859b18e42e385b5059a11ea18ecf8f1d3a0c7c7e342c380da09c483991db248101b615c80452302476c161806d063a23d42c1807900ee241c46788f30ee2181434b8389121e48cc1d681f124610c7603682c3057201148c091db063a1a644a688d5122a18141da86c7104a20d43c49141070e0e5c9198954876b1a3c02080450a8613d218ec2b90d3201b41618583008a460403c807723b60c7447388e90c0a437c4779233075a07c46a3431d857201b41618583008a460402191db063a48cc1da89a912660e246a88da71342162c3b243b5872236c218ec2c30bf2010c01f806d05720c741be82a905de1a64022918100820e1c67e8d5f063e0edc3cc8829104e1e2c36091410c0a249218ec5ef0d1e17e403b8041007e010c022807b055a227418486690d5213ca036c31d11ea01148c0831d129a01b403d82c32226160c15c807723b6112c4aa83b5089e3a7c405444f8bf21a441bb81750896255434b860511aa01b403d911310c247c469786c707362094449883522521f5c43e8942876b1fcc18e806d057201148c0894d0d2e0b0c2c1894f00f6444c8ed844f0dc240841da8d44863b0b0c2c182b923b60c743fa4d1799da32ac677c1971a311fd602291810896241c4678909121e181434b87f4913b0104021889b99de353c18f8d84863b0ae434c82c30b0601148c091db08960c7444d839111ce23a43028f5e9137010c6af804119fa0c7c6c68da30d32160c03b801900da36c41cf83670662037c6908d1719d2069c44d919b11390c76036807b222617bc2fb85f90d22160c03b801f00fa26a447789a1063a3f5474f834506ee34bc1c788a92252))) (q (q (ReplayFast.packedGroup 6 0x42d423a91210de21a948c0866b065e4d34300935119a2127c0e18d4299a3069421c84ab03b2071c69e868b0202095427990ad0806334414a821699a305ac099810b1a723cb46808d3319a201240ac813b007a03bc92f5351a43615a4255534d8872168c27c90b508ea0cbc12a85850b0e0ff484d8403269a127c2b48f2383b2071c69d8d371a4a34c46a28f231a4633fc667804b007a162c0ac80ef269f1c1c3d185c0a69b168c27c8439216a11d408084ab012a0b4c06f934b83863502890c615097610e42d18bc509f242d423a86372696448435282c90cd54d2e08093498d4a19aa890c615097610e42d18bc509f242d423a86370d4a19ac12a9120a68f48a428c45a78d3a447487d85a6a6871a4c28c5341824a00ca85ac419216946fe12a805508724cf41f7808b02ca453a890c28d0611426e14a8210978b01542d184bb0c2a10e499e8637070e0d1c37986f10d4a19ac1778bc52136202c1f78c3b191e46fc88e509b8872185425d8637010603ec0808307060604142558475213642d25e2c355097618dc30a866b04aa015421c933d178a0fbc401808b01f60c1c18184ab2137157c28783b1267e412a5e2c5a3097618dc30a866b04aa0bbc02a8439267a0e1c1a383db26860c1c405909b0a8644843028bc526824af2890d1210d2e4d04363512199122f1434c9120a6870bbc2d18439070e4d14255881d0a864d0a1edd05d07b642d29a2c2d301f60c229a1d3410d8a0b0c3068b22a683209441890150e0246141db8c3ca67f0e14695533d808a00fc23a4ff98b0a1a3c1fe855f0956075428c4fd19ff23f441d98fb8a443488436f504b8d72412a99dc26b06e54c661899318a6734394361517da2fa0ba299bc0ff01814cd607c80e4a66718f411585b6a6631ca439a532f8c7a1802996c09703194cae07b80c0a65318bc36d5327834e3912992c77d06494c8e189833ea64308fc38552f7a5ee1b2c98f52f786260e8497b92f8a63f0c4c1d08370a63b0c341ad531b892e146a98cc39d04e20dda98ac70b26294c5e8a58740a62b1f442945313a4620dba988c62106f21b42987c22d06894ace0bf92b2a61b0e4c981530b8c161b12984c11b02a14c1e33e85db0a714c161c7825d25754c0e41e882f26031b7c36e85d325ff19cc36352b387164aca97ec1ed031e3c0297dc64125f30e8437352f78bea0dda97ac6210da140de3f0910d234620f481b445b8156116a979c63d07ee16ca978c2050d36164a977c5e106c14bb60bf9037873240da975c39b25d318bc36f52e78b72164a972c347067d20463218810a5c70c5411752e184ce0aaa96fc26705d14b761338600a5b705fc1af52d989a21a5296bc20506454b5621b863109094b4e1b58694a5a33d841b38f00a59f448c30052cd8d8e439436e52cba4620dd2948c63d25214b2634c92c4a58f025401952c58c1a1b1a3efc17b0fbd4b0e34c86c6a0571a6481590f8a5831fac36e50bf8c6242fa95fc17f06c217848c852bd8d321b0a95dc0c70c620b02386c70d10494ae6384871ea56f46b429e52b5886e031c3188482a56741f41ad52b181fe11d2957c4390acd4ab6040808503d54aae04183e0a553020c0f852a78bc21502952c3f500654a8e1b3818ea5430c341af529f8c8a18028e5d1cb096d4a76886883d0db94a6e30286970d8d4a6604f80e6a52f09d494ac27722594a4e04c9084a5230fdc252528f8c761b9277bd02b0a7217542ed8ef70d8d40a63f387e50dfa4054814528da02a14e42ed86d8a51715140bc9012a513443429d4fcd9f9a13ec768528783f6083a942c0fd05d14a0e1e183f8a503154492b84b323d347a4417527f905e1b1a93ed0ff0a7149ee1e8879500d53dee30c86ce9ee3422c25445cb9ef63dc427d8ec28b37172c2cd43db8c360f6c82e527984e20bb2343d10d0d0d49de04e80dea4eb14cc3575273805e0fea938c3e71f251ff621b84cb0fee1ff487f91a70f92150424281a70a0549be017926d82d604ca935d24d0a7949a61cc91e10fb1499e04e80e6a4cb046409952638e0e1de417c5261827e497e39986faa2ab186c8aa525d8c3e1b3a92dc09d01c149662a28433232546762a2919ca4af154492ac60b0d8d494e30d83df20b9494686386c2903312cc40c524f8c16152c8d9924da18e1b1a925d19506b9490e07e80e4a47b1ee43ee52118c3e1b428ffc61f0ab21b3a8fdc10703d547a637f8570a367132c2a5919d886614e28bfc4370a7145f607c808aa2d3098c1b051158c821b9286bc0fb01c942fe12e87a6894f17cc25350b587860ff2166c69b059942a618d917ca13b00dc8ff508b809e490a719c5811c6541e62199078a01f47dc8d94835807e42d2414c0432151208e01f908a8b3716042cd48218d4245fa40fc62f21ad207602a909c903318a480748138afe4672225c6b70895204635b9114901f1ae491e480d809247ea2d3c57f0b4d20160299210900709548f447ed80a242fa3f1c097211116462be8590825300e4094420980760822103c03b040d0f4601e83d0816300dc05840ad806e02b2057c037015d02ce01b80b2827f012409f413d809204f20a1c0490285050602481408277012409d412d807204b2064c0470191033602380cc8197011c06540d1808e0342067c047019d087e025821e8443012c110421d80960872097c039025d) (ReplayFast.packedGroup 6 0x14144f791871392081430486b313e6184c9da89f1230a20ec80a921d059a164c18585b90d561fd485782171abd4ed615c847b27aa09249da46b38c1208149cb9043105a20ac412921d0efa40542c991850b7227c43198e9f0b6627a4284862d0d663d641a3867f0645461e2ec89eb277e4f244fa93970c2e4c444f9860527ae27c42c186331d3e171c9ea85b3213227a425883e3085a18b424091870d814f5e9df931113e64f244fa9185106e1bf416153d58c66171c33345058b02413c282904aa5cf080497353d38a8e4e5c36153d189e611bc27853bf8bb227ac26893c913ea4e5c37989f313da151c99c93bea7931bc422545d9a79226c42ec89f5279f0e9c9e1c6f1246517669cb89ed0bb24e469d789f28bb3132c9e186130d3e176436c88370d9e43fc9c853cd8c261b429d7c69f09964eba9e5c541221a20f492253c38d3e4e5c9e545d9a79226c49cb85d30bb24f0c4fa869f279727b426593af27354f0e9cb85630dde27b44f489f30ce3132c9e145d9a79226c42ec89f5074e158c8d589e90c5227c22ecc6250ce24f244d8939713da132c9d789f30c2617642a186ce8bb34e5c312867113da132c9d789f30c2618b44f4862713e217642ed884f0a721f6c8868817107a0c2c36e83870b8e0ae43bf847b0f121ab43338109212d4ebe2a38ef68ce31a7c9d7466f8ce2179433748218afe20829e4c1a509f2159c2b486f125f54f1e37792f8a78b058c0a853c38a8e4f0636390c722fd4efe8c289f10b06412a9dec61f0ab21b529ddc09706e54ee6268904aa76f1bbc36851278abe449a3bac0f105ea02b43898774a76b042418453b38db617741ac53b1900e1d8a9d7d2f913e94eb61298216a75749b435753a9884a0f829d3c547219245fa9d2c3470a421aba9d1c9b1274307b40c7939f82fe3c029cec6ef0d9d4e5e9cb89ef0d3627829cbd39713e618649ce86cf2302139c827539da72e4e6e37989f2a733097c1ac53978d3227829cac6f323fd4e4e1ef9180a723150c29c85590866279a94ac6930e5e4a541ba538f82e247ea83fc17520fd4e3609a833ea7171a643605389875a05429c3c5d100da022a9c2c2bd04394cbe18f8206a14b0ff41fc90a5265d4e0e35483330b69047608f811d0d294e0604a80f7210a02ec79e80df26ff10e43229360a6fb1ebc392537b805203e40de822901bd4de638786faa6ef043409653758bca17cc23a47a588e2118c300472f863209d41ba434d82520d343c3872e8eaf1d5c3d253738b4a087a9b8c61d0b391c3e399870f027608740d2936f8562037a76fc5ed0bfe11da324c6550c92180239ec7af0e7912b61e083d0894f129c2564779809a012476f463b8c761baa17bc7070ef20bda9b6c4db0d294dae1d686e8a6d304ec008821ca6cf107c1ff5365810607ca9b1c5e50be611da9b0c62325b94d7e04381f28e37024438d535d81fe249286ec14f21ba44a29adc63f045a16d2236c45f08da18029acc23d007601240ab870aa6af057408684fb027d137626e8694a6ab124407141218242025c1b58192a6a7048434a5351821a04aa9a6c1fb04254d2e1968694a6930ce434a52c1821e065c095525f812e02ea90dc0a3031946fe04680cb015e4666389871ca2eb31146148551189d448603f84c69ff30c5c01947a38f461c7a79ec09501ee0382796d01520da4662791c7990f2e40e480a91989baf1a441a046838d061e9c3c7883b23311a0e33d868323c535c681d83589a7b093c1094d3984a20842699c547258134062a5854f1461337e082908299a31c7c39b813c87b701148ba40138e1601ac39c87af027e004c1f440158c6e12ec30a93490c6e12ec21c83db0956185400a8d010386036412a82d301f6129402a933d1016106466f84750c0202e469643db802a185425d86370d4a19ac1ed81db1a010f6e25d86370c2a1a9433586e3002a10e499e84a900aa34cc69c86b907b64d441d883ef0606202a1edc32f087212a402a855f216a0f6c66884749a73015412a84390c020b2466f832b21260f22699c32f2455337e041841906120a3423a4bc581da3cf23ffc09101951f4e0778e408f471cdc09d479f80fe42122dfc4d50d29017e11a8222802b1a945e284bb0c2a18dc335801500be076c9a5405f8c6e12ec30a8bc50cd600542c1832f04aa16042c3843909523fe420c8475213612ec21c86370952160c7fc841908063c8c25540158b060cbc21c933d088a11f400a80550ffe12ac66f879f08ea42d420c84f90a2a200c67f804902b2017c20b84131b9d017e29487d30fa21e8c3e0805f00c612dc6b582391b9d017e2df805f1b9d1e7e23e832f002a1ffc66f82550b02161c2228101213634cc8418d450096105c11c85bf0f3e1efc69b805f896e018402f8d389a6735246b58d7119a608fc2098d329a73472c0778cce99bf11146e48d6d1bae08e420a8cdf1a6703bc25b87bf0f3e16fa3ffc5830872127c07d82d3237e037c85a809508e9005619782550bf21a4421c933d08fa12a4252804f01f60b4c9a286e3076249dc1ba82932106202c2018d451a4a08e42df87ff0f521c3c110801503ea0fac6aa4bc5897610e431b8bc5095212940ed8d330d1e1b8c198851b0ad134ce25d84390c6e2f1425484a503b618549a48d0181f60b4c90d908a978b168c25d8615087218dc02a8bc509f2)) (q (ReplayFast.packedGroup 6 0x541605a950384da029aa80c6330cd53e261028f88a8cf0434a33535182aa4d42a7fc6110b3953f618b8124a6a7048c9a954fb811a53ea822c61b2089538e15e94e2a7cb02149f254fb81d602ba147c28f0c0153e639c813ea9ef07d410e54f5807a103438554f38046006c0b68427011553c620e808aa9df0244a5754ed835652baa75c1c103d553a624f81c51e79480e09592030a51539e23380baa9cb06940f6544b8206512aa71c5a50445538626283e0855f1ce409d42a5854a17b415754df89f204fa39ec13f0e7a0fb22ccc599042553760b8949ea9b7107c1fe54d9841e535e9ef8212a9ab11bc05d54d381fe02eaa68c467098d533e2ae949aa99b0964045548182e21e1e07c81f086a3055c122813b06a21e1c39d546782aa5204a3354cb836a4c22a64c5c90c2219a2a63c11d02a1531619b8694a98710741fc54c1812a03dc05d54bf86561a52454c8ad1152022aa5ec01b0046022aa5dc0190042022aa52c1cd294952e608e948e902b0f141f047f7902a1fdc2d554b7809a0f0493d54b58c7a16d204dc09901361802a52c50b294952ce2cc83e0a9630af40644829848e20a2a57c47f019552b60d382b5019152ae0d387fea8cb00e4a3254a980720574209946487d70f042d283eaa94f073c93b541f8c2e507aa52c1672611528e07b9084a943134428f549f807e03fc045549d89161254300549b8c821baaa4cc3892281525e2ae9114a92b1264250860085970b2c16b8600a92713ec09e4287821e0c7c094427f84fe175c1435491883e16bc885548f82ce142c0a847078096102c2d28707291b1d84110532180760564024841726411446288811f02a1437e24d90dea9170ffc20080830056038aa44c49f07f1521e117802901bd521624f925aa907134429684f2a9034cc409540038f561c2c00183e8a8ff027c16580e2a8fb106424f9282a0eb042483a547b859e08bc01480e2a8f300f4207870aa8ef0244064547583b6422aa37c9c7136a0e5c4d854618bf216042c3946f017602040809460a8e73db4402833ea8e3027487b546f8bf20ab469e82aaa8db1a3c1e784f2a8d7114407980b2a8d30554a33c10d02755126348834523ee05248f854478d22070c0de8344a47f511c6dd840d1b9d3576a24923f1ab95196385872d0255518e07b809501bd5176021803f0559428e04780ac92d318844b490a328ba17e469e82ad020224946954d3d8b02161c69e545d8b0218844b485f90b0e0a9c1098081010a5172a30c213054d517e0439364a8af03d40768cdca14716142c0862112d21b54a2b945b011217e42c3821321460ab2a2dc55907c1428e4b486210daa515ca2d810108de428c043945d83e634aaa2dc5f90b02161c15582a708de428c0448212a8b31a4419e54578c4225a434785f909e634aca278169216e0aaaa2ac10528a705a40f9545182c6375aa27c169289b03fc0f9544b88d602eaa24c23f04723522a23c415082236d28ebc1f523ad5116010806f0175510e34784f2a8830254071543f85ce0b941d48f3ca8331074a0c543d8f4e1e3c1af543b82c650e60df81e8a7cf01dc9f35437837206d419f5435827a48342935433a11a01c49f553dd82c24f72a18d1f3019150be1248340a7ff16042c393fea85b1a3c277542b8b1634c2a14d0b91bad509e0138132a84b1a3c2c185850a36146424683faa84716042c38253042550860bd887ca83f0c1c336541da3fe428aa0dc0770102040c0848e32a82f505c69254198b06161428483fca82f169469a5415820619b2a09c2b505ed48961a383b690b70e24912485790ae216c0454853909e214c045541188ca462e21083e092d35044365918b0c42504436589691a8d504631093eea81f045427a540d8d22479a9f5c04127d5502e2a48d3e92d325a47f993e703e602140b194098d22160c2c3833f06820ea41175407837a0cfa9fbcd3f1956066c0ce8d19277e33b24b4d3f702de25a2a01c17301160954a015405a1720b92a01c2510551500608184c6a3bf10a48ef53ff84a2084a9fec69b0b160c8a9fdcd291a460c7c67653f99b86374c27d8d10a7ef4f9c8e653f585fe19a29f9c1791a314fc68ff8a30a7df1bcc36753ed8d1e13c29f5c115012e43da9f4c1f302d213c29f3c081020a03fc71953e5810207ca9f1c7e123460d6a9f0c4370a794e0e1c686270db620dc81c917182f64c7271dc6410ac61baa675c04919d638ea733c35122e214a272ac5e50bda0ba2675c04d0096399c72a8ceb0b5e16c435593830d5933ae0258e55009a399c0288ceb19d20ce41998513009a399c675927507914f7e30e905ca7bb044c09945138a261a529edc10121094f6618c827506dd4f5e0b48132a7a71684129905ca77f05b484653918202042423a52b1820e4ac28c3c615225713144f7c0ff08ed27260f685d98de63e0a282c9ef13ea27244f58505272e27b48958de3275e27cc30993110d9e412c2ec84db0d5544ae4e489eb272e1bcc9c84f97820a24924f8c4cb0a8127264f689ef13ea27244f985051f2e20948a59015230a27c489589e70aa23a7c8c3512b8a8e44ac8c3d05913d144ae21c84bb25213e5e4e493d313e527be28286352255278637791669393141437993110bb21ace29686aa8bb327844e485c9275a27bc1028f968a0b27849df93c913ea17644f593970d72) (q (ReplayFast.packedGroup 6 0x2fcabe8277226d1d3e17893048deb184c36a41e78752079a188c0dd05c50c3e188830f0dea1d3c103503782fe40dc29d5569875255a2b0ec0ff2399586e133861705fe564ab0cc637097619aa94ed29d10f9579625d95e52b512dde3178b76ac2f0c4c1ce960f23ee43dab0aca5525362942b09d06722fd58461c88b4ea2b3014c35c86150c724c641388229030e579c8ac4b778c5a2ddaaa8d55122814ce6317839126721b6ab07c63922b5559631c9564ac1b0e341c48b8cab87092418444d78a321474345868f09b2135c02a95c2ac1705e478056098ac21ba2b03c17b2369581689f83b8ac070eb43735601875a48caaedd5db06ed560625d9580abff170c33555fd87160d72ae1d5c30c0156a630a84bb2b5131ae6358abb0aba2b02635c1a50ac631aaafdc4bb2bf310e423a55f7875a1584375556786f2559aafac1771de556d6a9095b4abe707040f655ed82e207c296ec62112d24b72321c6430ac257b2af8c04500861682af7c6432bdb0ebc37555eb80de00ca53fc38914fd56ce306904105e20974ad9882c8f031e0441855e98d161a3ca8c55e786260e7c89b818923ee061c87b55e5a94612a2af1c25d05e2569aaf0c09b017d577e58c82f116e5577689b912f2bb709ac1c255d98c7a16caaebc13504320d12aeac38506e538160cb8e04aba709c41d18372aba318c43d355cf80a601542db55cd8bfe0aa23afc21d0ebe1ce2ae5c089045d572685a84a4ab8f07dc11755c587663d6aad8c57f2b6155d618a9574ab8709cc1378032a61f0ea498755c18712098c1ae55bf8afe18a43d348078c52201aadec53f2b7717841ae55b9812e064aadbc1b903d156d69a98192ab671b8414155b18d42205aad7c2192aa956b610c834706791ff61f387fd104156ae021803f05490eae32183ab0dd556a621c8476ab4f02ac3078282ab4b021403f8308817b040405e55a384aa0c22ad0c19d1ea50f161e28442ab3f10dc2a0559d886614faacdc09b017556661bc9150a1fb04040605031873a40c2785c02b21f93a5604d93da9c2f3a5478581971c2d3dc62fa85f90bfe3dc2acbc16702a15656052809708ed564e15594c125bd5646028804f03c9460e172918305d9563e01580e0ab1b0c64aad8376ab1716849e9820eab131fec2d5558785fe43a2ac2c39322c1455e3229156ab0709c41d18376ab0310e430a8827294611da83cc3930dbd178e21985e30f4e468c3ee9078a20343cc2659100aaff443429e557d812e02faabdc6170cd93ffe319866b1ffe48aaab0c22d2ac20d1419e802f2af305940a8557782260542abac26f045207faab9c6050d2e164aab8c54f02f243e2ab7c26b054d50f6131862b287955b6178825d1fa955ae303857d040a09744038763206955a631c826705fe185c17290b9054d553e41285dd2a9d559e135903eaacb099c30b8600aac705fc36f86dd0bba176c33e91b4aac307bc9ad955f883e0fe2aaec31306e9556e014802d031949ae219854b24d54eee219954c813302fc04c93baaab34e2c8ca9140a7330c349cc47f78afe1fda733c15f1ccd4e1e2e793868003012400052cb8d724b2a989c6b9262547be2bf91eea1531a4c854511188664442aabd4190d29480e0ae9202a96f1014a5b470784721c1a1a6c15b069948c635c9230879301541e450cd88664332a98c4172a610bae0d382eaa9c708e4a7154ed81de53b2a56c091295955160e381eca8c3179ca304e338bce38caa95c4172a5504be0ad812e804b108401251dd80a24772143c15b050d53be07794eea95f03bca5743eb88220faaa49c159292554ee0dd81eaa8f703eca3d51bf81d646fa256c40909594dce11c9372a65f08f49974d018a8e3402a82c4932a8952ce20f953a8b33094c2cc5485887a5412a18c42529654f9e2f393e6a837179ca0d509b83a25212410c62910412f16127909a902703bc5e247d381ea1f4a406c69d102520160aa880c8ee7092440242f981da0be4a18877293c714144f1400381ee000aa51c095294551fe07d947e99d7011c675544181ee510271dc3ad1c754a0e20c9282a313106c8c450bb883242ea853c043214d555632280dd05d9554e17f92e0aaa3468c41886c2aa9f41b41ac554d82f614f29e3c635278d552e3799310aa93132c8da5547a35a0d7aa9fc5d30bae478a8dec255237953e6127820e8eaf040c06043d38822162c05d9085088a09ec1e987572a7d139620d848d07fd004e27286948007025479e864501bd00060098003000253e2aa2c1d72485550e02481590e11550604480830c720c22a9fc2390b1608260fa8208a48303ec071947f248154f62af851caa7716bc1fd55398c6e19aca9bc5eb095554d632284a8aa67043c0ae8199025554c6122952f82be1c22a96c6170cd554ae0af852aaa530404a83527781f649da097c31f025d549e081846b24bd5496396812c804b01140818467011600941f05523820e249283ac25720e9548605280a30c01547e0528442a9cf040ca73551d8212131aa8dc49301fa131aa8cc6370872545e30a8600a3bb058c8ee55158de2459aa89c643075e1b9a165c2cb2a2303ec8454457885e115a3d1c41b07f50baea5581110f450b8e17585f505c5543e33d85e298d72aec2b08c6aaa1b20fc36f550ba1ee0f0c34a83190065496e07c925aaa1303fca83c0972109) (ReplayFast.packedGroup 6 0x184c606927f17e624a449395150866151422c8a99142e05e429e8b5324ea1f846a886ad23b21d1c2b385d101164a2c6c68afc96a724a4493863517fa1aac2e7880b08b254549e18929124e18d42cd8c1317fa1aac2dc8b530f16159c268866d020e1adc54c818f142e0cac0bc8d190d292d4e183830317ca2bf45a9844717392ff629986a90cd24694333459b8c221724a64904f0b36199c8d286ac8ecf182c2a286970ece493c2598bfc8ecf1a5c36387670ae953362968566a4ff116454c8a1702f230342a4818f03da3bcc77d855906fd1fae3f590f91a661b7c88686730ba649fa0cac11b013a06529b1c3932289458e30585570d89301621494cc97fb3014a4b8bfca077153481d51158a9a440222cc459181943363169100a077183c05590cc88b3445422c8c0520762ff42b18c190d3e5abc92c910d107a1b741c38545086644043178b5301ba46e457e87dd0dc2174c2ee84cb0c6e4d8c30986f3142e02acad391272199445681d8bfd0c6e4d8c30996af088a116460291150de61b3c60c85430d3e49642199101221a18bc41e8b530dba03741c391b915fa285cb109162a22b1bb488a56b38ac6445281dc459180a5abc92c914b0fca40ec50b56b18dde5802b57d363272a2fca9bac5490ae54d8e60b937517e6182c60b93630d8a5abc4125375982e3034a9e8c1908b230149d7869726e95abea9e8c1908b23014b56c69f2296405436c85db23255aae1d686eaaa7b1bc4b0053638a8e30329a3c54f233d116622c8c0ca1bb16e4978507b8ac22782194c1270651116686e9347182e11f422c84d10a5a10dc0a7851b07c642ec27785430ab22fcc259848120f6418a9a3d0dd268e2fcc9b18c190a8e441494d9375a726304a9a3d34718324d8e31a95f6a68f442486e51bb8a8e4a6a8abc5750776449e25882ef0cd943765fe83ef829e157c32141e7829e157c32280dd0752079c0f2915721ba08a411291bb268e449c28c80a307de1a4c1748803067d46ee0b8808b083a109c25350dd8752157c86e91292aaa0fcc1398ff8a2af03743228107020a455a865d36309ce4dd2321c4d123751166312845916a618bcafb8c1888b35ab422c84d7805200b40c94459a196190c60c862d17fa03742af8625124e24a41d4814f03ca54f41f78459095617fc22082e923d64d1a22cc643183218b45fe8929124e0374865814f0abe0ea40f2953d07de5ab44138bf30c4a12c42609189181a022c22c817105d2197426b50cbad5a190c60c862d17fa03742af882717e6189418096ab0962303422c82252cb911660ba85db0ba6099c57e8a170a8a02ac29e90cb08b15ab63218c190c5a2ff406e855f03cd5aae18080dd095654e42ff824d2cb954f62af953d094e109c0b884c101155aa625284a901ba15a2b53c3931435475e11991d6a6d31cdc3ae9368ad4b023406456a3853254a2a88c0fb2a2218dc07256a18846011402780fb23795a1e1bc9686ad3f05a48465605ac0a0b0ab4ec439097611ca93ec43324f95a6e013807f02651a1e92c84cb0d0d5a66327809a8e7f25a4a9041858df21cfc0c256978c2a560c34891af2c1d5a5625d863722dd4a7e138929ead2716e4b48d573242a4a6ab47c7910e8a154c0bd81a0ad1b15249f056518c72099c17f965105555a2e0869464ad1310cc3d347d987321f62b07c6b92c1d563613a958ca9db0244a7654ad81da52b2affc6112bfd595e34f96568b571a742d555fb8c2a57ea96ec6b525b9579e2fc95e6a5e31824978537980964de2a85c0552a151166219854508b11eee30492f1040a1eeab43c6210da92dee5c18b9107ce2deab42cf7d1d1206747035683884e131ab40d4a3216a57eaaf8c4bb0949140602680490a01186630c95f0acff12cc22b567da3460d7ab3dc26306b159e690a86c6acef0bfca96567587860f82977d03921fe4bbab39c72b26a159c62dc93f58c2e18e49fa566f8c6e12a2affc6332bfd59b6305860514654b3e31b92cea59b151c966543582b250d2b35c17b06b54bbe97785408b3307dc2cc56418f420f423c6d6410f19592635a9648ac27584cb2b40bda65602f422084aaab27099cac9565d8c8a5972b34c17b145140ee259903aaccf191496f5563a176146a81dc5530ae91f663ec903b2ac55996133863905fe0b92b31d1a3107e1e4488684cb0db659862ed8540acbf42ec279565d81ba0b9ab2dc17b2b3b1534ace565987ee147ab2bc62d0db5593e317964eacab099c17356538bd617cc3345651a9820b9ab27c62d16f559361358308ac9754fc871564584c65912b24c64525b9591e30b8668ac8b0d648ca86c6ac6318ccb1856438be60b9ab20c77d064558fe57c904317351c362be870d253558f6028804f03b94c96992882aab1356243e356318c2258c2b1dc429098d58e6317963790fa419c8795635aa42064a40dc81b1fa9534e04b94d2a3c70e5c317826323c5455e8ab85ff05d158ce83687eeac63170c33455d1886e5742b17c6e70dd219042b3562d8c2e0aa29d9d01520da4ecab15c6170555201e2bf88068b57189c2d552e5826a4b92b14c82f2579492e92586c2ac4f098c1af547b849251eab12c3952ab150f62bf943cac4703e40704ff9862a3fe20bbc1772b8158863ab90fd0cd94e76309939caaef40543b146eb8c6a1baa0b0c1612aed587e1c89328a60b))))) (q (q (q (ReplayFast.packedGroup 6 0x824692401584aa226c2dc93ff06aa481499f904105fe444c1a386050d2e005417794070d810056302808317622d9c00a8be90a6e4e2a00ac583002a313229bc583189a2094836882b105a18ac34b86050d2215ec186962504c645041af8aad0f4e0e1c8948c3d0a6e56c200ac6a706aa4ffc2fc86912bce420c6a080151a4a0d141bb85a50236054428a8d34a0830bbc1a3904128562ec4587820506462fa469195e7235150aea0382c2a0831604820533f9016200c183933ea08331245ea8b350d324104a03c8310e020ef2902c5ef0bce199c8ef81091015226e2dc85ef0bce26b44d5889b0cce19a43fa86ad23be0424902489b91362f6a9f9c6910b06161c19f87731bad3db62758d81a856348a44dc5810b7217e42f38d8111360d1c9ff83551eda0a9cb908d4e9edb313c4d58581193e0bbc69591a92bce306c42d8323172a0bfc59c489b8d623db469e889b02da3e5c27493dd0266298c9fb9473004e4f6a7b6cc4f135626b42c08c9f0bde17e434885e70cd6109c6958171280e041c04581f12e0a579c5ca8c1b0712113c59c8d8f1eda50e41a040158b02160c2c28d231a4a162c2d28d311a6a106485d801507c136062c08c9f0b0632844d5837f2bce07b456d93f327fe1a9c691858b1a623604198832f06ce33fc6928d19034e16946a08ccf1a6a127c85d4d81a7fe26ac1bf95e715b60e1462785f90bce34bc1c78b9505fe36029f9c9ab0b020dfcaf38adb0d224fcc1b3833f067a4f7485c93faa7e74fcc5315721993e081459c571f863e0d32b8ec547192d1646b3c8590a1a736fc6d984511975360615485ef0d1e0dfc86993189abf357c6c0827d198d5c6e1269112ae331a3c3488689037e06e491a56b78b061614b5b540782e203e434881f10386501ab8bc37b211a4c62a39c5f90d22179c2c1858728e55c5634882d3059e0cf2b89c5810b0e0a4c1278210ae23444c0f685ef0bf20ea4a0481bd05d15c3e348833d0682058c0df85ef0bf20ec43c382e6ae1b0cec17450d3a12a434c9e894c0a8e751cc6eb476583d20cf40df834086470c3434d825f040a3f543b28322ae171a3cb84c42309e15c1e4b4837ea8e3046ca38517d8bde17e48be9112ae0b17bc2fc822505cd5c0e2c093b8ae0317b42fa8668adff18e48694e099e02066c70456fd820a568a8e0c427238116ae8c290fb0b555bee39c8140abb75bdcaf393b886e3576c1b856f9806208ac1fd55378bca54dab7bc041008a520ab7acf5b0d963d32992d3250d8d5bce7fc8694ade3173c2e8808a9cdb401c801847f1cd95bbe8c28458adb743fc37e919d0cee5b6a8bcc63700aa013c21c9178addb10dc88045b58c7e08b42da92dcadd7171c2d9467b84ba18341c8862f0a9610cc8d8882d104a1e9c80a867b2651468612e91a08d7f0e4435f56e9862a1a52b73c0bb0182185c04d56e582aa39d2a78c05529e15b8e21c8467078612a2b70c27721e91e0e1208782a00b12cc2a89004adbf20dc81c88390efa20ec370921d0c12097c18693990d36081497882810646569c193838d0b2a10441218702889f5264227956c9f0b097c1cb862f1f095b760ba9636adb7152c92a566386ce0cfa0e5c33d03960d02242c437233e48f424252ef8d32493a1b0c4cb2cc64bbc1b088370321567e265959eadb3106c1fe56d78dde2042b6ac6790d81436e35090da9827134460956d3871a1a7c265817b0a82598cadd52a182f64a82887c57d0c0a443c1615019a0320d7ab68d21d25e13e167c296d10cf235c2b68c6db0ce63e12b67d1ab045d5b362a792bcad97183412f8791105e153c0bd86c70cf20d7ab64d10d107a1f848d1955f871a465a2dac5b70b6a0f1caaf56c78c22562a3c6c30d22821a643c656c584a6084213ac31904ea0ddab61c09b01711afe3179061227e1e5c33986bead7b10ccb5e56c187ae13d2b5fd14b202a14f429d85db0cfa1b6ab5ec54d0a7a4c5e98b9012acc340548a584cb2cc243ca86dc62921b53bde265869f1ded5aee2ab860b2585543604b8032a3c3468ca865035840a40d28b4c6850cfa0e5c8f09168ad731a1433e86772c970e34aa7d53f2c96553c36055f183c202740f24753887257c2004c23b05ea1ddc3a987090012081a8ebc04b23ad45be31a916e8e9305fc96d86850a7506c60bf843703621d2487f90390a821a148b4513fa08244fc83056b7883e0fea85fc57d217d554e30b9552ad6b1794252551d8cce547433456af9f5e162c7c5560b81f60b3cae1525b836e496a734cf79266a39a2aebc38d21c5569e14280f1050155ce11e9572a51b452c94650bf8c1242faac4c3f309494e36316862f16954cce9ad8b82a54b15540bd90f8a5170e4497450e5a1ca1b7a93fc3970dbd49361fb965925224ccc0a69122a32f1b7c36e85dd232d4696aeb8502a19b098cae850818a9e420260cd5890a051ff635087fc982f18f411584ab094a03649524c13829e5962606c6152c1d2ff630a8617162d2fce31686d897cb10dc8664b9da71a06ba5a9c6350b352a662528a17883a0ff222cc45917c91d9e30585450cfa19cc926919c88b31d9c60c8c0d24fe2fcc22c8a9907262bf460b86f3142e063c0f6960a95fb1514494d0ed26061b74886867d2339249e3f387e521fe40548ce867d0db91d9e378927f17e6303449389290c6a166c6098767182e) (ReplayFast.packedGroup 6 0x376ca25802724d908261a9816b0bde1a3c2c085e7282e08243358669004a1a9c2774209807e0d1c17781010412202a4bbc3291002501c1a9816b007e1a3c2c085850b9e1aa4a0b84ef004a0f84478810128365bc4848804f22f225dc6cb8d9508fe335aa0bc16b24da009ca5e944b020223c2a03d40710020ca434785810b0a0d4c1aa802511e2506ca0b84250d5250ae9e883e091e317bc2f388f10cd5501e40083290bde1a3c2f39407282e506c29b8668a837040414c96a32b464c641c05417802a3682a03c32924931aa4a214cb5996a364c2288d969003200419480150b02179c9ff835306aa501c924827b06fa36846a785cf27fa470c1028912a493200419485e70bf24ffc00a940724920ca400a85e7119a0df49fe8da0a80f17e42f394170552501aa0bc105060e0df4695540786fa36843528da29edb41cc4654801865200543488801073a47dc7b691cd065200542f38d4527fb0d5435293869edb17bc2f383032dfe03e407e8d4511e31a94336480186520054400827b11e23db435283851a5617bc2f396fd020e19b27b6c5ef0bce3514b7e81070cd523c613d838511e12a366558d2704fa348a478c5f921a2420c69548ad8b0e161403b95ea90030ca440088f127fe22b2478c16f0bf21a4412a91a922260e7c89b81b5836a0d12456c5f90bce0aa446595e703d9200619480150bf216042f385871a8a34ac12c83851002084c154480186520d5400a8d4504b217bc2fb85e7060e198c330806d2de24244af3804f11e212a44568ccf018e25da194c5f90bce0ca44008f6d1a562a3499fc2a907092a364008d2b267e2a3419488011a564cfc00a8d450d220dfc98c971b06824f749fd533f807e503434885870b0a025c019837f0236598a546c8011a3200fc4008d2b06fe28240bc95e715194c96126822e99df33bc67651c98492444a820c40728c93db640080151a8a19846a348018b06161c7b693f3020a058c4008249045e0bfc8208381263245d60da81e8a0833db400a8da10cc2368a400cf6d27e6058c348880106793db6820869122ea0cfc0b181ed1fe607ccaf3808301023db28bac33b03da4f94a0450418d220cf41a081bf03d9352e11e82411a950ca619494230d613db6a06970f067645f2194c329281a17bc2f38f6d0cd64fcc0b385331a913db6021940d0bde16042f385870b9e1744b6286a3283e19b4045889b91d24fca194c57b22ea0ca22bdc6b10cbe1aba194c0151a8a197c6a340158b0616e444d80150d621484194857b09623db48208c97058620bc37f971d0af145d60218427281a1a4408381710116091c3b250418b721ac421391750d2216042c38211214e02048205175884e1a442c08587042642e4a0d9041810a0cf41a0885b2872505a7b6c5b9002a1ac42bd83292082548c7b65041a08216e400a86b12a4615ea820c5b9002a0ca4358904109ce3602820cd2b0b720054358857b084e1ab433285f90b02179c2c283850552268c7d0c46707c1268e34784f48af7226c19485b9002a1ac4a0685ef0bee1a442c085e70b0a19ac9f981670af6216c6a489a3008a13ac1f084e708ee02a4080808b060a0c04124833d1002348c7d093fb15e93e8634b8205176256cc5a24d498b02161c021824f239208424d1c5ef0bce16e4335940d0bee160c2c389a3049208bc17f83032e2a022ca9a890f267a26544658975040a25ac2598d5693474fcc348833d1002360242dc5830b0a14341fe4801820a50e22bdc5b9002a14cc35844579a92162c6b343298b7200543588533113600542c085b91926115c62486b10bde1a442f3857b0cd60bbc9f9816710022cd48d888310e020ca42c085830b0e09248e18303045d200618283072385115e2c084568af7160400a889b0af61a645ea457b8b721ac42c08c930962160429085770fce1bf436184578aaa2972194c33d070e0eea192c16303d1005619285b90bce17bc00a86690cd6226c3538457058625644aa857b188a2ec49ff8605068e17e42f3882d0f660ca4587941b0552202c05484bf098630cc8ba906518510ca6415877d0d2e1a3c102832888af16e42f385ef002a19a4353889b064a19ac1a3868f1002216c22b804109e5216e022857a88af0c941a3889b08ae200634891f7070e581222bc4570b72179c2f7801527fe0c94335880b020e360222bc5b90bce17bc00a86690d4e0c94335889b0842170422b929a8b831a3c2a184ee88af17bc2f385b9002a19ac210808327fe0c9422b90831b010ca619484f288af20b43d985ef0bce16e400a866b098612fc21086690d4e4ffc44d83250d2e181425883470d1e579c22b885b0b822ee44008bf690b71a3c5e08c01100313cc18681272649170630285f90bce59fc832858b01520aa41be8d4e88af20ac3be882d0f6618145e98c1118ee319418693fd08ad0c962dc85e70bde0054334866b113616044d089a30d4e3124192857b8b02161421094e110150c962c08bd50d320d1c34785f90d2213cc27781270a864254361882b10621df43808325061a30541bb838707710056177834711361a3c2f38209002a0114020806d0a6f1a9c27942098d2216044ac89a323ee0e1c7d082c2802b0d549ff85b904aa0bbc1a3889b0b024cfc0418403208209ec17f91131aba00546248bd5171e170442d8801182a1d44af390831a46)) (q (ReplayFast.packedGroup 6 0x359c6dd827b053e477c65c871304410a1e111872d0eca35d40da8db507ca08e4028805f1b0e056c01c831f050e04a468d8007002251c4382803f0ea232e413e82068ecb017c6c38d3d1aa60a1c68d81c92e2a49da1f2c05f1b0e03a407a80ef01e635d466c8cb91a621d9404a81bd1ace0b3c06f4223836a088c1f2491384920b3c88943e5836a36d411c805f1b0e056c01c85ef0bce1c2c026804b008e36cc6b38cd907ca022420f9113059e19aa1f2c039036a36d411c805f1b0e056c385804719b201346d985830b0a0fec24f8db88473100c20984071bb636da110c08f01e202b20dacd31020e14da02fcd3123aa017a033c2d3294d017e69891cd047235d4110806700be088c389869101fe03e465c8cd907ca023405681971a3606d40f64067824e019c03b806f01fe03e4b8c81ec80cf05bc1108d67047235d411a82230096019c01c95b703d2346c0df81c31a1233640aa92b929590f962c0858704f609f469c8d528473473c69842239b6a03d407780f31aea336465c8d971b2508860338db50496444c11080f501de35d41678cd88443088c1998d0902aa092c889832f1b4e471401c85ef0bf21c2c39c92050441088e125911305620cbc6d383331a1216042c382230e721c8411c8d75059e33640d696a5019e32e423e847f178a36cc6a996b7047e36ea11cc581047642e46a94223865e369c1998d090496444c2f785f9240a51a46ba82e9035208ec1218db91a62346c6a98dbb01f2426c0218db31e6e4d5c6db405f8bde17e439a805f04960ccc1979205222634246d38221a8d249d417481a91b7234c468d80f92a75019e6da8413247e1aa46db405f9ace017c6dc83311b4e1d6c34786910d120884033815d1a6236dcaab81c1291e36cc01382230d5236ea111d4e30b4a336411180f926dd08861988da70eb600e41f28239122636ec11081f527fe354a110d3850442087466c85a50562075c072849f1b65244e1f283311b4e0594025875b04b24ffc6a981f5270a087466c82b10566075c06f8d7500320254a5d8cb90806434c3824239846a08e46ba8dbd1b750f960b2805101060f9411982351aa635246ba43e581d20cc46d3804b0eb61c144898dbb27fe1aa46a98db703ea104c9c28db501fa336202fcd6700961d6c39a80390d221a242c18d0902aa0434a34813f09f2337c6ba823524ea492404180e91f920f243828cd91b660ad41f2805ea4eb0554086813f09f21a443448583010e05cc1e48db726ae36ca7e4c6910d12160c04180e901fa0f247e48704a49306940f88d3099bf069466f8d30a40b0954197911306660b3c6d38d0919b206b4a3451df809608e438251c5809601246b383331a111d9610c91c5020a0d1c3488764a38b0d1ca2850d381e603ac6da8cd9009e41d27e4cdb5080e36ca489c4031226102c6edc85b1b6536f63308dbc9baf0dfc0f481c306ed365e04a80b89b2b5c1c1bd4d81a0a244726afc5ef0bf25c34b8d489b9136014c2f785f90746471444dc6911135355667f81a7199d342e02085870b0a027408a803299af05fc0bd89c6993b341468a85a51a1531e6b49866a98cf2cdc6df495992b234d25ecc5810b0a504259bcdcf0b4a35aa4accd250b4a3512489c411082e36da466cdb30b16355244dc5c12b0520066c08d448b83061c0c490f68647070c84140258d4a096490788f0802b00542f785e70de60c8c4ac8955004a19a490286ac804b00544b48323161e25544ac85810b0e1bcc3fa82110bde179c2e780250cda170440581031abd17062f785e7002a1bcc012866d0b9e25a41918b0f12aa160462485870fea08442e091dd12262ec22e0c323002a16e44b48b0f0b023124348833f1bae0e1cb8d839d17d22ec4194d2f12c664e62012c5cf0b7216041918c49002a25a4587860912aa25643798bb1004a5bc4405889a8647161c2c0801512d21bcc3fa82110bce17bc2fb85c1064650349f992750d5a1abc0b3885b283a198c46696f12722040407d8303095200543799275283a1abc42d85870b0225a43fa82110b060ca464e8c7918ce434c1f38d5119110ca635685b90b0620041948bd917722f0486983e71aa22f2a400cd5110010ca6223820506522dca466c5f70b02179c01f89a11196243c99e8205065225aa191c5c10b0e160400a89690de61fd410885e70bde17dc3448355119a2cdc33391df0212470ca5d94bd061242dc1919617121e244e1028d2286470d5400a86f30bce17bc33391df0b021fd408491c3119a0d1c1778913240a24cc191890e9227244c1918936966f17041aa80150bce1bcc3688969166e5c5cb7e8d46966f005437985cf283a49224bbd4bb2109233600a86f30fea25a446588cd240a173c9078d468b83005437985e70bde19b42e081071a8d170600a86f30b8120062c18b3716322c9c58f83e721a517066a38537a39a07cc0b181ed010a5022194cd57195a11446a942098bee16042f3858528b611dc1f0402585de0c1c1818b0f16ce0814978825d1f91005610489ad10020ca42f785e7002a1a949fe810128290056194835506a6200400a85ef0d1e16042f385c11b42506c3358669004a14da2e0c32906aa0d4c40080150bde179c6d0926d2836009c33585c1020652f22e0c083098602ea104c80106520054a03897704121704478941b1b41170621084270b82) (q (ReplayFast.packedGroup 6 0x33b438c842307c211149a8872d0f8212da38cc54327d912d62a180ef096217dc2c085e70b0a11dc65583e1011a114c05784230e3234ec3e1856f096912e625c85470972150c2a280910bee0f8c2f780c3096212a420380ef0bce160c5208a4312d21b3c4e984b70f7a1bbc8f98015143e53b406682f11b011c9612682e6897317dc04883e30bde030c25884a9080e03bc3df8453115a52bc39287c3097122b6222854b034a16042c283e1010e020c5218969018207a465547bf87c6101c07784b50f7a47cca7794ed01de12d43df872b0bee17bc06184b1095222b42a185f70bce315423b8a2c98ab06942a18c5501fe33be04281e898ab030c6aa8d3b2a664f7467648ad834a150c2fb85810bce1614275842307c211dc0be8c551aaa34bc676812b066222b262ac0ff2bd922b60ad8d288003017c00088ad1a3233bc4b78d3701de359c69f819919da13ac69d856f08263154222871b1a6a11fc25a87bd23e605e4a77471b81de030c2f785f70b0642ec85a847d095612d428a87bd1aaa1c6a62ac96f1a6e030c2f785f70b0216141f08083083203042548d3512d231526b3c96f0bde16042c284e709da11bc6a483e1010634ac06082992a5933be68c8cab19de066c2768d3e915b000402f8d971ace13b402f80c30bee17e405380450d1e1a443448db3024a48d44568db580e207ca6d9c0c3008a01448f8814903d9359e04293651acd315623f8c549acf17dc2c085e70b0a0f8423b8107124a1a3c27885e70bee16042c283e1050e11da042c5810b0a021c042807f02e2359c1f04da78d2e4eba6cbc05f1b2703fc2c085851aa611bc9af83e09aa703fc49280ff1aa607cc0428d678d1e0f642788169297a04ca6a9c68f01fe16042c283e1017613c4043942698ab15342a78c549a1324949f643e581fe11bc1f24b7ba39a1ac24b7c5810b0a10847d040018186017c2f785f70b0634240008d6712de025ca7384ab217631b44b78d310d1e160c02f85ef0bee030c04b94e7095642ec28f8d532a1225a46c993f902e23764698868f0a3e54244b480ff1b863674b5195b71afa030c2f785f90b0636b417482b70a9e2dea6c9c5ef0bee030c2558c710a9e37624b7c05f0bee1a3c2c085e70b0a25bcb8583e109e2548c23b4d8799ee37640ce8cc092df030c02f85ef0bee160c5ec84ab217625bc636cdcb08fe370a4b7c05f09ce160c85d868f0a2e35d49fc8de30de225bc00a45918d2e16424b7c05f008a25ba2c8c6050b2125be2c18c6f0c4e1a742c08c6d12de1bcc0f68c2b18e2170430286972bae2fe26bac1632995359e0008d409aa716042c2809708de4aaca6a4d3180a2046c11c4d1b8b0216142108bd907c234fc2338d308003342402f868f0b021614000842117b20f8427884671a3633b469f8d31833a32aa68dc1bb271d00068c6800099a3095c330920f00e246a2000cd09008e017c2fb85810bce16146768d3701de000421184e7283252941f090a11a6a33fc22284772b2a11fc0aa8d2b0172349c66887bf096d334601c85810b0e1c24118823b0426348a000cd3701de342467680c300be17bc2fb868f0b02160c2c28d3b02ba000423e84a9083242d41f084f90a2a15742af93d119fe00540c78cab021a023469583671a5e48640d68cd0800334dc69d84131a1233b40ae8d3101de017c34785810b0642ec69a847f1a3608e408d851b19fe13ec6368c6f1a9235142de80009a931a3c2c08585084a50aa68dc58300be42ec69a8d3b1a1233b42c08585195606746958d3f1a360f842228d471a6e11fc2098ced02ba03bc01c80471a9219848e58d2704821a946944d499a6e11fc20980ef008e351469b85ef0bce19ac8e59713047e348a68dc3d91a8e342e365855a9a13017c02285810bce1614275811509da34246858d1b1a6243dcaca83e1084a34e684a86b09a6334dc69d80c30bde17dc028805519e233fc25492071a69346e27685f70b02179c2c281690376346c1f0908708ed346e0b481bb2551342eb4f8d409a1313ac84a857a9a0305a40dd91fa815b46640564cf18d1e014402a851a931f263c2a389a699bf013c9634cd9856e0be265ccd01197215242a68c629973340452a8545146d017e6988db900be33c40208169231a07b40f981c5038e020c040806f01fe04148be94488f0f07140f6478583ae146a3b2c46b0ead100e081846b07cb03041a7c9690ab50a1e0b491d28447013c68542218b061614b6c41b5964202ac62c4129837a1e1a02fcd3100be32e407f853680bf06d409481971a3634c402f81b903d9017e02f81b5025208840cb8d1b1a6251643489711286e4ab2110cd31020a14da0dac05f1b0e090411e8d751a7a354a094c1b51b6a017c6c3815b04423424086828719720d3c094822301ea4fcc6ba434f80be361c2c08587063e354c6c9829f04290a1e1108d09021a06d46da805f1b0e056c2c080f3044604a418f94291aa5088e08680491b6a017c6c3815b0072160c2c287270e5a1ccc3858403080e36cca6f83fc8443017c6c3815b04461e141108d53063e0d3a11cc5870b0a00fca864221836a36d41f282390442336402f8d3d1aea011c6c3815b007216042c390b9042a359c13d9412844306d46da83e504461cb411c805100be361c0ad80390b02161c3b28d75050e354c02194711a3642e4a1182151b26) (ReplayFast.packedGroup 6 0x506428a8d3b19fe104c2de846f27a234fc9f5856f0e3634622dec4450bee179c655847729f613b438a967319d9080e2c08585040634d2068c05f0b021614068842117b2041c4b783e1088a16f465d8c55237d16f62c08585040710841f08583097642ea068c0c300be01142f785f70d1e1a443448583040616f402a90bb216a034425594190a2a352438845bd818617bc2fb8581095228fc2fb85ef018612a402f8203084a0114347886b0b7a0094384816302e2476444e86f1147615949fc470980be10942c0886b0b0a0f842dc85f707b6527c8c382090a861f022dec0c30bde17e412b824d1aee35a417382b513d1080e2f785e7040605a425bd0b70cd5080e6c980c30e4633cc6e385810b0a12dc65d8039040610542fb85ef018612a407780470b02179c2c1844508ee53ec2738a41147e1c546e085bd02ba1c22391c0450bde17dc34786910d1216042c1858500aa42ec20c90b509560f84a0c851527a21c468c692348407030c2f785f70d1e16042c185851b7e42ec20c90b509560f84a0c8515088a34340688cf527a24d4465e872d0e2e53ea068c5ef0bee160c85d84ab216a157c2c0858508320f842f384ed13de33ba067c0010186017c02285ef0bee179c1f182030e22033c06884a90e4613ac43586b10cd6517c4014723819e03442fb83e30bde030c25485f90b0633d43918da90f8622b46338d6b05da0af45bc48ad866634340d694668f8736a467a80391b9e102c2fb83e30bde030c25480471b1209140ad87c31af2515c15b83b324c51f0e6c48cf5008a160c69e8d57063e2ef447e8b3704921ac421191ea8e4717dc2f780c30952160c2c3871d0ee6319c520471d8bde179c33540d18d1e16042c2842117b2041c1f0844501a246fc0d2871d2bda13c238ec16901a216042c2842107c211148df81a523f503464b78107008e030c662840b01a232c407682430e3a1c8c0b191748e4725bc6538723194a1c960aa968a8e4725bc653842107c617bc2fb84eb197e509427d8a3b1a0212ba38ec0ed084225bc0228ca90e3a329c0d394ab0e3e1cac39b87c28e3b32a4048824301da102c0838047018601448ee816323e2042c0898ca528ca056c659909704a232bc65682b503ea03349b987610e4503464b78cc50842030c02287251952024438e80d100c2032c38f872b0e6e1f0c653805123e2200c0898cb302b63292068c96f020e011406882b1239232bc2d282bd196e50ec654871d01861a3c34886890b0633040e388a1235205a491a472592de33dc0dd8cc081a325bc061804519521c7404880d10e3e1cac39b87c3194e01448f8810b022604ac652471d820e06ac0d38cb72876329a067c3e3019e03ac076872512de198c65840cf8b02161421283e1088a0f8c38e87150e3e53ec3928bd9020e25bc3318cb1115a033c62ac1a519dd22b615882b52e3632ba392c5810b0a10941f080c30bde17dc392471d8b02161421283e1088a0f8c06185ef0bee1c740d291bf115a1c962548cbd08de0214435949f04ae09343928d79056a35aa456c96f0cbe331a3e1d35102223294a498c548e3b0f8c06187c3115a1c740468cd099ef2f640838cee8e3b030c1f188ad0f8616042c2842507c21114066871d0e2602bc668c725020e197c84191d903e131562758cbe8e4b16042c2842507c217bc2fb85f9095232f4237886b010a27a4392949e915b10940228cd08f87109402282b12e361f0c6b582b519a235e23e1c2b12e3625bc33187c3006e32bc15a8cb08f871f0c08382b12e36011c6b088ad1ac609043de95ed1ad922b608390828f87041c02382b50cc61f0c8418d728f8708dc3de95ed1af51ef6204952e8e2316042c28d37084225bc1f08cab088a00dc04680eb015e1c5438891f3019a0ac43de971b1a4a0ad43dfc6631a4d1ef639580471a8a102c25a8d3b09d633b49a88cff0f7a34a40ad82450e111ef61998d25057a0cc469744b588161d7402395311a524ffc691823f2a8633fc19883331a5e538c692420387c6000406185ef0bee12c425484b50406017c69f84e707c616042c28a3f0f7e1ef42dc842528b61f062c88a428f7f34ec1f1868f19fe146c27d8a3a8f7b160c520895906661ac2101c05f1b26080a25cc46f096f517c1f0420380be000425a85f707c617bc06184b10952080c25b84e7231a1a3c28b8d7527f228ea25bc5810bee179c2c28477010a0f84041953b1bb1080e2fb83e30bde030c25884a900be21ac02285e723e212e410184770e31080e02f83e30bee17bc06184b1095221ac02291f109721a3c3488689246a12dc4e9810b01de011c2738203197e374c0b185810b0e0704a7592ad020a08446bd827d1ab1080eaf989d30b0228fc2c38cf7295208c410182111ab512e61f1868f09d6044c28d8a3b09da374427d8d0e896f17dc2f784a90b0228fc4b48a430c0a1a5c25c81692cf2160451f896914861a5c30285f90bce12da25cc581147e25a452186970c0a21ac02f80450d1e17e434886890bce48d40b186c7105a487425bc595040242dc15444b587c6101c000805f097212dc25a47198d1e16042c2970907c112de2a185f707c617bc06184b10952017c2c085e70b0a12dc23b83e1145a108c2298cbf0ade28f225bc05f0a86354a25ac5f70bde030c25884a901de16042c28d19096a34c467f886b27d6)))) (q (q (ReplayFast.packedGroup 6 0x2be0889434804b017c012808f015e1a8c33086a5008a17bc2fc86911a9202c4174971b067902c60f681bf03725c6425a8db4815f009402f84250b0216141f0808f008a17dc2f380f9016202cc05784e702e211dc1f281f0815f017c012808f016202cc21286610b0216e434785871a92082408596c502264ab40de80ae822716042c3805f004a023c058810b2d8a109434780b31a92082407c804f0cc216e4022808b02c607b4057c1c50a320c949fc8cc1015e35f413e8d5a821702cc6a486610bf2179ca1182a8816703e402784250cc216042c283e10bee17e434885e702d2088c27683db08ee528c12989691bae0a9a058c65f004902be5908b23164a151c2c8408f804a000402f8ccf011e1984352805f004a000466780af19da34a404785b90d1e1a8c3798d4909e20be42a180b12846348a058c5f90b02179c100831f05522bcc2c88af0815f16042c2808f084a0f8402780450bee179c2c384eb09da34ec0578d3708ee104c07b80950066042c089813119fe0f6ca1181590462093412b8d231a4a349c01d81f501ea4de2057c65f011f052c332842101fa25bc5ec812f1a461a3c546808f19da13c468d80b2811f25bc6558d2701e204bc5468d450b061c4469a840b009a16042c2842107c211145ec8d3f01fa348c11f804509d6088c69d80b11a3234a40cd808f02d64274057909702b21c54692895919fe1d740fa821f056254146a0414b8e3a052c69b804f008a161c2c2841501e632ac04a803302264fcc0a5804f0b0a161c0228d37082a03cc65580950066044c67f84eb1a7613b469f856f122603ec347858304aa42b420c8d3512b2146c27d8c80882b04bc69189131a4a07d407d814b09d634ec1118d451a6e105411f803b009e01142c3858508a632ac04a80330216044c67f815926f1114e692804b09d634ec6a28d37082a348c11f803b08a61c2c3e885bd1a5213b4a95856f1a7d16f66a28d231a4a00ec22981f504aa42b420c87071a69114e2758d3b02be34a412a90ad083225641ec8d190b0613b469f8453033628d20a5cd451a6e1054676814b195603cc38e85bd02b6057469496a11a7516f60978d23122634940fa804b1a8a08fc01d80450e0a1ca42de92c11a3116f64898d2501f6013c2c38585013a51c40198cff02164de20a5cced0bde179c0a5815b02ba34a469d96a10cd5052e02780451a6e1a442de80f51a4e052c16981d728e2203c69582990de60df20ebc9130d220d120a5c913009e16142c38045012a00cc07b868f0d22510406f814b024a529c1a2414b8bde17dc2c181d7029657222ded4c11a8a04bc691823f007634dc20a85bd0e0a1ca402785850b0e011404a8033021633b423793ed025a4fecb50871c8b7b1a3c2c08585009a012469a8cff0832216ca15412f9a8a04bc69e871c825f4ffc2c08587025e09ec10a412f9a5209142c187111a6a102c02685810b0a10841f0844512de32ac05884eb19da34f468d815b1a4e03c484e40b18b02161421083e1088a25bc6558bd91a7e1a3c2c18d3b09e2105c0af82231a32066c04780b10e2a1f3c29484f91a8242d42498d350ace13ec0eb8cfe804b00040128d46816713ac67685810b0a0f842228cab008a04bc39687170eaa02cc05880f1001a349c99796a11a5104be676804f0bf2179c2c19351025e33fc694885b02ce500c84b895913b50be62c0858704f65b14546402580be011401285bd0e32033c21282f88e371c8c1f0471980be1a3c01285bd17b213c44b78ce904463774663819b1a4116f627584e70e321c8c2de896f0e3633bc0e28d868e4717dc2f3912a87cb161c2c2804f012a0f9238dccc919c20674651402580be00940b891d30b791c4624890ba8b7b139c2758719008a17dc2f385bd08ed0f961f280328b7b03fc0b885870b0a33a40278095006607ac1f2c68f0d2206f40db8124804b017c1f287110d1e16f42c08585084a0f8402286af004a45e443547118e22033a192c0f90d1e160c85a8519037a0c92388c71100bd16f65ec828709e10f961f285bd0e23041c3478bd927d116f61f2810717b233bc1f280450b0611f485d842117b2507427581070b7a05c40d296f100a2013c6659467199116f608385ef0bce19a42de8709a37a1ab22dec583009e014c66d8ce719c2334c2d2898e87cb11f402285f70d1e1a442f385870b0a0f9427584e70e3211dc674804f1e7a02540de81b726810f96022945f019e0be6357816f004a034603781f2819f17bc2f386668003017c00080cf01a2017c2fb85810bce161417c83e502d213b4a2f83e1289a11da1f2c3e503d912d634786910d1201bc07f923487cb1a442c1847d217631b40dd81c70d1e070406180450d120f948fb923487cb1a3c25a83e509e112d627385f70bce16042c2842307c24d7423b42f980be0a1c5ec81071a11087604682f8840708146ad40d18b0611f485d85810b0a34d423f8d371a8210845ec896f07c232ac22294fb0e2a1cac3e780d109d634ec204820319fe13ec0ac852884071d7465580eb006e011c06184b51a8a198c6af8d271a4a0ad411a821d0f7a07d469493ff1a4503462f7868f19da13c49a88cff0a16529468c92c10aca159c0ad81d91a521a9c37340cf8002017c06780d11a6a080c2c0858508320f842228583216a42ec02a80c30bde17dc3478d370956) (ReplayFast.packedGroup 6 0x115c4b59259221a20bc3ee921d0fb6151448784cb002a3db48c090bd259226844d489ab0d364bc4ad886b50de6184c2dc830b0d9e4db4355445786de243c02280412906261401f801f008601f482289a11eda57ec85e820512ea0fe42b292711351114e2be91f4883318442d044158c0a19c2205c54920d2467a1f6c4cb274d0fae8c885e10e910f96305926a87c3069c75f43db808200fc01a8ef91c7a37cc75796e501d652da1e0c69309e90dbe3788810869f3bd49938eba847f4f8c29d423982f605e4446421f9d0e381477d40ad811a03ac05696a48413206c97841fd80a60144349834483eb014c02785ff0be60bb209dc13b0c2a04ec3bc861103ea087c770804b1d92082409d8611214e3b140fe8df108a222f44b2827d0b163b3432b8ee6843f012c7648209027618448538ec503fa37c43bc841b0cba1954b3a8ecd1dce3b6c13e858b1185082630b813a83fb04ec30b8047294638e20facedb03af1064b3a413b808e38e40258ec90ef2344c68881d7010607d416c82df01ae04ec30041f583fa011c71c81d701fa03ec040808300963b243bc8d131a225254b7c822f0b6207d20fec0471c72075c07d80fd0102012c76487790bea07f411781f58b5e19aa0ebc04b1d921de468980471c7234440eb81eb292a07d42d784a1092219ac0258ec9008e38e4b05828b1dad07d63bc804b1d92075c68980471c7207ac688949503fa1284248822f0492093433541eb81c600ac014809f014242acae583fa83af011c71c804b1d921de46898d1105b20b3c16f94950c025244335935b2311052e0c3831b2b0504eea48935b22150496167949528f616c492040c580ce2d9c1c58b5680cf0e641c98b4680cb1ad48e8406389be1a52012c28d2525005e031801719fe07ac01f80e9239a07cc0f6892502d215ec1f286af0cc20092031c01703d603a400085810b0e34540318d0d01de03d46658d07012a244c5e28d0507a6340a031c01719fe07ac031846b069e4cda031c01719fe03a4492832480c30f6c000401780c2005c0748001079e1a3c49284f280c3082400b405f86de064a012d45719aa03bc6bc401783d603a4000868f0d2216042c3806700be07ac0eb80671a32044400b868f0d2204940748027018a349c0768ccf043e348c011814b004a34940fa8001027634d41e080bb088a018403280630e1e59020a5c001079e20040a54025885209348568024843f1a449ff8d4109263cf40ed833e829707ac013944b1a7e153c69f85810a8e2942062c027017234aa00bcd1903d600fc07485810b0e08fc66780ed0122349c5e286631a46031400b80550442106c0a582f8818b161c2c08bc500020f3c33188011a3208fc6aa858323921dcc98c81dd152e05ec4e04017800234d41e08d4500ae018c01e8d2512b207d400b86f70f5e1d6c1f580c5043d019e0f58001079e16042c1858700ce34dc1f08239047e014c02a8ccf01da349c5e28663100225644ce43e1800207ac0338d372a4e04541edc3cf1345019e074806683af03a41ed83e11a6e019e07780f5199e349c03381d687c307ac07483db2a0e25a400083cf0d1e549ca078583047208fc0298055134e333c4ac80ed0f7d0f6e0f58001079e16042f3858707c20fb411f8ccf01da349c5e2866310020f6c4b4875708d6199436743db8cc634646aa858115aa0f6c0ef848d02250fb634781eb07c2009c3488125289634fc074908512d2346400083cf0b0213bca79840b07da4ffc90b43ed81d207ac05d8445210a0444030806500c600041e78d2307da0a6469380ed199e04ec69a83c107a21e84400824d1a4a07d4387440b8b02296c2a48c9087db03a484285f9060a208a1f0c1eb01d2000434786910b02161c02fcd3701de03d46678d27012a244c11f8bc51a4a049469183d300be35121edcd191aaa16042c1858715aa326c0ee877312b108fe01f85870b0a337a0f5c23f07b60f8407880eb19aa349c07482e902d207ac0e28d7c87c34fcc11f80eb01d20f8448991cd199d0f869f9840b0cc60f6c17c8221047e03ac030806500c603a400083e1082a34ec69289591a6a0f0427d83ed0e7a1eb4008948c882b420c332944719d10f869f9823f01d603a43488cff07c2332a17cc68f05f2146a205c23f01e203ac07980e91a6e33746bc93f312261a441f0c32306890f6e11f83db01e634dc0788f971af10f6e0748925047e03c469386651a8d0c9600083cf28590be620d942485d351b4000423f998232ac11f8787194508fe65580e901de03b465e8cb103e6198c0b781710d6108260b480e903e5017e1a28257012a00fc34785830b0a0b4c06f805f03b6536c848816d0a31052e8de93f282771244089412f80020f3c46685a508ad044e2c185850f45042e1e083e88167018409d40b18ebe04ea047c10f28c902162f785f90b06161c125822f212e0cbc084928480bf17bc2fb944101be076c25240258d22160c2c3822f05ba0cfa000c05f011e0004012808501f207ca012c08f0002009402f84e701f22dea000c05f0002023c012810b016216042c281ed0972000402f808f016633246518197199a06ec671410b81622f640598cc903da0694085816328ce332a085c5ef0bce12da058c0b301623422059c4ed28a602c62c0858501061c6a012c08f00be16042c2842507c20094276872328a5)) (q (ReplayFast.packedGroup 6 0x121c367401d80f201dc0f8801908ae037c2d486ed008200fc00d801d008601ec117864b070e0dec4b486210d9e062c2a1801f111a221c42288931106450483687f10f2e05ec7758eed036239d200fc0190036062c03c807703e216a4376801f02ee217411c8f0082ef01e403b81f10d6a05da0d8c2b5247505de18683870082010c0bf8eeb06b639d418f87911de24434a5f84c90a75007e00c801b03160e1c00e807b08ae08bc03c807703e2037c2d486ed003e010c03e88cf11e623d442b817702f606c474187911dd63bb447d910d0466525c9dd83fd27120f6a325d3c30b51186634d92d68b531bcc01a890f006a255401a91ff12d6265402280412906261492c87e123461f7437086191342115c47794992ada24cc98888ca8b27184c31a86688b1f0e5c13196068863065c78344198c4611d201ac4190862254c379843111ea1864218894d006a08147f990208af30c348f144f585e24142218c4f5072200d417884310af21064485869d0af200d413d84570c261bcc9da89088af300d427a82f1072218bc20c85790d3a163c309861904f6115c91b80430de64ed47c582051335163e4d2870f057255b410c87630eda163a2bcc4f5006a10d6178839108634144b0f430f872e18bc8f09498806b00d420c875b119256ac30b806d28ba254c3308665061e09ac496430f8eb6106448584f504c60e5c3178419061a52648f1878f0d3a430c7ff89a4806b13d43178419006a232430b895307220c3c48591e122810c3e27a8391083200fc021892d04d60aa417783bb0f2e405499492eb0d3e1c6a01ac75f06f2184c35a84f5007e010c03e93ef0de6121c01a8459122a1a741c8961f107a20fc37f8701061e0bbc15485f507720bbc33684b10a860d1c35785210af22482187c4f504370e446c0403580fa1ad4309875f27de1bcc2438619007e010c32582a92e0216e42ac8041008a1cf401a869f0d3a520c4be403589ea0e5c31782630d063cb43f780352652478c41d8679061a1fec47c8841120e242421a84310b2616a410d830e8c9713d4131839700fa1ad430993ef0de6121c4b486190c5e00fc022828b0c9618dcafd86010e7a10b4341464b85de13d413183970de6184c9f786190d6a18bc2ac873d0d0610b4300864b0f0e478c18688f9085e23ea3c3c4f5072e18bc1318f230d3a1ab4912894e8e7b007403d8457045e13d43c3830d23c61a7439e860712cd1e1e47c8607120d121e31985c708f60ae4b7593d5051642ac243845d2a391d7e458861309ea115c45a83910de64ed4463911d106e40e48a088b3109201e403b8041007e07cc89892d08ebb488cb0f44f588ae106447584f50eb7184c37986d089eb115c467841911d61864473807900ee010c03d807d09ea22bc102885311c607cc2a490210d963ca227ac457119e1064475807900ee01ec03e837911aa234c4299001061a13d441b90392cd513d627a86dc8e2b09ac89b44198eba1d6c31784190e2a182c8bb475d8d2e1a643ae475b88321c543058457119e1a6427a92cd11c513d622b8041008a1a7ca4188de88331c5422b8419072e0e3446a441988321d6c34b845709ea234c46a83931106576c92788de89eb18bc1c8839b122a224caed84f512851c5622b871511b623e43af839112711d7e20c89630c0a1a6422b88db0c5e438c34f96f712b51c5601f80452bf61c5420c875b0c0a1d7c1c887868ebf115c3af4787927e48244a4475b88ae471a38ac75b0ba618143ae869900f201dc03d807d0832262c36f88370dfa1c54361475b807e0114afd875b11f64824481475b8d321e1c870875a8f0f00fc02295fb00821a7c34e9483003e01f41fc897d0ef318ccb75475f9f22213a3aec419120d1d6e22b803f008a4ca436d88db0c5a57ec46e4755872e45023a4c6150c2e22ea39ec04523020ae44cd4725a0da405497647238c2a01b238ec14f06851c6e4c0892d2bb6228a38cc61327dd1c5eb64919c8cbb4b2490a902e8b7b010401f85a19d5a39fa22bc65d0b7a115c2d090731191168613d838488af16f422b80450082520c4c08717106e40e441d87fb1216210c01a8043206224b418690731192097cb6f899f06b2167c2d085c5070e0e642dc85ed134a228c410880d2b5e25ca38bc457230a42f44d245bd8e321c5c2de47198e2e0b0c22b8825202a461485e9073118d1c5e02280412906115c01f90bd0e2e46144be8909248a1a644b895fb249e259a38bc045106e1bf482182c32302241a32ec7170afa115c020804529064e5432e895f12b623e434d8719230a42f44b347198996115c34f88f9107220dc40b90ff061a246c98c886702ea152443e465d808a0104a41865d11fe01140209483007e010c83986f3117e081438d886c8cbb115c38c865d0c4e42f44c6465d8866115c32e91008e3702ac706471988ae1a7c26584330a8a440494685dd0c4e1d8c83990bd1212231c81a88768e2f186422b8041008a520c9ca897b12c610cc4c485452202189c85e899a8e2b1554439471184320ae2387c0452302267a2dec045230216f2383c0490e491bde2e386aa8cbb153443746558d2e495a2ded0731181162e1c6939889eb10cc2a5910089bf012493044b9840a5a4225bc83d0dfe418a25ac27126320c4c8a3822d2aaa403a20cc043008a106222bc36f008a0104a418985132a) (q (ReplayFast.packedGroup 6 0x166c81a8c46920f20f488e8459120e06423ddc67f0d3e30e429686b31aa2413c2dc8347175a311c3dd917116164c4422c491b86ba0d6c36686cb0a8620f43cd86dd0dbe19f42ed86250a72452c48ac7e522ad11ee2e3847b27aa573c35686ab084e05cc0364913a6ea243e9d283b886b71d6c1ae4191907a1e441ad868503211b1e342835a86bb150c41e882f06ba243c36e86df0ce6174c3638908921f20f48b0490b8ef2171c1f186ab0a4213f21aec83d22c220f436f8543107a20bc2e9835d25fe1b721aec83d223a322c36e883d223a33f44d3862d18f6079c56c85dd0f2219fc826835d27724c641ce8dad231a34ba484c62f0b8e4ccc74f90bd2c9d241e22c817b144d240eb2786de86d30de435c8637087212ecb4a879304ae0c2404180fb272223cc41384a9283a54641b4909286bb447485e8458832308fc1ae867f032123fe64395db15a523f60bd854f249523ee26881669197091cae344878c261ad4379875b090e1c62460c6b50c6644d2324d5f11165121e24393b4813f18f4ae7911b07ee4bcc11581670d1621dc2209291095e027c3244167a5e6446c126822b07ee18f4ae788c10a2e59640a6816710b6232c25748f9a4b205ecaa348f5815605ecb47835e91e710e49c880fb216a12a2477c60f0dc21ecc055907091d7214c1e648e78b92199a471c4332201237e31390f291bb153c36248db871a1b6c41b90390dfa1b0c33c904891ab148482748d3904243ec92248cf8d0a0d7a466c6e104fd02ce2a786c5218e467a042c1a7022247cc39980b328ed006600c8084919700648e0489b8032226a2e0c0190b81232600c96f0918f0064a7848c380325bca460c019249922fe00c8c168b3700642cd48bd80322d4a45dc0192d2d22d600c92ce916700647fc48b180324562457c0192bcd22b600c91dc914700648de489d8032542a449c019252d223600c9294910f0064965488380324c4a43bc019245121ce00c923090df006471943cb80320f2a405c019101521b600c920e90cf00648f548038032200a430c019235d217600c90a890b70064891443b803210ea429c0192259213e00c90f69093006484b4033803200ca045c0190115211635c818e908718bc8b94841983e2dac1788b1290371adc34a481980321a3418d831904d64b3a40bd0db21f6595a0f3c01903cd203e928853a8ffb175c2ee90e50d8d1fc640896ce8fdf05ec84047d18a8a49f2092c913024900d6186803486c31a7c1b047cf8076475a3ddc69b0f751f1e30b96508e1b1a5c38647ad8c6e1eb23d5c5fd0f551f0e35c929e80cf0e6c033458d8d321632191c0f906451f062c396e88f7f18bc8b447bd8c521ff2085c405021512d61ce84b4846708cca7b45938dde164a3d7c61117f91c2626887088277012409d47ad887257923d5c5ed1ee11e8e34c95508f43571479f4787807a52da3b6c0190856095c8f5475f8b5e0f223a4c6fd20720c34823938a8e7b00641ef84d5225a10ec05a84788e471a7cb2545038996140c96a87b90f8d047e1a2833d023e55e238dd0b300c51c3e268852d09e11c2602a80510a5a146a341c56f1ee9195e92c923d1031192e17f94a28947128c24d86008a230594288934a890318b426584372c2613f42b784808b7b466c07280e1098e027c31c951687d30064602400f8e421eac065800f07d116a6b1785688b3f1d5c05d829d01351676268921e8a7f145c28d814f0ad5115e1a192e3067d113606e8645074649e21edc3db1932154c53143db8aa2155c52b43298c2e0aac15285f5040231e2047c25f061a081434d8609105a20ac412921d0dc21df4836902f0502569c142858d064e0d7c2088241032e056c04742098d36097c10487bb07660ca21dec0190d1a46bc8ad437d845a55542da42cd805600bc0c942399ec20ecc7a5422f81fa4d520f8c40f07a106c6311826d016a0aa209ec159027901f63c891a3221a20c48af853e80f70e7431c827105c901e68a5906d20ed01de00c808b237a095c356406d8032042483a8708808b18442e4859c80870f1ca6d404180320144909403f905a1b1201ac6992c8900762ff847480370c7c1de40198036007400c890b08ae233c47a8035121e01148c086f10b8e241c03689090d2e185430b86570c5623e4458825d05e256cc887844d1f5d006e00e80190036115c46788f5006a243c378806d0c2e48dc45882f11f81006e01a8019121e115c46788f5003a010c02285b90036241c378806d0c2e48dc45882f12d5d006e02180450b3d006600e803508ae01148c08019135623ac4cf89530de24f0c03686171192113c1d0892c80331a640229181003a115c00c801b007e1bc49e1806d0c2a1d244b188db089e0e8448d403f808a0104a419181006a01e403b803f00f601f48e1896b130a1814afd89950ce225d200dc01d006a255449c86f10e45006630580452302007401a8457003223bc47386f1278601b422583870c2e234c457830d2732081483682cc803301148c0801d00f201dc00d801903621bc4b00806d0896185c1be81f1031616f4430885d10e6113c42441b1808a0104a418035130a00d434c89950aa21b0c412914b24b105de15c85c70de2447c9e1401d8c26007436886ef0b51007e367862106f5007600e85a90742192a00ec5a90dda58042d486ed003a1ad403e837b0c42) (ReplayFast.packedGroup 6 0x13449ee92650c86146c2af96b691bf01440298342849b014c126808a919f13a49d548c58c5e55aa0c8c17b2afe0642404c1fb04291faea4181d70b391f8e0bd87bb899608fa3d7c4332a911d76a5d94bd0325178e12f860f0bc51d2e30796888d7b0b6c8cd860089e3189c8804449a07243fc0bd87bb0a76178446742c58baa19dc35e8538835f2ca44ec8b09129206bc1c38449166a032441b86fd06b644342788b2324b2464c58b85d511ba4e5459941af961206bc57d84490e962cd20d7cb29118a2c24162867713b2112459a854909e22c8c0d78a6b227222bc825885304ea05d443e867f221a20f43ae42c593b2112459a82c516120e4c1c8893914d62b9c591875d263220dc0ba87e28ebb112459a88c52bb62c8c584924507222c74573826f11be2cc2162cb090eba1ebc1628b328f5f1ebc98c817513b2112459a87eb2bb62c8c34f86dd106e1f8e87f87e310f91fae22493b912251d76573875d16662b9c2248b350626276446287af2772412c591889306ee05d442187e38a922ca23d7c9d90bf236c481f86cb165215246d5475d93b2112459a854f1dee4ce4591869d2772160c598462587221d72301c39902fe1faa162c9d91652112459a8555058a13c4591444b83da3bd2224c6f1089205dc59844499612112c57d86251666580453593c3070e18d44088ae722ce1adc3f184491f521fd49a2830915e2398c08087a32c4a031c2a1860b163a56a458b44498c4a2ccc5358ae7118a180c3fa84488c070bbc6d18ae7065e2bc47ce9625056a180c731866d01fa51d2224c2ef1b46098c31586af0d5a3d5c21594b90b7253740b88ed91c46022c08380f91fca19b473186030f5e069c15a8449101250f23f1cb0908962bec31283808e971f8c59189d909e22ca2162c2c5106e1bf40d9c1b30d890b160d78a6b0d3e23148c292452c3e2cc458e826f15cd06ce2e985d5220106be0d787e315f506be1c9869f0dba20f441f87010dfe0ee41a381af0e321bcc2a1906f0d5d06be1c9869f0dba20f43a5883f0e0206bc573883721fe1b5c59982c5034a06cc06180c7163a13e42b49259104e2c5a162c69f07261b7441f870107720d1c41e874b035e2b9c3178313106e1bf441d90c3026a0d0410c8d33034e0b142eb893f0d8906be189839d263205d41dc92e5035d244e1ce81ed0ad23d723f1c38d0d3e1b7441b90ff129d13c62a48913106e43fc81c84f115f60e340bd95bb0f7513c62a48913107a1bfc2ba84b126ea148441b90ff1272576c53581ed02f255c429d853d166613242168433162e187c2ac93bd08ee13c47ad8efb022a1f8a49cc3931271244e0648393071a29acaed8afa8c4b2ca4379894d2c022cd41c687190a861aec31280c90dfe20fc380891313b1253eb6989d8929b29ac3798357274125262a489d892871a5427783cf000124fe2aa89d89273576c5354209861a0822499ce9b063e3e32496c8250d89248631f8271073a08b498c84b523060274176491b8d2e493a484c60b21924962483c85b04525552481c30d08a523fe2dc8219101909be116826e910f12342b242a584aa094415248838c2618d4377866690e7043cb8f480f81f2426a397c3750e5e1a4418d88b48f771524aa64771a5e22cf23b4c6ed292d072e2c0869481631a7405881cb2bb62aa20e5c0b10d3e1a7461c40b18d3e1a740e595db115e25fc82580b1112644da058c69d0d3e072caed8a4b0ee202c433e8175190219fe944835a83971a740e58ad9016219cc4e1854f0d86209480a80c91599072e34e81cb263229ec317869f158a2284189888706f2270c536867f156615649dc8acd03da502a33fc25d0866578c307876b2a1d072e34e89c30d3a072c2a48acc839705d4058869d0cfa14ec886835b159902c634f869d062619fc33e86d7070e47dc3b481cb158a220c43980b106ee270c55481750722556c53d87bb0d961b240f68acd0a9234fc7be904b0ad60f2c3e147bb870e559c53687bb0a861534367861f15651eee562853b0fb61df4b818d5111fe0d1c30c41cb8d3e1a74aed8c390722072c3cdd3191701072e34e869f2bb6292c18988af20961dc489c867f0ce619f41c88b81039602c23b8c5491901072e0ba838723ee14ec3ed877d10a655d411482010ee2072a3b4c69f0d3a1da4aed8c3919160e445c0931902ea08d452547698d3a2b64554839114f64c640ba89c3046b19cc33e854f101d02c60588a8881930d6c36e86df221a4c1a058d5db178d00361229572801708d49b4871f0192002c00680b084e7071c8d4426f8c7a16dc1fa80dd07520bb4139826f116600cc0a4930e8e9b0e5c99444818866153429c435d86b61f248d383e709010d6e1ad883d105e151c980435b86ba0d6c41e876886bb0d74312835b107a44743cd89a71722116462591450dba1b7c63d867d1b0a176c0f39319073a0c4c56c81750a820ee43f083470e9a2e723b4c6dd0dbe1a7c4844625907a4514312835b107a447463d90bd120518961ae862506b620f43b485c722c24cca3b4c62506b620f46c286dc8c4b0d6c41e911d0f223a7c4d3835d1722079c9768ad886bb20f4974435b86b61c620c8c17b03210d6e1ae835b0d961b34312863308f5189648d835d06b61b2c2a1883d223a15646128a27120e552c5858bad107a44744a887690f221eec36d85dd0c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b0a668c82d011e5b425c0c04f1701333e21c8b1c81c710f40714b0980ca2c241bf42c985920b543004ccd8e6e2012218c4311d2117ee2f485fb08e9332e2b0928e8f9f39cc7688edd1d8e3b2c20687ce9993391c75e81a71df1003e402800f0e71331e08d932c998b4d44393847f8e6611fa65dc8b3067d20663488818823f1a4c08f46038a8e180a23dc61308f506560e4819492eb05549bb48c192ea32ea23fc15508fd1d4e2c188c08b9b18dc3a9420d8b9a0832036c42700d9002601d8008913b1ae444e4395996e063a062c58307f5019e0628067072a0e3c5f44afb81362bea661c38b2d4d33068ff94c0997f42e4b2e450b8a9215345b641e383ba142c0f142e5849a0b9211cc2391e8532f685c82a898db1ad41bc8c6c997717dc2f784aa98db31b40c94cb78d724b4a659c6b906d6170434a4c559e86393c0768c7895f7315484244a5894a2becb5a4cb18d1a1a445914caf9dbe2de2656c391071a2d2210ac2151e9132a679e94632982528c21c9648894b2bec15485f509492a662c285830bee17bc54c42fd9a820bf46a19380994f3d0407a8f7485fb3df477e819b1c0d0bee17e82fb01150cde0f1833703bd319e73f8c671ea532967be8efd03323a22651c9e70a8a27b210fc21f194637cc0ce8e749947066c0cc8dea99371104a81420d841a4dc2381c0390e0530160cc8c04992338247bf4b33812e2cca645c0ef01ea396a00fc01f06fd219e11e82371f0d1a2e3458866990f25f430048158846075c40a84a885434dc410582a098f7519c7484c799e86393c761800b1e7131b64b4935298cf06647794c558c460a443004c4b82aa056c7684c479aaa346258ec623163a305e2738474980b06746fb4bfd832e066470f4bd9832e388a5e2ce4d1dfe069c76042d385a6435a03bc10100ed2ef60998117166d2eb665c821e973b0a6487e4b9197223bba58bcb170a8a151c55a4b919c82069c75a4b8181f601da5bcd5d507012d4e2a389088ea310e48aa46778872187c23b401d8bda0072239c5e70bee11ca23cc5e70bee11e214dc43b0cee23aa103c29b211d00463948751025a004408682071d6125d6a0c8974966f42341b8837e966b179c2fc82ac853b0a3414e8600966704540c942a190a60a82598cdfd2b4239fa594c41d07fd2c8e0b692648f9f0c7c3e74b1d8c4611da10acf4107663d720fcc1f904290a86b608032851f0a841474afb8bd65732475c8eb00652bce0ad9464849f34f41278293250e1a52546d4d9269a2bea0abcaf31cde055c73e480190022a340d74b179562152c567415f8756057c71d9462935306a4779415f81ee02540af8f3c9007129c21f83fc869f0d3c4d48e3d035a3aba2e2c8030b892c261b18694900703d44014afb8b0e1a521a8c11106a127be4f7851a95e7056c0aa8eb6929f013c4a74ae780a6022a4bfc6e70ad1219e72080eb1bf5204e40980f301de379a409ce0301d639223e9cf011c9e069c76145c590261f4c72b4425884a0f0c0eb85c507f521262f485fb08ed18fe31f95ce900703b472446fb88ce50c2345c0ed01e2379a23fc10d027d057eaf780e281a31854b4e406b80d6350a066c80526624d42035d45f00d5023601e927a80d737942f88ae710ce200c2f4866b0ba2171c3528dcd0d1617ec6ea8d7f1b16104c07a824102be02340b181690276344c67c84f3007242d403584a524021f5427d8528811b35fc6c5824101ea1adc2fd85f10d720344045949f01f2330c2558ce5006e02341ff80470df648048f9847f295e03340d282b1056e0ec46d748038bf617c408286610d6205bc4248803057201440278055095648046b78dd51bbe344c2d284fb12fd219e6f281710a66219c8d48ab290cf379434686a715e6479c4338ab295e737943538d8b0d46377c12281a515ce1a345798d75037a06fc68f8ce51b5e024419e82491afe0ecc66c4af39bca1a9c346942f15652bc6346833e95cf07b40a78de50d1614647cb8ab295a753d4b7d4ab38be217a4351866a952f3e5c3354a898bf617a435a855b09ce4ac253dc5e70bee11d2536c47f29de4df40854a6b8096011c71f4a419e9208dc79a49ef839a145a4eccb9917960e5c59f49ab9c863bcc0d38eb893530d3c0d581a91c6d002e15a800a934b282c0bf89b687c33bf41f08e4a9347070c99a49a18dca071c373499fad6207b24cece5b08fe3eca218c4311c25266e92c8a208d03151450e467787aa00ca318c60d04ba10dc31886810f4e1f74416917f0cee4b12340c6810cea4f024cad0bd2769263e12f860d2daa0d624c6c17f229641b4953901c9317226c3e148bd8de222f24c4c43b21dd26160b7810707d1187613385810c3a18021dec69107790b0637090c32d120a0c8df82c0930318347c2497d83f2083a057c413015d25ee0ae815f1cf925d62fb85ef09510a2e145829b292925ce013814901bd25c6700827d1e4d25be07c81c52912127cac7496b82061084a684723861a1a643914967ad925b4a4b2d2b72639258e32296a892bf05ec1af91ad10f9256e2f386ce92b3335c54e49559e1a39ec18f8f0292a707740f080dd0ac925460cb8e80929f03ec045494dabe2064a4a4c949137e05ec54a494982fe05e4509493f9bde386418f8e0a927324e47168def033237e249cc9391e3a067473d4939832e066c75349138a5a) (ReplayFast.packedGroup 6 0xcda659c55b197232946ec8d43164532be1618a5091d7029c2ec80a711d63e0a64dc62714a523ae35388eb14aa291c5118a57014e326c509821506ce3d5264dc723140123ae05385d911d530b63ae83672b21048630987190eb61bcc35a931112d2048426b8c2d0ba256d4109922e985b19bcb2997011ab20aa46cb968291d723ac60bc0a71f0504868ed9527024255ec2f7869492730e147aa48eb814e23ac7aa492599723fa2475c6a706fe05d405383672b2232cc26d8649042a3522324c7a1186a31146218ba9094f1a7c8154351986a31143ef8be2837f564432440a7814e1aa43538f972a4619ba053c351073e3e5c1a881bf0372071c0e18171034a2494a91935d00de129c6168c17193617c42fa85ef0c66029c594871b12721c6426d84e70d2a53f418a88ea927332e42ad8ea71272519c7714c9b99361a8cabd866d0c2632e42ad83811fd1326e337952d0de60e046574c17a30e185460b4c2d9aae1a8c2f54351aa460d42544c7f501150ade15b82bd1f310d464928f97010201bc07c8351193619bc54485c7185a35d422b4c2d9b8217e46164c9b9f2e249403783510d4636cc6e98c2d9b821a441bb43519f2e249407c8351094e326c33785c7165230b264dcf97124a03e41a884a701021a8c6d991b71bae35d416694c31935375e379837f1f4e3f6c7e28e611e2637561d982411005374e6ba93229ba32f8c622839716bd373e429904a985b3efc7368d1518593736708819d1f7532be3358caf0c2a32e2657c66b0c2a156c7f44c9b8ef2115a625c54f2c6d0d46a91835087833c3c74b81971c350d460e281c1124a3e5c04083510d46312a1a8d3c326ba3e5c1e081bb038206942b2875b19d2354c65c83511fb23e941d98fc29897171c22b8a899caa45aa40acb8d188a1b361c48c1086a33fac7888fc306a23b5233bce151d26065c78443c1aa460f047cb81bb0cee249435193e50d962a2407f84e709b636cc8c08a8d2c5a2de233bc3c127863e5c0dd8565124a4d7433b86cd0f1519de273855b08722c7400e8b788c7b05ec60845b393322394923892287834f0c7cb83c10aca0714874864525be0dea1e0d3c30aca0f040b88bbd038a230435a8b2287834d749e181bb038a07041e089250d460204037856500c2115c31e85b307ea37046e58c9b06f50f069e1856526ba06ec0e281c1124a02046e6867718963dec40a83c1067d312e23e8cb91d5239ac7178ee51e3e312c6e34677999e19dc6574dcd8c7a115a6c9cd931eb9372e46f8cba9b8f03ac1754dc3848203b45794dc1a0960c4c6e04a7b80020f3c53d4dc191260dda4a1c6910d1e250a66ccc2724b230ea107c251041d2a065558aa3153e4bbc540447980020f3c23c461d8c3a099ca024803812206ac66c44a79006129ca9c45eb8bd617cc33548038c6e12aca9c85c7100536fe04a9463045200ca6c3c8291b0d36f62e393249b7705640ae8e709b73012c0238e529b6f11ac03587a49b6717b42fa866a82cb0594a634db18a9e2b3a253c41f094d36b626584809b57238c6314d699ad232626d4cdfd03363bca6cbc08104250f6e1ed8c648b3f04242cf47578206365c3ab403b807a00ec793459f8b3e0a746cbd29308d9364e77e81a91d7d362e21b93ca9b1308b41a14d8792fa0b9a2d3c5b90b4d361681885049b035a649ed4d7fa8de0e641cd89e2879b108420d83cc99ab183466a46f5a752462c335456f864a15ba341c6831ef91a062a48680841308247a9456f8dea15ba6bec55318bd082e10580449af70cbc3584d798d261e22262c4c50986022a6bbc087224135be13480329ad74d2c35846838d063de22b7c56f1ea5358e88193ae8adf15bc7aa85650d7232e4a8c8277112621744a1456f8ade3d4a6b0d259221a0d6a2b7cd611eaa159465c84bb04133d442b78f4e811f023c1044d619ea635ac6b08c831ac6303a6b0cd691ac2153c523854f1ad60e348b088370dfa0b0c65c8d6da72629426b5cc351abe132c622869f18863bdc9468697104a30fc98593931841358e6b18c989ad3153c52b4d67acc220926b1d6c92da629526b0c54f1425357e6a48a229ab7392c0d68ebe8cb3193432c4d598c2e44926abc5eb0be619b2126c6690f160932254c637097612a43c94d558ab6354ca5188269aa7156c27395fa9a93153c6214d458522500422f86009a7b3c8471881971d5534ce05a829a9a6311b43364d2f8a9a3192694cc6501562cba692ce891c0e065c77e47a18f423d1a691c61b2b15348623b864d0c010b06ae882c08b7b03f42de4d1b8c6a55ea32cc6590c0134567fe83b31fa50b9613393f50c720b924c7c6dd106e40e437e8d151a361d244c78aee9a372f449cc8b2c9a2b58fc60744af8b9a4cac31b84ae8823109ca8d4405800210442028dc689530b2c2544d13809e01542534d11845600ca687cd07070934361c98f5c86030c04181808a99df151c6774d098702341e182830701151926324833e9a07155495e4d01871a0e4453942c58d8a0b143614cf98a8e338267bc605274d33d631c80d325bd33ce22e866c99df5ae41c680c92d9220dc29c86fd22bd33b631985c70cd533a63c986a319cf1854b0c4ce5a5361814866882c99c701440ef4ce1a20644143614cdf88920e3466ec8370191087615b821c99b70c3434e91e299ab18140d74cd38bae)) (q (ReplayFast.packedGroup 6 0x14cc523887114ae284c2b28a232d9226048d989ed14620c04674424d822e2954090824d0e2a284a126c5330a6a045c4388d0714ae291c34f80bd0a4215944a58637099628c48d987db221a1f1441e84fd0e9a0f8c4f6877901ba4b7c70e8a52822f045c1268c4502420bec5978719190a150c2ac8c65099612043ee87e10dc21d1caf18b8d263218f480942fb822e093409080bd0e3214cc29a8c45190a15642b28c65099612043f091a30e2a2664608863d2b820bec5c6424d822e32646428121017a029c1268411043e13ac8c08c930d2e1594ad485b28823045c4a78b2f049a00546428121017a029c2b284110c6e1ae448286151d2a33a24a7c117193202f45e98699190a15944a585b3a49e3192208cc991ad2132c208424d822e048405384e9049a16cc2d0838109b6005482545b3822e326412684e709b6150c00a80a9230216cc8258c108b67324c94d882d0dc22cbc306825f050a08145e94411982218f494496ca849b136c08b80152096150c08b8c99017a09342ad85330a6a32144cc85650c7a333c26584bd0a76022c886820d105e4a6c649424d822e32642a185330a6a32142ad8999016e18f404584cb041a14ec649910d105e4a6a08bc24d0e32045c37984e92a96184c09080bd014e156426d85650c6e58842d9424d849a045c35c80bd0822253c30a85650c6e33a4ad487ad27b6506404d494f8822093408b8121014e2416982821f115e30b2208c5330a6a093408b8121017a104448285651aa632cc674490589d2136c05393050b67345c825441189d2093408b86b9024202f4053841129464c1430a846b0aca23046c08ce888230e142d0424d822e048438a4117822e1d6c05e85650de618dc23d883906f61bcc309877f0e3214d42ac824d05fe16cc683424d9b1a1dfc31b957b0cd2093420888c92caa16ca08bc0a7024202f42b28905022e0e0463384eb01a232e47a9494b8a6614d45598ce8822f029c09080bd0aca241429a837f18ce13ac09980d1004e045c65c94611b36018a482c55b0a6a14cc2738ce90c2a45e421c8d0727220c04ae188dd057220e44c748dd9ba25834b0848c585fe55ea41cc69f0d3a32023d0c21f0d9616823aecc592bc62dfa3a5c379267519d661a8c210a9b15344714557980636b45f7445b969e142c3ef8b7e85f70ea406e82fa86c30dfc7ab42a18aae2ed2090c0bd02ea048452b8871148e0a8450985c10aca132c31b869f0a4214d4299867b13da288c1c8961f108620e42a187c50e3213f465c83e322321eb2150c1210542295c523817514460e341b042a1861a2802090c175017a14d4299845b190a159426582a10de61c648ff854309b6139c632853b23021f84090874720262cba150c45b190a132c0ba8c991ad214ec886882f054246c459742a1817a116c64284cb02ea35a429d910d105e1f848d18c990aca2664299853503a2074c05391b91a0e2e34622929b19d25704649855b182217243d0818703124254150448787b634a4abe8e1e88b714cc29a80bd02ea116c379875b0e32184c8ff854309b6139c2b291810c6e11ec090848706f619ec33a8c5916422dfc63f8bc30866231233dd0e9089a014c18046758d3e21f4886883d2c3e46145c445dfac3e55dcaf14487986a252c5838c21187e3104265887d0c1e15f4313903b0fba5a24258825d0cda0c045af41218de6552c6c68121060a1d7222dc0bd0aca14cc29a81d302ea029c29085df0cea116c24395292b5232e446e874b12f2316459083010cf62dfa46ec993165a318c18080ab17160e44713474b8d3e45b4b3085d3104a2372243cce91972121c3d0445b986a310c6af8b07099621f434f860d0fba1f6c88687b30f8a20bc27e929b07c630fc3d6918118420f3c219845a8ceb156c6a9952919d1177e05e85650a6614d40e98175014e177c33a8d070d3e25e233ac5df1a0e264c8bc890523fa40aa2efcce90ab632e432484878d4e3dfa17dc64505f64b7a19bc54f190502f6a8a80a7066e02f452385df14ae1a7c4388a230a6a14cc33a894f06021bcc4eb89ed090e47fcb0f825d0c5e294c518883b0afe1d2a33aca570d3e21c451182ef034a29544a7830113ae27b4306961f04ba18bc160c39110763d6433a82c08bbf05d405e8a470996295c34f887114460cdc17781a50a6a14cc683830113ae27b4b0f825d0c5e0e4441d883721fe15042ea85df058102f605e8337014e1bcc3ad871923fe2e742748a991a49253e1828d07129e338a54cc0bd0e32136c3ad85330a6a0cdc0538c171a821d6c65b837a92730e4442140bd96ee0cdc05385350a6624e405e8a99192232ce0808bad1192341cb4a90fc975b45e4a224a998ab62acc6aa40bd8c6e14cc29a86651532344c6838d552b0232e405e8f53175a3424616c6b916452dde19b80a70a6a14cc49c8b771aa64efcb424c17860a0c1c6168d0696ef54a4080925f156745e468349398a6614d419b80a712720bfc683899312f2266434f8b7722d924ce4998fc492a33bd44a88dfe806b0e2401a4337814e176419b48eb9566329219bcc17014e148435386a3066e295c5118a4714aa085434f84cb070e1b7441c90ed0f8a28c427e8ce707c628f43bc83e714a50cde35180a711d632cc19b8ca51a862ace6a08b22866f185467384db09d234942358ab30cd617bc31c86952882) (ReplayFast.packedGroup 6 0x121a047d53d011d192636395bc890f05ec2a780a70baa14f21a2c4cb0c9245fa160d1a521b506d611581cd0689029e3608825229605ec2a7853d0a7617843429018811f06d40478a4714ae029c38c86f305821bdc64d41b5890e57740da4487811e29545008a57148e05d424389d71ace410a243c08f148e06d426588710b821ae4243817514ae09aca8c8d8b1479121e0478a5514021a64523924f146106d60478a551402295c5238a130e46288a047c08f272a121a047c1b511fa32140478bd3120a5772483c31306e124166b48c99165e183496188252296132c0ba853a91fb06d45e9808f04d606d46b49137190a132c64c81750a7619268869628890f06d40478c85090e2cbc3249319188a31942198c85099634bc5978b8d2bc61d8c8a585388c9331940ba8d2f09964c5cace4487811e56640da808f0c92121a471d10d105e4c2a243c55b18ca0e142438c45165e32645e983852d76574c4168b8d0dc2578a324c1b5190a023c63284cb193209ac5e996bb104a452c324959c91bb184cb07904b0fea0f2c82782172ae91d7621b90d5233d0f9634c83e4866f18bc8ae9636836b0cdc9ca81b48aaf184c379875b276a0da2240c39f1ff90ef61c89060836b0cdc309808f0d72155c1de889b0c72578445d86130746226cb0781f5029609c435c875d036a12023aec6131136583c21691010c4e18b43ae83a30c26226cb0781f5029609c435c84110aca314405583c48ebb2c6c25a8b2a89030f142088564878b38c471686cb1c410ef645d83c50eba096c1de8b7f15ca2d045b684cb2d5a183c055843320761d8c1418285220212c417782050c4e36cc5c385c317110ef631783910dbe20ec41b883f0dc243fc38083bd099612048308b149177150c38c475d91762c8462c8b7f0eba097430784330c5e0e443b5950f204922ee34f88bb106e43fc46dc64910f922eeb0f8ae516da44dc3c0c1752d7919d6317854c8aaf023cacc8336886b0de486843c596be18bc33a43bd8eba2c8219bc08f077a0e143c083c51042155c6a483370d3e153c21a8b8a9043226c0a583a3181a4f640fa843a8aaf0ef40478781070a236c641915d10410f161de808f0f020e140538cb90ab60f141d195d30132249470f918d015625842b743c59972155a1dec08f0d72029c13583c5077a150c6a483370d3e153c4c984cb1286546463a9245086e20dc46e90ff171615040ba88ba91bb587c41b90ff0c9215021dec3c5011e09ac1de88db19062e2c31796370c9305d489b43bd8c2e09ac35c889b02960e8c31c82ff2aca46e4b3290c5077a10ec1b881f702ea06dc1548d3108da1e942f586a50c91236e46d8c3516fe433c94548db8d3e174eb5688250d8a174c8b643c5811e32e41e2855791b6320c5c5869f0c5e155a46dc8db11ba20921e2c61704d61ae444d83a305fe5594ac391b92cca0284a6083c50552460485c48dda02a452cb568c3518b22dfcb0f867d0901236e98592bd176920e605495fa9043598441291b12c722e2a3c0cb2d164218f4577474d873e0c4c45791f71b811b4e1bc912e8c7b153c2e6c6991ded155e8b68daa88b70774a608ea0822f0d4438c408f811e4e5408b8c1117c6300c34f8557221a20f4b0f8b4f12464614922845904de2fea1a8c6130c720ea417f91b92b2633d406e86cb2af658ec9fa430182f6257c2ee963685cb05ecacf424d8996596a08bc08f0de647fc04787190a86029c37986f70eb6184c35786ab06f60d542dc85cf05ca09341a88117133218f464b88c91a0e1e2c18041179072116c2bc811685cb0ea417f8cf505c90f6e00f86d286a70ea413389072c910c0664284cb18ee10dc410920b0a81045e4b38bc281a7185441396810b99023e08b808f181e0ea431c89231822029c85e84590c4e0f6c02285c923021ac41ee835506a6202c18080d319ea361a1edcb9b0d323044601869f181618147ac4117811e2d3c6088c030d3e303c5cd8117265220dc37e96cc811f023c64183db19321a7c5e890bd18864e0c64a43db99322e2c1cb869f20bd0a8610c90da811f0a840538c4517a60dfc34c874d011e01142e4939304021ac41ed83470d861e042c6408f97a6265c64995690586023c597474d971a09343d1955907b618149c98c928543236c3a683a910720e1c47182a1061a24143058605176a4e4c5e648db8e9a029c15c85c71af5205616186c10c1a06ba3a6c8dd217a20e4150874d071a310461a862710291d3648285d711f90a8634c874d179e2ea49c986270542236a482d54f21c60c343138bce91bb237441c824d11c60c349238b4091c7478caa786991681237605381a50572171c1bf824d1fae3f7420b8d910b061ac41aa833324ca36ec7698e970a564834a34481582f6312a3a6c6990d2e2f3238ad6e70c2e0a6457d8d451aad1b363d08ea08b6709c4b264411916a08a422642fb85fe0dea126c8dd102904d622e865882430e047ab411791ba1b346e840bd871246d2053d53d022e09345118a57148e1a7c09080bd014e1484379871923fe150c2b28a310c6e132c219847b0a72294c3ed910d0c4e1f1441e84ff2c3e1b6c09a89ed070e254a160c5430ab2238c518424d822e295452b8a470d3e02f40d285350a6609344eb860d05f6159433d89ed0c5e0974511961f05e20b0217dc0bd022e14d41268a5513ae))) (q (q (ReplayFast.packedGroup 6 0xd1410b82a186f61d6a10bc345272a0ebc04c8345011e121c15086810de61c6423d8557042e59c44694557984a116421784cb0b1e0d445b1447b8de618cc23d42a197d20c342a484cb0bba05ec3f0823f23460e1c95096270bae097c5b38b0f0b6a313431c82a0890f0ebc04783450c92121c9ca8c28890f17743ee87b322f6566458741178eb6045c1bd43af875e02645d2808f068a1bb4a898b5b23fe307492c87e123464f3c33f8bde875f02642658c330d3e023c1a286f323fe307492c87db221a1f1441e890b0aad0d161d78ba7075e2ebc04784870aaa0ebc1a29347221a20bc94d8bab11ee22f2243c099174a0ebe2438c3b0132023c2aa8947068a30ac9e188bd074e0ebc61b8be10afa2d7233fc2632541121e2438345279e0dfc5f393c32a2a1bc40e996691e29121e04784871a0620948a59346890f026461886990132023c1a28d03104a452c33f848717bd19fe2aa83a710fa05d44834345868a2e9c1a28baf068a026404785551762358c5d2467b872e4784b3d44498a921122324c62d0a925bb2304d421180117762a4919e8aaf46149228c2e868b023c2a480990aae17741a28c3a8bbb17345f28c308aaf0d1462740999c760262253c62f04ba407a1afcc6118120c3412f88f4850b0f3c41c8284866f2d0c31f8bd6860302ac307928d20761f443b184b1106e19b436c82ef0bba0a0a11ac0dd075246e210bc649172e1d7459e40a797322cfc4ec854902f61efc33f4099811e0d7c04c8301014e085c1bd8be1174e1d6c0bd8549046a30ea10bc37b0eb6085c5758b97175e5b2c88692a4814f185421c898b0aae029c2a4838518762d74582862f0c1a41fc89740a78d3e185421c898b0aae15241c2833715d62ebc0538b3c866f1524343833716c90c0604c835f011e1134098854906022e9c5f08c3b02f608d611a902a889b18dc21c86b50de61d6c4b482070f250c062a48217172e2ebc1808679275d085e2a4895e8263185425d91790c6e1ae413591190b8229ec4cb872f016e0a644278ce919ce0ba409888c8814f18bc88b409986be023c31b8217094e026430986f30eb61a045d38c1f160a251c4ca837b086602ac61c8627014e2d7444d83a3029643a422687c310b60bbc4148275008a05d461b853d040a23343ee40a78156183c219825d2ad6444461b84b1014d02662538098814f184447340999972156c61d8ba7183e2c141c286991252182c0558387014e387c04c8be0894f129caa58117183e2f845ae843302f61efc2c744a798762e9c60f86990c161d9c8b680a70c5e2f84ac38b5c842f023c1af8637094e184c379875b0d021dfc46c837b042e18241d1867b06261e22304c4cb15be2d6481d925909621f74333921d0b7217243b88b60842f1d6c1bd86f308f6184c35a862f042e2c0c49e8c2504ba15fc457904b0e9a166c44981751846180443e8609085a435210bc4cb0eb60dec379861324b21f7437087fb042e183c055903b04ba449c14142178de611ec38c88b9161622bc189913920961fd42cd8dcf1126136c10b86ab11fe07fa46cc6f30c261dfc34f954b1b1a045c48c924711b223e248cc91911f3202c3fa91d90115192632488f9168d192634f862f248e15345ee44a7811e0d7c2538cb90c9225843438cd917ce2c343f09669061a248a4b0c3851972258434389091745258665c855b184e336458680ab221a387c1ad83870131129e047835f094e023c65c864912bf1a1c5f388f9861a0c02343c699275d129e65c84a70c932e8c4848bae894f561c13586b90c2e18dc45791370c0205d42168cb9094e2d943178980890b15244b0882522960da443e443598362ce4186825f12bd0da60ba874c86bf0d7c00a808f176230f45878637086a184c379875b08f60dec2428c29087230341b44485899640ec92c84b10fba199c90e85b90b924bc462444358a922c3c5d88385189e4b24412914b10fa05d40bd912f17d10d7e047827b086a0d7c5f48bb1187a0c3431b86f308f63134242857f23fe30a447c868704c61a6c3248b6686bf10d41af4a99859a237c0c98149197526663118db70555265e06c948486bf023c6278be9176230f42aa830d02f621f483e910d06be20bc669443584d610d413586b9002a313c5d88c3d0d32493ca8c8c2891b720948a588da8e1b2f6c3868bd49327461462e40c19b9a3a3a05fc0bf2d3603024a5cd151f7d18ae307857f04ba18ac4a5498f8afe18acb444981a22a309a4bcd5d9296a0fd46884961a5925aec58c495385e20974140492582ea577247ec3e7124918a61f3882d11fa20aa150c629054118f6135913702ea22bc21b895320962e0c26483910a82419c8a243458a9e18f46198bb1068a30f231ec905174a18f461549538746226c135895291630e8c458966492a70c4c89c9031226e373c4a7d57504520a4c83582e292974ec4af1492384be59f23efc7df16e902f61318c5718c230a40bd84cb086e02f2172c923248a20dc87f82e49087202c65d475d872e05ec42145d38d3e153c2e9463f8c7e09ba242c69f0d423132150c3e70afe132c8bf84850eba1f74061825b0ff60a841764649961e252c624407dad720e3403e902d218e19224a5c5c927e9249686d82bd25a9248e34f924716d124162a78ce08e7b188c39e457d8afa339247ec7fb0f8a0b02391c54f24a2) (ReplayFast.packedGroup 6 0x29c04c8037070a023c05580c10aaa4af441786ff0e8a15d425881b5915e44bc86881750bda17fc0d080a908ee11d4270904a81830264053808f006e0e1405580c10a922c94897903102ea2e0c1c883bd2d7e1e5a060c099014e023c01b838501560e7c4579139225e4f640ba8549018245e46e740c1a06209fa055c0c10aaa4af434c8825202a41b48c2955f08b206d448f8af719c21afc055826f169906d62aa85cc818315240608cdf180d03062a484450d3e0d4c23e843909760d244b183a90c7e0f8c85a95fb015203041c68aff08b2132c31385ab251a440410c87630bc20c442ea905a818318546c88f4d1b1e4ac441a40378132029c047835f0a92093413580370182561c2ad839f226e05d40da839117060f945b540c184d615242ad85651efa0e7c89b81b71ff646e41c88b6b074644245ba40378132029c047824d04d60d7c06095870a92156c1cf9137036a0e442e98036836b3d6c8c68ffa806f09ac89b8313227222bc1cf80a7011e15242ad8b7111da153401b8dcf036a33f2060c0a7011e15242ad8565006f02647be900d04d609ec1cf8313226e50dc7fd818729a635d435286a7239a49b41c88e2d0276402c80480e9060e030401b82430a46149417b435f849a0264053808f02620d7c2a4826b226e05d41d192bd104a452c87c43a3930618f4638435f8262152413591371162174c0ba827fac9e58da126c099014e0dfc047827f0ab615247a98fe9038a09340e38fd923720e441c68cad12122d521a5c5651fd109fe04c80a7011e09fc1a585490c460dfc9c9830119be301c5a690cf072203221a5c47d0c4611141bf854927260c042e983498d3e259c265892f16aa24ac946862f072218943cb87e524420eec1a5834926ea03d429191ca8603099c17f8cbf054d09fe04c80a706fe023c2b28d9d06be15247f4830104fe337c6708bf886bf174c1a9c9670c922ffa180c63904ce0bfc4cc427f980e2e0cb278486849b071c0e28fd9237211720fac5551af902f62a98352815731c45fc92bd071a20943fe906d2065029e04780a70156261c05e801501321c6423d954b191a2c9c2ac8c61086618ac1a28b84822f01bc6da40ab817a552c9ca86f30c260264053871908f6045c05586370efe150c00a86b504fe49648a587e50aea12c433681f5049a3e0a13fc015013225b4aef87f504fe09344368f82849b0c4c3a6904b079207340dd84db0b9502ae2b285431f064cdc1e281f51f7e577c05583a3163d07d6ad290b6822f029c05e801503e902f60538099272a02f45e58ba1177209340bd87e12346570408b8b44817b029c05e939506be2c9c604817b18c210cc18680990eb611ec3798117191a2e14a4c943d0f22181c8868c892d1a052c31b8c72817b026405393950c261d6c23d86f3022e02f41bd414b808a0a4ca6440bd817a2fdc49b845924b2195c8a58c010fca1dfc6c693750a42202c35740bd8a920c3405e863702960c041c494990f2241b437f879722ad0c065c984cb049a112435087db0fce240c9ba88d5171d052e2a4814b16e502f62a480bd06020e8e259840a86032df40a5c4cb02f6052a05ec0bd16e50b0618687e2843718e496e82ff0581052e1c4823e814f184c04c86b50296029c9ca854904360c044808bb3167e10cc31783910dbe48841ad883b096644343708bbb0a7a578c0ba8aed06f209ac397430184364e5405383010131086e1d180a782960264240821b014e152434f86dd0de620f441f82ed8dfe1c04487857285cb337c5cc421b87220e3459d414b81324e54172814b0746152430981a508f61bccaa5821b05da159431b83af15c61e043a643af81621042176cf83266e0f1405582ed15c5086e5b58c5d1082086a1d1c89b03eb0e8c309960f03ea0d16aa586f30e324c6482584db11b9052e04c939505ca052c180c69f0c261c6423d86f32a96150c1a2863708220ebc265854d0c4e0c0457444118722587c41e883f0dfe1c048ab43af96de1d3431396dc868b15947c19337078a0d141a980ab0cea2b821a2c64916d22c441a28c528297184c17286b5075e0e8c44d960f03ea09c40a58410875f0b94aa593950c72184c37996210746226cb0781f5029615947c193d71a7a0624a8f80311b9d0b969ca809909020b942a4848319be247c309875b08f61bcc1bd83af0efe12de6c688f88907152466f8bed169a418c1c8892685cb1a7c309871908f61bcc2a182e50c6e120c22c8627230a20f441f86ff0e02455c2a68cac89070c341c693b30f2e2452172c2e5271a11642a6869f195a0d745f542e58d3e0e34172857906a61f7a240d395022d11761c8838d16990ebe5fc8c6f19b62dd21a9c4b724890d4680b83bc868b0bc410d42ed87221202160c6130e321bcc67942bb8c720bfc379957a84ff3efc7a1918d0e99096eb248441087e25a435a8353116616fa10bc69309920f9c35087c50ff20b0204cc08f068a5ac410b8345013230ac61e847b0de630e41a89311075e2c1434e862d174e10bc259917b0c1e02ac3d887b5202a1edc403876b0db6120c12d82bb070e030c5ae91b70c720bbc176827f105208140228c3686a311ec61c869d0eb61bcc38c8ba70c262f841bd857916ba18e417f92dd0cda11741a84487861a19ea1d7d1ff183d085e10b96b10689085e04783af042e19245d84217890e)) (q (ReplayFast.packedGroup 6 0x171c32f86150496190c28d83010abe42eca4142a38016006ca27846f2905002e041865f0c8e185400d800b14f60ae49ee84e905460c06268864309da146c2af949108e90ae630a801b0f421684a41838506fe118484c42a38106002c00d824b8cbe185415c86a30b9e1344321851b0abe00b685d910b08e9002e041801b0016053c23785592bb6520c1bf91810b8e1a8c26886430a36157ca59802d005600bc99281332ad21e7a005c55908de020c32f864700360694a4182b92302174435185cf09a21c249ee81f90a36157cb5b802d07f6084c015802f026601fc0a9908513120dfc41182672882171400540838106006c12582a308ca0a1ca4142a38c2a19ac1518353029e0e8a041c01b0106092c180846506bd0c0615183530601092e30a846b0691020e1a580830c2a092c9ee87a10b420e141bf925304d632f2125c34b0106014c00d84d10a5a146c358824b06a60a8ca41816b09890d4e673861508ca540485d434b88d60d2a041c01b029e1854041863906a619aa1afc52d1a72520a041c08306a7130c232801b2456339c268852d2906146c358926f07f5020e00d922b19ce020c1af83af0c2a19ac67382a321760d4a1d7d45f26ba26421afc6150cd6006c9158ce706be0a8c85d83a3a19643c21afc083038e03fc8e6834286a7432c28e4083803648ac673808306960a8c85d830189a2139c4f7408380361854335922b19ce0d4c0ee94410106432c268830086a7185433585ef0be20d2c15184ed0f4216841bf836310650d2e00d8615069319ac23785ef0be2520c296926502d61ac2147c6b9051e55ba19bc0ef09bd0a3ea11828e8653576cada42a38c2a17ac23a429185220a8c30043119c2e0c440cd81991bd90c466fa819d1ced0c063c2851680bf1a4c26c805e85ef36a47a942eb98da0dea0adc15b1ee6103c7b2415b882610347b340e392f6056a041d0bb01c611d4041910a805b00c401683fb010e04ca071d5f901c611d2172c14f00350a6e0a7864282b73d140ad8e84850b14c4297808a84ff576c1bf426f829e4d0c8734217830e085a0e6c1cd03a6157caed834327e614fcada82cd0b620fea134d47f0686049429f425394f617ec08c41fb901207ec691400b9c863ae4798800b1e75093629684d113de085e0c4889c818b517c05b85850189017e04b805e83f34f742748518836b4f6426b41a1a90642ec2ce4025820200943d2419f8cee03041d983c0816702cc78a41318bce17dc0008537079e4ac2060ce8d1c1e065c78240bda75a094c30d8c86816f05a493240a786fe0e141b882750d220c6c4c4401b80361bc405340b397b23a72053d601003500de6bb91d2803702dc00d803701662e84053808f17b615545e58723099619cc33c93930e1902de053808f006e006c5ed8555177224245e540b3814e023c01b801b17b615545e580b7017a2f04059860527262f5205ec0a7011e00dc00d8bcb17b6155405b8bdb097604c41c28af5236220bc3a281b4816f2f6c4848bb8803700dc00d80a7011e323c2a492bd0d321c8c6048825229602dc63989252d1902de01b801b014e023c6478549257a1a643918c09016e318441786ff0aea12c43a28131070a06d205bcc8f124a0f9204cc39f0f122a2200dc0b7014e023c01b8549003602f42ad80991fd23d4c0e3918d2676121204cc549013102f6047854900364af441786ff0aea12c43a280b7036a029c0478549003602dc04cc38504d6236c95e401b816e029c04c808f006e152400d80bd0ab63fa40608f52817b1ae42a48015017a31f409888212a324e4c59c8b9503f2327c17882051f123c949f281050b6503068c695dc803700dc0538099011e26b405b86b90a9200541c2826b018231a42ad92590fba1f848a58617243a1d1c38087e50ae615d429084b318fa18dc40c8d59087e11043a6839f0f12373c0ba8b370416067c0d084f7193e114422a86f50d361654177801a8183152405e813118f902f64d68015233e1f6c1cf91392096373c10b8ca104560ae205bc0a706fe023c01b8549017a4af441786ff0ae615d429280c108fa02dc2ad8fe91ea607140dd81c11cbe3c4476a80ef05d502de04c80a7011e00dc1bf80bd0a924af441786ff018215d425885730a4220948a5882d0dc220ac34c801504de4e4c1268b57182a132c43e8175016e55b458040b7a2f210e44cb82691a5a02dc6cf4269a2f2546413488530d2a0c2c18b88b32b620a6c1fa8458816f18540e081c7016e11d419483d907aa0c1c42140b7816e513c0f98d7927a109be053808f006e0dfc05e8549257a0304412914b105a1b8430a9393060209345808c152326183432e82050bc20a12126c6990e4503062a492bd104a452c8cf8608817b152460d84cb086a0c340bd823f0a7647e43f08747034202a4aa940ab8c72586a01bc0a7011e00dc06080bd0ba62edc055854d0c5e189c19b40c1806e0264053808f0a922f248678ce1230a03245dd8bc7072218fc59f40bd8ba61a7c04c80a7011e00dc05e854909964a343f2857509621a7c265928d0e822434457839f22720c4c0da874d1b9e0e140ba894f12722d0a05ec54905ca174c4b38b9e81572edc05e8bbe806f029c0478037070a02ac2ad854906963d4c23e93371c3e3d4c6cc8d9b1fd207148c681c11cbe3c4476a8bfd1b8e3a640a992648157) (q (ReplayFast.packedGroup 6 0x4164338ad30f9d031600d8011029e00ecaed80650d6a1344a508519059a10740df83fb006e188412540a389a24efc28c403b8036002c0a7801100ca077c660800b0036324402f8ea0806f002c7ab836706f500b6129802c8023006c005806500224f940e0918d0d6a576ca0480b7006e0dec0599211266d00de00d800b00ca00440e390e70d6a4f940e09409016e0c54349871d038a157c2b092f523fe00dc7cb824f0a7e13cc17f81d701824dc201bd3e523fe00dc8dc82171aae1d4c22b40118022002c00d95db0076020c00d81d30e3a09240a793f300ca1ad431080a3065100ee00d95db0016020c008801b029e4fcc2af856100ca1ad400584f90c4203146488ea11e96134410f8f570a7e0a4c849811924ca47fc0e684ed02a635dc0ed833510ce3c047618f7702b6044401d40c580ca188400582990da1028e168824b08ad020e1bd8f568023006caed8011020a006c03286b5001606941bd8969029e020c11c81db03a61a2c75084d124ca1a540a9833518f1020e00d814f00ca04141bd862104f600442af85610d6a002c27c81a5018a074c0e88a9921ce1c7434580a501461a4c15486cf2172091c0418f431e96055c120819f05620bd43bb873702823b0a0cfd63108ad031600d814f00ca04141bd89690c4200442af85610d6a002c75084d1043e1a54932853f010e01fc0a9819f03ba1c740f582df05b23624062419f834a076c19a8c548023006caed800b033e3d2c7a18241020a0dec14f827b003613e40d2814f02ae3a2c7618f2f100a0c7c0088734833f0194082837b12d2188400d855f0ac21ad400584d1043e14fc0cf82690206106c0f1871484d319bc336841f03c718cc1fd419f805600bc099807f23fe02ea082c06500164f32032c2e500c9029eb7c80c080cb006c13f826905463e5c00d8065033e0a12032c2eb0546071c8c6811704d23e5c9f281050036157c17480650b660dc40f18373229a029c2ad406585d60a8c0e3918d04d24f94005837f051a02cc6d2855b08e2019431c863308ad0bae13494550547006caed829580160d820cec19d1fd90a3e1359292833b388c0ce8e9c851b3c5474e81991fd90a160058da31b4a006c268814f0a324d740b8871b016509a600d827f001609a47f7800b231a07140e38fc71f523c547318dd51fbd09a60058f5680773b0c727803b066d07360a78af127e6157c0998b23010e09a40e681dc84ab0f7c279421d843a3ed2129c583016d087e35a84e912b62c8a10ecfb31cb63ebc5368f06842f17b479941f98c6e54dc33641e38d7213442f786330a3602dcb2f419f837209ba062d10b0c01002e00d814f0016190c00d40658202031202fc4d103f1002e005865b0c9e006c02f81e3033e463410b8b3100ca576c1bf837b0e7e0baa10bc01b033e157c0f18352833f017c0f1819f043e002c8e78284833f078c02f82550036157c005865b0cc2199432793dd28aa0bdcb1e81dd042e08745de816b033d0876a3f806527ba196c330864f043a0dec13a837729f21a4c65890eb0a36075c277421d85fe25a4920421780ca11e418082fb2481078e37982530016006c10e91cf00be078c32d864f0d4e0ba4268948313de085c1bf8d2d2b69094e005821d239e017c0f182550c9e58f42d087a1014e342a0f1c66524da13b437982530ab5017e12a801b0abe002c080828f03c6053c8e681dd2a525a8c84a828d00be040492f86a727a1078e0f1800b050b3e5c33086b083c7002c00d855f051e040412a866103c654a418286b111be0a120f1c00b0cc2006c0f186b0851f192ca2042558036071c0e995db04aa1bcc1bf82f704aa0874195801b2bb6002c0e386650ab60dfc53d8d2d25b10956005821d04aa0ea40e981c700360404ad18299051e319c936816b0046009c26c94bd050a454c05d428f8752002c10e81012b46196c327828f0d6a25a4062428f80160ea410e81012b460a6414a832b065e006c0e386610ab602d42688d2d0d2a00046b28da107a6353a10ec01b001619840cfc52d0d610316012959a818316bc992400b80160a6c00d400b8036576c00586f306fd002e1a481c7038a06ec00d800b054603048e686f3020e03144788d9b016e1c3a060c1a50016006c873814f15e21a4405b8311033e0f0410e828f01810a8e1a4801b038e03fc8e690e7029e0c541a181c5054603fc8e6935d1b7a1ac21a4c6f30036157c005834906a61c3a1a4c01b2bb60dfc00583491ea508767ec8fa51f860ecc7e18fa51cbe387c120821c86a74efc84a84d113de13bc35885c721750d2e32193dd0e1d031600d855f0382045c9f2945f19721344387852d0a3605a414380c5293e21221a4c00b00360bdc63393dd0692157c65c84d10a5a13bc30a851b08ce33b485d4349a7ba190a180cedf08ee21841bb42b98c9a1d5a147c241051e301473c42a3a3724a4c8db428f8336200c6f4424b8b0618cc1944083859a13a48468115212a14fc043819306860fec05190aa805b4f7427493d724e61472005c00b0de6156a005c01b029e020c125800b0036197c30a85c70d46173c321855f09a200b44f7424b8016020c00d864708c60a3c30a824a851f1b2c032838506fe0a443518cf10b81092e237846329064234599807f051e541a005c00b0036020c15185c704964f740e081bd104e0682125c4d10d46) (ReplayFast.packedGroup 6 0x473c00ac0010d12005435886ab12861b2cb0e81d0802b005435780010d12250c9f286cb03f2087a00ac6a5000202a408040019a56005400d852d00020f3c6a386f1002e03442b28d40802f005c6a386f31971005e69f8015803613a46a3801b002e150c258852d0d96148403080190de2005200cc5810032160c8c28a5914a6292c52f85710d3e1a5c8144019906e20f437e86ff0ae2585200bc01700321ab4365803d00020f3c2fb85e7070a0a640e6403d8bce17bc335801980361a8c6a3401780361aa42c18585007a14b450b8405084e09440b980191aba1a9c0308581013e01b4028887910ea005c64e812f0e0e33ea04fc01b0d4e1aa401e80bf04a200041e785f90b02179c04f40bf8bde11ac3b28b9d2c8d00f600d86a90d4e033a00dc01b0af6006c35786b10cc205b407a82e900361ac4a11819b0b0616149ee8d3b19fe012405f84f909f6536c69a401b85d205ac846868912860ba400d8d2b080600f43658665049d00f69ee82f9044205ac099802308064ffc2fc85e70d56198c1f482a90982080c126837b25ee044a00dc2e9212a1a244a1801b05d201846a386a5195634ac0b693ff02d6000401e86910b06161c9ee86cb166e0e141278017042e1dcc13d8d5d03d6092a00dc6890036250a128c001079e1a3c344858104a22a32089c68f022614fc2b2424f8bf2179c9ff933e84971c143898001214651ac68e40f59a6e03d4693420380c216049fc89ff1492080c4ea423b966a00041e785f70bce11d42c08cb51a9e28cc4fd820513a1088e51389b714421ef450f419b8496352c11d8d4c82db0004206840f1b91055e1c8839b136d02a64578d9480c3068c030409f85522002030c0a900c24efc03080a909d21a244758d470de602a46a3806102da14b427486f10aca12ec0cd40619a5601846a0809f1a2e06c405494a50d22055c353833e82af06c4054852d0bde1b9c0ab409f8b061614054852d142e05b42c3944b0eca00840138969013d066e65c8d3e82db002c6a080a90a5a05b4378856882db033c05486a31bc602a435185ef04a609a4127816d09d2066c11181d311821b9c2b2424f81521a8c3548d5082db02a4129816d0d4610ac00083cf0bde179c2748473049d09a6054825304d213a49fb4269815200041e784e9299a11cca6088c084a7002c05486a30bde094c6958d170a5a06c44bf425381521a8c3548d51284602a4351842b0bf214d412991ff0ace15a44608b8128c603dc04a8823074a0dfa129c0a90d4610ac2f785e7049f511403b866c8153068c05441f9a89e0ba20d1c00b03d902a66a082e9015250cc0d186af064a1bcc2ad857b14f5068e1749095015102fe000803d03f24c52054c24f0af6093c054819b0d5e34ac36581d081531a244a1824f0d5e0ba405f8d2b0152150c12786af0d620ba4093868f0bf21a442c1858527ba0dfc1bb83870dc600542e781a3106e1b74129851b07f6127c62380b084a71b7c31786dd0d3e46143cd41a38e86068a127c2e900020f3c2fb85f90d2216042f38583068e05ac9ff8d47064a006c69593dd0d960dfc1c2800b24da2cdc1548027070e1b8c17780150cca0bfc183847501be311c05886dd106e20fc37e8701076e2a9454f8aab0caa2a9a00dcd4705d2006c05fc9690d9602fa00dcd470d4a34ac00083cf0bde1a3c1c2801b0532512ca96424d8d560964936802302d6179c10f83850cc64e1c2f7941e8497352c6b9410182de17bc2f38100843f21bc1c242179a7607e60ac8cfe83d7012c0248d04833732ac69f819b1a3104068d4866c804b040401296e68207040c23596e683c7184c9db41dd89c652fa004c27d0011074600083cf0bee179c0e6c4750ab5070e5688a95071a2a920dfc49b0c6e124c165866c8363074c951419f8c22429a05fd3bd017d056e30a86372d861e4a0abc00b0ad1050631b8601091219b2082cf4d13523ae207fc0290042009c13688b4818b185c31a959b0206507a05bc64f040d02ce2359400814700a410981b0813f34cc2ad4083abf610e485a84a880cb18d431b856a806f1874414401b804e49b427940118a9236c2005c01b0536006caed800b03760192005c01b2bb6020c01b800b00220dec0594011803600dc008800b02d61acc48986b507063692041c0112c3a006caed80658016020c01bc01b001601942b0855f006e004484a809e80cb006c01b81bb002242540058f5706fe061c1269482806f006c2af85610022002caed8037239a4f9c03293e701fe028a032c52d0d6a02dc03240a386fe369405b80b2813f14b4032c6ab09a247fca41803b884a14fa01bc01b029e576c01b829512d21ad4008800b09a247fca5f845a806f00440b582a30d6a25a4932402d8d66171c26894830a5a558a008c01b029e004401b93e5022e502401681b90076079c04f84568077006c008814f006e00b40dc90e70d26147c13795231f2e1c7400595db059a52cc337402d8036053c01b93e52812045c0058011005a079c04f84570386134428c8f972a4607e2016c01b029e00dca2f800b2bb6004403286b509a20f6c28c802d26ba34f201bc0c5003600440a7803b0146576c03286b5001613e426894a107b6146416684e7037e073c01b862112d24bd463695b50d2a025c2478f7710263dac13d8f4b1eae055c0d281cf066a33ac082829318a9))))) (q (q (q (ReplayFast.packedGroup 6 0x12c4083808b15ce3e6c17182bd11ca238404281430aee1c9c46f91290e761fa41a3830b001623443b0877d26a208cc190400f834a3efc0dd81c5050e3c1c0e381c11d9e10c47da800f00aa1424a6e909f1c2608747d7845103062c7400e91ff16f23ea210ec50908b613ac38f8ccd1d21003e7df81c51f6a322c0e08ecf0376396c0d28fb3043a1184203800f08950a1e2138423083a08720ccc1c11d9e044409e87350e5205d4a2f82870332115a230c99d038a3efa218d3e51e8506667838e911b06066421880b31f791176005812a838307b40e08fbe8253058c0944089811208c41fc83bf0119116ea3e92831cb6322c23e94aa8547530415194a288af4d447484455891a4a0a225c4eb1d2102cea2587650166112630b80fe888704349ac831f2a4911063bf88f8886b184c182442b8d3e207cad6901a882311640bd817f13850f2630a84390c6e1e4c04d829d27b5044e0898a1b06db0e5c1c48a2a84f31bc49ea86350cda1dfc9e195150d6e125c1fe83c9049e0b24015803106da12dc13c41198232233a205c8e906bd076e0ed90de866b134419a4405a6d6100e2b0808e87f712ec11043eba0da05fc1c586c713190f6683690152abd0e9e2e1922b105253fa15fd5d900aa25e2132c3990e4a1d244128837207907d62a383ea83630e3c89f4183830631840d8836f16d5060e517800b183e28bc55782bf16260e9c5b581ed03ea060c1328bec874f0e4c27a92ea84cb150c1c9839d04ca156a0c1d0552346060c85e883f13250afe55781ed057e1f645f642bf83ea552c2ad41f58e32316436b8a2f03ea15a47be4265adea3d820d8c2b127922fb40c1c35704ca2dac23d818318ba318434e85791765060e3ad86f3133e27849e1818303624e7c557426597da317c1328c5b183e2dac30283892ab22eca132cc5f17da307c5b5838904c625742e482651082185c10693df26e222f41008bb318c215e43c687490c5e1a741a3876f18ba1ac43bc8fff0a6a4a0c26088c684cb0e24131826518c20afc3aa8bb2857f18bc3c791a3218620fc88e82bf0e223172132c95d1179060ea8a8635278626841d381d317da28bc0c0c17b1e0101e6268824c803727944f1807913ea0e344f68cef13e6100c0c089ed00f227d41ad910d23fe279c00d90268303102c4f5840313c601e44fa838d13da0d6c8868cef13e621444268181030605fc1ec814f080a19f434284cd0dba20dc8ff903907f60d644f482650abe1be47748739028510164f6919d0809102e20189e300f227d41c689ed06b6443467789f324b210168ff89e6880701e44fa89ed13c633bc9cd43fb80f227d44f689e3071a0d6c37f89e70036418a03cc9ed272e0fec03c840b13d210dc20289b10ac227ac2658403081b151c9288538880b0fec03c86e30a0a278c0d2840488170fec03c86e30a0a278c71d89b1080b063c1ec89e50716112a03cc3fb00f2100e37789f280f327b44f193970a8e2794361882500f25aac4d843fb8a0a278cb0093a287eb132c4c643e98dda58ba1f2c64f049d0f660bd817f136109b61368d6e83f3335c0fc8a1a87ab0b2433642518c2e0942170c85b2b1200ca062c635018a58820dfd24305c20d72000c001037d077600081dc81ff000407f41038002040a012c0010049020e000808282b700040ad40c58002031209ac001026902de00080b6828300040a040bd800202f21a2c00106890a4600082908573000415c43d38002373a0b2c00102c90f16000859e87830004254429d80020a721dbc0010cb10ebe0008d58874b000458442c980020b221d1c0011a410e560008394840f0004103437d800256d21b9c00116450d7e00094c686bb000435e428b80020a2a1a9c0012c690d2600084a2868700043e1433f8002303219bc0010b790cd6000881a80c70004031432f80025b9a194c00111850c9600095108623000445a430780024462182c0012c1d0c06000952085f700049bf42f980025592009c00100250bd600095188137000404d42eb80025272174c00124c90b96000935285b30004a5f42d18002144a08ec00102390b360009348859700049c042a980024292151c00126c10a5600087a4850b000426e427f800211b213ec001211509be00088328233000408c42698002424a129c001215d09460009098849f0004300424d80021a52125c001277108ee4ef92c91411088630a93d4843f044c4f2838d13c5085e31c9676805300c4014844282f305e40bd8a8e84231844335420380f224b20fcc17912b107ae0bd807c83a3153454f416b800205ac93241cd800235aa0cdcf5d1dfa06ac725417382da330c1cc8a0a82db26dc1c689b482630004a62412f8002412a089c391072e282a084c0010a210406317867a81eb013c6df40cf8a8e358a01ec3a9007902fe30b88188153014c45f409f897a23ca036c6a11831018620f875e807b099c1be401b8a16328a00cc23d10e5005e350835c802b042421388a28003005408b8000802b000400b9523002e00047cb8015002e000403085f90b02179c2c3935d27ca0aac108823a802f0c9400a875b000204c42ad40158002005ca918014802f005400b80010bde179c54b4017802a00042f785e70d461db43364015800200540838b7b000200544c2857a802b000400a8017239e1ac200bc015002e198435740178002) (ReplayFast.packedGroup 6 0xc420c5c02111250606010888c8267008443b411780420f2a058c0211015022e010886080eb008442e40738042216a038c021087500ce010803280df0084045405386020632028c3c90105013e34c924f0a8e1b0c412914b20da464c2f093c3070e40cc9e48a90804721f429e84330305008608b802105b21f5a010c19300160084028804f0302008c1f087090ad1008e029831300a20d041a3804f247209e40c0807100de01cc03a88a9110a225405886248043008435d837f04f206040c9807100de008c027805100e601d409985a112ee09a40c583e111522284448888b19b622120c5c19300e2008c09985a1175a15ac0c0c0210d7607cc08b86f106c1015604780108043064c00587d70042060445380550ef2269c08b8053009e0144143818b0b4a2f1418983410d4a1f4a0c5c053009e014415740218302229c0c9811700460084498818b06fe57d20c0c023051e008416c818b00de01c40f4804f00a2060437987d283031bcc0c98023051e008416c818b00de01c40f4818111210b660058192851f064c0058071004604cc18987d700de064c03881e90d9a01c4037807300ea25dc147837906e90b060538568857b1a74aa742af9d6638fc0d38eec84d3099c17f8639218907f634f929c83e70e840fe41ef84ba263a0c9c07100de07cc0c982690eb621ea0c9c1ef03260eb444080550ef221e434e83a900360abc42f807100de01cc03a857910ad0abe1cf819283df064c01180212112211c134887b009e014415e82af10be211c0c9805511020ec40f788790d3a189c93442bd832609a443d8379073a212c432806f009e0144039801b06120bc45c842af8dda1f4a0c9c1fd0046008408b8193009e01441a7963d108d07f60fe812e84d321c413482bd10d509a6134888104f221e48c282af106d0af61348cf911010abe8bc96db10d10a1e02a804f00a2332213cc05500a618cc2db426980e201bc0f98269050e09e41d6963c850f5aac134427984d2074c9e1426980e201bc0f988470fae013c02886f10fa508ce8f486c4843b10dc33c86850819083e37686ae83e31bb435541c7929a07820e1c7490f320ee20e0c6230551066630a86f12a2a1adc2b392af097609e41e04191a366152c4714159aabe26da0a1c1ed1a1902d621e802704da02d41d1413da7ba0dcc28c411d89a21ad412640a789a21ad4053856b0dde48cc080c2d91aa1029e1258065014e1ad413483f30c26125c127805502010426379859a82030c5c13682a0800300043e940a789a21ad429686f30a3604246a8403b8202006a00fc11d014e284c500830d144600ec048838b011e291c379801f1292150c3dd411d8de64bd40538a1313ae097c511803b01220e2c0478a470de647fc4a487af1461029e01d808f0de604740538a56823b1bcc9f88a2300761bcc04786d70ad210cc98889d70c1e291c04883931ffa1a7c6f084a7027900ee3798d510d6a1344359816b290616e429691ff144600ec008811d14ae0e4c23d904f14a6075c8f781090a2d04f61ce89ec823b1bcca4b8a3d23fe28c4217833500764e740f192330a860d8c1c38a0112922594509403b8de6101437991ff09a21ad42968d510d6605aca41829b0abe00ea088c7dd10764162065c53506bd01f637686e8807f0f849ee8e88805b0474283959680232a940168a6900222b4444c86f1117a2b2c9e48811152a29e42278a84805b00b4560801115a2226445e8acb2a2a1bc430b86b70ace00fc5678697249e2ac41e483fb010500fe0088ad127860e1c4df87192a96150c54a82c1150900b60088ad12a2a1bc435b9497007e2b3c38c8d5102320424016403f80222b44a8a84f918d610dc44c88bd15964f0c1c389bf0c0a1fbc1258a94802326fc44c803f00fa2b3c0088aa503d624142e98a9515762b0435c80bf00f101f6aa58a950e32150c36b81c3137e15645588433032100fe03e8a9514d226fc44c803f0e3211ec5528acd0d3a156455885df068a29e201fca69159e18344df801101962b2c088803e819726fc065801114d22b3c03e8a95253620b490e8143027a2b020a1c6b909a214b432181cd21ba2a1209ec9bf00222b3c34b8ef6822326fc8c0804527260f3c10088ef1561032e03e8a950dae092c2b4407d937e032c56783570022252403e8aa4819729a44df871908f62b342bf86270ab2178c55840af80660f5cb6340a7874258ba048c08f137d0216a6b820e801f3d0c00781ec806316b424e9366801f3d0c7df81c5038e396c7d6800f1f360b8c15e801d8016006a007c00f1f7205c40e08ecf034a360c174800b18f5003e7df81bb1e0e07047678111034a0564157800f09f2070476784fb1f663efc0dd8f07038a10c40d287210062517c0e3801d0fe21592018ce5b08fa12343ff8c8b1f690076018822b07f9003e7df81bb1e0e071472d809103823b3c08881c71f5a06940078fb9027a1ce4390801d1f6a322ca7794b128ee032c7d98f9b056211f404280af014e007433740af883e0fc47e088cb26423e2a042cfbf03763c1c0d281c11d9e04440078fb9027a1cd400e8fb5015e071472d87390e42024464580cb096611f4a778fb30eb2116ca2f8faf1f720fe41df81f0803b3efc0d281bb1e0e003c0cc8fb8801f07047678fbf03763c1c08881c71f5a071472d8431034a14840b88287001e)) (q (ReplayFast.packedGroup 6 0xba21a2c4551fc10d0e5ec8f14864302cc5ec42ef9fde57cc7ab423d9f8e08f47c78fc7046e09147ce85991fe10a5e14b85972d890a6e204840f1fc60f0c7f042698c360f7c9e9904512fa0bd211dc23b14c5015627c8054841700442a38aaa812302440e5d5150aba54549e186f10d6e0402048c00b003f072c00d801f06de295a00fc091003e1f64509401f803e092c523401f803e02445119585032220dc51893930dfa32ba0e5c29b14261ae400f8a010d320c4c1908a5103960bbc41b86fd20861b0436189d70c16150c105826914610bbe04882ef14ae288c31790788643007c5118a010d320bbc52b862f01220e3c30282c3245a438c4128a530d3e40543bc8a47228a0fdc51e42ef85364f24509429b94020a6c00f80912c4a007c30281e914a10a6e04887d914ad024651182ef14260044048829b0abe28f42018a57003e0f64884882514620b0c6b642ef8022576c048429b81220a6c008425d9aa2413c0b587ea8437152466f415b8742062c81f414ba6b62812081c61b04b900a69b190c10e9d007e00f8a548047008c5268a11144200a452786350de207a4b018a49009e0b0c1f58824804728440148a4f0dda288435b861308f61c643ad85430206006c13182ef147638ec027918f02fe1e44886802302b6020a081c0292dae293a014c0290542040a014ca11020600a431b86b514420e3423d875b089a1bcc525814b030636344ff869d223a292419785791076181c34d801b243a4fd497382cc820729345088a2119de291a014c3570d6a1b5c4ff8321003618e437987190eb60dec0a5821b25ba23149fa81030ba20b340148212866b18fc00d43278dfa0662190ca21061e293a177c2630dde28841c489ff29321e3c86187b92d62013c3a792bb13aa0bbc68d84b125690b9ea4c8a1a859b0bfc133962c858b569c381832685030ecc14042bb85e2277a12ec439068508462a28022839b172410841998a8e0b120a1c01d14e606640a186f303da09720a1c143169606645ab825516aa451441b86fd169e0aec5a48b55272646ec5a84143839a29cc0cc8b57168e0ec40a142bba4ae1a6459d41cd833215a453981cd03322d5c12a80a716ae2d3c1ad910d16aa55c400d41cd83320ec45ab82551b5e06645ab825509a214b42ce864302ce0f8c0e685a708b1066635b82bb16960664a67855d04c31344130419985762d2c5a686f103d22d44166969503320b9c5a442cd83d22d443788b4d05762d2c5a785b9059a2d2492c87dd243a2cec9788add0617185c17ecd8d06210b9e48d8b54859b171ca8a85630de2190435b861508720f043c98083004a207215dcb4f08fa1adc9e195150de207a45a882bb16aa181434b81010ac219c45a641018ace134408042bb8de254548ff847b1692116432b8b4d0507158405342618262190a093c2fd194a049c01f41f386ae019c53f81f284bb0ec40338f6084ab019c68081f2840f04cc1e641f380ce29d455641858ad215ac28a966e8127467426784cd086614f431681110f4e1ecc3dc809320ca02b471240938126098c130818483d740dc3428399257d070e2a781ea82b30e2c0e141418dda544a078cf4101e2381a090c5f50bda03f413e40ff8a5a032a027c0ff138a0484412906d202a013c4e3814102b226d20b6c62f24fd050607f89c5009e271c0908825202a050400d928b136d050607f89c5009e271c0908825202a46140a040ff809e03fc4e389b3003626dc18789b502da552c4d7416d809e271c0b689bb136e03fc00d815706a245120b6c0ff003626cc02789c702da26d418789b682db013c4e380ff003618bc4db81570dbe20fc380816d02ea07c41de89ae83e309ac1bc955c82db013c4e380ff003618bc00889b702ae1b7c41b90ff1076430c370847d2a9626bc12e82f1234204bc264919d0a8246fc2ea828281ff03fc0f882a081ff07c44da80110d6a013c4e3862104ce18e496e89b702da26ec17a80ff087e26e438b84c903e505b6310826705fe18e435a816d2cca0b9c1ae82ba82db07c402789c702da11f42b586b5043208b44e188170b5626f41f194a109a20b32091c18d024604ba0f8c39d025e4c64ac681170869050649089c2824300442a392bd1365013e37886b703e219040f6804f087204843c982071ead04860a081ed02424bec0f8404fa2ce07c40088141138a15744de804f136507c60f88335061616e40a089c50d6e134400885471aa214b40b5948304aa0f3c1904335937605044e289b9002232e42ad90051aee47ec7bf43299aa205ac38743218b222702185c9bb0282271418589b90d56004429092810d2e07a44e0430b8282271492989c1002246ec2a3882f0dfe45bc258857483e3159c8b3414183d2004430986ef0e3247fc4dc86350dca1b9c9e680a7137a49643f087010fb6132c2b386b7070e26dc4e0847b13861a840f8824d09a6136c26a86af068e47940a0836504da0dea0f8c30b08a626ca0ccc6ef03e21ab444180150b2500860108198816b008405a410980420422057c021015d0c46010844084db008413642e180420b8200ac02100290b8e010898485b300841a2409980420262157c02107a5096e010825a851f00842b742878042341a13cc0211a1d01de010807684d3008439e40bf804202fa0f9c0210651079e01081e683d3008445e41938042) (q (ReplayFast.packedGroup 6 0x2862049c01f0ab2024c4ee85430206032441b90392732022a081c55901260e345144093803e180c0278cef0126150c1ab80cf0046040c412901502da006c0f38a1e82071b149c98cd4819f1a7c265928d104a06ca049c54319c1022e00f80cf011600a44fb81731412040c4fe843710aa216438c847b0eb627e41bd85430ab22814b64827b232227ec2bf8092819f007c045802913ee05cc504810313fa10dc38c847b13f2150c502838d2d9214e434e86852a7d022e01489f702e605e45044029822200a49ca8a0680530444014801b0d72040c4fe817314120cfc045801f019e01e44ff41118222092c4ff4111820627ec4fe843702e628243169109220222ec5034029820627f40b98a090052281c08884370c5a440488389ff0c0a5c0c50141118052281c057c547003d00a635c81731412040c4fe843713f20e448a28111107620dc2a190ff2d0e272c01490bf009e280c3a68175030e06242a080af09921f02088c173141227e41c8810313fa04448a290c3106e43fc9f081750e9a07c4027874f1395040e0b789f702ce27fc0b98a090296150c0ce801b0206281c2ac89fb0866440431384b51409040e0b789f702e628240b389ff0996052c2a1869f251a209435d929b0ab6040c501419d82e628240b389ff0996052c2a1869f251a209431791010baa10cc4fd85590d8a281a0b7c1731412007c0b7817982f2281a0b7c16f13f615640a5416f8296150c0b98a0902ce27fc2659037009e10cc880862f0c4e05ba0b3c01f02e628240b3855f009e092c4fb8603014e281a0b3c19d009e05cc504814b0a8613440b38a05230a20dc87f9039025e07ac4fb419d803e05cc504814b0a86053c47d8a05230a20f437f85730a42453a0a5c14b0d6a281c35c89f702e6282400f817999de27e20a5c19d003e05cc504814b0c2e05e44fd8afd21da1d9c1c391850db22814317801b05f2099c8dc82ff22ca0bac24d849929821294aff90b882f3007c2a3814b0c6e12ec21c95a901a20a741e7952d0b7216443a88a028297007c0b98a0902f246145028719140e151c0648173029628220bcc179033b1c645034179906e1bf48dd90ed140609a44fd41738de258040b940518c2a01420b9c04f0c6a4be49d089f682e3151c10e92b282df0cd450241698abe304a0a5c5a30b8e052c00d839113f105560db81ec81cb039431b827c827f3e7c7d582b51cc904b62228210818b1adc062412b8dae05ca090c1791349047e36b8254821b17f4090410b8d4218a204cc3130131011e0238dc2820f14cc29a806e81d7134408f40bd8a5a023635b80790de24f0c19586ae81130b3c86b4069892a0d7409082ea80ab0baca2040319eae00c40748da500aa398c07780eb01da3f947118fa90ca20cbc22f83c480ab369402a82cb038a3fba02ac0311b4a388c0798fe51fde07142499149066d00c67ab82ef1db205a474e810d02aa00c40d1812a806305c47f382ef1db201a427d8fe309f201547f28fef082605a474e8155007201246d2872d0e1602247e38443046e09041228f8f1f3a3ea47f881f70b5e0304018829720220b1c127408985de3b6402481691d3a00e40aa81711fce01547f284130e5a1c2c393873300d213ec7f184f91fde3d5c8e7800f04863fc40d4946880d30bbc76c81691d3a05540b88fe700aa3f94209819d0a5101567f78f5700aa042c0348fe3083605c47f382ef1db205a474e810d02aa01246d28107098e1854222813f09f2148c94183f909ca427c7f083bf0c66022404683d1049e01bc3ca816f0e623f1c0968241048a0c747d48ff1051202f209fc2ef1db205a474e813f29ca033209fc0691fc6041c20d81711fce0bbc76c81691d3a0554024813f051a08c40dd90831f8e09041228fa90cc63fc2034c10b02e23f9c1778ed902d23a740aa8049081213ec1188f57020e01a47f081a7035a111425687590f9a14a20d6c107098e002c8a441a782e23f9c1778ed909f610240b48e9d021a480a085c2ef02e23f9c76c81a71fc613ec23e81691d3a06b47ab810702aa012411880691fc2042c3d487cb0a5108c601c9314835b05c47f384091fc6069e2468fee80d31084118823d02de01ba02ac1711fce0bbc76c8069035a3fbc27d8fe300aa3d5c0b48e9d29d2203c1a1405585de3fbc7ab8e631db2069c02a81ad80d204fc0b88fe705de3b640b48e9d02aa149c0cec47f0f9504fe0b88fe705de3b640b48e9d021a0554209840f082e0a6c7f28fe11fe23d5c171813f0e6a1ca40ce831d12e90676a1886fb08ca0672034c06905de3b640b48cc51d3901a60b88fe705de3b640b48e9d021a055402484f91fde13ec7f1812b0e5a01a4a549479068a3f92034c2ef1db205a474e810d02aa04ac39887d502e23f9c034852a83530bbc76c841f12de398c0d3c1ad2a8a3f7a0b8cfef06c63d5c78a836106423f940b48e9d02e2069c1a8935d17b1069e1778ed902d23a740868155009206940d381a91cc63f7ca3189a304e60c8c7118bd9093e003c7e380f31fc609048204363a31a3d5a1b0c2b11eae0d841778ed902d23a74086815506c6398c0f681a503763c54a3b871f0e5611721b1c1c529010d867ab83211fca03a407795ed038a398a190d5231ead0a3678a81691d3a3694190828c86a305a474e82ef28ce3b621a7c547149905a67ab81691b4a) (ReplayFast.packedGroup 6 0x29c0af856b04c1029e080804f0206022c0108cc303da029c7ae410383da0a0c09f4101823a040c053913d023a1a4c09e814102ae0de4080923282af0de40f681570532489c0ab8ca903da057cb3380671ec1055e0f6815702be25440ad8066827b1ad4053813c82bf0ec40add649062a0c5c03941578ad634920a0c6cb0e3104fe3768f8282570ea400d4121948a29841f38a4e823f013c1c7801a80cf047c033411984ea056c1bb410982fe05c203ed3c704f60a82010c6f300fa002c0f680211f06002c160407d803e046403e8a1f23fe042435a852d02ee0972084d1ff143a007c08c807d143e0084515899b0fba44341ad83870eb6048408480dd23720b641bd410988f6289c31b861300360c440848d8d144a273c30381ee824304ac0ab82d9003504662a1925d0d0101f623e80210d6a01f48cf8a2123fe14b46a8807900ee42c4878814f058101f60108a2b003e1f74886921d0ff620f41ad9245144201f423d8a2680fb0e1c0108a2b0a5a1aac82785b9144a20349788219139e5994988821e80431ad49e386ed07b6150c08c802114160c3403e96b30282287c00d826302421f743f087b90ff6468c1ac83872356582451388fd00450486b598a1f233e28842b08ccb034101f601093c70dda0f6c2a1812100fa1e44886887d27c228843b48a1e80fb00849e3812100fa0e1c98e8a0a80fb0fa4053807c80431ad437693c707b60464005818f004204fc05383e8827f4f1c005810080431b5c01086ed133e1ad403e813f07c2057c750419386f600c20c4c30d047d061e1c68391028505e631c83d482d70e343bd858a827f0cc420583b502610406a8a875b0de6184c35a837b05fa0402079c0790ad103c635c831306ea17b42fa85ff04fa12aa076d2671c8a0d9c72140bb82d604fa05cc3e102f10156078805501de025465380b91ea9015602a8e4b01da06247a0405581e2350c02a80bb2882122c0c394410916025411784ae81770154078809501d2350c05d805501e2350c2ff82a280ab03c46a185e50bea18e402a40f181e2381c0798f75031319947c1418785223d5205dc27f017503be7ba80ef1c9505e60ef804e82ef157c05341739cba38d418f8e5082e341f4afe85d7040505be3238653049d05b602f855a81fb1ae48cd80fd060a03920b5c2b71ca60acc72c41698d72064c0adc2770065052e37886ae8223273c1c689cc818b111c52e40b386fe00c203bc6b300f214b4212816b0f3901460278083004201dc0598aa317ca2a8406286f723b62aa4028862703a103160598aa30042020c37980cf155502ce010804f010603143798aab19c2433c0598aa0818b134404180771aa21acc8ed904f049a16e40b58aa70f3a0f3c2c88aab23fe029c12e40b39d3e46145544083809e15240084021955a1adc03b80211556184c37781e323fe031402781ed27864a8c750816b041d008635d808300422a02041c6bb09a21bc49e183a5006101de008808304162aac03b8aad019e14b45514083a72a1bcc54f86130d6a14cc9e686cf009e07b426d84e9010602cc5ce866d00ca18dc80384b31541020e1ca8ea080ef01dc30986ef273a078c8ff84e9009e07b40628ea125464f0a03bc07703d22a9a03bc0770962082c555852123d246ea03bcaab03d22a9c30286970a5a2a8c3388aa10de214b455191db0a6a14cc088807702962a7c30a82210105052e9278aaa822314b45518aab19d2493c54f41038626063a066c555009d019e03381f31539024e005808a811b024c4ef805f011a07a4066408d8d6e1bc404640cd93a610dc02f809313be4e744ee81af0d2e335400f8547237619c441289d5229614f40ba8385263e040c4e6409381264e4c0d7409380be162438c89dd003e335434b93af241246ec4ea89d3104a3a7c80a918513b502361e495a880bf017c2ac8385011a056c097408d8ab20e14045805f0126150c4ef823b145620b4370939314ba55b46c2405f80be1564046809314c603340888a430d6e1bc40bb80508223017c2ac808d019a024c531847d0ace5452066c0930ab20234531805f004627742a18e3b148610dc8cf87dd27261bc452d9513217e006a02fc559011a28640498a6300be290c71d855d009e063c0f690d880bf1564046809314c610dc27c8a1913ba097c2a1808b07060c34088804f0ac2053c02f8ed7019a3a6a088d191235a4b6a081c635003e57dc0278171139d0236088852d011a052c08180930a86277c522843704be18349c98a5d253615f4416801b2b7e42f453041118206024c00f8559004604444ef8a450c1a0fb20b3c1e9035d052e04985590295040e04985432726335408189df139a38ec0278203139d040e04985590206052e50d811187021bc401841038a86007c049939302061a5c9628825229641b40fa804f1c7621fc668808a8207297450a8e3b04be013c0bf907d2bfa2892049c093003e040c1258111272633549048a3b1b4e28fa049c14b0036007c08180930dae150c4e68631141e4e4c50a869725363bdc4128023202a03248c28d7f02d211620a5c01f0206024c2a1814b139a18349048a0f2726285434b929b1dee2094011914b202a079c8a390f9230a10420a5c10304e2150c125812f19c2033caf48a3a820715640498a190a86040c5268be514860446097818b2bd1040e2ac80930496)))) (q (q (ReplayFast.packedGroup 6 0x20dc3d986fd2cfe19541e79181142905ce0808171141a154492a8699011505c60809393142a18140bb817302e105de080869f0d3a008c22c8e9f2412283a0b9c1012726285434b91bb275e20940119015230a3a7c22c41718202283c31686d9106e1bf48dd9393142905b6aed811282bf1d2441b9197232a40f2084c5470211056e87f832682a3495c821803c822f0544933837680f70bfc35c82f900f64c641898229022e0932049c15b17ee024c5ee816d02e2060c0af8a91261a4434ab88a0c82e3056c5fb80930ba628320b6c0930a8e2fba0afc15b17ee024c1f78bef19f22faa0adcbdd17de024c2a386f1278607a41c38bf1253620bc176883082af097c30682810b190536102825f273216341d98fd4805f00bc013814d1b9505562f485fd054d05461389298801f003c0b640b3801e02ca0a0c00f04f104fe0078b16827b003c1b84139801e32e209bc00f155504b600788a48257003c5634121801e2af208ec00f14f9045600789dc8227003c5264101801e286207bc00f145103d60078a5e818b003c52140b9801e28da05bc00f15b502b60078a62814f003c54d409f801e2b6204cc00f151502560078ab48127003c5fa408f801e29ba046c00f15a902160078a5a80fb003c1bf4077816e58b2034c31b0065000ea31822501ee01bc1148f3d000602540a880f500e6081c170405f801e156a023c00f0709010e327865b060101060078549069d008678d8ea5032e38aa00bc00b2285003e00b800f0016272200bc00f0016005c3ad837b278e0b02007c00f017a0082007c041001e005c4ea404180fa0086010800f149e011c1258a1a804301dc125801f0dae003c00b802308f61c643798a4b00be46140c1883721fe04b40ba874d0582450a00ac25f071a1c5c06486851ae1003e080861300861bcc00a8021070e13e400b800f00d2006c31c866d0cd2021421482391f061aa412c85650f1612340204085801e0ecc1c384f928be4f94456952305c63f444a588871f9901a61c882ba8087008437984f92c02010a020c0410b95010e1c381ed0b523e0a00ac6f3002900a630781ee802b008427c8017002a18e431986370c6a550400d856507fe0e440909002802b184c01486670d56005435640298b72184c010838709f2005c23d93c30b9e17240348029011a006c1818305010a010c2b2900302420e4c04c804e811b0e4406289de810b184c181831080d3005c0c9404786ae01da010c0770e3200843ad86cb008e3ff4010918d0d963d82023c75b004244cc9e384f90e9a15a2010c021020100f604689d080431c6400b86f300420d5c0c940218de6007c010835b221a132c2a18539085a467c0fe803d24b213e400b86b506d22834507861f2d2a1e4c31b847b04ae0b2404f8308807b008434f801f0dba20fc380835b221a49643e486ff0dae13e40f685691f0600f42908523008e1b2c3ad404783da15a47c1804f003e1ad4341828f0d924a8c1dd83b91dfa05f40298e4b008e00fa029c069037d00f636b801f0d3e07b427c85691f06015402784cb09fe13f42808f790aee04dc09c84070d4e1a8c7a48f81048a2bcc3c38e8909d63da2010c021007a014c0ba86f31456005c4ef801b05e213e435a861300ee0e7c0f6856908163d0419280b880ef1d6c00b837a80a7008401e83a9073a07e201ec3a1002e0dec0f140219176132c00b853b0fc2468c010803d13be414c50d403d875a07b40c78efd0dc64bf2010c3a1073e13e40f685691dfa4a8c3ad40178de6005c01e8175023a01dc98883db031e150c049800b0042008c00d89390226132c0c48a1a802f005c1d48017007a188435a92a305ca0634029809705aa4b8200bc157007a029c0ab808506f2005c2ec408582ae023c133803d0c421ad436a86d1036a0b9435291512b724b8415682a5239e071c196826f0109023e3ad82b1007a188413d86b506f2063c0d28093001604ac14c8293027a023c0e782d506a60454056408f86f204ac09e8293053200f40c7800b0126069404782b104f604fc16b81e527ba02b649f80ad02e504fe01e86210d6a0df209ec03d023a01dc31086b50aca19141be412b807a0de40c78267023a01dc31086b5025615941a481d32ccd04ae1bc803d031e024c010808f0752085200bc1ed0016024c9ca8016811f00f40f681b902aa46e201ec12b03da002c09581ed01264e540108077023a04ac0f6808f0da6008c00b801b022604f492c87e1221a468c1ad82e6802f01dc01181ed011e00f409f8017141a1164219854509e1005e03b808f004200f4265838d0e2e28d412d8017145904fe03b803d0046023c08e8a3914c2195c12d8a448257047403b8141004204fc00f815b070e17642b4815f02e21b4c011869f0dba20dc87f812b24b204f20b8c11d00ee1764226856482bf17640ad813f02821d6c379811d06f2286c0af91ff1471057e08e80770ad2293c00f802124b21f848d194990255056e2ec874b027e047437981570036044c7b04157823a01dc2b2825b0ad10506045813f8016047403b85690bb104f651c830f14190476376862105fa545403b86ed2c02159a081c3e50555040601089f8814f07b40c783791ea901de29687190ab2029c08e8693020214fc37980a70d6a01dc6a840a7814e157c321814f014d040683d80a7823a0c4c081811d0d6a) (ReplayFast.packedGroup 6 0x53ca4589450c76255c34f8502809704ec0de8d43009a3dbc00181d50032012c1998214809751fcb0586170249006607881290275000e0258003027604a479a400382760cec09d800301ba035406c80611c760062030c8cb028a0524030406b866604ea00cc13b066604ec9ee80030016037409d81bd0182024477e8f491eba3a247958019063e061c4884061844e08ac15f806f00e610a405440038182024409d83332936000c0b0806100da08b4035406d8276058406d806d1222035c49a406d8092012c02680f908b2247431384cb00d903e61cc817f1e2d036e025804d111e04b444b88ab1112227c186869909961a7c31387f681af05fc4aa40678096013445585ab113d018606d80d7048e04ec04880c10666000c030806701f2058c8a4806e81f3085448b817f00a1036e09d80910182000c0b0806ba8c6018c07c89732789019e0b080fb059e25cca3193c500c7349400040618276000ca4d8339018202440268f171e32347c250849100c2018c167806680c719aca96819e800704ec00184910672003609d806b05a1000e09d804d00064dec7b74003809a04ec199802f028e000c7148ff501223c64006949b018201cc031813301b6019a031c04d1fea04ec1998fcb1f620ecc6e288fb0672145c0318ea3032e00647c988cb0c8a00da084c04b009a11642d589348183024498c813b01820cec07880f9287503c60258f348183024409d804b01e2030479a40f181f206f4b7080de818304ec0488275066603c4084810d018208542488f751e82126425082510cd6339c30888b7265624ec0eb90a71c0e11444b8410d8d7203ec14595c28213024409d804d02123dbc07c81bd0f5643d2084c04d012204ec1898377021a06f47b740f1812203c42489023009a012c7d1833b027503c6048912f1eaa03e498c80f0812304ec0e48090820f065409d400980ae016402e8e071e821fcc0048f2a816f023405b41018bfe590a046c137039654542b393c9014e07a4378836f011a026408e844f0616023a055c0ab0496041a055c10701560402083c12115262a0c34c8723009d040655f81211572174c02740c982b633bc41b96ee817b004485e86d700ce024e0ad8cdc80e3017c7c18615034a556c0c788450126063490d8071012e04d423a84e1025d024e0d2955b031e009c1574091813a44ea042ca7712422b1201ec091010a024c01e854702b620dc4ef83930191024e042854f007a024c1c99303221a55c2049c091007a0424580824b03da15a40238f548123021401e8b2f07260244577824b02be2be2048c085165e00f45909585106e1bf416181af27262c548b1801e810b024401e80851642024c9e48af881270e2c1fa88250586059a042c091007a151c08480bd0e02056c3f385730aea4f2429084b115ee0644049808502861adca8a86f1278618549578178810b0e3c04283b8817b1f8441881988157159c05583870dd502ae2b383a103da3d72048c24b012200f405586b700f2042405e860b19aa024c82283df03f502f62a386c5105e20c437f87010ae60ee42908085868e052a01ec085007a29c2055c3872785021602781c314ca174c1258a66807b1bc49e48192804709bc82e400d811203ec167824911f6521a000c00101661bc400f8023001a006c045836d2282468c418803501ee02b408a844f02d602141d380f4806b1a640a8400d8166008c00f86f1000242f401a808b061a1a640068045040200f405589df13b6044415e40aba08620b441588250dc21df48368157273100f60458699139e28ac513860d1ebd003634c8001061a335440a882d1056209490e86e10efa41b401e80ab10c6273c5128a2704be12e430c8205001a16ec16240ab800202f44ef81af13b60444916403d904a41b4415877d105a1b842a8803d015602f62c5814d14b902ae4318cd1144900d685e80f7015a045407a816b0115008e05986f10002008c07b80ad011601f401a91810b921f64027830f003608d405e403581660004011807d0de202b401a80f6807718e417f82672aa61f1c17d943e806b022c3ec804f061e041a011c07d004602cc3788001006a197c32386a30cc2185c00f808b0076006c13395532ad20a9c0f690b904121f1c696829480770db40804035800202cc378808b061a008c00f80ab0d620d1c01a8265009e55a401d4035811628ac2a38a5d02b218140278035020f55a400d40ab8a5a02cc37880230d4e02ac1b985210116007c2998535050e041c0aa85650c6e339ca96966d027212c4119415592664d349f28f54820f14cc29a82870c2e093426984d504da0a9cb1590b926ba0cf41a080cb03b23d52055c68d0a5a14cc29a82871b3e05542b490b923d9008e059807d011608342e491810de2000401180ab042e12fc26080b1020e1ac2055c08b01661bc4000801b06da02bc3d14023803e02ac5158023017a006c080c5470f4502f610b896b2aa5008e1c38389004502ae0af8387072e008e00d82172aa6119c0554001803e008c0b88a1b0d6e5454378855d0ac607b40c9840b031e013c30b8000804705c450d810102e6008c34b80bc82e7040430280bd83d22852011ca0f02e2286c0808671017a008a0b8c10102e228342a88177141e05cc41290ed0866452c8c2919308b23a7c0114177820205c4506860b02ee154431686d91076)) (q (ReplayFast.packedGroup 6 0x10417a869f018a10dc5f9883721fe27c40ba874d0005009e00280f72a2a02b400f80230226576c00181ed002a3e0a011c26b0d7200145f280c5075e0bd421680b92202358431783930036561c006400782ea000a002c013000e2884002801f0026009c0ad8391106e006c8c290bd1495001e0028007019d001600893c9145600bc0238023000a00340458699000206c46c2402f804a008c000807b023e006c135800d01161a6435c802f149e493c51c82f5148a15b40f680c701da000a017c24b0001008e00080232bb600ba011c001008e00c4057800f0032008c7a94031808e022c4ef860d0002007c01a882d0dc200c452e80450402254c00e4031905a1b84000956d003900be0458699000209ac9e78a4f003e00c40198a61005e1de2019c001279e007c1358031148a0c4c1cf85470996042c95e403180021ae417a8b53147100be5278a452506460420a8a5c800b00144e7402b831e000a012d3c90021008e0f6918d03721baa009c24b0021001601e811480070044012801300060c4c098813c80071a4c09e8013004a000c16581ed27ba13440c5835f01964c6403f80df1a4a028400f802300be13840028419001d008e34183b71f05000e0f68025002600340cd803f06760cc40018f7d14d604c4268835f0196049c77e80551ef229040a9801f021e519429180408007004c0f6800d03360094098805f088a07b4006819b00260cc419d802527ba13440c584d309b613841af80e3010e000c692802308e203bc1548f6914821e1c7b74003802607b4006819b004a13441af80870676000c19893dd09b6038c27084d30316060402f844526320c4c007801b04f652140e082af0d6223a43bc81ff0b72198414f868b2bd204d41118f4105e63d8c84e8e06804b07b46a14013802200340f68025272618541f080130d720c4c09793190056060407282d301ce011c04080a2804b017c09c8f7c802b003413586b90c2e1bc4017836b06ce07b400a91b91e16556c019802502364f74663818d02d2029402183010ad601dc31988cb0176006c0389684804b003401880250ad100ce00680ff006e00c66ad8f5c805f048c30b826b0d72029404b8102804b09ac35c856b08920ebc099931a802b0d9c1b5861704d61ae407e82cb004a17cc01780e524ee02040e680152c5900be17f82cd2cca073485c402584d61ae41d782f9022d0076818801c8027364c0f0800c802300440c7807d0025008e235805e802700c4009800100220034011810527ba16847a68ef31a5a06ac1658e428047008c0098001002200349ee89ab004a0bdc69682ca804b0044006801327ba26ac7aa86e307620b6c2748d2d05d2077403f81db02de1ac2011c013000200440068c670b4234b47aa82cb0dc626ac1d88639067600ec15c802502020612009c1ed0023002c000400d801a4f2400686f1016500360068011019a004c017800d002200cc02840138d7201242c486110b9246049c983dd0626092c0118285002615a409f86b1201640247f48ea706aa0594058841702ba00e409d8ee301d24d3ca3382430346050479f4049805e003400880510496012454386871585012600686970586209480a918525164ebc042402f801a00440178a9d0d72092c0978ac90992062c5a98ab727260bd456b8cf7015500de1298568806702f4064402f86ae013c0c781ed02f601f4779402d808e40c2006c00d005a014405b804f04360042016c24b014d003602880b70256020c5f280ab001a00b42f085db086643cc04a8837207202dc31b83070132415c053402d810604ac05b91010c5e189c08e90bd013d0036047812b099602dc34f8083251a1e5c028800d077a0472006c0b7025602340418be50156004400680950ad242f4069400d811e020c0958051016e00342198d61014e44041c38391025e189c075811d045a027a015c6b905ea062c12640278a8e024a010c31900d100661d0831302790056aad8212801b151400a40098c460022001c0031b71002601580b4800f151c2a7801e800b11a40294003803204ec0248003000a490c99a83390fda01340068f6e800b008400380050a420064001804901123cf409d82b105be0b741148027028e00bc0169623026600cc28b83c70096015c35c908d006e002202bc1070097006401680490006588c1d5822d26323bf4033817f021100b6010801905ba04ec013802f09f20eac1168339000e0014024805d00b600ac04e811900ce04240bf8e671e19009e00c822d0276000c024804d005a00ac0138401278a3dba016c13b009205840018f3d01c2588c03f93092632018a010c06b0031001e00c813b066600640018049011204ec003933506760852003c01900060124044813b05ba04a410a40058032000c02480890276030c00280071f6e0ccc7e783b31fee0b7473440078276000c00c8049000e0134a408f6e800f1434594833b06720082002c0490032000c09d833b06720014003850d16520086ab087ec800f012409d804d1b8a00b4126400582764f7400c813b06663f3c00180491e7a38ac0448fb7000e001402d80c31d4a00841a6831f1f2a20a413d8775056239a2010c00300923cf47bc925b004101260248019059e0ac409d81d5037a015c02c8333042a3d043c18f488093000c09d81bd009a3dbc02581d50092013406188d71282) (q (ReplayFast.packedGroup 3 0x3c011801b0736001c00f856b00ca3a7c07a911d107600a405c86152b521eb406894a32dc6026c28780210499007e0038009001e0d2a003c005003e0094056801d001a008c00d839b06b64434004800f022615a40038d612b0202e2003c005018a10dc00e8025022615b400389f080470004004802c803b0004002816d000a03dc0048047003a001401280ad00120454189839f08550026000800501ee00249e480ac8013009c00286b90dae002401780bf003e008c03c8112805f009c36b856b2bb61592004c26b0d72150c09c82f50aca0ca403c852d001201d2013c00504d61ae4a8a80ad004e150c00f81390696) (ReplayFast.packedGroup 2 0x10006002c0f68f5500224f2435c8005001603ca001c003008d0016189801080070044009800b000a000c2d483a10ad1001600b80038016004c0028003002a00aa002c011002a00642b44001800a00740068025015a000435c8009022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34244 : (runProg 6 (evenMask 217) (s34244,get4 s34244 0) p34244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h45 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s34244 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R Z7802 u64 64),(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z4792 u78 78) u90 90) u112 112),Z864,Z864⟩,⟨Z1817,Z5541,Z1817,Z1817⟩,⟨(R u117 Z2752 117),(R Z6785 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4048 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1098 u30 30),(R (R Z4939 u90 90) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1998 u47 47),(R Z5797 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2926 57),(R Z7073 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4280 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1215 120),Z5114,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2213,(R Z6176 u16 16),Z2213,Z2213⟩,⟨Z3339,(R (R Z7306 u16 16) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u45 Z618 45),Z4614,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5280,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3570,(R (R Z7486 u16 16) u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u27 27),(R (R Z4829 u78 78) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),(R (R Z5591 u96 96) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2788 117),(R (R Z6845 u30 30) u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4104,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,(R Z4980 u96 96),Z1121,Z1121⟩,⟨Z2022,Z5868,Z2022,Z2022⟩,⟨(R u57 Z3013 57),(R Z7151 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4394 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1309 u30 30),(R Z5158 u112 112),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2242,(R Z6290 u64 64),Z2242,Z2242⟩,⟨Z3386,(R (R Z7396 u47 47) u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4690,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u91 Z1592 91),(R Z5339 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2611 u122 122),(R Z6562 u30 30),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3632,(R Z7611 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3911 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z4854 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R (R Z5633 u96 96) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2846 117),(R Z6934 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4166,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1153,(R Z5022 u112 112),Z1153,Z1153⟩,⟨(R u120 Z2066 120),(R Z6018 u47 47),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z7200 u16 16),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4427 u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5201 u90 90) u112 112),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z6338 u16 16) u47 47),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3451,(R (R Z7431 u16 16) u47 47),Z3451,Z3451⟩⟩,⟨⟨Z738,(R Z4745 u78 78),Z738,Z738⟩,⟨(R u1 Z1663 1),(R Z5372 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6634,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3692,(R Z7687 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3998 u78 78) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1036 53),(R Z4897 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1955,Z5679,Z1955,Z1955⟩,⟨(R u120 Z2903 120),(R (R Z6998 u30 30) u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z329,Z4220,Z329,Z329⟩,⟨Z1175,Z5062,Z1175,Z1175⟩,⟨(R u106 Z2167 106),Z6086,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7280 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4488 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1473 u61 61),(R Z5241 u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2446,Z6402,Z2446,Z2446⟩,⟨Z3505,(R (R Z7460 u16 16) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z754,(R (R Z4768 u78 78) u90 90),Z754,Z754⟩,⟨Z1761,(R Z5512 u96 96),Z1761,Z1761⟩,⟨(R u53 Z2735 53),(R (R Z6705 u47 47) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3741,(R (R Z7747 u30 30) u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3803,(R Z7843 u47 47),(R u1 Z10 1)⟩,⟨Z887,(R (R Z4798 u78 78) u90 90),Z887,Z887⟩,⟨(R u4 Z1827 4),Z5558,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4059 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,(R Z4947 u90 90),Z1103,Z1103⟩,⟨Z2005,Z5806,Z2005,Z2005⟩,⟨(R u121 Z2939 121),(R (R Z7079 u16 16) u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4294 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),(R Z5121 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨Z3353,(R Z7343 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z639,(R Z4650 u112 112),Z639,Z639⟩,⟨Z1555,(R Z5293 u112 112),Z1555,Z1555⟩,⟨Z2560,Z6510,Z2560,Z2560⟩,⟨Z3589,(R Z7502 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),(R (R Z4836 u78 78) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),(R Z5597 u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),(R Z6866 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,Z4118,Z228,Z228⟩,⟨Z1125,(R Z4986 u96 96),Z1125,Z1125⟩,⟨Z2026,Z5966,Z2026,Z2026⟩,⟨(R u124 Z3098 124),(R Z7169 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z461,Z4404,Z461,Z461⟩,⟨(R Z1314 u30 30),(R Z5172 u112 112),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6306 u16 16),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3413,(R Z7407 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z717,Z4706,Z717,Z717⟩,⟨(R u91 Z1596 91),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2635,Z6578,Z2635,Z2635⟩,⟨Z3642,(R (R Z7651 u30 30) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4870 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,(R Z5642 u96 96),Z1928,Z1928⟩,⟨(R u120 Z2891 120),(R Z6940 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z302,Z4182,Z302,Z302⟩,⟨Z1157,Z5028,Z1157,Z1157⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z3199,(R Z7224 u47 47),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4442 u96 96) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1405,Z5223,Z1405,Z1405⟩,⟨(R u45 Z2352 45),Z6350,(R u45 Z2352 45),(R u45 Z2352 45)⟩,⟨Z3462,(R (R Z7441 u16 16) u47 47),Z3462,Z3462⟩⟩,⟨⟨Z742,(R Z4751 u78 78),Z742,Z742⟩,⟨(R u65 Z1700 65),(R Z5388 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6654,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3722,Z7697,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4004 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z4914 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1964,Z5707,Z1964,Z1964⟩,⟨(R u120 Z2907 120),(R Z7028 u47 47),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z334,Z4234,Z334,Z334⟩,⟨Z1179,Z5068,Z1179,Z1179⟩,⟨(R u106 Z2175 106),(R Z6098 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3260 u123 123),(R (R Z7291 u47 47) u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u68 Z583 68),Z4506,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1478,Z5247,Z1478,Z1478⟩,⟨(R (R Z2450 u109 109) u112 112),Z6422,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3533,(R (R Z7465 u16 16) u47 47),Z3533,Z3533⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4773 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1787,(R Z5520 u96 96),Z1787,Z1787⟩,⟨(R u117 Z2739 117),(R Z6721 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3760,(R (R Z7763 u30 30) u47 47),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,(R Z4817 u78 78),Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z5571 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6826 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z186 1),Z4068,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1110,Z4967,Z1110,Z1110⟩,⟨Z2010,(R Z5841 u112 112),Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R Z7117 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4311 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),Z5127,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2228,(R Z6222 u47 47),Z2228,Z2228⟩,⟨Z3372,(R Z7358 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4666 u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1562,Z5305,Z1562,Z1562⟩,⟨Z2581,(R Z6536 u30 30),Z2581,Z2581⟩,⟨Z3595,(R Z7538 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,(R (R Z4842 u78 78) u112 112),Z970,Z970⟩,⟨(R u53 Z1877 53),(R Z5606 u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2822 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z253,(R Z4126 u90 90),Z253,Z253⟩,⟨Z1129,(R Z4995 u112 112),Z1129,Z1129⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z7188 u16 16),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u106 Z470 106),Z4416,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1373 91),Z5178,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u124 Z2278 124),(R Z6318 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3420,(R (R Z7413 u16 16) u30 30),Z3420,Z3420⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4734 u78 78),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R Z1603 u96 96),(R (R Z5351 u90 90) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2658,(R Z6598 u64 64),Z2658,Z2658⟩,⟨Z3671,(R Z7670 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3983 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z5656 u112 112),Z1937,Z1937⟩,⟨(R u120 Z2895 120),(R Z6956 u47 47),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z307,(R Z4192 u90 90),Z307,Z307⟩,⟨Z1162,(R Z5041 u112 112),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6044 u16 16),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3206 u122 122),(R Z7247 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z541,(R Z4452 u96 96),Z541,Z541⟩,⟨(R (R Z1419 u27 27) u60 60),Z5229,(R (R Z1419 u27 27) u60 60),(R (R Z1419 u27 27) u60 60)⟩,⟨Z2362,Z6366,Z2362,Z2362⟩,⟨Z3489,(R (R Z7448 u16 16) u30 30),Z3489,Z3489⟩⟩,⟨⟨Z746,(R Z4756 u78 78),Z746,Z746⟩,⟨(R Z1734 u42 42),(R (R Z5401 u90 90) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6674,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,⟨Z3729,(R Z7726 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4024 u78 78) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),Z4920,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,Z5723,Z1970,Z1970⟩,⟨(R u120 Z2911 120),Z7044,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4252,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1184,(R Z5082 u90 90),Z1184,Z1184⟩,⟨(R (R u106 Z2185 106) u122 122),Z6138,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7296 u16 16),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4534,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1496,Z5256,Z1496,Z1496⟩,⟨(R (R Z2475 u47 47) u64 64),Z6442,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3540,(R (R Z7473 u16 16) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4779 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1799,Z5526,Z1799,Z1799⟩,⟨(R u117 Z2743 117),(R Z6761 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3778,(R (R Z7768 u30 30) u64 64),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z4824 u78 78),Z917,Z917⟩,⟨(R u68 Z1848 68),Z5580,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),(R Z6836 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4096 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1116,Z4974,Z1116,Z1116⟩,⟨Z2016,(R Z5852 u112 112),Z2016,Z2016⟩,⟨(R u57 Z2953 57),(R Z7133 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4372 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5137,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u123 123),(R Z6234 u16 16),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3380,(R Z7380 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z659,(R Z4672 u112 112),Z659,Z659⟩,⟨Z1569,(R Z5331 u90 90),Z1569,Z1569⟩,⟨Z2602,(R Z6554 u30 30),Z2602,Z2602⟩,⟨Z3615,(R Z7575 u47 47),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4848 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),(R Z5620 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6914 u47 47),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4140 u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1141,Z5003,Z1141,Z1141⟩,⟨(R Z2055 u56 56),Z5998,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7192 u16 16) u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z506,(R Z4422 u96 96),Z506,Z506⟩,⟨(R u91 Z1381 91),Z5192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u45 Z2316 45) u47 47) u61 61),(R Z6328 u16 16),(R (R (R u45 Z2316 45) u47 47) u61 61),(R (R (R u45 Z2316 45) u47 47) u61 61)⟩,⟨Z3427,(R (R Z7422 u16 16) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z734,(R Z4739 u78 78),Z734,Z734⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z5362 u90 90),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2666,(R Z6618 u47 47),Z2666,Z2666⟩,⟨Z3684,(R Z7681 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3987 u78 78) u90 90),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R Z4889 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1948,(R Z5673 u112 112),Z1948,Z1948⟩,⟨(R u120 Z2899 120),(R Z6979 u47 47),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z322,(R Z4204 u96 96),Z322,Z322⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨(R u121 Z2125 121),Z6070,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7256 u30 30) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4468 u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5235 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u106 Z2391 106),Z6382,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3498,(R Z7453 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z750,(R Z4762 u78 78),Z750,Z750⟩,⟨(R u106 Z1749 106),(R Z5411 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2726 53),(R Z6690 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3735,(R Z7737 u30 30),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4032 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1070,(R Z4930 u112 112),Z1070,Z1070⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨(R u57 Z2918 57),(R Z7058 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4266 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u56 56),(R Z5108 u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2189,(R Z6160 u47 47),Z2189,Z2189⟩,⟨Z3323,(R Z7300 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u45 Z603 45),(R Z4596 u112 112),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1535,Z5263,Z1535,Z1535⟩,⟨(R (R Z2480 u16 16) u64 64),Z6470,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3550,(R (R Z7480 u16 16) u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4786 u78 78) u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,Z5533,Z1813,Z1813⟩,⟨(R u117 Z2748 117),(R Z6776 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3787,(R Z7790 u64 64),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R (R Z7831 u47 47) u64 64),(R u1 Z7 1)⟩,⟨Z877,(R (R Z4793 u78 78) u90 90),Z877,Z877⟩,⟨Z1818,(R Z5552 u112 112),Z1818,Z1818⟩,⟨Z2753,(R Z6787 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z170 68),Z4054,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1100 u30 30),(R Z4941 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2001 u47 47),(R Z5800 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2927 57),(R Z7074 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4286 u90 90) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1218 120),(R Z5115 u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2215 u47 47),Z6178,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3341,(R Z7317 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u45 Z619 45),Z4616,(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5283,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3583,(R (R (R Z7487 u16 16) u47 47) u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4831 u78 78) u96 96) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1859 68),(R Z5592 u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2789 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4114,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,(R Z4982 u96 96),Z1122,Z1122⟩,⟨Z2023,Z5954,Z2023,Z2023⟩,⟨(R u124 Z3095 124),(R Z7155 u47 47),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1310 u30 30),Z5159,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2247,(R Z6294 u16 16),Z2247,Z2247⟩,⟨Z3388,(R Z7398 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4692,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1593,(R (R Z5340 u90 90) u96 96),Z1593,Z1593⟩,⟨Z2613,(R (R Z6566 u30 30) u64 64),Z2613,Z2613⟩,⟨Z3633,(R Z7615 u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3967,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R Z4857 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u109 109),(R (R Z5636 u96 96) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2847 117),(R (R Z6936 u16 16) u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,Z4167,Z281,Z281⟩,⟨Z1154,Z5023,Z1154,Z1154⟩,⟨(R u120 Z2068 120),(R Z6020 u47 47),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R Z7201 u16 16) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4434 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5206 u90 90),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2348,(R (R Z6340 u16 16) u47 47),Z2348,Z2348⟩,⟨Z3452,(R (R Z7433 u16 16) u64 64),Z3452,Z3452⟩⟩,⟨⟨Z739,(R Z4746 u78 78),Z739,Z739⟩,⟨(R u65 Z1689 65),(R (R Z5383 u90 90) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2693 120),(R Z6642 u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3696,(R Z7693 u30 30),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3999 u78 78) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R Z4903 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,(R Z5691 u112 112),Z1959,Z1959⟩,⟨(R u120 Z2904 120),(R (R Z7000 u30 30) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z330,(R Z4226 u112 112),Z330,Z330⟩,⟨Z1176,Z5064,Z1176,Z1176⟩,⟨(R u106 Z2169 106),(R Z6090 u47 47),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3247,(R Z7287 u47 47),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z577 68),Z4490,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,(R Z5242 u96 96),Z1474,Z1474⟩,⟨Z2447,Z6406,Z2447,Z2447⟩,⟨Z3527,(R Z7461 u16 16),Z3527,Z3527⟩⟩,⟨⟨Z755,(R Z4770 u78 78),Z755,Z755⟩,⟨Z1765,(R (R Z5514 u96 96) u112 112),Z1765,Z1765⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6706 u47 47) u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3756,(R (R Z7753 u30 30) u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7849 u47 47),(R u1 Z12 1)⟩,⟨Z897,(R (R Z4813 u78 78) u96 96),Z897,Z897⟩,⟨(R u4 Z1828 4),(R Z5566 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R Z6803 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4060 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1104,(R Z4950 u90 90),Z1104,Z1104⟩,⟨Z2007,Z5809,Z2007,Z2007⟩,⟨(R u121 Z2940 121),(R (R Z7081 u16 16) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,(R Z4306 u90 90),Z387,Z387⟩,⟨Z1235,(R Z5122 u96 96),Z1235,Z1235⟩,⟨Z2222,Z6206,Z2222,Z2222⟩,⟨Z3355,Z7349,Z3355,Z3355⟩⟩,⟨⟨(R Z646 u78 78),(R Z4652 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1556,(R Z5296 u112 112),Z1556,Z1556⟩,⟨Z2576,(R Z6524 u47 47),Z2576,Z2576⟩,⟨Z3591,(R Z7511 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R (R Z4837 u78 78) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),(R Z5599 u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),(R Z6875 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z248,Z4119,Z248,Z248⟩,⟨Z1126,(R Z4989 u96 96),Z1126,Z1126⟩,⟨Z2027,(R Z5970 u16 16),Z2027,Z2027⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z7171 u47 47) u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z462 u42 42),Z4413,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1368 91),(R Z5173 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z6310 u16 16) u30 30),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3415,(R (R Z7408 u16 16) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z719,Z4730,Z719,Z719⟩,⟨(R u91 Z1597 91),(R (R Z5346 u90 90) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,Z6586,Z2639,Z2639⟩,⟨Z3647,(R Z7657 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3980 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4871 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1929,(R Z5645 u96 96),Z1929,Z1929⟩,⟨(R u120 Z2892 120),(R (R Z6943 u16 16) u47 47),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z303,Z4186,Z303,Z303⟩,⟨Z1158,(R Z5036 u112 112),Z1158,Z1158⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6034,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z3200,(R Z7226 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z532,(R (R Z4444 u96 96) u112 112),Z532,Z532⟩,⟨Z1406,Z5224,Z1406,Z1406⟩,⟨(R u45 Z2356 45),Z6354,(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3465,(R (R Z7443 u16 16) u64 64),Z3465,Z3465⟩⟩,⟨⟨Z743,(R (R Z4752 u78 78) u90 90),Z743,Z743⟩,⟨(R u65 Z1703 65),(R Z5389 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2706 124),(R Z6662 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3725,(R Z7715 u47 47),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4008 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z4915,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,(R Z5718 u112 112),Z1965,Z1965⟩,⟨(R u120 Z2908 120),(R Z7033 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4246,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1180,(R (R Z5075 u90 90) u96 96),Z1180,Z1180⟩,⟨(R u106 Z2177 106),(R Z6100 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3263 u123 123),(R Z7293 u16 16),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u68 Z586 68),Z4510,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,Z5249,Z1479,Z1479⟩,⟨(R (R Z2451 u109 109) u112 112),Z6426,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3534,(R (R Z7467 u16 16) u64 64),Z3534,Z3534⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4775 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R Z6733 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3762,(R Z7764 u30 30),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z914 u90 90),(R (R Z4819 u78 78) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1836 4),Z5572,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6828 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4070 u96 96),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1113,Z4968,Z1113,Z1113⟩,⟨Z2012,(R Z5842 u112 112),Z2012,Z2012⟩,⟨(R u121 Z2944 121),(R Z7118 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4312 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5129,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2230,(R Z6224 u47 47),Z2230,Z2230⟩,⟨Z3373,(R (R Z7359 u30 30) u47 47),Z3373,Z3373⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4668 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1563,Z5306,Z1563,Z1563⟩,⟨Z2582,(R Z6538 u30 30),Z2582,Z2582⟩,⟨Z3596,(R Z7549 u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z4843 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5607 u96 96),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6886 u16 16),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z254,Z4134,Z254,Z254⟩,⟨Z1134,Z4997,Z1134,Z1134⟩,⟨Z2032,Z5986,Z2032,Z2032⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7189 u16 16),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4418,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1375 91),Z5181,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6320 u16 16),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3422,(R Z7414 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R (R Z4735 u78 78) u90 90),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1611,(R Z5354 u90 90),Z1611,Z1611⟩,⟨(R Z2660 u123 123),Z6602,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3675,(R Z7672 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z5658,Z1939,Z1939⟩,⟨(R u120 Z2896 120),(R Z6968 u47 47),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z315,Z4198,Z315,Z315⟩,⟨Z1163,Z5042,Z1163,Z1163⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6050,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3207 u122 122),(R Z7248 u30 30),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z546,(R Z4462 u96 96),Z546,Z546⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5230,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2363,Z6370,Z2363,Z2363⟩,⟨Z3491,(R (R Z7449 u16 16) u30 30),Z3491,Z3491⟩⟩,⟨⟨Z747,(R Z4757 u78 78),Z747,Z747⟩,⟨(R Z1738 u42 42),(R (R Z5402 u90 90) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2721 53),(R Z6678 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3730,(R (R Z7731 u47 47) u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4026 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),Z4923,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,Z5724,Z1971,Z1971⟩,⟨(R u57 Z2914 57),(R Z7052 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4258 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1187,(R Z5086 u90 90),Z1187,Z1187⟩,⟨(R (R u106 Z2186 106) u122 122),Z6142,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (R Z7297 u16 16) u30 30),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4546,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,Z5257,Z1497,Z1497⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),Z6450,(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3545,(R Z7474 u16 16),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4782 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1802,Z5527,Z1802,Z1802⟩,⟨(R u117 Z2744 117),(R Z6764 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,(R Z7775 u64 64),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z4825 u78 78),Z924,Z924⟩,⟨(R u68 Z1851 68),Z5586,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2785 117),(R Z6839 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4098,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1117,Z4977,Z1117,Z1117⟩,⟨Z2018,Z5855,Z2018,Z2018⟩,⟨(R u57 Z2955 57),(R (R Z7134 u30 30) u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4374,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5141 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u123 123),Z6262,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3382,(R Z7389 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z661,Z4674,Z661,Z661⟩,⟨Z1573,(R (R Z5333 u90 90) u112 112),Z1573,Z1573⟩,⟨(R Z2607 u122 122),(R Z6556 u30 30),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3618,(R Z7577 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4850 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z5623 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),(R Z6916 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4142,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1143,(R Z5005 u112 112),Z1143,Z1143⟩,⟨(R u120 Z2059 120),Z6002,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3158,(R Z7193 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z514 u27 27),(R Z4423 u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1384 91),(R Z5194 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u45 Z2318 45) u47 47) u61 61),(R Z6330 u16 16),(R (R (R u45 Z2318 45) u47 47) u61 61),(R (R (R u45 Z2318 45) u47 47) u61 61)⟩,⟨Z3428,(R (R Z7424 u16 16) u30 30),Z3428,Z3428⟩⟩,⟨⟨Z735,(R Z4740 u78 78),Z735,Z735⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5364 u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2669,Z6622,Z2669,Z2669⟩,⟨Z3686,(R Z7682 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3988 u78 78) u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1023,(R Z4892 u78 78),Z1023,Z1023⟩,⟨Z1949,Z5674,Z1949,Z1949⟩,⟨(R u120 Z2900 120),(R Z6981 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z323,Z4206,Z323,Z323⟩,⟨Z1169,Z5056,Z1169,Z1169⟩,⟨(R u106 Z2163 106),Z6074,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7269 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4478,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5236 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6390 u47 47),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3500,(R Z7457 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z751,(R Z4763 u78 78),Z751,Z751⟩,⟨Z1750,(R Z5417 u90 90),Z1750,Z1750⟩,⟨(R u53 Z2728 53),Z6694,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3737,(R (R Z7738 u30 30) u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4044 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1076,Z4932,Z1076,Z1076⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨(R u57 Z2920 57),(R Z7065 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4270 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1209,Z5109,Z1209,Z1209⟩,⟨Z2198,Z6162,Z2198,Z2198⟩,⟨Z3327,(R Z7303 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u45 Z609 45),Z4598,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5266,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2507,Z6474,Z2507,Z2507⟩,⟨Z3563,(R (R Z7482 u16 16) u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4787 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5535 u112 112),Z1814,Z1814⟩,⟨(R u117 Z2749 117),(R Z6781 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3789,(R Z7791 u47 47),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R Z7839 u64 64),(R u1 Z8 1)⟩,⟨Z882,(R (R Z4794 u78 78) u90 90),Z882,Z882⟩,⟨(R u4 Z1822 4),Z5554,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z6789 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4056,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1101 u30 30),(R (R Z4945 u90 90) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2003 u47 47),(R Z5801 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2928 57),(R Z7077 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4288 u90 90) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1221 120),(R Z5118 u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2216,Z6182,Z2216,Z2216⟩,⟨Z3351,(R Z7333 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z620,Z4618,Z620,Z620⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5284,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3585,(R (R Z7488 u16 16) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z948 91),(R (R Z4832 u78 78) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),(R Z5593 u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,Z6848,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z219 65),Z4115,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,(R (R Z4984 u96 96) u112 112),Z1123,Z1123⟩,⟨Z2024,Z5958,Z2024,Z2024⟩,⟨(R u124 Z3096 124),(R Z7164 u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z436,Z4398,Z436,Z436⟩,⟨(R Z1311 u30 30),Z5163,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2249,(R Z6298 u16 16),Z2249,Z2249⟩,⟨Z3390,(R (R Z7401 u16 16) u30 30),Z3390,Z3390⟩⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨Z1594,(R (R Z5341 u90 90) u96 96),Z1594,Z1594⟩,⟨Z2623,(R (R Z6568 u30 30) u64 64),Z2623,Z2623⟩,⟨Z3639,(R Z7648 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3974 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z4858 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R (R Z5637 u96 96) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2848 117),(R Z6937 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z291,Z4168,Z291,Z291⟩,⟨Z1155,Z5024,Z1155,Z1155⟩,⟨(R u120 Z2072 120),Z6022,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z7212 u47 47),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4435 u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5207 u90 90),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u45 Z2350 45),(R Z6342 u16 16),(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨Z3456,(R Z7439 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z740,(R Z4749 u78 78),Z740,Z740⟩,⟨(R u65 Z1692 65),(R Z5384 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),(R Z6644 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3719,(R (R Z7694 u30 30) u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4000 u78 78) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z4907,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1961,(R Z5692 u112 112),Z1961,Z1961⟩,⟨(R u120 Z2905 120),(R Z7006 u47 47),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z332,(R Z4228 u112 112),Z332,Z332⟩,⟨Z1177,(R Z5066 u112 112),Z1177,Z1177⟩,⟨(R u106 Z2171 106),(R Z6092 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3258 u123 123),(R Z7289 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u68 Z580 68),Z4491,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1475,(R Z5245 u96 96),Z1475,Z1475⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6410 u30 30),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3530,(R Z7462 u16 16),Z3530,Z3530⟩⟩,⟨⟨Z756,(R (R Z4771 u78 78) u96 96),Z756,Z756⟩,⟨Z1773,(R Z5516 u96 96),Z1773,Z1773⟩,⟨(R u117 Z2737 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3758,(R (R Z7758 u30 30) u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R (R Z7850 u47 47) u64 64),(R u1 Z13 1)⟩,⟨Z903,(R Z4814 u78 78),Z903,Z903⟩,⟨(R u4 Z1831 4),(R Z5567 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),(R Z6805 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4066,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1105,(R Z4951 u90 90),Z1105,Z1105⟩,⟨Z2008,Z5810,Z2008,Z2008⟩,⟨(R u121 Z2941 121),(R Z7108 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5125 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6210,Z2224,Z2224⟩,⟨Z3357,(R Z7350 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4654 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1557,(R Z5297 u112 112),Z1557,Z1557⟩,⟨Z2579,(R Z6530 u64 64),Z2579,Z2579⟩,⟨Z3593,(R (R Z7528 u30 30) u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R Z4838 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R (R Z5601 u96 96) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2820 53),(R Z6878 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z249,Z4120,Z249,Z249⟩,⟨Z1127,(R Z4990 u96 96),Z1127,Z1127⟩,⟨Z2028,Z5974,Z2028,Z2028⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z7172 u64 64),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z464 u42 42),Z4414,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1370 91),(R Z5176 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z6312 u16 16) u30 30),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3417,(R Z7409 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z722,Z4732,Z722,Z722⟩,⟨(R u91 Z1598 91),(R (R Z5347 u90 90) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2645,(R Z6590 u47 47),Z2645,Z2645⟩,⟨Z3649,(R Z7659 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3981 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4874 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,(R Z5646 u96 96),Z1931,Z1931⟩,⟨(R u120 Z2893 120),(R Z6944 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z304,Z4188,Z304,Z304⟩,⟨Z1160,(R Z5037 u112 112),Z1160,Z1160⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6038,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z3204,(R Z7235 u47 47),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z535 91),(R Z4446 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1415 u27 27),Z5226,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u45 Z2357 45),Z6358,(R u45 Z2357 45),(R u45 Z2357 45)⟩,⟨Z3467,(R (R Z7444 u16 16) u30 30),Z3467,Z3467⟩⟩,⟨⟨Z744,(R Z4754 u78 78),Z744,Z744⟩,⟨Z1706,(R (R Z5397 u90 90) u112 112),Z1706,Z1706⟩,⟨(R u124 Z2707 124),(R Z6664 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3726,(R Z7717 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4014 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1059 117),Z4916,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z5719,Z1966,Z1966⟩,⟨(R u120 Z2909 120),(R (R Z7035 u47 47) u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4248,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,(R Z5079 u90 90),Z1181,Z1181⟩,⟨(R u106 Z2180 106),(R Z6110 u16 16),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 Z3291 124),(R Z7294 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4512,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1484,(R Z5251 u112 112),Z1484,Z1484⟩,⟨(R Z2453 u109 109),Z6430,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3536,(R Z7468 u16 16),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4777 u78 78) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1789,Z5523,Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z6737,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3763,(R (R Z7765 u30 30) u64 64),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z4820 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1837 4),Z5576,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6829 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4072 u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1114,(R Z4972 u112 112),Z1114,Z1114⟩,⟨Z2013,(R Z5845 u112 112),Z2013,Z2013⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7124,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4370 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5131 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2233,Z6226,Z2233,Z2233⟩,⟨Z3375,(R (R Z7361 u30 30) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u109 109),(R Z4670 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1567,Z5312,Z1567,Z1567⟩,⟨Z2585,(R Z6542 u30 30),Z2585,Z2585⟩,⟨Z3613,(R Z7558 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u4 Z976 4),(R Z4844 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1881 53),(R (R Z5618 u96 96) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6898 u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z264,(R Z4138 u96 96),Z264,Z264⟩,⟨Z1135,Z5000,Z1135,Z1135⟩,⟨Z2052,(R Z5990 u30 30),Z2052,Z2052⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7190 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z493,Z4419,Z493,Z493⟩,⟨(R u91 Z1378 91),Z5182,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6322 u16 16),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3424,(R (R Z7420 u16 16) u47 47),Z3424,Z3424⟩⟩,⟨⟨Z732,(R Z4737 u78 78),Z732,Z732⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z5356 u90 90) u112 112),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R Z2661 u123 123),Z6606,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3679,(R Z7677 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3985 u78 78) u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1940,Z5661,Z1940,Z1940⟩,⟨(R u120 Z2897 120),(R Z6970 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z316,(R Z4202 u96 96),Z316,Z316⟩,⟨Z1164,Z5045,Z1164,Z1164⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6054,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3209 u122 122),(R Z7253 u30 30),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4466 u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5233,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2364,Z6374,Z2364,Z2364⟩,⟨Z3493,(R (R (R Z7450 u16 16) u30 30) u47 47),Z3493,Z3493⟩⟩,⟨⟨Z748,(R Z4759 u78 78),Z748,Z748⟩,⟨(R u106 Z1743 106),(R Z5407 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2724 53),(R Z6680 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3732,(R Z7733 u30 30),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4028 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z4924 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z5736 u112 112),Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z7053 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4262 u90 90) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1203,(R Z5087 u90 90),Z1203,Z1203⟩,⟨(R (R u106 Z2187 106) u122 122),Z6146,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3317,(R Z7298 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z599,Z4550,Z599,Z599⟩,⟨Z1498,Z5259,Z1498,Z1498⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),Z6462,(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3546,(R (R Z7476 u16 16) u47 47),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R Z4783 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,Z5530,Z1803,Z1803⟩,⟨(R u117 Z2745 117),Z6768,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3784,(R Z7779 u47 47),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),(R (R Z4826 u78 78) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),(R Z5587 u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2786 117),(R Z6842 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4102,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,Z4978,Z1118,Z1118⟩,⟨Z2020,Z5856,Z2020,Z2020⟩,⟨(R u57 Z3010 57),(R (R Z7136 u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4387,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,Z5142,Z1296,Z1296⟩,⟨(R Z2240 u123 123),Z6270,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3384,(R Z7392 u47 47),Z3384,Z3384⟩⟩,⟨⟨Z670,Z4676,Z670,Z670⟩,⟨(R u91 Z1590 91),(R Z5335 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2608 u122 122),(R (R Z6558 u30 30) u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3619,(R (R Z7596 u30 30) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4852 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z5624 u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R Z6917 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z277,Z4143,Z277,Z277⟩,⟨Z1146,Z5010,Z1146,Z1146⟩,⟨Z2060,Z6006,Z2060,Z2060⟩,⟨Z3175,(R Z7195 u16 16),Z3175,Z3175⟩⟩,⟨⟨Z515,(R Z4424 u96 96),Z515,Z515⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5195 u90 90) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R (R u45 Z2319 45) u47 47) u61 61),(R Z6332 u16 16),(R (R (R u45 Z2319 45) u47 47) u61 61),(R (R (R u45 Z2319 45) u47 47) u61 61)⟩,⟨Z3430,(R Z7428 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z736,(R Z4742 u78 78),Z736,Z736⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),(R Z5368 u90 90),(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨Z2670,(R Z6626 u64 64),Z2670,Z2670⟩,⟨Z3689,(R Z7684 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3994 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R Z4893 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,Z5675,Z1952,Z1952⟩,⟨(R u120 Z2901 120),(R Z6989 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z327,Z4210,Z327,Z327⟩,⟨Z1172,Z5059,Z1172,Z1172⟩,⟨(R u106 Z2164 106),Z6078,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7271 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4480,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5238 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2444,Z6394,Z2444,Z2444⟩,⟨Z3501,(R (R Z7458 u16 16) u47 47),Z3501,Z3501⟩⟩,⟨⟨Z752,(R Z4766 u78 78),Z752,Z752⟩,⟨(R u106 Z1752 106),(R Z5509 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2729 53),(R Z6698 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3738,(R Z7739 u30 30),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4046 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,Z4935,Z1088,Z1088⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R Z7071 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4272 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1211,Z5110,Z1211,Z1211⟩,⟨(R Z2210 u47 47),(R Z6166 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3331,(R (R Z7304 u16 16) u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u45 Z612 45),Z4602,(R u45 Z612 45),(R u45 Z612 45)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5267,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6482 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,(R (R Z7483 u16 16) u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4788 u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R u117 Z2750 117),(R (R Z6783 u16 16) u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3791,(R (R Z7795 u47 47) u64 64),Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R (R Z7841 u47 47) u64 64),(R u1 Z9 1)⟩,⟨Z885,(R (R Z4797 u78 78) u90 90),Z885,Z885⟩,⟨(R u4 Z1825 4),Z5557,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R (R Z6790 u16 16) u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4058 u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1102 u30 30),(R Z4946 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2004,Z5802,Z2004,Z2004⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7078 u16 16),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4290 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 Z1224 120),(R (R Z5120 u96 96) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2219,Z6186,Z2219,Z2219⟩,⟨Z3352,(R Z7342 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z637,Z4620,Z637,Z637⟩,⟨Z1553,(R Z5292 u112 112),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3586,(R Z7500 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z952 91),(R (R Z4833 u78 78) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1862 68),(R Z5596 u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),Z6852,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z4116,Z225,Z225⟩,⟨Z1124,(R Z4985 u96 96),Z1124,Z1124⟩,⟨Z2025,Z5962,Z2025,Z2025⟩,⟨(R u124 Z3097 124),(R Z7167 u47 47),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z440,Z4402,Z440,Z440⟩,⟨(R Z1313 u30 30),Z5164,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2264 u42 42),(R Z6302 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3412,(R Z7403 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z716,Z4704,Z716,Z716⟩,⟨Z1595,(R (R Z5343 u90 90) u96 96),Z1595,Z1595⟩,⟨Z2634,Z6570,Z2634,Z2634⟩,⟨Z3641,(R (R Z7649 u30 30) u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3976 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4869 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1925,(R Z5638 u96 96),Z1925,Z1925⟩,⟨(R u120 Z2890 120),(R Z6939 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z301,Z4170,Z301,Z301⟩,⟨Z1156,Z5027,Z1156,Z1156⟩,⟨(R Z2078 u112 112),(R Z6026 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3183 u30 30) u61 61),(R Z7214 u64 64),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4436 u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1394,(R Z5222 u96 96),Z1394,Z1394⟩,⟨(R u45 Z2351 45),(R (R Z6346 u16 16) u64 64),(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨Z3458,(R Z7440 u16 16),Z3458,Z3458⟩⟩,⟨⟨Z741,(R Z4750 u78 78),Z741,Z741⟩,⟨(R u65 Z1698 65),(R Z5385 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6646,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3721,(R (R Z7696 u30 30) u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4002 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),Z4912,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z5697,Z1963,Z1963⟩,⟨(R u120 Z2906 120),(R Z7021 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z333,Z4230,Z333,Z333⟩,⟨Z1178,Z5067,Z1178,Z1178⟩,⟨(R u106 Z2173 106),Z6094,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3259 u123 123),(R Z7290 u47 47),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u68 Z581 68),Z4494,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R Z5246 u96 96),Z1476,Z1476⟩,⟨(R (R Z2449 u109 109) u112 112),Z6418,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3531,(R Z7463 u16 16),Z3531,Z3531⟩⟩,⟨⟨Z757,(R Z4772 u78 78),Z757,Z757⟩,⟨Z1782,(R Z5519 u96 96),Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R Z6716 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3759,(R (R Z7762 u30 30) u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z911 u90 90),(R Z4815 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),(R Z5570 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),(R Z6819 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4067,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1108,(R Z4966 u96 96),Z1108,Z1108⟩,⟨Z2009,Z5816,Z2009,Z2009⟩,⟨(R u121 Z2942 121),(R Z7115 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4310 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R Z5126 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2226,Z6218,Z2226,Z2226⟩,⟨Z3359,(R Z7353 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4656 u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1561,Z5302,Z1561,Z1561⟩,⟨Z2580,(R Z6534 u30 30),Z2580,Z2580⟩,⟨Z3594,(R (R Z7530 u30 30) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z4840 u78 78),Z966,Z966⟩,⟨(R u53 Z1874 53),(R Z5603 u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R Z6880 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z250,Z4122,Z250,Z250⟩,⟨Z1128,Z4993,Z1128,Z1128⟩,⟨Z2029,Z5978,Z2029,Z2029⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7173 u16 16),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z466 u42 42),Z4415,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1372 91),(R Z5177 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u124 Z2276 124),(R Z6314 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3418,(R (R Z7410 u16 16) u64 64),Z3418,Z3418⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4733 u78 78),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1599,(R (R Z5350 u90 90) u96 96),Z1599,Z1599⟩,⟨Z2649,(R Z6592 u47 47),Z2649,Z2649⟩,⟨Z3651,(R Z7666 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4875 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1933,(R Z5652 u96 96),Z1933,Z1933⟩,⟨(R u120 Z2894 120),(R (R Z6945 u16 16) u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z306,(R Z4190 u90 90),Z306,Z306⟩,⟨Z1161,(R Z5040 u112 112),Z1161,Z1161⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z6042 u16 16),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R Z3205 u122 122),(R Z7237 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4450 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5228 u112 112),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u45 Z2358 45),(R Z6362 u30 30),(R u45 Z2358 45),(R u45 Z2358 45)⟩,⟨Z3488,(R (R Z7447 u16 16) u30 30),Z3488,Z3488⟩⟩,⟨⟨Z745,(R (R Z4755 u78 78) u96 96),Z745,Z745⟩,⟨Z1712,(R (R Z5398 u90 90) u112 112),Z1712,Z1712⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6666,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,⟨Z3727,(R Z7724 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4022 u78 78) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),Z4919,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,Z5720,Z1968,Z1968⟩,⟨(R u120 Z2910 120),(R Z7038 u16 16),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4250,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,(R (R Z5081 u90 90) u112 112),Z1182,Z1182⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6130 u30 30),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u120 Z3292 120),(R Z7295 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u68 Z589 68),Z4520,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z5253,Z1495,Z1495⟩,⟨Z2465,(R Z6440 u47 47),Z2465,Z2465⟩,⟨Z3538,(R (R Z7471 u16 16) u47 47),Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4778 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1796,(R Z5525 u112 112),Z1796,Z1796⟩,⟨(R u117 Z2742 117),(R Z6745 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3775,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z916 u90 90),(R Z4821 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1838 4),Z5579,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6835,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),Z4087,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1115,Z4973,Z1115,Z1115⟩,⟨Z2014,(R Z5846 u112 112),Z2014,Z2014⟩,⟨(R u57 Z2951 57),(R Z7128 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4371 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5132,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2236 u123 123),(R Z6230 u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3376,(R Z7367 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z657,(R Z4671 u112 112),Z657,Z657⟩,⟨Z1568,(R (R Z5327 u90 90) u96 96),Z1568,Z1568⟩,⟨Z2599,(R Z6546 u30 30),Z2599,Z2599⟩,⟨Z3614,(R (R Z7565 u47 47) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4847 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5619 u96 96),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6902 u16 16),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z270,(R Z4139 u96 96),Z270,Z270⟩,⟨Z1137,Z5001,Z1137,Z1137⟩,⟨(R Z2053 u56 56),Z5994,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7191 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z500,Z4420,Z500,Z500⟩,⟨(R u91 Z1379 91),Z5186,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u45 Z2313 45),(R Z6326 u16 16),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3425,(R Z7421 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z733,(R (R Z4738 u78 78) u96 96),Z733,Z733⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z5361 u90 90),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R Z2665 u123 123),Z6610,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3680,(R Z7679 u47 47),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3986 u78 78) u90 90),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,Z5662,Z1945,Z1945⟩,⟨(R u120 Z2898 120),Z6976,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z317,(R Z4203 u96 96),Z317,Z317⟩,⟨Z1165,Z5046,Z1165,Z1165⟩,⟨(R u121 Z2123 121),(R Z6062 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,(R (R Z7254 u30 30) u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z554 4),(R Z4467 u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5234,Z1447,Z1447⟩,⟨Z2368,Z6378,Z2368,Z2368⟩,⟨Z3495,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z749,(R (R Z4761 u78 78) u112 112),Z749,Z749⟩,⟨(R u106 Z1746 106),(R Z5410 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2725 53),Z6682,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3733,(R Z7736 u30 30),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4030 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4928,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z5737 u112 112),Z1974,Z1974⟩,⟨(R u57 Z2917 57),Z7057,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4264 u90 90) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),Z5106,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6158 u47 47),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3319,(R Z7299 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z602,Z4552,Z602,Z602⟩,⟨Z1499,(R Z5261 u112 112),Z1499,Z1499⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z6466,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3547,(R (R Z7478 u16 16) u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4785 u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5531,Z1808,Z1808⟩,⟨(R u117 Z2747 117),(R Z6769 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3786,(R Z7788 u47 47),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z4827 u78 78) u96 96),Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z5589 u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),(R Z6844 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4103,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,(R Z4979 u96 96),Z1119,Z1119⟩,⟨Z2021,Z5862,Z2021,Z2021⟩,⟨(R u57 Z3011 57),Z7137,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4388,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,Z5147,Z1302,Z1302⟩,⟨(R Z2241 u123 123),(R Z6284 u47 47),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3385,(R Z7394 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4686,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u91 Z1591 91),(R Z5338 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2610 u122 122),(R (R Z6560 u30 30) u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3620,(R Z7602 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z4853 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R (R Z5632 u96 96) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),(R Z6933 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4154,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1151,Z5011,Z1151,Z1151⟩,⟨(R u120 Z2062 120),Z6010,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7199 u16 16) u47 47),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4426 u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5199 u90 90),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z6334 u16 16),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨Z3446,(R Z7430 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z737,(R (R Z4744 u78 78) u112 112),Z737,Z737⟩,⟨Z1659,(R Z5371 u90 90),Z1659,Z1659⟩,⟨(R (R Z2691 u56 56) u60 60),Z6630,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3691,(R (R Z7686 u47 47) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3996 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u53 Z1032 53),(R Z4896 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨(R u120 Z2902 120),(R Z6997 u30 30),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z328,Z4218,Z328,Z328⟩,⟨Z1174,(R Z5060 u96 96),Z1174,Z1174⟩,⟨(R u106 Z2166 106),Z6082,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7275 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4486 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5240 u96 96) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2445,(R Z6398 u64 64),Z2445,Z2445⟩,⟨Z3503,(R Z7459 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z753,(R Z4767 u78 78),Z753,Z753⟩,⟨(R u106 Z1755 106),(R Z5510 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2731 53),(R Z6704 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3739,(R (R Z7740 u30 30) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4047 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1097 u30 30),Z4936,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1984,(R Z5796 u112 112),Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R (R Z7072 u16 16) u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4278 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1212 120),Z5113,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2212 u47 47),(R Z6174 u16 16),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3337,(R Z7305 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u45 Z615 45),Z4604,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5278 u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6484 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,(R (R Z7485 u16 16) u64 64),Z3568,Z3568⟩⟩,⟨⟨Z859,(R (R Z4790 u78 78) u90 90),Z859,Z859⟩,⟨Z1816,Z5540,Z1816,Z1816⟩,⟨(R u117 Z2751 117),(R Z6784 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3793,(R Z7796 u64 64),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34244 ok34244)
