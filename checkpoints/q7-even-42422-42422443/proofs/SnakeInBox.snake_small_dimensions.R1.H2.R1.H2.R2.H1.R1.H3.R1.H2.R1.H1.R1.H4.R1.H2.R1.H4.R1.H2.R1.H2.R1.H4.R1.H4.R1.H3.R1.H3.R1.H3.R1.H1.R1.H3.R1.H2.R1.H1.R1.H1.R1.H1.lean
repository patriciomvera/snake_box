import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s40306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 7674701295563557027852) (lf 90117)) (node (lf 123156108083344) (lf 13690830853) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 117659287601196) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859683) (lf 124807724097604) (lf 1859683) (lf 1859683))) (node (node (lf 1253521) (lf 3490139) (lf 6125039689778361270292) (lf 1253521)) (node (lf 1400875) (lf 8926216276) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 1116991671688265780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194605) (lf 1130511268542185492) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 98965106622492) (lf 6493974574551758274586) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 1035922479140667420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448523) (lf 1080966172667232314) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 1130511269615927332) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 94567060422700) (lf 7969876233336327274528) (lf 10805780631)) (node (lf 105015777091763) (lf 1135043453861691420) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 136355548954736) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 1130517868967493702) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597573) (lf 3326265) (lf 7010438366023221690382) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 15033475168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 8264961095818015064110) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608413863) (lf 1130511268005314572) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3211625) (lf 7231916391796985692180) (lf 11476787339)) (node (lf 33538124849165) (lf 1080981567373705302) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 12214550582) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 1022421579084578838) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 117656804573212) (lf 6936804518712649908250) (lf 10134659219)) (node (lf 1080961228892078224) (lf 837769590141796380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553310987325458780586000) (lf 13825114190) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16711876792) (lf 1022435873809694758) (lf 16711876792) (lf 16711876792))) (node (node (lf 10403070090) (lf 1008901983103090734) (lf 6789194543922755797030) (lf 10403070090)) (node (lf 11511025036863824265240) (lf 12482723870) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043081) (lf 8486466157483194499150) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3293511) (lf 6051252710184853962766) (lf 565253)) (node (lf 88859811120685952419553286) (lf 17046683653) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624729795) (lf 1008901980485746734) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404873) (lf 1022408384407977998) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774698310208405636) (lf 3252619) (lf 6493947550754970746902) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 123154228609120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214411) (lf 9298122883533751631926) (lf 13893214411) (lf 13893214411)) (node (lf 958563) (lf 1022421579353014298) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 98965106622494) (lf 6493992592248802672672) (lf 83418980840614172431630340)) (node (lf 6863008549520194945170) (lf 15033171996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353737) (lf 16643981396) (lf 132506252353737) (lf 132506252353737)) (node (lf 2089087) (lf 1022425979412856888) (lf 2089087) (lf 2089087))) (node (node (lf 10478020867438799962124) (lf 1080962875541815348) (lf 8560226106682844512324) (lf 10478020867438799962124)) (node (lf 1531963) (lf 16912449566) (lf 1531963) (lf 1531963)) (node (lf 16913268940) (lf 1117024657037197396) (lf 16913268940) (lf 16913268940)) (node (lf 3408159) (lf 6125012663782550487052) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204817) (lf 3473749) (lf 5682272796012252938260) (lf 204817)) (node (lf 3288670245) (lf 1117004866700378188) (lf 3288670245) (lf 3288670245)) (node (lf 918844288368394372) (lf 12080414772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007727) (lf 1044959917650018318) (lf 1007727) (lf 1007727))) (node (node (lf 927820697673220230) (lf 3539327) (lf 7674566193072293806102) (lf 927820697673220230)) (node (lf 105015240155303) (lf 1144050653854679160) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432139) (lf 136351925076026) (lf 14027432139) (lf 14027432139)) (node (lf 137454121795762) (lf 1022424878290599968) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 963853893275631750) (lf 138547391594526) (lf 8560081971703559094304) (lf 963853893275631750)) (node (lf 101716973625493) (lf 6711574556) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 17046683738) (lf 48933972369429) (lf 48933972369429)) (node (lf 1729451534465302640) (lf 1130531062436134972) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 1318945) (lf 1144014369836744758) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 131948912345118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 1117019159478976612) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7674566187574735667212) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 90119) (lf 3424565) (lf 8560262104693537964044) (lf 90119)) (node (lf 11476983971) (lf 13825531982) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 126455380754476) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 1022398488668962828) (lf 1859779) (lf 1859779))) (node (node (lf 1646745) (lf 3490145) (lf 7010483405318030360596) (lf 1646745)) (node (lf 11745468587) (lf 8926298196) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501005) (lf 1022435872601735188) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 102263507337244) (lf 7231844337501482516506) (lf 11879456909)) (node (lf 97318524526761) (lf 1080959575597105180) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 9298239979323086733370) (lf 14027448463) (lf 14027448463)) (node (lf 7986667575) (lf 1044959919126413348) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 1116987274514333740) (lf 8560226086891635212320) (lf 12416393365)) (node (lf 105015777091735) (lf 810743593928343582) (lf 105015777091735) (lf 105015777091735)) (node (lf 972895731106496662) (lf 139654620758136) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178765) (lf 1022435876628267088) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3473723) (lf 7969669057857863204878) (lf 1597575)) (node (lf 774711505958748292) (lf 1089636) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551866551) (lf 113261375242286) (lf 140200551866551) (lf 140200551866551)) (node (lf 1908841) (lf 1130517865075179532) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3441003) (lf 6936804515414115024916) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 123154362794074) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 131953610063926) (lf 14027399365) (lf 14027399365)) (node (lf 7584194609) (lf 1022431474689376278) (lf 7584194609) (lf 7584194609))) (node (node (lf 10403111059) (lf 123151744991239) (lf 7010609509406131847194) (lf 10403111059)) (node (lf 3959873587) (lf 1116992771199516700) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 13825245262) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056315) (lf 1022420481317765168) (lf 2056315) (lf 2056315))) (node (node (lf 102264984453258) (lf 1135002772669693998) (lf 7969822193439333613606) (lf 102264984453258)) (node (lf 101717107974313) (lf 102261292744734) (lf 101717107974313) (lf 101717107974313)) (node (lf 1117015867454570696) (lf 1035945568885194836) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326229) (lf 6936642381429482881036) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3457357) (lf 6936696425724523053070) (lf 1613957)) (node (lf 127005875298467) (lf 927853682350473292) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 100067638165556) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 1022418280012775438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3375485) (lf 7231817313704694988822) (lf 1171471)) (node (lf 1433647) (lf 126452763508836) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 1116992771199893558) (lf 13893197963) (lf 13893197963)) (node (lf 974931) (lf 1022431474957811738) (lf 974931) (lf 974931))) (node (node (lf 83572884127876) (lf 1089566) (lf 7305649331493499338784) (lf 83572884127876)) (node (lf 33538930286613) (lf 16643981340) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855378520966094717072) (lf 123159664394326) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114808510) (lf 972878681226281016) (lf 17114808510) (lf 17114808510))) (node (node (lf 34636831121435) (lf 12214902838) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124558541550665754) (lf 117653516222494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2064588) (lf 1035945568885309526) (lf 2064588) (lf 2064588)) (node (lf 3211553) (lf 7010456379322219577356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598041) (lf 3473751) (lf 5903651739295679725588) (lf 598041)) (node (lf 7046832169) (lf 1144026464598868044) (lf 7046832169) (lf 7046832169)) (node (lf 1630279) (lf 138550545711156) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 1130488178797658132) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3309953) (lf 7305658333195195957270) (lf 1187857)) (node (lf 105015105904783) (lf 100059182252060) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432133) (lf 918836584605384762) (lf 14027432133) (lf 14027432133)) (node (lf 8121131061) (lf 1130517866417356832) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 810742499852582956) (lf 7674674284960909033504) (lf 1253401)) (node (lf 828761849185206420) (lf 1035945568885194780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12544308434414017740820) (lf 136354475212896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162371) (lf 1022435875420307518) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777241) (lf 12483354682) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548349) (lf 1135039055815114782) (lf 1548349) (lf 1548349)) (node (lf 6510223393) (lf 1144046255204073572) (lf 6510223393) (lf 6510223393)) (node (lf 3440941) (lf 6936714439023520940044) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 6493920524759159963662) (lf 548875)) (node (lf 55528357404707) (lf 1106004) (lf 55528357404707) (lf 55528357404707)) (node (lf 1564735) (lf 139649520484396) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1022407284762116108) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1006739467) (lf 3457381) (lf 8560009907512451268628) (lf 1006739467)) (node (lf 11745452195) (lf 136348368306260) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 7896044233139708969014) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 1022405086409916438) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 1105948) (lf 8560009910810986151962) (lf 14027202705)) (node (lf 132503030849681) (lf 918833285130780700) (lf 132503030849681) (lf 132503030849681)) (node (lf 936862535504150670) (lf 13690945612) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131097) (lf 1130506871703568422) (lf 8121131097) (lf 8121131097))) (node (node (lf 14564139161) (lf 11678031918) (lf 7010510435711887654948) (lf 14564139161)) (node (lf 855785096552530086) (lf 837768490630152222) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526963769431) (lf 1117004865827717196) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 5682236762817187397644) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3547567) (lf 6789095451536813932558) (lf 1335443)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 1144019321196298414) (lf 123156980039726) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66528037642343) (lf 1022398488803180558) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217805837) (lf 3285391) (lf 8560136008302017871892) (lf 42334217805837)) (node (lf 103915460059301) (lf 126452897726554) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638077641) (lf 9371864823832450269238) (lf 15638077641) (lf 15638077641)) (node (lf 7583965233) (lf 1022405086678351898) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161240211) (lf 126452897726492) (lf 8560136011600552755226) (lf 14161240211)) (node (lf 12550840499) (lf 1008908577555300380) (lf 12550840499) (lf 12550840499)) (node (lf 114912858316945) (lf 138552290541646) (lf 114912858316945) (lf 114912858316945)) (node (lf 1007675) (lf 1022431476434206768) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 12080701492) (lf 8560118009296671146032) (lf 15944730714125)) (node (lf 136901614297241) (lf 688158) (lf 136901614297241) (lf 136901614297241)) (node (lf 9150593986187843141784) (lf 1144031961552699476) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3277079) (lf 7969660049559096819724) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3490127) (lf 7674566188674247294990) (lf 581639)) (node (lf 8486322021408760414342) (lf 963882479369502796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 102266661453876) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129196200) (lf 1022421578547707918) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81604190059559036492267526) (lf 3473789) (lf 8559982887014198624278) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 139646903238756) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 113262180548666) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 1022407286104293408) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 9060384798) (lf 7010510433512864399392) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 1008918473160097820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 8523817073) (lf 1022424880169648188) (lf 8523817073) (lf 8523817073))) (node (node (lf 17044242358287) (lf 100064618512438) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559987) (lf 136347495596062) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114603727) (lf 1135030259721961562) (lf 17114603727) (lf 17114603727)) (node (lf 3326241) (lf 8559982881516640485388) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187975) (lf 3227993) (lf 6936669407425293664276) (lf 1187975)) (node (lf 12416524455) (lf 113258623877198) (lf 12416524455) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 98962086985780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 792714904921833492) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 8925724700) (lf 7969786155846221561878) (lf 5435957263)) (node (lf 855780697969082510) (lf 131948911771676) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 936861435992506508) (lf 1008908577555513402) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852564565) (lf 1022408385884373028) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 11543085061) (lf 7969840204539308245024) (lf 5972893719)) (node (lf 34638441930791) (lf 1135030259721961500) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 16107044964) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 1130512371275055172) (lf 3293443) (lf 3293443))) (node (node (lf 10625756950164884652056) (lf 102263507550266) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 98967589650476) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843361) (lf 9298240003512342544486) (lf 1843361) (lf 1843361)) (node (lf 3408175) (lf 6936768482219049484300) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 5682272792713718054926) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 1089626) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576082975) (lf 6715425586424339398702) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273252903) (lf 1022418279878557708) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 3408231) (lf 7231862348601457147924) (lf 10403029131)) (node (lf 12550758539) (lf 139647037456468) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 112162400469046) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 1022413882503069718) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 8926167068) (lf 7010555466210603302938) (lf 1812111379)) (node (lf 1080961229026328744) (lf 1035926877187244060) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750412361) (lf 131955086458956) (lf 53331750412361) (lf 53331750412361)) (node (lf 66527500640313) (lf 1022425978204897318) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50029725442067) (lf 95666437783598) (lf 8560081973902582349860) (lf 50029725442067)) (node (lf 855784546461073558) (lf 12214255646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103972048106303450790821912) (lf 963883575726997582) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244303) (lf 7674485122781442850828) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3162439) (lf 7305604285601620901902) (lf 1089541)) (node (lf 56628540203047) (lf 16644104312) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 136351119769646) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 1130488178395004942) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136398098436) (lf 3424627) (lf 8560172037099036901396) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 138547391594586) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107537483) (lf 1035927976699134006) (lf 6107537483) (lf 6107537483)) (node (lf 132506722107568) (lf 792718203456716826) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 46731190542357) (lf 139646903238684) (lf 7969930273233320935450) (lf 46731190542357)) (node (lf 12282388643) (lf 13825064988) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579145) (lf 15033172052) (lf 132505178579145) (lf 132505178579145)) (node (lf 2072701) (lf 1130506872911527992) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477269) (lf 963869285229969460) (lf 7674701319752812838968) (lf 33537319477269)) (node (lf 1116994424628740264) (lf 819230) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1558312547386998810) (lf 131948912345172) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3440925) (lf 6124994649384040972300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3260753) (lf 7010555459613533536270) (lf 1630343)) (node (lf 2751782949) (lf 112159112331340) (lf 2751782949) (lf 2751782949)) (node (lf 97926090784102505085681668) (lf 12080283700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893027) (lf 1022431474152505358) (lf 893027) (lf 893027))) (node (node (lf 96216999387275) (lf 3408255) (lf 6936696430122569564182) (lf 96216999387275)) (node (lf 91277957943850287122137102) (lf 1135033558861054054) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12248998395249496195084) (lf 123157785346106) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056371) (lf 1022420480244023328) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546404981246148614) (lf 123154362794014) (lf 7231916398394055458848) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 1080977167783411740) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586579) (lf 15435874394) (lf 6107586579) (lf 6107586579)) (node (lf 8389599329) (lf 1130517868296405052) (lf 8389599329) (lf 8389599329))) (node (node (lf 10551816850933027127318) (lf 100064618643510) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 103916399648923) (lf 123151745499166) (lf 103916399648923) (lf 103916399648923)) (node (lf 17047486678) (lf 9150666047623862812768) (lf 17047486678) (lf 17047486678)) (node (lf 3260709) (lf 6789122472035066576908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3359067) (lf 7674539170375017906196) (lf 1187973)) (node (lf 15637749925) (lf 1135020364855738446) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 9150548929844295155764) (lf 118211393167559) (lf 118211393167559)) (node (lf 137454121730218) (lf 1022420479438716948) (lf 137454121730218) (lf 137454121730218))) (node (node (lf 3288604689) (lf 95666571690012) (lf 7969849206241004863510) (lf 3288604689)) (node (lf 62125695688749) (lf 94563637493788) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920481182758551622) (lf 9150548933142830039098) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121147495) (lf 1130506871569350692) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475609) (lf 94566926155820) (lf 7674701306558673305632) (lf 3825475609)) (node (lf 30239992635415) (lf 1080990361923141660) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 131956831289446) (lf 14564384979) (lf 14564384979)) (node (lf 3514795) (lf 1130522266879852612) (lf 3514795) (lf 3514795))) (node (node (lf 123156108083344) (lf 1116994971229945914) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570810925) (lf 8264979109117012951084) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101272273) (lf 9372063014101892137072) (lf 15101272273) (lf 15101272273)) (node (lf 3178801) (lf 8560081960708442816524) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 7969849200743446724620) (lf 155653)) (node (lf 2617548835) (lf 13691297868) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 11543461932) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 124807858315334) (lf 827491) (lf 827491))) (node (node (lf 1384593) (lf 3539291) (lf 6493974571253223391252) (lf 1384593)) (node (lf 3154485291) (lf 9060434004) (lf 3154485291) (lf 3154485291)) (node (lf 8486430125394151096454) (lf 8855473082258443518004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501029) (lf 1022425976996937748) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 100064484048924) (lf 6789122479731647971354) (lf 11879456911)) (node (lf 11216124826914795126800) (lf 1080958476085461020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912858300559) (lf 1135009369000984634) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800631) (lf 1022425978070679588) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 1008900883457245228) (lf 7674737335355692335136) (lf 12416393367)) (node (lf 101717107957927) (lf 11543085086) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 138554572243056) (lf 14430134471) (lf 14430134471)) (node (lf 3260681) (lf 1022435875957178438) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1138823) (lf 3359035) (lf 7231799294908138962958) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 15033171975) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216672799) (lf 102266258800686) (lf 69823216672799) (lf 69823216672799)) (node (lf 127558852821190) (lf 1022425976460066828) (lf 127558852821190) (lf 127558852821190))) (node (node (lf 13624270987) (lf 3309929) (lf 7674638249566820237332) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 1117010363385823237) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399367) (lf 123157516910646) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 1022424877619511318) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 8926216220) (lf 7010591495007622332442) (lf 10403094675)) (node (lf 1466419) (lf 12214255644) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 117661569302606) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136904768684216) (lf 1130522264866586662) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12483518610) (lf 1080959577006932014) (lf 8560081975002093977638) (lf 12483518610)) (node (lf 94300641405253634983526424) (lf 102260219002910) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043033) (lf 1117005965339344974) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227925) (lf 6124985642184786214924) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3342663) (lf 6125039686479826386958) (lf 1155205)) (node (lf 127005875314855) (lf 17046741118) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161600707) (lf 963865983809404974) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915977) (lf 1130494775464869902) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918813498284261508) (lf 3449251) (lf 6789095455934860443670) (lf 918813498284261508)) (node (lf 846773498580123788) (lf 123154362826848) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13758980291) (lf 1008906378532306998) (lf 13758980291) (lf 13758980291)) (node (lf 958547) (lf 1130507970409906202) (lf 958547) (lf 958547))) (node (node (lf 83418980840616371656237060) (lf 100064618266654) (lf 6789140497428692369440) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 819228) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 16912449620) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800639) (lf 1130512370469748792) (lf 8523800639) (lf 8523800639))) (node (node (lf 10478020865789331144716) (lf 1116991672560844852) (lf 8560262135479863541828) (lf 10478020865789331144716)) (node (lf 34638710399003) (lf 17046683678) (lf 34638710399003) (lf 34638710399003)) (node (lf 1835212) (lf 1144050653250650196) (lf 1835212) (lf 1835212)) (node (lf 3490079) (lf 6493947545257412608012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3490133) (lf 5903633724897170210836) (lf 335889)) (node (lf 3825541157) (lf 1117004866834595916) (lf 3825541157) (lf 3825541157)) (node (lf 109964384813188) (lf 126455917625396) (lf 109964384813188) (lf 109964384813188)) (node (lf 909387) (lf 1022399588717477908) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3178881) (lf 7969714098252183502870) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 1144052852743716988) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 138550948364346) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389599349) (lf 1022425977802244128) (lf 8389599349) (lf 8389599349))) (node (node (lf 7896026202252887867526) (lf 138547525812254) (lf 6936804522011184791584) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 126450682986524) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 15033204832) (lf 48933972254741) (lf 48933972254741)) (node (lf 1729451534465302624) (lf 1022424880303865918) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 18144022470681) (lf 1144014369970962486) (lf 18144022470681) (lf 18144022470681)) (node (lf 9224227824150619963546) (lf 136347495727134) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288977) (lf 1135033558256894052) (lf 6510288977) (lf 6510288977)) (node (lf 3260711) (lf 7969714092754625363980) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 5534689832924518449166) (lf 155655)) (node (lf 12013854883) (lf 688133) (lf 12013854883) (lf 12013854883)) (node (lf 138551150198964) (lf 131952938975276) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859747) (lf 1022399588180606988) (lf 1859747) (lf 1859747))) (node (node (lf 1646761) (lf 3514795) (lf 7231844334202947633172) (lf 1646761)) (node (lf 11611234467) (lf 126452763508820) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 9372062981116543303732) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 1044959918052671508) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 229381) (lf 7305631313796454940698) (lf 14026940557)) (node (lf 97318524526737) (lf 819754091852234780) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893198023) (lf 113263388508236) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 1022413883576811558) (lf 2039929) (lf 2039929))) (node (node (lf 14563877013) (lf 1116987274648551468) (lf 8560262115688654241824) (lf 14563877013)) (node (lf 101717107859607) (lf 11677319198) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 1130522267685158992) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3506491) (lf 8559964868217642598414) (lf 1204363)) (node (lf 810740302977712260) (lf 819207) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 140200551866543) (lf 11677630510) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 1022435872064864268) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 3457387) (lf 8560117993903508357140) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 8926298202) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270277) (lf 136351656640566) (lf 14564270277) (lf 14564270277)) (node (lf 7584161873) (lf 1130517865746268182) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013723795) (lf 123154362794012) (lf 7305757414586021543962) (lf 12013723795)) (node (lf 3959840803) (lf 1144014369366392860) (lf 3959840803) (lf 3959840803)) (node (lf 114912858317001) (lf 126457662455886) (lf 114912858317001) (lf 114912858317001)) (node (lf 1024123) (lf 1022421580829409328) (lf 1024123) (lf 1024123))) (node (node (lf 18143888236565) (lf 1144009971924451374) (lf 8560118003799113007142) (lf 18143888236565)) (node (lf 101717107974297) (lf 1135009369000722462) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 1080981565829988436) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3490125) (lf 7010483402019495477262) (lf 122887)) (node (lf 127005875364007) (lf 927853682484691020) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336097181763) (lf 819754093865517108) (lf 42336097181763) (lf 42336097181763)) (node (lf 1117024664621465800) (lf 1130504671069667342) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 25840603766799) (lf 3391869) (lf 7305604289999667413014) (lf 25840603766799)) (node (lf 34637904994343) (lf 126452897726564) (lf 34637904994343) (lf 34637904994343)) (node (lf 927853687049044106) (lf 1144014369366769718) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 1130517866014703642) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 1105950) (lf 7674584212968361459744) (lf 810731505810817156)) (node (lf 31339638464533) (lf 16912449564) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609906966672) (lf 126458199326806) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523849849) (lf 1022435875017654328) (lf 8523849849) (lf 8523849849))) (node (node (lf 18144022421519) (lf 12214919222) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550600218) (lf 123151745450014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16913268940) (lf 1117010363385938006) (lf 16913268940) (lf 16913268940)) (node (lf 3244321) (lf 7305604284502109274124) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598057) (lf 3490135) (lf 6125012668180596998164) (lf 598057)) (node (lf 7046897705) (lf 113258623828046) (lf 7046897705) (lf 7046897705)) (node (lf 47834058006599) (lf 139650057355316) (lf 47834058006599) (lf 47834058006599)) (node (lf 614443) (lf 1022405086275698708) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3342721) (lf 6936768487716607623190) (lf 1140973581)) (node (lf 105015105872015) (lf 245788) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 9150503897146556252218) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566565) (lf 1022435873407041568) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 810742494416699399) (lf 7969822190140798730272) (lf 1677910037)) (node (lf 846776247694688404) (lf 123151745499164) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761367) (lf 138553498501216) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 1130522266477199422) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777233) (lf 918836583665713157) (lf 53328528777233) (lf 53328528777233)) (node (lf 33539064504365) (lf 1144046255204073502) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585320401054597152) (lf 1135043453861691492) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457325) (lf 7010501415318493364236) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 6936642382528994508814) (lf 286739)) (node (lf 55528894275619) (lf 14362386518) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576148527) (lf 918828887621337132) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 1022408384273760268) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812045835) (lf 3506533) (lf 6493992585651732906004) (lf 1812045835)) (node (lf 12550791339) (lf 136348502523988) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 8264979114614571089974) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 1130491477466808342) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252850316) (lf 112159112134684) (lf 7010501423015074758682) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 98961684070428) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 8121032793) (lf 1022421580158320678) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 11677319175) (lf 6936768495413189017636) (lf 1269787)) (node (lf 855785096552530070) (lf 12080021534) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526963769429) (lf 1135019264605716556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 5903597691702104670220) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3195205) (lf 6936669404126758780942) (lf 1597587)) (node (lf 30239724216359) (lf 16107217008) (lf 30239724216359) (lf 30239724216359)) (node (lf 139650796044470) (lf 11677761582) (lf 139650796044470) (lf 139650796044470)) (node (lf 62129454243913) (lf 1022399588314824718) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 7231979442191768993812) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 131950321729626) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 7896134305132256542774) (lf 15638143177) (lf 15638143177)) (node (lf 132506789224625) (lf 1130491477735243802) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 131950321729564) (lf 7674701303260138422298) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 1080966172666970140) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595529) (lf 139651802185806) (lf 132505178595529) (lf 132505178595529)) (node (lf 2072827) (lf 1022435874480783408) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025429) (lf 918833288956182580) (lf 7674728336952530599984) (lf 33537051025429)) (node (lf 136901614280873) (lf 14362001438) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454455960) (lf 123151745499220) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293463) (lf 8559955859918876213260) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171591) (lf 3178833) (lf 7969714093854136991758) (lf 1171591)) (node (lf 8486322024707362447494) (lf 112159112249420) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 55530505183301) (lf 8855274923874838855732) (lf 55530505183301) (lf 55530505183301)) (node (lf 9150666052579047833768) (lf 1022424877082640398) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81605370651179753903570950) (lf 3506557) (lf 6125039690877872898070) (lf 81605370651179753903570950)) (node (lf 91276186993368266130636814) (lf 139647037456484) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 12482936890) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 1022408385615937568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47832447049751) (lf 117656804573214) (lf 6789194540624220913696) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 1080976068271767580) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 139652339056726) (lf 5839167571) (lf 5839167571)) (node (lf 8523817057) (lf 1022425979681292348) (lf 8523817057) (lf 8523817057))) (node (node (lf 34636696870935) (lf 963870384875814966) (lf 34636696870935) (lf 34636696870935)) (node (lf 105016045559979) (lf 117654455762974) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114521807) (lf 1035951066443448416) (lf 17114521807) (lf 17114521807)) (node (lf 3178789) (lf 6051252709085342334988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3277145) (lf 7010456383720266088468) (lf 1253511)) (node (lf 15637749927) (lf 113258758094926) (lf 15637749927) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 98962758074420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056395) (lf 1022413882368851988) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 9059942428) (lf 8560081966206000955414) (lf 2214731789)) (node (lf 855780697969049742) (lf 139646432690204) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 1080966172667183162) (lf 1695823) (lf 1695823)) (node (lf 7852564533) (lf 1022413883442593828) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 11543814188) (lf 8560136014899087638560) (lf 2214797333)) (node (lf 34638441930775) (lf 126450683117596) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 16643981412) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326211) (lf 1022431477776384068) (lf 3326211) (lf 3326211))) (node (node (lf 10625756950164884619280) (lf 102263641817146) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 68723570860077) (lf 100067101294636) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272273) (lf 9298276032309361573990) (lf 15101272273) (lf 15101272273)) (node (lf 3440943) (lf 7010555458514021908492) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 5903633721598635327502) (lf 1138821)) (node (lf 55528894341157) (lf 737287) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 98967723868206) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 1022420478901846028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 3424615) (lf 7010510426915794632724) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 117656670388310) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 113261912113206) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 1022418280549646358) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 5637373959) (lf 7674638252865355120666) (lf 3422724115)) (node (lf 8855234388183685070992) (lf 1080962874132037660) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62128917192783) (lf 136353133035596) (lf 62128917192783) (lf 62128917192783)) (node (lf 136904835801273) (lf 1130512369261789222) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738724379) (lf 95666572001326) (lf 6936804524210208047140) (lf 50031738724379)) (node (lf 1515577) (lf 918834384642424862) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 1008919572671791182) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260687) (lf 7969633027961332547596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3211591) (lf 7674539167076483022862) (lf 106501)) (node (lf 88858040197222780681601030) (lf 16912449541) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4765294659) (lf 138550143057966) (lf 4765294659) (lf 4765294659)) (node (lf 108807751488355205487591464) (lf 1022405085873045518) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112709673787531) (lf 3473779) (lf 8560226080294565445652) (lf 112709673787531)) (node (lf 103915728511117) (lf 138547525812314) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107553867) (lf 1144014369366638646) (lf 6107553867) (lf 6107553867)) (node (lf 16174940336) (lf 1022413882771505178) (lf 16174940336) (lf 16174940336))) (node (node (lf 46732801187861) (lf 139647037456412) (lf 8560226083593100328986) (lf 46732801187861)) (node (lf 12282388627) (lf 688156) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 819284) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389566525) (lf 855785090914435128) (lf 8389566525) (lf 8389566525))) (node (node (lf 33537319477261) (lf 98964972716084) (lf 7969930289725995352120) (lf 33537319477261)) (node (lf 1116994424628740248) (lf 15435874334) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12765696388194831515674) (lf 136347495727188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490077) (lf 7010438364923710062604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 139271) (lf 3342673) (lf 7674638246268285353998) (lf 139271)) (node (lf 3288670247) (lf 1035940073407561804) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 117659824472116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 1130517865209397262) (lf 893003) (lf 893003))) (node (node (lf 113811198713999) (lf 3441023) (lf 7010483406417541988374) (lf 113811198713999)) (node (lf 97318524510375) (lf 1135033558995271782) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124497688531386380) (lf 12483067962) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859795) (lf 1130506871300915232) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279848181766) (lf 9060515870) (lf 7305703374689027883040) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 117653516222492) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134467) (lf 16107044954) (lf 14430134467) (lf 14430134467)) (node (lf 8389533793) (lf 1022435875286089788) (lf 8389533793) (lf 8389533793))) (node (node (lf 10551816850933027127310) (lf 1035927978913873974) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 103916399583387) (lf 131948912263198) (lf 103916399583387) (lf 103916399583387)) (node (lf 17047486670) (lf 9298240000213807661152) (lf 17047486670) (lf 17047486670)) (node (lf 3309861) (lf 6936696424625011425292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3391835) (lf 7969687075554907602964) (lf 1253509)) (node (lf 12416589993) (lf 1144027564110495822) (lf 12416589993) (lf 12416589993)) (node (lf 118211393151171) (lf 9298122882434240004148) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194661) (lf 1022421578950361108) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 98959536390149) (lf 8560226081394077073430) (lf 5436088337)) (node (lf 62125695688745) (lf 963864884028997660) (lf 62125695688745) (lf 62125695688745)) (node (lf 12322920481182758551566) (lf 9298122885732774887482) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121147479) (lf 1022421580024102948) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 963864887183458348) (lf 7969849211738563002400) (lf 5972959257)) (node (lf 34638307581975) (lf 1117019159478976540) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 136354877866086) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 1044959921273897028) (lf 3383707) (lf 3383707))) (node (node (lf 15033704600) (lf 1135009369605242938) (lf 15033704600) (lf 15033704600)) (node (lf 68723570810909) (lf 112161729380396) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272225) (lf 9372081028500401651824) (lf 15101272225) (lf 15101272225)) (node (lf 3211569) (lf 7010591487311040937996) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 7969930265536739541004) (lf 286725)) (node (lf 11208532131) (lf 13691314252) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 123156845821996) (lf 139100905971885) (lf 139100905971885)) (node (lf 843875) (lf 1022395190134030348) (lf 843875) (lf 843875))) (node (node (lf 1646737) (lf 3318163) (lf 6789122476433113088020) (lf 1646737)) (node (lf 3959791659) (lf 123154228576340) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 9150620987438333214772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 1022431474555158548) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 100064618266652) (lf 6936696432321592819738) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 1116987273641295900) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027448519) (lf 9298167921729048674362) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 1022431475628900388) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 94566926286892) (lf 7969885240535582031904) (lf 14563877015)) (node (lf 101717107957911) (lf 1008900880973791262) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134423) (lf 139654083887216) (lf 14430134423) (lf 14430134423)) (node (lf 3293449) (lf 1130522267014070342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3391803) (lf 7305586271203111387150) (lf 1204359)) (node (lf 99517413531813) (lf 15033491552) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216607263) (lf 8264979110216524578862) (lf 69823216607263) (lf 69823216607263)) (node (lf 127558852821158) (lf 1130512367516958732) (lf 127558852821158) (lf 127558852821158))) (node (node (lf 11476885643) (lf 3359083) (lf 7969786154746709934100) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 1135024762902249558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 12214632502) (lf 14564270279) (lf 14564270279)) (node (lf 7584210993) (lf 1022425977131155478) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013707411) (lf 9060433948) (lf 7674674281662374150170) (lf 12013707411)) (node (lf 3691421747) (lf 927841584031383580) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487312) (lf 13825163342) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136904768684216) (lf 1044959919260631078) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12483518602) (lf 1116988374025961518) (lf 7010591501604692099110) (lf 12483518602)) (node (lf 11511308765289750265880) (lf 102260621656094) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930377) (lf 117653784674388) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277077) (lf 6493920523659648335884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3375437) (lf 6493974567954688507918) (lf 1220741)) (node (lf 100617059360931) (lf 17046683655) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161633475) (lf 9371954891426951331886) (lf 14161633475) (lf 14161633475)) (node (lf 136904835915945) (lf 1022413881966198798) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891447050372) (lf 3187075) (lf 6936669408524805292054) (lf 918828891447050372)) (node (lf 846771849111306380) (lf 1035951068658057312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 9371954895824997842998) (lf 13758980235) (lf 13758980235)) (node (lf 958515) (lf 1022424877887946778) (lf 958515) (lf 958515))) (node (node (lf 99516071190675) (lf 102263507337246) (lf 6936714450018637217824) (lf 99516071190675)) (node (lf 29140480991253) (lf 15435874332) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906966728) (lf 17046683732) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523735103) (lf 1022431476971077688) (lf 8523735103) (lf 8523735103))) (node (node (lf 18144022454295) (lf 1144013270325116980) (lf 8560226107782356140102) (lf 18144022454295)) (node (lf 33539064422427) (lf 1117004865827602462) (lf 33539064422427) (lf 33539064422427)) (node (lf 2064608) (lf 1035945568885227606) (lf 2064608) (lf 2064608)) (node (lf 3522847) (lf 6789095450437302304780) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3408215) (lf 6789077440436839301140) (lf 598033)) (node (lf 7046766629) (lf 1135019265209892940) (lf 7046766629) (lf 7046766629)) (node (lf 112163408068740) (lf 131953475846196) (lf 112163408068740) (lf 112163408068740)) (node (lf 909355) (lf 693635713119502356) (lf 909355) (lf 909355))) (node (node (lf 927837190414786694) (lf 3244417) (lf 8560009908611962896406) (lf 927837190414786694)) (node (lf 105015240155279) (lf 1144052852877934716) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980293) (lf 139650460008506) (lf 13758980293) (lf 13758980293)) (node (lf 8121131109) (lf 1130512368859136032) (lf 8121131109) (lf 8121131109))) (node (node (lf 963870386017198214) (lf 139646903238686) (lf 7010591498306157215776) (lf 963870386017198214)) (node (lf 846777897163571364) (lf 131948912214044) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12544308436063486623812) (lf 126458870415456) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1729451534196801632) (lf 1022431477373730878) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 18144022470673) (lf 12482723845) (lf 18144022470673) (lf 18144022470673)) (node (lf 9224218816401005428890) (lf 138546787418142) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 1144040757645852772) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 8560009903114404757516) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3506485) (lf 5682263785514463297550) (lf 155659)) (node (lf 8338730055520019054755) (lf 1089620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150198956) (lf 136350985551916) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731139018789) (lf 1022401787203895308) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3375461) (lf 7674566191972782178324) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 126452897726548) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 102266795671606) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 1022401787874983958) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 1089564) (lf 7674566195271317061658) (lf 11879587985)) (node (lf 132503030849709) (lf 837768490630152220) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893197967) (lf 13690896460) (lf 13893197967) (lf 13893197967)) (node (lf 8121147481) (lf 1022418281623388198) (lf 8121147481) (lf 8121147481))) (node (node (lf 12416458905) (lf 1135001673023848492) (lf 6789149506826970382372) (lf 12416458905)) (node (lf 105015642841255) (lf 918829986595848222) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 1117004865827668044) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 1044959922079203408) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3522875) (lf 5903651735997144842254) (lf 1335435)) (node (lf 810742502000967812) (lf 1106020) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551833775) (lf 117659421818926) (lf 140200551833775) (lf 140200551833775)) (node (lf 66527500755045) (lf 1130522263121756172) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 24740957921293) (lf 3506539) (lf 7010609506107596963860) (lf 24740957921293)) (node (lf 103915728511147) (lf 9060515930) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 138550679928886) (lf 15638012101) (lf 15638012101)) (node (lf 7584161841) (lf 1022435872735952918) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161207443) (lf 8926298140) (lf 7674692296060883664922) (lf 14161207443)) (node (lf 3959840787) (lf 12482723868) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573325) (lf 131955220676686) (lf 123709085573325) (lf 123709085573325)) (node (lf 1040507) (lf 1022424879364341808) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236557) (lf 12080021509) (lf 7231979452087373643814) (lf 18143888236557)) (node (lf 136901614297269) (lf 13690830878) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570648) (lf 1117010363385823316) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3408207) (lf 7231844330904412749838) (lf 188423)) (node (lf 6715398561535624495238) (lf 112159112200268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 55530236715075) (lf 8486322028001467220020) (lf 55530236715075) (lf 55530236715075)) (node (lf 1117024664621465768) (lf 1022420479036063758) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 43433863553039) (lf 3416479) (lf 7674539171474529533974) (lf 43433863553039)) (node (lf 26941189316623) (lf 131948912345095) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 9150620988537844842550) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1022435873004388378) (lf 811091) (lf 811091))) (node (node (lf 98966046916740) (lf 112159246352414) (lf 7969732118148251156512) (lf 98966046916740)) (node (lf 33538661720085) (lf 17046683676) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906933904) (lf 131955757547606) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523849841) (lf 1044959920468590648) (lf 8523849841) (lf 8523849841))) (node (node (lf 34636831121431) (lf 918834388602028086) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178115550791936065562) (lf 6711574558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101255887) (lf 9150621006130030886998) (lf 15101255887) (lf 15101255887)) (node (lf 3277089) (lf 7674539165976971395084) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 6493947549655459119124) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 113258758045774) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 918833285667848244) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133264657432618) (lf 1022407285298987028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 1089543) (lf 7010555464011580047382) (lf 2214731791)) (node (lf 855780697969082534) (lf 123151745007644) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027432077) (lf 7896134307331279798330) (lf 14027432077) (lf 14027432077)) (node (lf 8389566549) (lf 1130522264463933472) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 810742499986800684) (lf 7010609512704666730528) (lf 2214797335)) (node (lf 846777897163456660) (lf 123152013983772) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106587207) (lf 139653010145376) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227907) (lf 1044959920871243838) (lf 3227907) (lf 3227907))) (node (node (lf 10625473221738958618640) (lf 918836587491065914) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064504349) (lf 1135043453861691422) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843417) (lf 1144050653250650212) (lf 1843417) (lf 1843417)) (node (lf 3506477) (lf 7231862344203410636812) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 7010429358823966933006) (lf 548883)) (node (lf 29140078370853) (lf 14362402902) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148511) (lf 9150503889449974857772) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076771388835266596) (lf 792710506875322380) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3539301) (lf 6936714443421567451156) (lf 1812062219)) (node (lf 11745452171) (lf 138547525812308) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 9150422830154240180278) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 1022407285433204758) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 113258623778844) (lf 7010510430214329516058) (lf 1204243)) (node (lf 132503030833297) (lf 1008905279020367900) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 13691027532) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121032761) (lf 1130507971215212582) (lf 8121032761) (lf 8121032761))) (node (node (lf 32437673631771) (lf 11678048302) (lf 7231916400593078714404) (lf 32437673631771)) (node (lf 828762948696850582) (lf 1008905279020367902) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769417) (lf 9372026965513663807564) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 6051171644292049518604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3227973) (lf 7010456380421731205134) (lf 1597603)) (node (lf 56628003282983) (lf 16107233392) (lf 56628003282983) (lf 56628003282983)) (node (lf 139650796044462) (lf 126455514972206) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755017) (lf 1130485979371716622) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 7674701299961603538964) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 136348368306266) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 9371873831031705026614) (lf 1663051) (lf 1663051)) (node (lf 16175136976) (lf 1022407285701640218) (lf 16175136976) (lf 16175136976))) (node (node (lf 1220629) (lf 136348368306204) (lf 7969849208440028119066) (lf 1220629)) (node (lf 12148170899) (lf 1116994970222805020) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353743) (lf 14362001492) (lf 132506252353743) (lf 132506252353743)) (node (lf 2089211) (lf 1044959919931719728) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025421) (lf 98964972666932) (lf 8560226095687728234544) (lf 33537051025421)) (node (lf 136901614280857) (lf 737310) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558312547387064394) (lf 1080987063388209236) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326231) (lf 5682272791614206427148) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3211601) (lf 8560009904213916385294) (lf 1237127)) (node (lf 8486322024707295297670) (lf 112159246467148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 112162266251316) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664621220008) (lf 1130511268139532302) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 6493974572352735019030) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1080990363332509798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 117660227125306) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056419) (lf 1022413883174158368) (lf 2056419) (lf 2056419))) (node (node (lf 84022336846697872777953286) (lf 9060433950) (lf 6936768493214165762080) (lf 84022336846697872777953286)) (node (lf 93091568025198314593222676) (lf 113255335444508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107603027) (lf 15033172058) (lf 6107603027) (lf 6107603027)) (node (lf 8523751521) (lf 1130512370738184252) (lf 8523751521) (lf 8523751521))) (node (node (lf 34636696870927) (lf 100064618561590) (lf 34636696870927) (lf 34636696870927)) (node (lf 105016045559963) (lf 1117010363385823262) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010866382) (lf 1080987063388242016) (lf 139653010866382) (lf 139653010866382)) (node (lf 3195173) (lf 6125039685380314759180) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3293529) (lf 7231817312605183361044) (lf 1384583)) (node (lf 11879653541) (lf 1008919575289135182) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 1116991671688134708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 828743701940862996) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 94566925828124) (lf 7010609507207108591638) (lf 3288473613)) (node (lf 855780147877691534) (lf 11543085084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523139655) (lf 1144016568389894202) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852433461) (lf 1022418281489170468) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 11543830572) (lf 7231979448788838760480) (lf 3825410069)) (node (lf 31339772698647) (lf 131948912345116) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 16912449636) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3416479) (lf 1130517868833275972) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164750401552) (lf 1008908580172857402) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570860061) (lf 8264961094718503436332) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272225) (lf 9372063008604333998182) (lf 15101272225) (lf 15101272225)) (node (lf 3457327) (lf 7231916387398939181068) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 6493929531958414721038) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1106010) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 100067235512366) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 1022421578413490188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3457383) (lf 6936768486617095995412) (lf 13624254603)) (node (lf 1417261) (lf 1008923973335646294) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 12214501430) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 1022420479572934678) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570207763) (lf 9060384796) (lf 7969786158045244817434) (lf 5570207763)) (node (lf 1080961229026328720) (lf 1116991671687872540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 138552156323916) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712007896) (lf 1022431475763118118) (lf 16712007896) (lf 16712007896))) (node (node (lf 50031738740763) (lf 95666437832750) (lf 7010609514903689986084) (lf 50031738740763)) (node (lf 31339772813337) (lf 100061195714590) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048137830297449857048) (lf 1080977167783460942) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 172037) (lf 3227975) (lf 7969687072256372719630) (lf 172037)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 139649654702126) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205353373736) (lf 1130491476929937422) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112711552835723) (lf 3506547) (lf 5903651740395191353366) (lf 112711552835723)) (node (lf 103915460010125) (lf 139646903238746) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107521091) (lf 963870381855916086) (lf 6107521091) (lf 6107521091)) (node (lf 132506722107568) (lf 1022418280818081818) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 83417800140907063963435012) (lf 94567060045854) (lf 8560262112390119358490) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 14362001436) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556881) (lf 15435874388) (lf 123709085556881) (lf 123709085556881)) (node (lf 14020088513050675347516) (lf 1022421581366280248) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537050976269) (lf 1008905281503756340) (lf 7969930291925018607676) (lf 33537050976269)) (node (lf 1116994424628641944) (lf 16107044894) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12765696388194831515674) (lf 1080990361923141716) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522845) (lf 7969669056758351577100) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598023) (lf 3375445) (lf 7969930266636251168782) (lf 598023)) (node (lf 3825541159) (lf 1035940073541779532) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 12080332852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 1022435872199081998) (lf 892971) (lf 892971))) (node (node (lf 113811198697611) (lf 3473791) (lf 7231844335302459260950) (lf 113811198697611)) (node (lf 105015240155307) (lf 1144040758250029158) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249124496039062568972) (lf 126456320278586) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859763) (lf 1022421579755667488) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 126452897726494) (lf 7674638256163890004000) (lf 118209782145171)) (node (lf 103916265447589) (lf 6040485916) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 16643981402) (lf 14430134419) (lf 14430134419)) (node (lf 8121098337) (lf 1130522266342981692) (lf 8121098337) (lf 8121098337))) (node (node (lf 10551816850933027094542) (lf 1116992772206690358) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 105015911276699) (lf 123152013983774) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010866382) (lf 9372026976508780085344) (lf 139653010866382) (lf 139653010866382)) (node (lf 3162407) (lf 7010483400919983849484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3440987) (lf 8559982885914686996500) (lf 1384581)) (node (lf 15637815465) (lf 117656670355540) (lf 15637815465) (lf 15637815465)) (node (lf 127007486173379) (lf 1035926877187637300) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389533805) (lf 1130507970007253012) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 98964972404764) (lf 6051252716781923729434) (lf 5436219409)) (node (lf 62125695672361) (lf 94564040146972) (lf 62125695672361) (lf 62125695672361)) (node (lf 12322920480632667160590) (lf 1008908577555562554) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121147447) (lf 1130507971080994852) (lf 8121147447) (lf 8121147447))) (node (node (lf 5973155865) (lf 963864887317676076) (lf 8560145022098342395936) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 1117024657037197340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 138553901154406) (lf 14564384967) (lf 14564384967)) (node (lf 3178761) (lf 1044942873944719428) (lf 3178761) (lf 3178761))) (node (node (lf 15033704592) (lf 1135009369739460666) (lf 15033704592) (lf 15033704592)) (node (lf 68723570745373) (lf 113261241024556) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101206689) (lf 9372081032898448162936) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 7969822179145682452492) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 8560226075896518934540) (lf 548869)) (node (lf 12013838499) (lf 13825515598) (lf 12013838499) (lf 12013838499)) (node (lf 103916332548268) (lf 11543543852) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 1130481581190922252) (lf 1892579) (lf 1892579))) (node (node (lf 1384601) (lf 3375457) (lf 6936696429023057936404) (lf 1384601)) (node (lf 3959808043) (lf 123154362794068) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489772093574) (lf 9150666023434607001652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693613) (lf 1130517865612050452) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 102258473926661) (lf 7010483408616565243930) (lf 10805715085)) (node (lf 11216124826914660876304) (lf 11677319196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858267791) (lf 9371954898024021098554) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798647) (lf 1022435873675477028) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 1035922481355735084) (lf 7969930276531855818784) (lf 10805780629)) (node (lf 105015777091751) (lf 1080958476085461022) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 138555109113976) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 1044959921408114758) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3440955) (lf 7674521152677973508110) (lf 1335431)) (node (lf 6641602578041397330052) (lf 819205) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309487) (lf 112161863598126) (lf 105015911309487) (lf 105015911309487)) (node (lf 127008761233574) (lf 1022431474018287628) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 13624369291) (lf 3391851) (lf 8560081965106489327636) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 1144031962157006934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 126456051843126) (lf 15638012103) (lf 15638012103)) (node (lf 62129856716849) (lf 1130512368188047382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 123154228576284) (lf 7969822186842263846938) (lf 14161191059)) (node (lf 3959857203) (lf 1008906378532012060) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 123159127523406) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136904768684216) (lf 1022418282294476848) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 102264984453258) (lf 1135002772535476270) (lf 7231952430489609371686) (lf 102264984453258)) (node (lf 11511308765289616048152) (lf 1008908577555300382) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930329) (lf 117654455763028) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293461) (lf 6789068428839538032652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1351813) (lf 3440973) (lf 6789122473134578204686) (lf 1351813)) (node (lf 127005338427555) (lf 17046757502) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 6863008549512073887796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803273) (lf 828740403405979662) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891648401540) (lf 3219847) (lf 7010456384819777716246) (lf 918828891648401540)) (node (lf 846773498580074636) (lf 1144037459715145824) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893198019) (lf 1035927976699265078) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 1022425977399590938) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 102263641554974) (lf 7010501426313609642016) (lf 810731505810817156)) (node (lf 33538930286629) (lf 16107044892) (lf 33538930286629) (lf 33538930286629)) (node (lf 8265082710607389065360) (lf 14362034262) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 14093884496544902529086) (lf 1130517868027969592) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18144022454287) (lf 1144013270459334708) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550665770) (lf 1035941170838618142) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16913268940) (lf 1117010363385856086) (lf 16913268940) (lf 16913268940)) (node (lf 3178785) (lf 6936669403027247153164) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335897) (lf 3424599) (lf 7969669061156398088212) (lf 335897)) (node (lf 3825606697) (lf 1144026464464650316) (lf 3825606697) (lf 3825606697)) (node (lf 112163609419908) (lf 136351522422836) (lf 112163609419908) (lf 112163609419908)) (node (lf 811083) (lf 1022401787740766228) (lf 811083) (lf 811083))) (node (node (lf 927837190347636870) (lf 3277185) (lf 6936714444521079078934) (lf 927837190347636870)) (node (lf 105015105904807) (lf 94560953024540) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980237) (lf 918836584202731578) (lf 13758980237) (lf 13758980237)) (node (lf 8121131093) (lf 1022431475360464928) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870385950048390) (lf 139647037456414) (lf 7305739403486046912544) (lf 963870385950048390)) (node (lf 846777897163571348) (lf 136347495596060) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12544308436063486623764) (lf 131956428636256) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1729450434685173856) (lf 1130517868430622782) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 53328528793629) (lf 12483338298) (lf 53328528793629) (lf 53328528793629)) (node (lf 9224227823600260169882) (lf 1117024657037197342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288929) (lf 1135039055815114852) (lf 6510288929) (lf 6510288929)) (node (lf 3375405) (lf 6493992581253686394892) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 5903624714399380570126) (lf 286731)) (node (lf 1351717) (lf 688135) (lf 1351717) (lf 1351717)) (node (lf 138551150149804) (lf 138550008840236) (lf 138551150149804) (lf 138551150149804)) (node (lf 59930162274341) (lf 1022405085738827788) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1138699) (lf 3424613) (lf 7969714097152671875092) (lf 1138699)) (node (lf 11611234443) (lf 131950321729620) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 7600896327959819272246) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 1130488178931875862) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 229383) (lf 7969714100451206758426) (lf 14027071633)) (node (lf 132503030849705) (lf 12080021532) (lf 132503030849705) (lf 132503030849705)) (node (lf 13893165199) (lf 117661435084876) (lf 13893165199) (lf 13893165199)) (node (lf 66528440164409) (lf 1022420480646676518) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14563942553) (lf 1144008872412823596) (lf 6936723459416915230756) (lf 14563942553)) (node (lf 105015642841239) (lf 819754091852234782) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 1144026463994544204) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 1044959922616074328) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3350935) (lf 6493947546356924235790) (lf 1597579)) (node (lf 810742502202318980) (lf 15436128358) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 105015844192430) (lf 11677679662) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731273498697) (lf 1044959917515800588) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42333143965709) (lf 3539307) (lf 7674692292762348781588) (lf 42333143965709)) (node (lf 97318390292621) (lf 126452763508826) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 139650191573046) (lf 14564335817) (lf 14564335817)) (node (lf 62129454063665) (lf 1044959918186889238) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 9060515868) (lf 7969840201240773361690) (lf 12013756563)) (node (lf 12282405043) (lf 927843783054671900) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595533) (lf 136353267253326) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007707) (lf 1022425978875985968) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477275) (lf 12080685108) (lf 8560226090190170095654) (lf 33537319477275)) (node (lf 136901614297257) (lf 13825064990) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117012018962432152) (lf 1135024762163740756) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227927) (lf 7674512144379207122956) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3457359) (lf 7305631307199385174030) (lf 319495)) (node (lf 8486285992611741450374) (lf 112159246417996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530505150531) (lf 9150404814656219037748) (lf 55530505150531) (lf 55530505150531)) (node (lf 1080992019110232232) (lf 1130506870092955662) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43433863667727) (lf 3441021) (lf 7969687076654419230742) (lf 43433863667727)) (node (lf 34637904994319) (lf 131950455947364) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921925) (lf 112162668904506) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 1044959918455324698) (lf 811059) (lf 811059))) (node (node (lf 98966248267908) (lf 113258757996574) (lf 6494001599448057430048) (lf 98966248267908)) (node (lf 93091568025198314593337380) (lf 112155823800348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609772716176) (lf 136353804124246) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523849825) (lf 1130507972691607612) (lf 8523849825) (lf 8523849825))) (node (node (lf 34636831121423) (lf 927841587856785462) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 131948912214046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603735) (lf 9298239994716249522262) (lf 17114603735) (lf 17114603735)) (node (lf 3293473) (lf 7969687071156861091852) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1106053) (lf 3211609) (lf 6789095454835348815892) (lf 1106053)) (node (lf 11879653543) (lf 963883579015348302) (lf 11879653543) (lf 11879653543)) (node (lf 56630687948871) (lf 9150503893848021368884) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 1022408384810631188) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 139647037456389) (lf 7674638250666331865110) (lf 3288473615)) (node (lf 792729753094504590) (lf 6711132188) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 13758931085) (lf 8855364999165921312826) (lf 13758931085) (lf 13758931085)) (node (lf 8389566517) (lf 1044959918857977888) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 819749699241558060) (lf 7674692299359418548256) (lf 3825410071)) (node (lf 1499191) (lf 1080987063388209180) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 15435874404) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260675) (lf 1022425980218163268) (lf 3260675) (lf 3260675))) (node (node (lf 87046200935750735069642768) (lf 927843786745823290) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570860085) (lf 95669054717996) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843409) (lf 1144052852273938532) (lf 1843409) (lf 1843409)) (node (lf 3522861) (lf 7010510422517748121612) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3178809) (lf 7969660050658608447502) (lf 548899)) (node (lf 55528357437477) (lf 737285) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705591) (lf 9298167914032467279916) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1022413881831981068) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3359079) (lf 7010501419716539875348) (lf 9597722763)) (node (lf 12550758563) (lf 139646903238740) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 9297996782744185028662) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 1022408384944848918) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 113258757996572) (lf 6936768489915630878746) (lf 1543675923)) (node (lf 797232803100295312) (lf 98962757812252) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434573) (lf 126457528238156) (lf 62127843434573) (lf 62127843434573)) (node (lf 8120901689) (lf 1022424878693253158) (lf 8120901689) (lf 8120901689))) (node (node (lf 50029859676187) (lf 918829990421299246) (lf 7674638258362913259556) (lf 50029859676187)) (node (lf 855785096552431766) (lf 1080962874132037662) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103971162662587912732344344) (lf 9372081008709192351820) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211535) (lf 6493893502061884063756) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7231817309306648477710) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 16644087928) (lf 56628540153895) (lf 56628540153895)) (node (lf 139650796011694) (lf 131953073193006) (lf 139650796011694) (lf 139650796011694)) (node (lf 66528037642341) (lf 1022401787338113038) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 7969876226739257507860) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 136348502523994) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 100062269702198) (lf 5302231115) (lf 5302231115)) (node (lf 16175136944) (lf 1022408385213284378) (lf 16175136944) (lf 16175136944))) (node (node (lf 29139004465171) (lf 136348502523932) (lf 7969876230037792391194) (lf 29139004465171)) (node (lf 12550856883) (lf 13690830876) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595473) (lf 737364) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056379) (lf 1022420481854636088) (lf 2056379) (lf 2056379))) (node (node (lf 18143888187405) (lf 98961684070407) (lf 8560136028093227171896) (lf 18143888187405)) (node (lf 833265998702641304) (lf 15033171998) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1558312547387064346) (lf 1144037459110920276) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3375389) (lf 5903633720499123699724) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3244369) (lf 7305658328797149446158) (lf 1368199)) (node (lf 1384489) (lf 1008918475643289676) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 113261777895476) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 1022425976594284558) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044590043142) (lf 3383707) (lf 6789122477532624715798) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169870) (lf 1080990363466727526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386436) (lf 12482986042) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056403) (lf 1022418281220735008) (lf 2056403) (lf 2056403))) (node (node (lf 84023517438318590189256710) (lf 123151745007623) (lf 7010555469509138186272) (lf 84023517438318590189256710)) (node (lf 103916265447603) (lf 963883575726948380) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107619411) (lf 819290) (lf 6107619411) (lf 6107619411)) (node (lf 8389599345) (lf 1022431477239513148) (lf 8389599345) (lf 8389599345))) (node (node (lf 34636696838159) (lf 1008906381149601846) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399648939) (lf 1135024762163740702) (lf 103916399648939) (lf 103916399648939)) (node (lf 15034138830) (lf 8855473106447699329120) (lf 15034138830) (lf 15034138830)) (node (lf 3227941) (lf 6493974566855176880140) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3342681) (lf 7305604288900155785236) (lf 1646727)) (node (lf 12416524453) (lf 1135020364721520718) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768226848774) (lf 1144013269855010868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1663147) (lf 1022418280415428628) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 95666437472284) (lf 7674701301061115166742) (lf 5435957261)) (node (lf 1450033) (lf 927836086473162780) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 963872580879171642) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523817079) (lf 1022420480512458788) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 918828890909671468) (lf 7305766425083811184672) (lf 5972893717)) (node (lf 34638307680295) (lf 136347495727132) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104419007622332438) (lf 17046683748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 1022435875822960708) (lf 3449251) (lf 3449251))) (node (node (lf 10805772432) (lf 102261292744709) (lf 10805772432) (lf 10805772432)) (node (lf 33538661785629) (lf 102266124582956) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101206689) (lf 9298276037806919712880) (lf 15101206689) (lf 15101206689)) (node (lf 3506479) (lf 7674638245168773726220) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 6789077437138304417806) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 15033171973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638307647519) (lf 7527091332868290822190) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563297027211302) (lf 1022424876948422668) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3506535) (lf 7010555462912068419604) (lf 10403045515)) (node (lf 26941055082509) (lf 1080981567239487574) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 117659958689846) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 1130506870629826582) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 117656670355484) (lf 8560081968405024210970) (lf 1812127763)) (node (lf 1080961229026295952) (lf 1135006070465789980) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843418129) (lf 139651667968076) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712007864) (lf 1130517866820010022) (lf 16712007864) (lf 16712007864))) (node (node (lf 102264984453258) (lf 95666572050478) (lf 8560172045895129923620) (lf 102264984453258)) (node (lf 66524279136309) (lf 1135007169977434142) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930391) (lf 1135020364117213262) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178773) (lf 5903624713299868942348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3260743) (lf 8559982882616152113166) (lf 303109)) (node (lf 88859811120682653817520134) (lf 16912539772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161584323) (lf 918829987132964910) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803303) (lf 1022407284896333838) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552868493) (lf 3539315) (lf 6125012669280108625942) (lf 112711552868493)) (node (lf 846773498580123812) (lf 139647037456474) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107521035) (lf 9150548930943806783542) (lf 6107521035) (lf 6107521035)) (node (lf 974965) (lf 1022420479841370138) (lf 974965) (lf 974965))) (node (node (lf 83418980732527781374738436) (lf 95666571690014) (lf 6125057710773940551712) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 737308) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579089) (lf 16107044948) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980590780) (lf 1022424879901212728) (lf 16980590780) (lf 16980590780))) (node (node (lf 10478020867438799962132) (lf 98964972798004) (lf 7969930293024530235454) (lf 10478020867438799962132)) (node (lf 1116994424494424216) (lf 16643981342) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980385997) (lf 1135033558256894036) (lf 16980385997) (lf 16980385997)) (node (lf 3359007) (lf 5903651734897633214476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598021) (lf 3424597) (lf 8560226076996030562318) (lf 598021)) (node (lf 7046766631) (lf 1080976069681348684) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 123157382692916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 1130522263255973902) (lf 909411) (lf 909411))) (node (node (lf 783705509597364358) (lf 3506559) (lf 7305631311597431685142) (lf 783705509597364358)) (node (lf 97318524510351) (lf 1144046255808168048) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531337228) (lf 131953878499386) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1728691) (lf 1130507970812559392) (lf 1728691) (lf 1728691))) (node (node (lf 819738705199775878) (lf 136348502523934) (lf 7969786161343779700768) (lf 819738705199775878)) (node (lf 103916265447573) (lf 123151745450012) (lf 103916265447573) (lf 103916265447573)) (node (lf 117661905731730) (lf 16912449626) (lf 117661905731730) (lf 117661905731730)) (node (lf 14167666970339759226976) (lf 1044959920737026108) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 10551816850382935736334) (lf 1135007170716205110) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150620029098) (lf 1135030259721961502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17047404750) (lf 9372081019704308629600) (lf 17047404750) (lf 17047404750)) (node (lf 3211559) (lf 7231844329804901122060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3473755) (lf 6051252713483388846100) (lf 1646725)) (node (lf 15637881001) (lf 117656804573268) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 1080962874132430900) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194637) (lf 1022424877485293588) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 98959536390151) (lf 6125039693076896153626) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1008900880973791260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858300615) (lf 102261293006906) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523800679) (lf 1022424878559035428) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 94566926204972) (lf 7674728328156437577760) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 1135039055815114780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384919) (lf 139653412798566) (lf 14564384919) (lf 14564384919)) (node (lf 3211529) (lf 1022431477910601798) (lf 3211529) (lf 3211529))) (node (node (lf 123156108083344) (lf 1144016568994218042) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 11543412780) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709622460577) (lf 124807187226684) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 7231979437793722482700) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p40306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc987531987621cd439b8431260e3d3c90683ef19b54c5e6ba87351aee1d3c2f78d62a62b1c842d38735262735dc3a78d62a6131e2c46387aca5cb4b9438f863f0c8e19243908d7507d21cd4394873726121d3c6b18a2919b635bc2d386970dfe34ec98192ff0dda1aec188831518664b8c20d930f8e7a4a043a353098e6a35da972cd750e6a4b9413f86470c7e4c2498186bb261e35da988c23926094c3e17b87290e6e28a466d8d6f25fe1a5c37f8311062a30cc204828708360eb4930823919494c2639b9308a60b1cd439b843126094c36036821f26171f543bf5309876a102a983c7350e6e336c6bb841719494c161298f14a60735dc3a78d631452150c97f530194524bfe516808c8f071674036878310e54bf61af840aa5f701b429492f3a5e61e0297cc49b02f617942ce92f78a524bd643892f39182215a978c31501194b966ba87350d6e1ad438e827b022212bc0c892e515a14bbe33a9231011a014c17a52ed8f321f5e46087d695a32b44569808ca5cb1d3c6b18a29145a4b92975c10501194ba628884f1087a1212973c8dd25a64b12972c27b0d6615042a1871d1103064404641a58e02155c2db8881111620ac46f83cb0cca1d1a0d1c1a50056068a971cd750d16301a970c30d05e116f61e592d90b794b7e1cc83910252060c0b052dd84c2087219fc33f067a4a4a954c73525514b6e3978329033a477c2db92d9905a20c444152d78e6a1d22433c8c310cd152e2a588a690a3222c42851fd8e62066c8fe52d5906220b2969c8b3113949d6398841724e94b4623f8622a59f47b446452cd8e6206742dc52cb8222153c964c08b06411cfe39b873ea4fb181493e52c782060382962c46f0c354b0e32692c184f60efa95fc0b108ae137295ec52f0a214a86256808c914f21ec45392a0a5771f3495cc78300d94ade460881aa56b229c466884c903f221440f52b38aae15d23bdc77b0fcd232e455866c8eeb1dd446552b1852619e292ec8d710f12226042808903f107f623f81fc8ef31de444445ad80da49741d345a98b5202242d6431d84fa0c5a18cc31d01060c62957c4c9098e00da30fc6050c3d4ab6303847f0c4d4aae2609236a55310ac3a452a7885a1d22952c6070c16093a951c879114a4a862da86cd0cd94a7e3bd88a50cd94a7639e929b8cda232446b88a48fdb212c44587eca38f22048e391f8a53348ec15f830d049d4a5e3bc8880a52b233443d5293898a130c01b52918a9621ea947c033034111160538445026200da946c403057d4a2e315861ca513226c46d52878c12182c01b484991662122942c6810a2e12dc05884daa50703242885281a4c6235293fc6050cda229c3ba88d90e8d1fce30e87f31137230c44d43bb877619b293ec46f0c3d49ee44e88b310d149e6084831ea4c31d1c93082d4a4ef19b443f88b3115547a639782870836066c8f48746a4eb0ca41e3527382a6077a938c28706520f3a937c5b524db136c935c87911ae2112934c191077d499e8ab90ed038a4462932c87924c7235c46447f591661fd2930c7f51166237292fc3a500da497640e878391621e0a92dc43d09054966023826d040a08aa92bc389076d49560868200a4a7015c13782e10499030602182bb0181494646387c8824f03cc0f64125824e0494370524f86620f7a926c08900e6093c186864ea4970cbc1c952498af21b828c1d183230a123c8c351838922126c8c15247808a062404652458c0e19e2921c2050451490613c86508883016422084c1090148fe2f98546a47b45dc249917ca47709bc13682bea473142c2208480a46f1cdc1468678a46b06442599230a467130433c513f84b6098489f522d80ae48b2918c05704e202320a3c123028d48be0918189028d48b61288035090948ae2c186e0a45306340fb5227894614142a6522580b2129c04651898d5a1ac48c4522385760c82910c607243f1cd4370521d857a484a90dc36b076d486615f9212a42f0f540cf5215820e07da909c043018148464668898a41f1fec3eac8c70fa9004602b8010a41309b4904520d876a3182905c18d03fd482602b820504a1002617080088023094400f808c8013015c137825280030044004800100da11c43be8839918a20e2903c825119a1f02902c72b240216e41e488790d8a480e3bd88c90e794806395882310561dec3bc88c9110216dc2dc86c30cb61cf28ffc419019e076a8f3c7310972066c8f3877b104621e48fec3cd0da216ea8f3c7b7108a479c0e0477784360fdc3bb51fb8e661cfa8fcc72d0e06108c3a351f7896202328fad1f50e7a23243bd8823116a0f1c33486d2a3eb196432e86d3078e47ce45c88c3104d211e8ee87468eef115c37880b10c06185444787770fd2211c8ec866b09b947c604085aaa3df212c3368779115947b646b88228a971dd446c45458a8a02142a551eb8a2a12dc26d51d98d1a47628f4d1dd0795475630186f30d0e47528f3c5e909b54796198836aa3c71ebc4608798a3c31cb420e819507e20a141e551df833a0f3a8eec8d923b7233441251d981620aa28ebc327078d475610d8614a3a71e5446288528777233445343b98776021c1dc51d186520f328e7c72f239b15542da51cb8e5e06741e551c991ae23528e3c77911bd07f6303824b0c4d07ee0fd808103f9193604080870641192e325808b0c99) (ReplayFast.packedGroup 6 0xe544d589cf1d5638d475384f71411273e339805300b2144450489cf00ae014c4e983751e3e13dc72149d39e8e13dc72549cf80b2015c7a183751e3526ae2c589e313aa276c4e786971356167c4e9855708de4b9a537c67300a60164288805700aa18fc36c8a6f072a3bf47ac8f391c9e3c447aa8e9f06ea13dc4e74efd80aa1b6402b83951dfa0fcc5188975061a3c5277ec73713d129be31f87370e3629bc4f4805707e628c4972830d12e929be36b805500b2162433980530a223d647ae8e4f1eaa3a7c27b857114dd204e76d854b108e483477e8812a4ff49fc5fb83ef17e149fe1f983f918a127d60f787afa5de1eba409c8130e421acc37586830c7e192430185ef13e9498e908813f24a321bc3d0c8c70f4127d639a87290cea1cdc928805300ae27d417792e4a4a302341da83b124a21d3c6bf8caf1a8a31ac6b08ce50e0e0ca41f785550da61cf493188b4a4a334e46b68d6519b2355462f8ca30dfe155419383ef082e47d2908c4970b394736681877e9ec31f2c0fa481390263bf62a185370e6a176a77cc7350ba92a5618280d1100222143ce48138e361acc31f86490c5217cc40949f595ba1d3c56249ab93ae1d3c4f148138d06180c40985c09343115492f48138e6a1ca436c86750e6e14bc409805500a6015c1ca82ef13422aa43a78abe934326844d58ac7158a29d44fa841b0d3e1bfc25d828724fd26ae3a78add13c627fc53d869b04721c1c14384bb0c3a484445349a193561d3c4d049a9822e055a409c735011a168c2ea454b908e18fc32486291db6483439a87290db219d454a86bb0a961c8440989a913fa3be404685a30b8214bc2ea4ef98a7e1702572c18502bd1e2e928878a93fb169c4efc543011926a6301805500a6015c5728adb05de0e5434b86ff1352277c11c92890c39204e39a86d90e6e10444098ef9011a06141c989fc9df3104433a8efc8a972a5435d88470c92483433a854b0822204c77c83b1011a3bf608282f10e6a1cdc6718d8b083630ea77cc7350e6e27f677e8d8a9027104439a86d90e6e015402b8ae513fa0e6420b89de900f230c409454b908e1c6c54a86bb0c7e192490688070a963d8403983b503060ec477c85350a5e170277cd1cd1df2094401a8d7d0dae120c2c48d510e6e10246718c0f1a6231a423783eb1ea9152e4038a950d76211c31f8edb0e6a1ca439b85371b16357c6718c0f1afa34c434b86ff050a1a1c25d854b0e8d4c5639b840c900f211c54a86bb0c7e192476d920d0e6a1ca433a8737262a201a98bc6f31173230c45c86d2900f0e6c51f8d8b19c635f404686970dfe042c16182c107d2083c1ae8c690e8e0c9c37988d9069e233440353158cea1cdc03983b50762473477c8251040a102c15f5311918221c2983c7c7260b23143ca52ef91821f2a77cc7350cea1cdc73ec43305d92a56423863f0c9218a476d920d0e6e1acc54a8721260e3be40398081076a06240c183b11dfa39f418691cda60a35f461d8239195939f639b8efd062e08bc73e8d7c9dfb338c20b8cac9cfb1cdc2048e7d05ca180c39486d70ce64bbc97f91cd1aa139f677e8e7d1e9e0d3463452ef8dfe1a5c9778588a5134a243a352ff8dfe1a5c28892ef88d21d1c944861aa39b1bfc34b874711ba22cc44e92c51a613be6324863f0e424c1c35986290c061ca436b86731df20c44977808d244a1044172805515b6162428886970dfe47345524ef98c9218fc39093070e6e3be41d68ce3147e4bfc6be8cad08364c4277ccf610e6e0c541178ce30e6e10246078c6907d6086c77c53078e6a362a973c7050ae649ec30d4a958e6a362c2f68a94a39b1d1c9738a789ba32154681c8c70f152a5639b8a951ba2340c55d91cca4c3040c0464a959ad6211c31f87370ce61b6439486b30e362a5467191cd908e1acc906864926061c6c36c9261239a105c20d92ff030a0e4c65652ff811a0c4461d5261a41a211c359864925fe08c417b863f0e6a1ca4339841105c217642d1857d011a040c2888d31187635f434e82870dfe498297fc64926061c6c35987350e6e4bfc8e685d90b4602341888434a607063c980c10d01194bfe36c8411082e0e4465651cd9ece17a476f4a9580aa014c02b805913fa2b6c1ca85110d2e1bfc4ef8a79082e12ec3a388d9119a21ec8e68a94908f483435b86b50e3e4c1c13d8111108e28f47b0ca3f0119211e38e8735108e290c3a785f31441211e088871f260e1b54918862504f6023402c87350e521cdc52389e914621a5c37f92e5061a4bbc4ba8411050a0fcc7b08409075a272c4239274a5cb1cd452386ff0d2e1cdc4f48729132a106c1438f15075a26c41f78327108e0f1a78ac735148e1cdc4f48995083610c44e582391e293d867b08f110c323d5276dd20d262e3b6c13d86490d6d483632386b523d312bc38e4edba41a4b949818d750e6e4c0498a871d0c7e1acc7ae8f590936178c17b87350e521cdc5148d771aae336c5158a2725fe35bc0748315021a0c4434b86ff180e3b6c619828502f6106c8f4926103ea08d495d5301a6020c5498e5303a41a4c0a98eccdb07e6301a98cc10f01194c5e3908d75262b1cd42f69312a6071cd435d93031ae94c1e38e81910e3d483697293170d761ad46ba931526320c341d8863f0e6a1ca439b920d1aee336c6b7930725c61bbc1f786972637)) (q (ReplayFast.packedGroup 6 0x12ec90192a283e300d40218049108e18fc3148edb0ce613c40f88a3c88c327c44bc8a4d152e2a2c54083f3050a1a5c25c929c878b1bac34180450086011c02486030e521b6422b86111c423a04780888f1186233c39e83e905420d341b5896883e31bac34186030e6a1ca439b8a191486279c5178a030d2e12e450684570aaa1844446888f11ae230c43c88a5119e16ec33683c50e7900d60f88035108e19244098edb0a9626ac31f86290c06483435d89cf0e6a1cdc2928461020602343d58edf0f2a33946b68bc3082a169c65783b10e411eae39a873705ca10d23cac7370f2a169c39083b10f562e8440dc42319191eae20e841717311e5666c841d176d118690686bb139e149477487350e6e1a8c3858e3d01e21eac39084611c72214c42c8edf118a22c43ca88e70eca206c04a81a31d65206e02580d3084a03523d5c5250e6a1ca433987371e2a02341888f428a4b3ba439a86730bc21d3c2f18d331dda176477e857d250507c601a8edb108e152c40989ab0d761924301920d03e2149440d87350f56396c78a81cb038e3aac765857f0252058240dc63f0c9218a439a87290ce61cdc5d78bc317761d3c5db85a7011a040c1888e5b1e724bfa292d20d1db6211c2a588130d7626ac0f886490e6a14943d5c1031e220232292c0fb0bd2483476d8603108e152c37588130d7626ac01a81f11e8e05e4341863f0c521a8c385852503e61f2c3e687cf118222c4442881b10b223a4293876500d6123c24a83a50c221c0c44688d7112e2eec34b861a8a4b17a49068edb108e152c40989ab03e2192478a808d241a3b6c30188470a96204c35d89ab006a07c438d863f0c521cd439486730e6e020418a8311081a3c6c2cf85250066121428885de8a4b1b6439b816102920d9c93f8e9f0396393a0f8c035241a211c32488130d763b6c2a589ab0c7e1cd433987370d461c2c390852503e203a4084810306221eac230885710a6230446288710f2a38947168e5f0096024406981cf086a3daa712c49b02f6166c2b585df25d217223d5c8130d76483476d88470c9218fc2a589ab006a1c8429281f10622040c084831501d21cd439b8f8b1c52396c0bd8e250096024472a87c7118a1e5406981cf086a3d9a292c5e90bce3e2a0f8c08d07620ed40c18169248e1a8c38585251f163a1c75581171cd203b472d8f1f1e9e3d9c0e687ab03e13d3e39a873705ca10c278fc7370372102c7ac47ab809a1cdc3e387cf118a22143d588e902ae05543b28571082e3e042878cd09cd3060c755804d076205a47ba8f67039a07cc3e388c50f56055c0aa856b0ae20dec7c0922d1e3d149604683b5030605a492387370d4603ec7ba846110b222c43e681f50816068c7a781b9035e39a2230c5270a4a126c2478495099a3e147bc843d08c13d3e07d8f5d1d3e3d3c24d81cd0a4e496e0f9885911621f327bac7350e6e38e23c0c8c10f0201b27b8c5271eab4bcc0364f478c7e1924314871b1e8e17a478a808d02060c4439a87290ce61cdc7a1c5ed1e353ce60e78f239716106c5d04f1b9862349c6b68d6519b2106c97f4f158e6a3c462d185a70bb13a3e23485109c8701b4985821c9c0f223c46188ce94df060c046403589e64834423864910261aec76d854b1356273c31f87371c0e120c243925b005e00cc2b580351dd23dd40d492c71d96396c07681c70afa273c774870b14de3e2a71ac2e1049d29be0bd85e7092e29ba01ad20d09e6211c31f8edb0a96204c4d58e07090600bc35d92c7241a211c324854b10261aec76d89ab1c0e13cc31f8487090600bc0198e4301f617a42b580350e6a19d439b86a30e1638d42be87211c723c4404681690762094417a8e8f0936166c43888c110ae14a426685c89e2303ec2f48311049e3a3c24d8e9382f629ba747ce5f1ed63c8c1688b8a9c7310d421983110762023271ac73703523a3c71c8587038a38d2747c1cb038e161c7474e4389e6273c39b8e4303524b1c74949cfa606273c3904e939d6638f42c381d11d253bf698185a324c238f2721ce430afa1c82721c56b0e6e1c2c38d89cf1dda178c24d85871d2601340b8859b10da23143d58157023e069c7594e079c0e390a77cc86d1dcb23143d54e258e6e3be2703d20d108e192440986bb1db6152c4d58e251dca1c844e786d70e6e1a8c385856b0b12060c04680e9062a04240818e071f163ba4714849102f6179c2cd887111821f2c72a8ef9837610347ac4e559026483442386490d763b6c2a589ab139e07d47744e07891e13dc72f8e3d1c0e178c0bd859b10e2230442b8529099a134c2338e549dcb390c2cf85c49d4f169c0464e2589e63b6c423854b102626ac35d863f0c9218a4301920d0e6a3e0471293031dca17a475385ed1df13a9e2cf8d651ada355469c86990dfe12ec8e7861b1c974b4c43f4e2590263e0476d88470a9626ac35d8649241a1b5c351870b0e423e142f1849b139e3b9407d817b1c8615ac2c4859b030621c404688c10212215c712852909a613342338f709c8713cc39a85de94df166c43888c113a71f2c0f949cf831a4c024d5c6bb0dd61a0c31f86290c061ca436b867300aa014c02c851114de0fa44d5871b0b1228245188699142a1c149629203112d0de634c8707258a22641bc88b7919a22dc36949ab8ce6014c02c851100ae015439a86d90e42) (q (ReplayFast.packedGroup 6 0x74037804700fe057c55c86071dea3a5400883751de12ae601c8035147a0d0c5148a5712e6086c532801d00f601bc0af807d076e27241fc8079008e01fc3928011081e466c8738375231d29961498a5714c9227640587eb91661faa392c63f0c4a0b8433a4039947a1cac02280470072181c36e8725113a28a44c889e7145e26bc34186eb131a0dac1b489c907d20e6c209832904721c1c39e837d100e233a44ec725147a00d4377872b145226444f3868307de1cf446488d710463a04208841b1571209625d91ce8e4b01bc03e8039254a181c03c8043008e26445178725135e263475983ff13920c5c4b982391e16384c14f8ef08e4b00e43038a2f132201bc03e92a500f6011402383430e4a27241db82391e1a39bc1a58ef08e4b01bc03e8039254a01e401a872515c614945218991121a3aac4554725947a28a437580390c0e28bc01a8e870e4920560d88eb0807328f4024804500de007c023807d006a00e456c87411dd228a44c889e7135e180c34f82870836263412689c9086223b43818329145e08e48d691910c1a187444c889d119a22cc412881524ea0df41f4839b06d93ba656c872b145226444d786830dd61a7c4c68eb313920fa43818421261d3ace022804723c92b6656c8eb300de01f400f8ad9049a23b43958045008e28a44c88a43145e26bc30186830dd61d2434d833106d60fa41ff83d312e619e414184b525393b6e880908303623f5a56cc98d135d00e6037801f00fa00e412688ed15b201ec1a1807d076e01bc00f824d008a011c4c889c9145e108411c8edb234a426c1a591909db71d0421b4ad980f601e456c8ecb8be207fa56cc039006a2b64759ca43085e1d22740c28723ad2b66037807d003e00e412688ed068628f403d801d008e00d451489911486272451787490472057c56c897307f2086c207918e95b325240228043008e0a3491b82c507aa243456c8a2103ce396e87f8fd50362420256cc06f00fe173c2e88a132472281c0a9846f21d123b631f862480732b6401c4897855a19e201cc03914511fa633a823105ee0b5201cca3d068601e403e803500720c5c33a872508120114021804712e60fe410d91451fd242540db890c8e4b01e403e83170d06180c3778525148625cc1fc821b132228bc34f82830dfe1c9435b86290c26223444788d71186225c3f4861d05960a92392c6830e561c92448c5350d751c9651786ff13221a7c30186b70c52184c740888c8ceb18fc35b452588521d2201cca3d006a19d439280390a4a264420d89e68a4b1a0c377872b1cb500e601a8ab9006a28f433a87250d06180c1b786ef0e5601e401c801b00de1c2c20888ed1322279c1f78287064e037c1e385251046235c44688050c2a184c1a78353093205d4135925e8e4b010c023828d058a1c9455c8991121a3aac4484ab98e92290a448c0450086011c55c472587d21a0c30186ef0e5610442148a430e9e2644510869f0e7a234446788c91166230c46b88911012235430987470d961c041a78a130736167c31487248ceb28f434186ef0e5600d433a87491486264475989e707de0a1c193841b1c9d3ace341872b066e0a341f383df03260fa491b84b50e7a232437088d70aa221e42dd8a189d5710944a44e9f8aae16da427c8b3109d39560228043009242cc8ba81b71ffd19d633a863f145e104451e86830dde1cac4c88e871caa279a743c9910d361044341872b0086011c1468429058a290c1f4931a9d03235c46a87469cd3397c7ed81b12209397e0d581b71f8d38b602280430092422c7ef81b1221119d62088a3d0d061bbc3958e2d0cea396a71cc56324c519d60218047051a0b141ea890d1c72011433a9091035a41f2716c411147a1a0c377872b1c5a396e4f389911cab0fbc14383271c9f0f1c71ed203104538b63068043008e0a3416283d5121a38b471cc13b141938b602280490cea422c0d690749157011402184d19cf638740db8edc899f1a1437986030e620a1c19383c7104620a446b88b3111a22ac308866d09a2133c7134e2980f20114023833124520da2712c5fd04013886398828708260f1a2fdc5fb24a92b8e19b922907212b6603d807903ed2ae684b9147036e3faa53bc34f112222cc4054a65866e109c20783de94af010c02389fb861a0a2416049f1854a27b644788c30fd126ae3fa8828934f47cc369498d808a011c4b0c32f12c11fce34d870704721fcc16c4961875a0da2453c5ff0401229610d8ef690e309647924853a39a01b2423c2df05ca0f9a05cc06d239a02e2409c5350d691e56186840e8e530a4c21382f48db301e403e83168a4b149402180471f2a03cc82045258086011c2924675808a010c0248fb30c1a3eb2292c0ed01d63f4a230c047009246348d5860d234d0f162cf871c83e30cdc1c84035806a010c02388470c7e18a476d87350e5219d439b81f10a261acc16083c50a7614bc2308a430e9e2882230c60315722b8c4fd8ad9131a29dc14286ff0d2e1a1c25d88a7119a213444c88d909f618743a380c905a208c417789a6878b18fc30187350e521cdc2928685078a2ae457189fb15b2263425c82850d2e19b445588b310fe12e49668960878b1a1431486030e6a1ca439b86eb078a11822a5c8b3112114965338a5b13da29944bb8a530d2e0a1434186eb07e61d3c52b85351492) (ReplayFast.packedGroup 6 0x43763bf8801060d42ce22b8610a1371a0c39e5097850e0f3a84ac27d0ca5422e08180e4a1030a0c447504d887a1212820c17924bd3ffe25c91ce80df1bcc03743798c0a0de254ac0ef152902e601d80b88b7b1cc42de4feb8e5e49ba7f4c72b23e93e161428f849eeb014c7ba4f1b86163c6a727c33b1c9d3ce630292e693fb15044fe4efd897247f274fc41525b53a0656c92de834b1cc40d24e5f810e493271ac05725311fce30287f2935303ec97c48eb8e0a4b12474c73123bd235e2708f388c3b181430e48cd8e5a3bf2292c7350a49232e39a92a6908f1cdc42348c78372397a462c7311d01230e02689a89183015c71a48bf8e5a3a7a45ec03f25b922ee0c192569167104c93848b18132485a454c10924450f2e39883ca8c23180c308413d807a04f230dc6050c35087e01f821e844300fc110421d807e087222dc04108b51166020845888bb010422e40b7807602da059c03b016502d601d80b482b301340ac4157809a055a0adc04d02b505560268154828300f40a040d18096034206ac04b01a9034e02580d281af012c06b423d809e08f211fc04f047d08ee027823a828700f40a14223807e088a120c04f048104fe01e813e91171cc48e8447380a211ca23ac05108e911c6028847088ef014423b485991ae22a2408c8d710211efe46b87be8edf22c43b747e391621f8a3ecc8b10fb11e3e458878e8fff22c43ff479b91621e6a41fc8b110b120f6458883e8edb23043b64835918220d23f0c8c10fc11e8e46087a29063230441e480f9062203a3f7c8310fdd1f1641887c48f7b20c43de486b911621aa431c88b10c5212e445884a8f87222c3e147bb91161eea447c8b311952026461880890bf230c42f48379186223a417c82f106d21de417887690b720bc42d48a3905e23aa421c82f1085221644288a29003221440047e5910a1f923edc8850fb522d644288e88ed7231c3b54833918e20ca3b4c8c50ed11f7646287dc8da722fc36948af917a1b4a456c8bb0da522a645a86d28cdb22bc3364787915a19b23c2c8a90cd901b63c3806c8eff1e14036477d8efe01b23b9c77d00d900663b980188edf1dbc00c47718ee200623b6c76d00311dae3b58018905b20b441888e10e8d1a3e3478605251521ee20e819d07921b4439683cb0cd61b2c332874711b2233443d85ba878f1cc41e343cf8e620f3a1e4c73107910f3639883cc8e7b1cac39e47478e5a1d1a2dcc72f0b7116d639785b48b6f1cbc2db45bb8e5e16ea309c6030c25185630186148eef1a343bb4f1580a63c52572c05515c93f7e02992c6806b1ccc01a4fdb85124b82060c10901813f56146928c9fa71cdc9274fc780b248e27dbc26d24853e56022922e828f01140a3424d80ae0932127c057049d094602b825084ab015c12a448580b21212244c0590911120e02c848289030164240448780b2121a129c05704a508a6023822887cf1cdc1f340c580860312061c04301850836305820c888f1824223414d808a05320a4c0450291038e02980e281cf014c07346278c0e189a0b0c05502c1058e02a816282cf01540b3416580aa0592072c05301c9037e02980de81c3014c07040c78086031a0a5c0450295057e02a815e829f01140a746258c0e1892311c6070c45089e0238226845f011c117422b808e08aa116c0470459117e024845e88cb012423244638092118a233c04908cd0f7e39b83de87c31cdc1f043e38e6e0f8a1f2c73707c93c7e0298f1e95c7011c5714f8b80ae4a927c2c3f31ef13e0695a866c9ef3067490091ca8ed31da400c4f7581be02847b5c0a30cf13d9e35686b1235d3d76242860908861b827accfb720c606c485e4f438dc204cc7a142998ce20a6414b86e11e9f156c2ae80369e8f3d1c8b785e322e13d1e2f485e723793d0e3388f429c7305dc0208e389e8719bc05492869e7314042f785468c3b1a5c30e4f1f820a140c78a4f1b8512041408582ef24120b0278ac0a301c13c46029805705dd23b6303824b11d90a96343821b05493c06303863f25a13bf634d86ff0e8d3bb6305867104560b0271ec3b11c793ba60c782009d4f16947534eab830a060c3904e878e3a1c7c0c883b69c9f2b640188129049e0e6271ec3af011938a632483af0e3d2b8e03a802704552b6602a805707312ae68168f930362403a46ad04d21ba074488448ab804600940d048798a5e1aea411c5370d751dee32385330d691d26302869b0e0e08e430e47258ef6208a037c603111a2014309834f0c520e6c38f40398c0e23b2008ca3d0e5600d401c8a57002228a44d789730d061bac4c689c900de279c14283f30e4a1d245218e3d24e91c961948a5712e60fcc1428a290dd61a0c39584111c9d01be4c689c914521bac341872b25523acc52183e90e7a232446b887911aa1c94037829306620f9c48688ab03262ae450c48ab9c5222aa392d2a9148625248fc8697145e181c3924ab98cf21b8425a85510b75004601c8a57147a1cac0228043008e0d0c3778a2912e61a0c1fc821b002210244f390951fd20c9c1428ab911ae208c1e681b112192ae6301888d0fce184c152862905ee1ada008c039002229969548a4280230d0c01c8a57006a28f44b983f91452086c53289c90022103c023919d00df108c4a4401180f60d0c03e8035007228a452b8973043629941db89c900f2)))) (q (q (ReplayFast.packedGroup 6 0xb84997520788320a1c8ff920707954f4e13390dca7a31d3c6c153978e6e4e5a9e7c18b029d4f3614683e2a79713dc2bb53c9a71e360a9d8c33727614f1e2c6813b0aa6159a9e2c09f03414f0e21293c18d3e1d1a9dfc1d120954ef609d8350a7770c946fc41d983b2356a9dcc3fd23e54ede2a99354a3e71bb48f953b5866e10a41f053718d0a4dc2285c50b0b114ece040831ea763109c9d7c29307cd4eb625c84dca75704ec2b453a99df216629d3d25d0f6d4e96098855f005e06829d1c60321014e8620191faa73f03dc2948dd1016d4e6e0948160a7270c941bf53798346441a94cc28723953a3e21792d683b307646c28e8f26f221f4441929710be1ef496a88df272617b42df8b471a32065c9ca8cdf1a7e15549cd8d4d0aaa4a646c086e70b1e159c8fd813b2733100463252998aaa4a649cc8ca8a5331cbc94c8c65273b10048fd539b8b9a34b49ab869d19524e646c086f70e8e10442128c372736107466f539b866e48b41f48401080631949c68c0aa7331c841d68c650dea04ec2b484571ae14e4e74781d9272636129bccd3f0aaa4de29cbc3370dc14e4e69f855526f2220c96a939319be4e56953887aa727220c3de9392a5cb162c97253939a7e359c9b48b47032e47ec1f48401037e04ec6325391a7063192747c1d91b0a360c69f85550e9636049c885ef0bda2d1c2e481970b6e21f4441929710ce1f1446988df1b0a4e542ef8d4d09823a3c65493930e413a3e380842302a6077c2bb80c91d1d4e562e68d2d0e424d5c6549393875a319495286831ae14e466c181d91b0a4e3e3a78d66a71b02c409d81c2a7170fb443d537788fe188a99bc21b0de6184a6d5c325117133ce1f788c483b3076466f819d266e33cc2db85d31b554cde99b937703b2337c0ce8329082a220c96a9389a54e0f2299bd37703b2337c19484151b064cdc5a35379a66616da0ecd37706de07629bbd37926ee32a46c18cdf119630dc69f8287083206742aa85b711064b5495391caa70f0ce4127538588320a1c4745383875a1c829c0c65d0e794dfe14482c2a6fb0a24178537b851219e29bcd3771952337c96b819d1a7e15542db888325aa10442168c37050e472c1fa8b469b3b06741e64cf39b3a0674679882519dd4dde2928ca8a6eb065c9b9c5550b6d4dc622b86149fa70cc414c8fd2a6df11a42c4534f89761a8427e4d9d8b6e16e42aa84bb1b390f661ec86e083b332a40ec85cf0ba24d3c9b6c41125ad4d3e6548dab269e220c3e292a9266630dc6a6815303be033c69641d983b2107c9548c36a6d71d646c041d983b24cce0cb8b4683b34ccc95481d8a66716e425d85b70aae4daa0eccd67186e220c3e2936903b2054c999936b9a9a174c696536983ce2d1a9a4c329082a4d229b3d2af0cf14cde1fa819b266d4d9614c83e4a6c7199c2da53478dde1a2c9a35361812e00da9afc0cf0fe54d761439344a6b7066c0d252a58dde4a929acc3f5240221ea9abc69d23f14d560a9858f0ae94d4e2c78564a6a3033c0ef534f8b6a16dc25d819716b14d360a9846f0aed4d2e0bf815ea693220c94b92d511be23a433291f8a38f067474f85b70cca471a94cc5550e060c9437a93490b6a198c333929923f14d26381887d252e22e446f865f23f14d1e1fc873c9bf3181438388b89bbb1d3c3ac8df89bb337643ac874b1bb937666fc874f1bb142063509080a667107c9995345819e1a8416b50f9838a072487c534390b2232295dd2bb03d94d0604580870b654cfe96c85b8a51719a49454dab8aae15546d5533d82a61c24959533b8976033c35084faa6730ca41e45337a4020f2299ac18502c94cce25d80cf0b72076c3e288829913041c2784c5398a632241f68d0898a70fec1fa8c528da7203c36953318982175a997c27104a54cb65b78b7f0eb22df2995c08508bd4ca633585baa64f06341de5325832a0f22991c3d503454c863d0877ca63f02042d9531d850a0f2a98dc5530ac94c3e14683dea6170cc4370530387ca0a4c21b45239eaa148a980c0a101cd4bfe1468fd2a5f3026c90952f38f760702977c19307cd4ba637a88b8a5cf152c30852e58c521c72970d2970b6d4b7e09d81bea5bb041417852db846211a431352d1887a1202966c84910c146b60ca91aca58f189c31182730ca9190e2d286430e39036614a80d905e14b1696c887aa56b09cc12652a787d247ea952c3fb0e794a8e22c882f00d94a7625284a70e394a6645b88d8a51b0fa439e528ba52e22ba8b8c45722e14a2604f80dea5071c7c93fc4b30e4149c6200842ea4df226438e52638306057a44fc1910b65226613f864e90d709ec1db48518976155c44c889f252a214443585bb09fa07442bb52618efe1f9411d525785e20bcc1488250a49f155c2c791cf249b15cc921c86710f948e6400877ea45f06240a5522d85260f7a911d1f50b7120b620e882d10f5485e04f80e6a41b04940a552038efe200418250b38d0a42ca8b8d1711ffd47f646c92951ffd47d6932873ca3e71a2c39e513da24e1c5489e51df813e3f7a8ebc09f01c1474619383cea39b18448dec565235f218c44951ad850e0fd439e92cf0795469e08280e4a33712ec8cd91cea34b213c43f519d897216d28cdc87f109e13ea8c8c275045d463e13e864ea31b12ec2da51718aca451642f887ca1d3065c873c4b90b71) (q (ReplayFast.packedGroup 6 0x4ae096812b0dc150f604b80ff2426030ca0380df287713049bd5439820207daa1bd40d0ee550d62b18117028150b6313864ea857139c33c5429867a0a5c1f2541f827a0e8440f87a6a82b061c0a454138c3208f2a06c7dd0476502e16480dea81316cc04386270ca54ece01d80f70ee511762818678827f063408092a080d7019c03185e903e9005641987a100d6019c09f8143002a086422e530d8bf21aea3dac8430f694bb62b1843b08b148f609a834b0ac60da463943018efe2004180517d896212bc045808922eb1c741de504b8222153a72ac4ed0a9d22f6085854c905f021c9d94819863e09ec393c27d0e4d1f5e25384868f5320bc3d44633807e18cc315930c8f13022c041854c8c8b1c6c3294621820e3ba229ec4930f0113ae045831e89c70cbc1c8447d89c619e2225c263007e01340b792b8887b05dc08b857102b10176a09917b0bda01748ab843d022245e42479177282645ec23e848b0afa16aa21ec05d22ae10f48ba8499091a12548be917722f21acc913843d286e45d221ec05d22ae11f4024843d22f2123c24e917722fa09f4912443d891613a4233405d891601747ee843d22ee123c246917922ea13ac233443da82645ec2be843d282645ec23e848b0b564134a1a9174887b01747ee843d0086504c8bd847d0916112c2d794170c8a45d49128495021645e2296c6b11acd10f6245917d247a127424c917922ea13aca0a405da82645ec23e848b00ba45f491e849d093245e48ba843d08be15f42d5852d09010176245805d22ea119c231843d22ee123ca0f405d80ba451c13c804705ee11f4246849522ee45e49128105209614f4310915105e60b346158455186514f6a09917b00ba451c13c847d008e12348bb9225092a45e429e80590916193c4fe8537281514f62469177282645ec23e848b089616ba097c12f0dc1113608b813e8897504c2be917a80d3081c115405f824a052202ec47d00d2422402e9427220d017614f806b285614f403490891caa09cc8a882030f120d0c10e87db089a4bb48ba849522f2019402f805d012602dc22584530ee2045440c478988fa053a226d2ed22ea50ac14f853d00d2422472a827322a2080c035878d0f121f5c45e821f0686113423e805f00ba052c0a381150ed2024c88352eda8560a7c29e8069211239541399151040611f4032806b091605240a7803302460d0c22f9107043a133404987d728713956022847d09160234012814880d350ac29e829f08fa122c034942d22a2080ca0691751caa50a48258091059a4bb4912808d22ee00a4247941f08bd4bb6a09917b08fa0194035848b04fe50ec8b291790696502410e92ed01a950a6a09917b08fa122c02992a1285250ee2fc84e90b6619242a754398f1a02daa16c47d0916015c139808d281a3952034d42b0a7a0a7ca09917b08fa01a4032848b285a003c0098203016645443c6805704e61e8c950813d22ea0d2ca1b91650e3616caa16d42b0a7a0a7ca09917b08fa122ca19834b22ca09fc38d85b3286e45d4a1692a0a86f504c8bd9435892a17e48bc543380d20194035821d0fb61e9c3c89431827a50be00680b2a85b122c0148462a85748f48be849922ea10f424584628a7b122c29e917d247a1264a0b91748a7b14f4a0691748a7b122c29e809120960414a14d179091e505c8bb5427824605221c2c3850dc114f614f941322f611f4034806500d6122c2318467006610f42669177016e123c3c69179256e14f42d9870b0e3645941d383430696052c8444819853e504c8bd847d00d2019402f805d00d6122c10f87d30faa1f5c3b488190f1a02cc0a49089026e17e42d9870b0e360e9c8b2523fa47e19e2a12c5050b0e1202a0ec099018511f623e917b2827125c8ba849122ee126c8bc848b087a13a422f523f8142038223ec48b282648fca0e9179091e12548bb9175209a11f423154238fb61e9aa10c375040608faa0ed23f091614148bb848d22ea119c2829177091a5072a0bc43d08c550463a587531ad54b463a98bb6a47f504c24592d122f250448ba8499091a45f48bb8487247e0204a0b85f30a99505e29d863f0b5148fe040923ea8235044a09941f25a3122c247849522ee4b448ba5413a826505aa0ac43d08bd504ea0a91752826507e2749178a827123ca09541d89d245d2a0dc7591b1550666978d270ea634caa0bd41122ea505624694138afa45daa08c48b08cd483e032806b0446483c183540f81220352a06c48d22ee12548bc8505092e45ec2be85f925ae1752a05c48b0932125c246917d22f645dc2be84870c7e16c2a04c48b09e6123c24d917722f610f42be8480a80f025c07f80e0a80b1b741ca540384ea08aaa00c27704514ffe086920aa543012495053fda57201b43d8884302b2005423853fb8936179407d8f70a7f30ca47f453f781de03b48ae53f583120d7c1df53f3812a034a9f8c0fb01e241129f7c03d008200fc84c53ed84b609029f5c49b1f194fa60c4836aa7cf182427884a108c54f967c18f210c323e3a3d5c10305ca1eac7ba48858712059231ec77f110a18f2645c38903060ef263bcc7719161bd46e14c778dce1ba463b504d894241329f1c20304394f8615c8228a7bf3a2c1a68f08a7bb0fc458753dba7b60fac1f68af4a7b72fdc1fb8b2ca7b30b940818316a7af0fec57a53d5870e) (ReplayFast.packedGroup 6 0x532c7b38721279e100c14e85731cd639dc73f85e903d607a40208e85298a3a0c028848d239a153c9e9c6a30d664f4c73951cd89da38240d681a31ccd397e8a285668ae752fc202855929a6526c31994cb1ece1c842c586290276318437894db1d56168c62d85530ae631543428457239915ce202860718c61c1450f840318a21cc436e86010c1631740cd85b710fa219c45c8573065211bc6248c57072a397c43c54db827626c4338808d0c9209e413e8c6505823954a6d8ed50d623b9aa70d4d11dc1537628e84571ee53d9e38d8f67004a01cc4d889110296539c5154f678c1609fc115860711321c6c3388e3d248e28ac7b38b43167653642f38f770bd2115c7c48b370d6613b41604f6784fe182c1158f6702765364a6dc1e71725536677085631dd53d9e13f860b0c0e09443388c9d1a7a3d9c7698eeb0472178c6158ee7061a0bbc16094d78a12501a7b3c1e7176128ae73585e71d1118ce20294bf29a6526c2ac86710c0e0a7438f871d29b2022c03a807d04ae09c413d82772982532ca508e5529ae5334a6894cf0c1a28ac6b88d6f168607a40f5863304063d9c78554d9880a52fc38e93cf0e3e534ca4d855908060fa474394db23d25364a6e94e10d6e0aec18694e929d638f2a76c13b08ae39faa75c9e7003a006c0d38a1903363ac473381b71c1953a638f839b0dba27a44d88ad9132a0c9c3798411118a209c404835129cf04ec50854e58336538e2ab85b6a9c352fca69871f080a3a1c2ac949b0e3a4f3ca6d91e929ba5364305822b08060fa433886071caa0b0418f88cb29c252844f48a47143a28c44a586ff0d2e20b2a70c6070036007451989e7145e28640d3862b29bf066c76754dd9222243471e54db9d0e182c115871d0d6a536c25594d7299a5344a67860d18c22d0c69d813b0bd23a12a6dc71f2996535ca6694d1299e1834a6cca2d145238f2a6bced11dce535c77054d3880a181c3058085010601e447194c90456532ca698ed11dce3b84a6a864f29af3bbc30686ab1ae1535618a86baa9a70214a65840529921564a688559080a182c041822b29925334a5f84030bd2179c7c493cf1d0a534c0d581a31d91534e5878b43069618347a2871b1f1953462f48f72a99f17a47c654cd8bd23c12a65c60908c5532603c80830216044477654c79dce178c77554c58c0e18242be848486030b34180549ba96e526a47cc5e70bd23e2247bc8f711f20232a5fd4bf1691530e34d84cea97f156420194bea9830c4c13f86b6a97f33840d181fb177e52f60ca81e71d6152ee1ba8e90a9130114a4454b99e123a2c1a58f4ca96f01e403d8200a96b181c5becb7716fa18ac5bd54b38312053a5b1c60716ca2d8c3158b60a963524c58954af91b2476c1e454918c0e01dc03a864e8ab335a4a488558a95b19c41608eed0106021c13c82011ddd52a650f8722a94f3bd43068f3ea91f523c0c680790401528e0858e5493a71e044e95239a4720bfaa4bcf8d0d623cd2a48d491292e100ca5154a5836e3a2aa51cb41176e068c0ca841d1d8152860c8808d04f6529aa4ec6071aca30c4651841b04723c4aa4dd48f1dd21c82a4bc4050ce2181c30594a12936528ca4b822b05820c348c7949ca9371d0420184350b860aec3388f11057a010ca5494a10e82100c33786070c1221e405e80bf09da4a1ca4d851105de1214a52857d143e1c72a4dc6711e221b7417584330bb2526ca55c15d072952a63a085daa92f528433894970612529e13b82c0a93b1c7c7438a2529395296a50808d2462525aa51c741080610d2a50c7410806101403b807f0112022c941929d23d222eca50871d0b42053c2ee866f0db61b7428881a3086a04cc06e9286a9431014045928311764a743a086db0e3616242ec549f8c8e1ad28f4c4b123d152763058387075e08aca4d830b144238f2a4dc67105820bbc02180ff1c79526613b822aa92f1c7c20286710106021c13e82790c920b045a08c5f1ace053ca4a8e731caa1ac47425495827634e2a49ced71da20d2c735549188063362a47c8e32415523618686b68ab3100c66c8b410ab2066c0ca8bd8a91709fc1db54898246288e04c9286943f181c04480870c9d238e041810d020e3bb22accd6d1ad210141f4873925ae104462f8559064e1da644192d50791156696b8411143e288c6b18c5f0ec60c9c47183c923da35542dc85b70cb612f425f855900de084c3b45487897616e2a42c1110a994ea61db83bf06de1c2c9d48158a9071f243d0813ca90309c4128547f840a089aa3ec10924254ad631392b50c4551ee0c58146a89b1b94a265479821204442784c89821e3222a3bc10d1dd108be13b822ea8eb044435a5469807219d4a39826f28d151ce31f86b4a8e314ec35a48eb8c0a23aaa37c6ab09f151b60c181649ec31e047b0546b8c0e48caa34c111062d519e19b83dea53f135c28986b48fcf4a7c3f354658a9621faa31c61109ae212e4258892a8c309e4117545f864a2162a2ed22f0e41516e42784f88aeb1b1435f86c3100e219c1bf857528b30e6c2c58720a8af1cd4a2ac32f0dc1514e14283c6a8a30814126544f866247941b281890291513631b8610a897063ca24c10f03fd3f4e39b8fd28af704ac0c2816115ca0e3e2bd838f0dc1511e324944580220232a21c2d1047551061a5821c8883110433c543f82c6))) (q (ReplayFast.packedGroup 6 0x192c50f92830e42053c8c785f91cee52b47938f4502761ac469f54b58c121194a5b8f3e96f352d45bc863716852dce318863716e5531e35a85f92935321e3158c86a98721dc2ce549d828e01cca444dd5835a37520f5d49d03d607a420184050c121c542df871f08ca530c0a68123169235cc6708d5d1a3635040cd84571d89530e38a94c18c1211945a48d7318ce346ca768d40a93b07ac0f48403080a182477785bf08ca3deca4e8e8b295a52e415e8e2f036e52de59b8b3b08ae2d0aa56cc5918c2115c62a549d8e3e4f3c0a6949b02462d2467094df1ab9375e0e28aea998705fc6614dd581e6024c0e28dd381661e2e3c581ee998704840a541eb83d607a43038b270c96194413e8c758bde1aea593c5ed0e41133e3588ef283d74a0c25684b10966022420293d303d2100c303864b0b7e1aec15d830d029e07ac26787171e0e38ac744834b036e2c3a267c6010c0e35ec6b98ce11aba30e468d8d410e6212e434d82870d0a49dc7ff41eb9dd639aca49871729b231d20f4c4050c0e07ac38581e9099e374c6ea8dd71dae3bbc593865109661c5c7754b27899e375420281eb03d2374c6eb8eef1dae100c36e807500fa021c139827d1da652b4a4e948902963ac40908e91072a0dd46618c9303362c9aa4ec4cf080a07ac0f48dd31baa375c77793d32926317aa47c48f0ef9375e38586070c1652dc47182010112021c0c3822b0ca252e462f4dd583d207ac3038d650c5a358a6e9c4cf03d207ac38584050c0e523ca4c8ed124d23bbc6ea8dd30c6e18346eb8ee10d6a12a625494ca9bab133c202948f03d61c2c9348eef03d23752934c60704fe194404483be9bab1c2c6ea8713298249a477554998c1652627b3cdd51ba618dc6eb4dd58c5a18c46ea4e55a3da2012267c4cf03d207ac38584050c0e2d046b18d650c5a3d9c71782bb0d6e359ca4b94c91caa022404584af29a53d9e0db81ad1d163b3c9e78f952935133e0f481eb0e16100c20283e90cde181c314864b1ece194425884ad0d760aec18684f1099e4b5c2088d6318be359466c8d13298630c28f7cf451e7e134c70c44cf8c0e358c62f8d6519b235b46898c310d2e106c2674f678ce210149e9827d0582021c04581eb0e16181c32581e929961aec2768b411ac6317c69c814f29da344a6d4c02b01852a5666c949d1ad918ce75e8eb50696399a0f4c1eb0e16100c20286710c02181c7b385132992531c6d484af0c66192c9e9865104fe09cc13e86a329960b0412b93cf015613b4061808f0132025c17794f103d22d0c5a28b2d166e2cfc58387310d0a12e434d828723de136a0f4c1e903ce06ac75d8eb71c6e013c1668a94a9e3524c7588b0f18a2066c62e54ef8a0e120aa75c60d1dc1536e0b681568c673d9c6d484af298e07ac38584050c16182423185b3279e021c0c8822b0c663bbc38a8ed68c6718cc74594b90eba319458786b7036e0aec71746338c661adc15d8715294e39dca6d8e18a9d303e486e54dd80a201347524da99ece07ac38584051b52022404584b129a70efca4d520f8056052a6d4d4c703d61c2c20286070c120a742318da90b263bac7bb804129a6192c9e9865104fe09cc13e86a31e0e021c12b8f4b1e423ccc0a78179009e03e474490dd0696115490754d38b261c2c202860b1f1e18cca69822b1e0e183435b82bb1c56526c9fa8e8929b706dc5a14da9a98e10147b381eb1b525374a7494db0bce3bbaa74d4dd080a021c0a794c727a609fc62c85e7292553762028087029e07ac74494dd1f1e4f4c13f8f071e960d2c62c54dd8c52536e31994d386261ada6d4c60908c61c2c303860b045619446d48f771e0e3e3c3068d3a9b53181c38586510b22526c1df8183297e34d26d3c6071b5218b46d354c7880a3d9ca6481eb0e16181ca478ee9040202240438651293552fe36d86070c121624a55c5050905526ea4d93698e261c547a54f6783d61c2c202860726d2523ca5b88e31dd2080404480870ca21ad47b3949b9e9a1c5c7c74f678c0e3d9a9b4c1eb0e16181c2b991cd0c964da47778f678eba3d9a9b4c70b0c0e192c31994cea39b181c35a86bb062612cc32846338c66181c7b3cd790c5a35c25bcc60716f218b45ba46338c0e18c431b8d6e8ab34da45de41eb880a1564a5f94d3293618cc0f591e9096615ce47c94c683d71014a5f94d32936100c0f58043008a53ac48641eb8ae62cec33884050c664f4c2ac94bf29a6526ca658f670e4215cc8e6827d058219245a381eb04e6021c5878b430de6100c59683270e6224443038b4507d253742d58b37017a2cfc943855529b652ac5918df9104e21f4a73d329079952ae36e94aaa9b7067457551cd880a2c3c5a186f308062cb419387311222181c5a2858b299619bc300864f011a168c59d8b3d0e0a154c45c885910fa21742b28457166e2cfc4128b390a5e21e415d84f08ae71014a5f855929a6526c31994cb1ece1c849e793d30ae607a462c91cd29254f4e30582790455473630381b7035647349e9864f04f253341a585e91e894f4e30586490d7608ac15d94cd069638628e6c60b03d61924359822b1dda13b406180991d7a0d2c75a41eb8ce2181c8e641e98ce2181c14e8e6b1cee39fc2f481eb03d2010474294c51d06014424693d3239b193c8c78e5504f20b022b9c405297e1564a69949b0c66) (q (ReplayFast.packedGroup 6 0x27d60b681c513ea055aaaec27f0119556e0aa83a5103e1ecaaacd2d70bb1555e04880eb01a555563e481f497cf2f9c3a58be8aaa7025c07f80c287030e04370496784f248924b2c96712ca0232aa8c27f077d553e091952c8a7b014429e554d803a0094046554b8036008c04652119a06484295dc04d038a4aea951c05108764a8a7cac27f0ca102761af8f948137026c04e8678aa7b15fca9e5549895e0614aa3c57f0b5551fe136947eaa8b13dc069554383a20b34068554183a24fcaa9fc12b02c111ce21d861908e554f60c2939aaa7703fc9094459891a10ec2388459106620ea16fc2df0cf154e62b88156aa6f04641a5813c85570a7c05b42a3854619741555535830a15fc0b055338efe207c1d055318fca08fa096c585025a0582a97c12915c954b60c58148aa57143c24051f1810a47c2a94c25904060882a93c50f23ad001e41e92b9000e11c24e9c0f913a547de08891f69f3b025406848c7918e3e740d78fa8802b00548fd5505aa0a06ec0d78e0caa4b0afc16281090185548e2b88eaea47748ec460839304a154866b1862b1ac9547e2b88d48aa3b027c943551b9d9a179476455118ce25442a8cc3ad2931545e02a80572809545666c8417194553c62f28f4a9cef53c477a8f37069a39daa89c0ed1cb15446162940305852d8e2b18b62aa1f39ac0bb8eea990305ac08b815498ff18c46b74c7d8c0e31f4640863118fd534ea188f7b092a3e32438d4d310e23c22a86c34d27c5542e0bd81731d11542607f9507812e037aa82cebf035a386aa81c04700860b12a80c0f329ff024c05954038c16500aa7ec18b0b6553ee07e80ef1cb153e60bf8121029153de0cd8ce0990f061c1004c85990e3212a7ac375189553c6a788e79068e39b2a78c34906963bdaa6fc4ed01854fa61dc93e90779534e132825f1de15316020803f1dfd50c624e84991ee5390e1018e42a85f50bc0dc81af1ccd50be73c81ab1d7d4fbe07980fb1c4d49b63c0877d0f1a48463d094309b5b13bc2324da79b4e36b27a0c1b91c6138e601e80411cfd374e08182e5063d1f3e3e78e1b036e39e23e7c1b90f9d36ee1c3937c96c3008c03880c296bb0d84a4c4b4f83ce2efa507cf8d0bca3e3a48dc04f00963902487c09701c51f3e0dd8e0886031abc180476f8ede3cd412d8f248edf09a412f8f0a84271294a6241e99d1217947424015802a17b40f441eb9dc206ac76241379dce06ac76440159e8210140f5949903d217842018609053a1ce42df846529664fbc6dd870b0e3a09fc00a8213026e3a247368e7f02f6125c0d18e670f9e38240d68dd50ede398c0e488bb1cf51f3e15d80c31ce6025c07c82611c62012c0e389d28ecf1acc44c444f9d0615c4731413784265264a59860908ca4fbc0b98137089e06dc0d58e2b283a3b32227d4991e0e09fc14e844f1d9a1d9c79982bb1c5637543b78ead039222ec7b4476781f21d9a3b7c0f30126374a227d4991e0e507471580f30ecd04de0b9860908ca526414e8137089e3bfc7088563242203cc43781b71a0650bc71c460f8356167608c8e38889f1f3c09bc17304265264a59860908ca4fbc15d941d026e3cb477f8ec501f206ac3b341378ac604dc69b8cd31676066c75a42138c0e0214a6494d5113104de0b984970ac64844a56859d1a1a283c69d88730432084c09b844f25721dbc074808f018516762b18b6112362c4c5a78b5d0c1e08642ce47cf82e65264a59860908ca4fbc93685631c3e03cc0db87678c0e2d0c0fa890f161e1f2c3e782190f0222d4245876729831a8c44c526d9a6e334c59d819b036e068c7064875911e20a41e6459d897205cc24b92111c7221cc08c811d257216ec07980fb24d9005638e870b293252cc304846527de3b447758ee11cd621d424b81770ac61674439886f1c72247448c891b002a045408c928725723ac404c809f1c1e03ac71d48758c12119477084970e1652cc73581770ac6167443a88b503463ac40d88e0f05763b543b386070d461ac444c84b11dcd36ee20281eb03d252cc30485bf08ca3d04a4c926929823b447758eef1dc239ac30687130ac636eaa60c40503d649a40f494c10bde1ad2a60c40503d653cc93481e9296618242df846529e253045bc8f8f1ef6158c59d54c1836e534ca0e8e2b298238baa69c1ab29be534aa79c08301020efaa78ce8929823a2aa6fcecf29831c4ca6054d39f1e3a2476681ab16f1531e044808b077d52d60c081f691c701e447153699cf6158c7b151cd879206fc7aac7bb105507ae0f58f418be207a20f5c1e90bc21014303860b0c120a740f58ed726d21a8c2df84651e7e0104a5a93d31dea3d0415d827d061a1acc7aa8e19049e3d148f7872101e63c3424a8529279e013c12c88571cee05cc3c04f4180821a8c76b86070c123c9c35d8891261a03e41308541060e3d2c24187fd02f6125c7a080510f013d5679f80410d46181c30582bb04fa0c343598e190ca2093c8e68f4523de03cc2458f0d1e9614a4027825902f63d52a5ac1e926d216fc304846503d6181c3058f4d0e3e204c35a86b7298e150415b8313061a120ca53824f1e82378430c8f0ca6d307ac0f484050b7e52d4a698f4d0e3e18242328f3f0c0e52b4a6f813b1cee4f3c9b48d811ae653b63158d7aa9bf181c6a08d3b0c5a34f2a69c5bf296a18242328f3f0c0e) (ReplayFast.packedGroup 6 0x48b6215922ca8bf1bf4a2f544d802a4dea233c4ab08cd46f63738457237a51328b8c55522e1227ea63889e99ff115c67f566b80e200dab15c5532c55135e42484d6acd3060c9605667813603127f4c3290dda3fa2b32c28d081d5886b1083ccacc719a436783c69fd3154c7f443e387ce0f8c198840e88b7183422d53cb82a61c249e581deacc34da47b4565f892e563ab2ec6a1111d3fa63848fe8acb7015c02c8626a7f31bf49fc4dd19ba21482102c205049d1e2e04980f3035a1e2ab2cc03d008215a2b2bc857106a116ab2ac19d1bed58b6302962c9b5302046d45653824a0532122c33904895946431880cac9f1a1c308564d896e4feab25c84b275915962b28863115d59260cd963f2c8f4b641e55645867600dab21c5bb0cd60f2a9a9c55326a5513622b944cac8302640d3563f83365842a73d25d23da539ab1ec02b029158ee3de81beac7303ec4fa56378112021c32a53a7ac224e9c0e155cdab9a5842b1ac8272c6716ec33388b8ac631934b03562f8aaa066cb149610abd71894af58626ac5b1c1445c47718fb61dc284fc5550d2a0a1c398867f2c22427c36386cf2c5158ae2c78566ac531cc443e888311724b5433483ceac4f06742de485188de2144475509f8972427ab12c6770589588e0238043058d364e33f867b1b2506a609781a8ac431b3c4474dab8dfa36aab0fc0b10d1a0a9ab0ec08701020c5a84fd2772c213fce84f911903623fcab0dc27b062d58660949590ac2f0624a1356158366440ab09c28d06620ffc1f252ff87fe4bfa6fbc555097616ea6f8c6812101379e6fb8de70c5a37c26f9c6371be5582e37884572c1658462aa960f897216eab06c09b01855496a9280990589582ea328614ac130424063560784f60ef2b02c6f10cf618dc2aa845709721844a3285baab3b109cace528f805e4a3a981d30307c1580e036885b0a415806138824eabff49dc2dd55fd82165662afdc10d03ed57e613e83209bcb18c46f255f7825e0682afac08525913f7e1768fdf05e900c619e803107cd57ce34082a69dfb0ef41b4461fa5a6187a336c4b90cda223c96a887f1df957b601895ecabe34a5c2dc55ef81320312af6c3312bda048c8f2940106cd57b6198944f0452021c13b814906cd57ae2538654abd304840b042458522091410655e785ee1af2af2c6830dd6184aaf1c24904195786023807d008a01ec90d836cabbf0a3415f5223806250a243ac73110e931c614694668fd31fa401c4031805a00c40d04c6d8972488a3f3c2f905061f9c15349df98e212e463645418a82277aaeec62b0e91576e19383ed2649514e19383eb28a52a562188a94a81312cca0454478c8e511a9b2c73726c9576610986e0a5471234951541f82ea507a9fdc17b27f5493e37d924ea6ab1c249aa42998e6e0a627aec0591eb93fae25c8feaa6371bb498d49f5823e27d2abec25f2af9550e04a9542aaf705b4abd53b78e124eda8b8c6f122e1574e19495d2ab7705d4add531980aa4c62a9bc1752a6d0aae07a82aaaa8b03c4aa24473893211caa9cc1712a71543612c950c9bab05b46ea413f84fe04fa976c49125d950d60b89434a827097ca09544184c65102322c27f0c894f463aa93d0a82f12b4a0b53dd87d64f729ebc3f927ad37763ad8ddcabaf14248d3509589624252acbc4c52b2d55262f99548a7c709649f1544d8cf65132a80c1ad2a01138e1d684e291d71a64475540f81d6503a9f0c27527c14fde07893f6a7e303f49f848858306221230ec6ff0c39230e0b588c2918309bc46048b38e6222ca454c27b115154ee04b953aa8a309b4a2844a18942505a487c0ff121d575625594ca9f6f011c7db55d3850a105c1e355d18852519aad5c3352b554dfe186937eab9f10148fd55cda5b20f32ae5d2910e8d572625985b2910309ec44055c784fa1952929c38724a557160c4805ea7fb042c063400780a215c49fe800700061ec40ac55c3809a05c43c0421f84be1834101821e9ed70a547b555c1820a14248eb55bf82125662adec1032511474e8e98520ab770d2c0a155b9821613b4a0e52c7a58e192aa25c5ff289556de1748678ab6b071c7ce55838316560c0a455b382220c82ad8c29f15e956be8fd85caa3ef09f48fb40a5814e029433c50958d664252ad6c18b00bd56ae1998036a633060498c530b8e6e4c2a27cc66b0cca213c96984f90d56186aad4c333066a4abaad3c2df2b4b040c7ba55a3896e135a9a1d2a5064a4d0aad0c4a309050b5e34a82d69bb71d446ed559f87e62cc2acec3372459566e1f683c8ab3302649095597817a565614780a89e7311bc3158f38889b05ac22655938b0e0582ac8c1830712057aac7d2b910e6166a63cc719069631e2ac6c0e102ca17340ff558b8122562aabec2d12af9562e07580b485670acc33c5589802e087aaafc43b2abd561e101823aab0b11f40615583804a00740c584af01191e2e3c580b4ab03129404652bb82da4aea765c1871d9550962519424a4a349442cc557f8be207eaa6fc10b29bd55f630c8240aaf706ac0e281eeaaf30dbc217413186960e9a097c131025d55de1b7870b074555d60ac95738f6a11d2ab8c4f301c1520ea4181f4aadf00ac909556d83625582ab5c4ad08c555a62538484aacf1aac294556589de030aab1c1910e3612cc2d75561812602d2aafc48f08e1))))) (q (q (q (ReplayFast.packedGroup 6 0x4bcc69850e7a64205022b2c30d112113563a9856509aa34e279dd33f079113563a887330aca0fa420b87410dfa1c2c194873107820dbc8738343073e0ee49ad8015167634dc69f819b07924b5447092f31a4214d4448830d055a0aec2188c2b24663fec79d91b90d3e0a1c68684d50cd94d6e1a19642a1cf439cae78c58a1cf0fa469b8bff2ba620ac2df8b3b252e34340cd90e6916f066cb0745658aca0fa4373874b082e1bf419494111abe155445b88d925e634c45a5935b28bf17346a852e7a95e2f02456c8ad0e264b9a2b2c5650dce105c37e83290ea61d441be8d5b0b7e2d1cb178d188acb0fa4b4d84052c6a1b9c37e945f102616fc448862905ee159457a8b372ba620a42a590b31685159620b83290aca300cb178bfa8acb0ca439895d30aca209c4158d11252e15540cd9632ac6b5a6c20283e928be1b9c37e85bf2d7e58d4ae9882b252e5b1cb578d112d42355ab63cd0b2c7e3492b4dd45f0e160dbc1dc873307d2105c3a083290782590c00a969b11220c34156843124665b1c1cf8f3b2d92209c99c88c5160e066c61756c98dce1bf41948731101222e44058555167d5b1e62e8b0f183631540cd82872b995a6e20b86fd2d365afc4058805239247b493a96c38cca1d1ab5fcb3f2d5e2ce2b4dcc5d2d5e315ab21c3c1080d58d660196af17f9517e3a98350a5e71a743a3481181fa1df2405c6e706525afa2b2c2850aca5ac239fc28905dd16f6979882a8acb1c94b0f437f8c06115c2b2437d8b7a328c1a8c73f08221b9c37e96352c86517c2158bb718625b0c1f484011682317c1cf832502760d444058805109e4b4c408969b06fe0df46b281530462352431385d308d2349c6aa96c5819e4d3aa2fd6432c6a1b9c6b6872d1aaa15549ce8c5f073e0c94b6183e9168204ec1a8880528be180c6b156c3a3f6590eb1a873f082235aca088d6d08562edc61887571ace3554b218d4924862d029c9c39f2725590e2e98d27104a1a84067887f23361fd442792d30a264d3c35d86b508d20bdc31482d90e9208c43138d64a487155437e858f248558d637e873f08221b9c66c873106525b0c1f48b411aaa15540cd96292c6a590ab61d1fb2d8557ce14383f101620be41e387252be55b0e66c873f08221b9c6b58b4107ea4fe42aa8d54ad435ac414296a110515b06a088d6ca65358a4b1a93289bbf1b9c6ef4bd983362f62b5fc39f2d7b04ec1f68350ad2f0ca43979696a59f0f1c967873cad7720241a75691a772065cb4888c8ac571b9cb1556b984f6491aa27c33106d6048ca274ddf873e0c941fd93bc88f711ec2234ddb9bb2376c6ef56b789623e52b5ac5b30b115ace20a95daa37b163c8de56b187e2574ab57c4172d514d8e46788c9117249749b156ad8a5e1ad2b55c12b02cd187e30f8868ad371bf411c87490e2a0df292bc3f51fd10bce179827324ad376638587571bb14ca60cd8fd3a6520f3a39fd69b1fa616f465186e71aaa15549ce8c5f073e0c945a0813b2d5620141a883e90e7d5aae397925d26c6517a921c153032e4acc92185b6ad531a743a388d9252a2092b4dd69b19b1094e1398252ad3716f465186fd0dce2edc6aa9699882a0ca439885552d2f067463885bb252319ac33389a711d13f4eb4b8d6a98e31054194819d2c5116f66aa8b410b7a155466c8c710822109cb4d8c31176e35b434f81970dee4a443a34c719aaa2d042aa86e718e235242c78fd318be04ec2b3885d24ba4dcc977c197176d3f4e2de8cd9273a5a62638c5bd19b25a646388c05144a28846aa8b410aaa3f4c62f813b07ee358c343821b2d520cdc14c92ef0b6d5aa6373887f10fa152c42f88090c26159cb42c71906a93f4e2008fd28f0f1a1c3c348af91724a5c33385ba8b7b16f46aa85550e5e2d0462f819b02760fb445785b68b7b5a646aa85551682066c2de841123f6573c1f48c05050a5a122decd550aaa5a6496b8d6d0dee2d040cd91fb2b9e0fa46028285176e107441686630b795a16b4283caad4f174c693562187e20a143409620ad4b3edc1ca49ed8cf60be499b89ed05495a8e3a88d6ca95f1a740ca841d295e1d1ab50c0b108ae1a1c2a588490fd642cc26f961f0c52144caf34f55832a47847aa81c2a5234a442db569f917221f42da51458ace45142da569da3da2232b4cd6991ad54c6e28986bca35f115c85991af26355a663a596972d3235b4b4dc42919b15a663a58d6d0822232c6188d55176e0a1c0ce937311064b541e583f51681597625d965cad2f1d2c96b8d6cad2b155409d86e7064e066c1f688af0b7619ac33389a7079913ee28984faad275674a1d840e915f0c9c373887d11064a5c42f880925aa159c1a883cd0e1e19a44575691a4ba4dca94cc41925315a3e370964586725912b46d3fd2c121aeab45c329276e154c432c8b710c94a6e302869925355a26023804506d557a60bf95e8ad0f455c87681cb20b14a7e342845709723ffc43f854b109242cc314929ead0b4b642db5683a52a4d8a45bc73123b622dab40d291231959fe0ca9106816f024407580b6acfb09bc18b567b8e6a4ac2275c08509d559e60cd85bcaccb09f435a4e559caa576a903c195240d598eb3283e6916f598c45b5677a5b24dcab3ac52f2ce713042785671833a5842638c40318e159be0ca9104835302940d4566d837a3efa3f7c7ef1105) (q (ReplayFast.packedGroup 6 0x1ad435b81110a8d59f608182e32cf9239e41f88e6ad43106c2108c8cad37108c65056978e962f02b45c0b110c9496e07d925b0a515a062c9837cacbb3ffc8b8887f0e26593e2a590b2a1031a1c840564b82120c7272ad59d1959212e4258e548bd706fc2b185eaac8710641e55635861a54a2b19c2872cb958be8fa8824ac5358a42dd520587ea48129b1c7092d3115a62aa84570ad149d622b964b26c5187e30f8576934f1cb419489a724e9582e3a68d80abd71c0ca2f55e78e0a21428e0c62b238136f66de8ffe9c0f42cc703873cabc71d6c6b45381a3b61dd49c083ca8487189c31192b504861952ae5d451044a57aa9a7c87f109e4d3a6f5c57f0b5137064128dbda34a4cea45fd5cb117d36e66dc8dc10c5a36f2318c6310c5637aaaaec4a509094dde258955c9fd71a340588fea9cbf209409d85551cbd324620391fa841308241ca4c8f9922323a16dc26f04120b6c1264c91a6ee3242721c2591c8555ee04880d0a8ff0adca3f53078256057a873c2bb2b7d3e760e580ed2af64c1c7ce4e7582ee046487348ad82120c82432d0b308ae592a32cc8650cb222b2432cd450dce2d3432c8d8b09aa339439b86fd0e160dbc1f4840107722194635832502764ef44028d610e5e155442c86012ca639d2ae9c0a503415496015808102954e8e11c8d7ea6370fdc45946598cb22d323e1d34707f2086cb5d88ce8cb31f0c37184d519ca19649d18d1f0d12549460883fd0e7a23442a588490fd64c6c6bb90b31a894c6e6bb862901624c6c30684dd09be19ac28995e72c3d4c6e05882a323b20bdc335931b09b5549668f868907fe584c14681932a4a083c6bb8d612c163512ad1cd61032e2f0aacdc55723194e8ead186e30e16135467286592b3630441fe868b0a761cdc1b794710d764e8cae984c11ac234cc39e88c924ba20946a255d38a761aeca38827d06624ac430586070452194404484ad2c0e13c41b495cdac7a51f29d1c27d0c5230441fe868b0e5630f418b873d11a2152c9d1867728f21124b278d76a74718a496987491afe181ca3586791a6635dc25a93a2ab47566c29d865909aa33941b792ff0d760c3421b46598dfa21943718c6b1ac20c946a283fb0e564ef42aa88051012216446786592549566e3ac8d6c89ab0d4426a8d44908b211492e85b8aa87214ca8054378972223a9fcc3ef18d54ac639b92b0a7cf1ccca2a445b8932116a018c29700614ea60779542a6e319bc9f353638de24dc2859c6f12165364e33e8d92a6ab0ce4af153378d0e4cda09fc053027d19162598644a687013ca1b523d873648f299cc17127514a2e377934294ef12e4a3148b981061952459c687266e086c53b47c38eae36121e0c4571aed0d461a883c10eb20df426a8d61167e0fd42e78d4726da3fa21a8c6fd0dce0f04b4c835106522bac5d683f511710f061a885c311661f0c1e08bb50b9e4d546a348b391661f0c1f683f11abe3174ae78c0291672cfc3e1c6e70dfa0ca4398855511661f0c0cd959b26e51f0e37e87c291670fa41e086fd065222cc8fd8b4aa39f573c62a48039146200a45cc555115f1cc40cd963f251657321e0c8af06a2135437e83291ac2362c68f83c118d6573c5a6819b26723042457c4d507d222b68fd8d8a90cb0e7c635437f8dce180c1bf84570d0a22b2405c75d1b091de62aa93630e7a196432d88b910fa473a1a8c35110ca1de44058b3e90cb2ed4405c73106a21bf4b4a87c38dce5a645754779882a202a1e0c7312d2a2d321a8c3c106a231721e0c3510dce1bf4b4c8b9286a34fe41a895d32b4622bc3ac859303f60f043ac86e70dfa0ca46af8d47176a47ec2a9886487830f042e98d251abe068c5da91fb082a079c0ca83e9221e51342be882b22161de43e185eb09ee076aae9cb3f2b4722bc37386fd065215549908aeb11674db445948afa7f20d443ac88aea7f3568c9fc95d2aa5314ec35d53f9aa521b9c2e78b3f1a8e2ed41fa8553082a4fe2a94c6fd0dce155499085cf17661744a9455d389aa358437384d50dfa15549908bc2ab4716fc6af86e70dfa15549908bc08cd321f444188b925aa19a41e6559b90fa220c45c92d50cd2222a457c4d51ac2155437384d50dfa0ca43988d8b169a573c8fd819b18220fa4142888b104e22bc4155355882a1b9c37e968a90cb10549aa83e910c954a62a983290e624c845d7882510fa22e43018bb886db01f4023804500f60ef41b64e5588ae395298fc085263d395628a95a290173954405544d865210549925339850a5732994cc6518360be45f85321882a5a5a710c3291c4146e61868c2e9fa7476c94a8fd28ee300fc3b895289aeb066cacd4d1d8892185246ec731050a1a0444748b383364ca2309c7332899135699c874b1abe1d4c6b584170dfa4c8426a92d5267e23846a885cd2371135699c874b26422d2c3a88d830ea635ac26a84170dfa0ca4b5883cf1166303c1408c3b061a224415f86b70d7646e410786290a7635d446e8d1d0a96184a994c7310dce155499451fda3fa1d1aa2fd68125e5184e37286850c254d6e94a85b8a67313548fd52e785120c3417644d589aa50443a584d507d2105c99c92e70e96135437e8d5f082e2d2c0cd945f267f4b54470882b252e155c3a386630b754ce699c93219abe066c5a552e78e96135437e832907d234c49738b4aa373) (ReplayFast.packedGroup 6 0x19c4161822502160232ba3c671057e31acba2c8a518214bc6305804704ea4bc411445818c0e18242c08484abd3551c36e94032e4a57a41b357439de2183478b4ded9bda181cb9c57418dba0c3418982bb1f1650b41c8573f895e1ad2b90c6b7043147ae31482192e421ada452c3f9114914ce10c8a47148635b41d68c6b2a321a0c1cd867111a22124b9e8c1129920b0471e80ab0a6614e469991eb1a3d5cf6467880911a2152c375868307f2086c783861506aa5cee2b18d44ae435c8430397392e4237b63038dfd1bd95ce66bf862d1b115c8610c8a4700220864314962d8d6a47a40888e3caa8f1b74303860b07262304a0254eba9d63b42a16c67105820c3421a5339853e38ba44ac121012e4a1a40cc4b32859203e1a58f068c373dfc7b784d31c4515b67058ea909a63a8a1e0c57126710866aa383c11b0a35dcb95867b04320eb4b90801518220d3e2df8d1f1a8a2d3405888651ac108661e08d85099e0054b9083af2e56291c52195470cde086438e858b1d4e167ca6495d5235e51e4a4b42199b0a0f0426780152e421c2c6bb8c6b0cf6551c30388990e36122c25884a7069e086430d80151b1631ac67283ef064e35dc3798a41148a181c6bf840b1ea6238c7ab8f5b0e56178476c80fb02f61cf4ac788cf0ada58b230dc3c10c0e226425384b12e52361426780152e421c6c1d88d8b1aee31ac37994990cf65cac6bf86db0ce21b745e18b4d03ee0fec39e88d111a64b4c3dd880f058202ac40c83e727620e2461e85891aa61c1444a861b0ae23b340e28eea912b3a643588ea890332d340c9960b0385203e38d8607113212c425697290cde5ce440c434f8782181c44c84ad09625ca46c284cf002a5c8438d8d8b1aee31ac37994992e560e6c33795e51e0a2254358880f1de620641a78ce52e735674454973789e217221a7c32707de0d3a267cc6b29325cac6bb86071822086c784889904fe5ca42588321099e3c12b99d73318d55cd673985631e595cce10d8f08aa8f0f046c28d771ada5cacaa3939b0eb60eb4a8c8d8b18d63c2400a973184363042aa3cd6d0c0e192c44c871b2e5212c4593d20b0ae50f0636e86070782192c50f872124fe12cc1ca8b272a8d5cbe3ad8d8a964f181c593864aa35f35dc6c58d451aa6347c37591aeae5b09cc7c557298c0e5b2e04280830c9d379630386092d950f066c297290e3e37949cd8d891ada526c2df95d51a8a347c1e08f7a9bcb181c6f2572b8c0e35dc3158d7e9beb30f417c8c109bcb379431b862b1be937963038de4ae531c7c6ee4de59bca37b2b93c6dd05ca0b8c1c8539b8eba4e6ab92c60b056e5c8e13a8228a94b529471757219b121d5c6c548e391c648a244ec3270de60a1410d82a5113a0d3aaa1cee11c3e3b1407981732a855c7e39084b3231d5c7627980e4ae37526c6c0551d8252547293fc6070c9609cc93f57198966193a93fd27f0c9d5c5e30380830a6e193a0b0c66f011214cc0b084790a215c5698f9713895e15326dbcdb71ad15046a088d6c93db0a0c4f657118d765c3625896eaac172d346a2813b18d537f66bf862d1aed37766c58d850eae36226edc74b2c153766b868ddd1bb237f46ed4ddd9bba35a2b86d70d2e1f35a43aa8d80ae1b1d4c6ed4dfd8eba37ea6eecddd1bf936de1be8db6ad831d4cb85541ba8225b046b45411a822361c3a78d88a8235044a0d570b86fa34e2b84c4b90976342ab83c10d2c354bae25792eaae0b0df46b4507f8bce41fab81c13b1cbe179c0df5701985e0be460156ff9ace1d346b55663acc60f82b7ec74d14655bee3a58a36adf31d4c1be8a84adef0d7c1db56f58c8e192404652bd80b2014c26092bc9be337c443f56f388de3372b78c63f0c4513ee1868fdb0d76032427d56ef99be338c3ab8ce092cf011c4b34a0d941a284404656b582d605b4834534b82424d2aac0c0592b014e6e3aa8d88a67f057cb5a45bd87e202c42de931c9aeb0c9c6ba531d87e24c72332ce4b11350b660c1939a85a70b6433282d285ab1a6c16a4fd38d160ff439e43cf8aae4cfc7e983cf11b25b0ab76c4a309094b3e19386ef259d590e380874691371c1444d52e98dfe1d1a124c2490c4d472e2aa92e893570a1c9a289ab2395137e143964289b3137c32d84d8add7181c32856e987e61a2c142882b11a6066c39e86c507991e1e3018731050a1e1ab73c10f24150b562098e21047226ac16a56e584f208a219ec33d052e0f9aa37c09b01813fee7fd81ad22c949f692e91c90b7216dc33186c90e8d226e34c927c909b1bd409d83528f0b1a249524605813200da1ddc69908de18143c283bb11362134a3788eaadc7011c0228368adc319646574efd80fa011c022807b1df95b7e1b295c506d55b7614683ff057d5b6e31b862d1af15b5eb6b8ca8adb333541a88c9eadaf0d4466f56d583ce2cfa721c04f1c855b4e2e78d50a12f1cc484b445588aa18e430856d1833a3674b67c6d10b6d58ce2ab819d0b754a562e88d20a3b75b3c2dd5097833a12ecb19882910fe4e1436885ba8f83067425d91ff0f824a548ed85bb0da2425ab67c8830f8a077ab66c3e92b394d3e067934f10495b2e25384828c371a6c30d50818c064202425c685109642cab64c283032a0fc4b2156c789c21ad2b5fcce52d770fd45a656b19c0e347a8d6c41923595abe1508c108a8f))) (q (ReplayFast.packedGroup 6 0x6346b6834f07520d8461e43a9843232ba1b0c60727450d3e79085e71da50896303827f0432194404483bc843308641a78a471486089435b962d0e3d089611280151822290c5238d770c160d3c10c8e290452191c1d486bb06c20eb41d88e3d0e3631ac2a0810b021e086c6b6942d0bce3c1a1b0c219044a0d3c1d486bb0c8e532c00a8c11148229145218a471aee182c71482290e160dbc39091af06c2061498c8c6b2dea086c074853f1dfe3bd47688d1f08a63cf482051af843208941a783a90e424c346b68629002a30446bb860b1c5208a436e8393280a2f0c208972d084e33947038c6b06d22d340fd954f2979381e99b969d28a50ea610c834f0c8e18a46bb8225002a30443438a43148e182c714822923f60fa47038c6b07525bd471e91ea9c0f1b741d683691bdb53e4aa349f18212238eaa5921290a312cc2994815902a1be60db81ad1ccd150e13f970c8a6709f4b7544f58c165c8a1d5cf051c22134c77f434f869e5c84ba4834f04321aec11280150c1636246bb834f2e425b9460882190dba5c3413f8273072a0d84635821b1dea1c5c783930d1dd22d345e18d6d03ce3b421b0c6dd2e9d0d3e10c834f28ea0d3c3038d772e72089400a8c111486291c10c86dd06c247ec35a97250bf212bc784888129fa086c1b48c6a86c30d3c3038d772e723e3c6c48225002a30445218a47043247ec35a949b2e4a09ec784821b18d60eac2a096811a890d3e6bb8225002a304434386072e7209f4328970d011212cc1a78d6d046b49542b94225843219bc3038ded044a0d8413f8d771b161a0c375823507d213d4328970d2eb602146a28e071a3e13c4bb186ba89eb08d41f48d8b1aee1a0c5218a4706c208946f68219075a0ec4b7a871b18d60ea435d8543299214cc9a38c1087530bdc18a8311182230f410d9337050627c211aca431b16291c6bb8361044a086411a9519075a0ec4b7a8c6b07520c54ba243a9844a08d41d68c6b06c21c6ca8c8d8b1aee0e6c33882bf18225cf49a34235844a0d8413f82192e1a1aec1b0822504fe5d6cb8692691b12362c6f6866f0dba182c11a9411075234cc2e68d531a8a163c8d784f127c25afc1b543a9846a181c1b0822504fe194425984a71b12362c6bb86831bda086436d86710c022f0c1d48d530b120e246b0946719ca0fcc84b8c11061a30f21d4c6071afe1a6437c88511ac108d63038361044a09fc32884a7010a5c346bf82191eae3d4c1d4830d187a5cb4787823509ea13cc27b80e51c9913d61b0822504fe181c32884b31eb65c347ab80851482291410c86a327f613d21d4c2190d46362c3038d7f148a29046bb86830dd60d84112827f2e1a194424584b31eae3d6c2538f530bc6304430596e51dee085c042961b2b3a339414283a909eb48a476c43a98e5603ec0bd93fb1ec213d494d8fd286c30d841128ded1aee30441d494992e650ea65238225075208621b0c2250432291c1d48219044a2d346f683611d16526463588e327be3bbc7af81b7035638bc767975f2b721ae21d4c3ad07520eac9fcd7570d690d8611283611bda0d7ca4c8f091aee31ac10d8c11013a3b3c5e188e319863bbc0e28eae86c337b433886dd1ebe0d84bb2949d07ca362c9fc8ce4aecb37b411294991e123d7c338976486c337b47af82250ce20d846c58f092d7e5d9671782c52d5d5afe52386710dba52241f296beaeb7181c13f975aaebf042415d90e72ebe1022bb1c2bb21ce5d86b0d93b108195d7e9d8961aaebb386c7a884d31ead5d6e2568650aeaf290c2a09410ae8f1a0c7035741836e3bbab35c3b1288d57a608286baa85b383c76a829f1da1288e305860900f259aa308c22906ba0b0a112cbc32eae501436e8393169a089451183692bd21844ba095171bda0864ba3840d19ca10d4a16819505d65224bacce8d1c6e072c7585757844a1b74ba78a22aeab3ad475d829f1c19288e52182252bd21844ba095171bda19c4635840b081e0b045e1974719865d4c319812914455d4e5a681971ac15d1e36e86070c160e4ca0283d5084e093c1398eef1d5e071476757418dba0d946bb97471b15184611295470c225d02ba8ced11dae0d1c76c57418dba0d946618e7718d51846aa382251bda08641f4975105765d041ff8cc30c2231aa40ac8151cd51846a5c86b3169a19bc6bb8d8b0d061bac95288d10a96184422484f11a3e381c6a2574184325d441129740aea3551c11286dd081e5d3ea7c8368ae9b09bc7c555e9abd2551cba5c1812bf55d2604280832dd557a6a8b82190dba1aec08795e9296a0e52af4c6b70d7612c430395e904e6063c3908650ae233bdc794829f1c3557a630386bb0d6e12c40878273288e1942946cf271dea0a7c70c4f3d84c6099c77948379df63cf41a58e7a844b0864112940327a61ada112c20f008e545c6f682190dba182c1128367106e551c13a817f024208a49789287061a3e2c1c895e9086a4d9404f81611b1635dc0c995e5111a49746b094871a6520de41b82190d6e09e4b8842258432182cb9282252dca1ada112d725106e086435b82252e4a5c4241bc83704321c7c02395170c16191c32496e529aa1aec04691eb9d56551a41bc721043237b4a8b871f041e182c9e986b32dca35dc6c586830dd6579441b88cf251a12bc36e836703165d226f6c62923d61c7c6f65749808e) (q (ReplayFast.packedGroup 6 0x15546a24d93843204fc63586dd1e6e181c1b283672412364a161c2c31bea00546358c1107ee2d326facc6b1b160fec5a642c39b2a04fc10c86710dba181c305836506ce30f41b08def2dca00546c596bf05864dfcb8f4def84320d8409f871e9bd33adc74683751d79365ea5d8ed29b274d2c6c94d958c0e182c10c82c904aa3cf421b8f129b273a741ba8f0e9aa7179c7bb4cf58112022c1de4cb58112022c1db42379bea361209fc237299608dc10c813f0112022c255917498eb32d47bf449f98ea3b8a24eccf5093e12747c44cf5a7d63e3a65dc49309223e3a65acf8d0c323c7263aced30c323bba568c499093e3dda49cc1892ded204e303860b290108de49c8813046e04fc10c86070c161ad435b917d04f60444b92825118ea064456897431afe18645538a432b0131d610c813f0e3a0d8256ec4831edd2a9e7b7860d1e05291678385631cd927c670f8e2b0ac6382249cc939102604fc303871d1bfa362249cc237027e5cfc0c88237027e086430586090d6a1adc8fd827b0222581caa6954b0022291c01b4813827e3dec11b82190d6a1adc088917d04f629ec409801523f64e741af8a451d163bbc49c871d1f1e158c67a8cbb09aa370a49cc27b027e06444f88e2f036e24ec49c8880902708dc4098a47154d204e09f82370d6e09ec10c86b522fa3dec30386090e3a3e3ca0883bd102606240c184831d163abca5f8f870ac615c46d84aa7827e1adc13d82190d6a45f40888191110200449fc4a7b9d0e0ee2522d20b264e17fc38e4237827e182c11b8277045200546ee88ef0bda1c72477cd852e5e35b2459c27b2b6515bea6c8e6a8a3f0d7ca5942378ade08dc13d813f043219bc30396e11aee35fc6c28d890c561c747438f7b1ebe06441af88a91d1638bc459851f1a8a13c422b8d1e9167181c6bf8d770c564954ba08b4c8adf04fc10c86071aee35fc6c2862b1e12525c79a917d0a3e35b43ad8d8b002a3044a5193388a3f0864b708d890be61c72267d4eb1ddd08de09f82190ce21b741f4823706d60ee4743827b057e133c6c2423787d247ec11b827b04e2147c33882ef07d219c436e822507ca048c9e2451f87d247ec10c86710dba089421b83de86c35b846c4423783120fa48fd8219076e0fa433886dd044a513c1f2413f8ce21b741b091fb046e04fcb0b83e5044b3394b5d8d8a827f089438d813f0c0e226494e8361046e3d6c7a986db29f2162474e85711aa508de112836104fe086409f8a1f076e0d0c30388990962122ca48972925421c6c30582510dba486c1148d45053a182c477856f06f24f8433784f11c7208643038caf1aee35fc5228d851a3e115c7b98f771e2e39fc70f851f046e22ca2b7c56f1b0923be7ad8f510ac639e22b7c6b10add22ce0bb81bd24d90d8613f8219027e287c1db83430c0e2264258848b29225ca495082250e36182c12886290cde0fa41af835d06c20c84454829d002a13c46a28a7b1b2622cc47783ab1b2d29ee6f48dfb1b2a1bc4ba348b39b2623bc6f78d9708ae3ddc4598f7291df1bb4b588d76916738e46f78d970a3e115c78b8e7f02ee390a1b0c13f29225ca413f8a1f2542089410c83b706be181c44c84b10e360d842b786b106f235122b7cf891ee65cec7424379ae6a3cca1b0cd85027f0d842f082250e361c2c30382190c1609fc12886290d4631d43b3813f043219bc36d860700aa014c02c88ef13c62b4c56e85110b1229ec553846f1c063dfc78c8e571f063a9424d823701e215bcae1837911ca1bac3af413f98ea1d9c11286470e36181c10c860b04fe094409f8f211166062492392f12dee53540848ef11e1e5abc70948b38c1239bcab5973b1e2d0dde2698e12827f32d48d7860b18ea30f418696e523d6181c10c827f04a219c417a813f044a2c9c314839b1a8a32bc6bb8a4318220dec1bb86f12dea0ed47558c6b1d2a398c1a688b2827f013c63a8767044a0d842f0871b0e16182473d8efb1ed23d9401e817704b2126c09f8edd01f655ac0369369298504fe112871b1ed231d4323827f027e273c9b48a96a3d7290c304822506c246bc63a87672ad630f4172860b061a181c10c827f04a22c9cb7a83b51d5610cc33786db0dba1b548f584f11e860f548fd85c8a3d719c436e95bf07ca103c2df9608a35f31d4112864704fe491c1888c3c996b086465a4f3da74632ba65accb1047232ba658c6071afd31d663a8360964f19c418895e905dd0d861b08d6c8ecf181c3b3436186c2089438d86070432182c13f82510ce22c9c17682f50206482c2b9876789621d9a593c225164e191c38d8cb104fe19c430382190c1609441b086b305de041466594bf08663c44923920b145632d41ea91fb288e0ed4b054ccb83065534ac84cb5844a2c9c323827f0ce20d8465886b31e22181c10c860b04a20bbc08292470db61b7444281330bba0374521928699632c9c112871b0ae64ffc35d4b27844a1c6c303821911325ca48be8b2693c33b542f38f3288a733942098cae86c335b41128453076a1c6c30382190c1609fc1288629187a3cf42b9834f0962226435983611996278c4f08cbb011a208c29f8cb5109632c279ec6071e7a22648d796e70d7546be3038899044a0ed4b83810d002a291ca234f3d810a482a2a0c27f0c0e22644e786ba88a7089438d86070432182c13f8251076e) (ReplayFast.packedGroup 6 0x5baa2c0c39b0bf60e6c2c0817f1dfe080ca62810d000a0b2412e860700fe12c425384b31ee63dbc7bb87210bc6192c35187dd1c3e1fe40788e39aa0e394a3fcc04f0efe563c7b887e50ff11f7602793b3102e1f74ac78f710ff311bc11f45fb84fa5bac2fd87208b0309f4303860909165bac8c787210d66063c7b9848f1ede55a42cf925482ff043412e839b0462013c305804704ea4f84a0191af1c3e0d0c0c3803b074620742c087f9102e497c245817f011a50144e5481781ee03ac7b98e5300a647da3fcc03b04ba0e6c0278f7b0e3e18643fc8f6f011a122c25192b90c5f03dc7b94581821a0e6c30385810e3e27f451896f48b03181c6bd40059c72001477081872bf50016317926102aa160412e804f0c160e9440b881d0fba08ec002820325723bfc07993e11c3d49860b4817902fa3b842fd8f76a2eb013c77f94c504064982317ce3906de0dd49a58ea28b0338e41cd82310c0e05540bf8ea3280a0dd42c08f7b0e3e33243178ccc8b030e6c24586070a66463c39086b31ee6123c1098f6e82ff122c022805502fe49fc7bd853323ee16043904e398736181c8d7917506ea3a8c71c848b24fe3dec299918f0e421acc2c0c58125433dcc8f5c48f1edd38e61cd91af22ea0dc47b191eb1dc24a8473f8eff069605d471c825d009e4ae440e930d82aa0e9a950c0ed01e6394c70f82e5012e03a406f529b8c5a3dea93fc48b15a2124c936c5811edd47ae1cd91af22ea0dd4ba58ea2a35f1b74b928367280545d673f817504ba3bfc101834b04761f7440b83a09e7b0e8c0aac1551e171c2c29984b30e2e3dda4edc48b0a66534a3fcc60700ee0164a8b89db0a663dbc30c8f7a8c6b025ca3e41558e2a3dea0a8c155073608c40a8940506ea097402783a1074a3c2c77f94c504060d1c11d8f510fba1f943fc863501da03cc07c8e531c3e3cb431cc097018118d638586070efe122c6ca8f7b0c6a18e46634d958c0e192c29986a3060a3cb20aac37504ba013c36e86d50c0e205c40e8ee50fba2c9c1208005002605640aa856b039607147298ec52b823dcc07d92b909163652785c37504ba013c30583a1074a0d0ca01822d27a63cb414e8f7b01f20bfc3fe87e1164e090400286350f013a96762954f1aa537ee5ae94991cfe0d0c0db8173027937d6b9284f51ea20a740dd80b29b2b11b46bfcf5d1edd2c9e12e83750475290617a89c505e10b46303860b05920b4412a8f16906f355c10d8c028f7f03b407c8e448f2b35cc3a98d62875309ccb8642c3a4fe1c7a10cc62d0c5636020eeca41038a071c719413f964e086416181dd08221efc61e813f164e0ea433886dd05da2f0c20a8ce507be1e546bf47bf87521efc0ee413f8752077409f87bf883e2f0a09fcc3d164e077420882190ce2181c09f920905da1efc27a413f964e077420882190ce204fc6ca883705d9365659387bf861a35fa09fcb27043204fc161ccb1138a1efa09fc13f0dba0da41b28b2703ba104433882ed05ea014c6f782c2964f0ea40ee8411027e086433886dd0c1600546ca8ce508262c9cb718a4706c230f438f8cb12dca0bb417a83691bfe040c3474b278c1600541168b2703b93656305801503ba4e741168b27875204fc10c83611bea1c7c3148ef51e120dc46588ef08d1f1c7c390818b2de90b0e423840c83bb0864657821906c2365461e81dd0d1e0b0c5238d7f061a08644e28b27027e1c7c39097250dba511c0c58de986d2103a6cbc66f28f213c4aa580c09aff04fc6ee89fd8c0e5c7c38f49c58c0e182c1378250873b365c76b41dd9bf6077410c8f3d08663a920eec2191bf63cf475286dd027e0e744e286711e221a3c16183d518d62f0c1ff8b4d182207744fe87bf0ce21b743058cb12dca5ca450f82ef06d207dca9d934b1bd25d520eecb4d1afe35dc3758dfb0ce22f0c10c8f3d1ada07ec0f38eef19620bbc06481dc93fb08641b0813f0f7e1c8435d864913f9380e7018f0a9e7b1a3c31487be938b5b8c4e24de9a85a07140d68e0a9aff1a3c6c54a419d22074471d483799621efe09f871f0d6e37720eec1fb0d1e0b0c1f4813f1786362c5a68d6d0d06079c39e8ed71da623241ba87bf03b90e761ce975317850e761a186711bf63c4434782c3027e0864303860b106e330c6f482ef04a232c4041808704ae051c75e8e371d763b3c1ce804b081e07dcb958d7f1aee0a74758862f148253a26f4cdef1d820bac6f44def808a182c304809f024600da41bc3431bf61a3c16182190ce2181c41b920927a60bb420583d51bde3b3a41bc3430d1e0b0c09f88370c660f542054ea58ce20bb46588f6c9bdf18a46f7406fa3da01ba746c59f02c9380e1ba8e989bf7365461e468f8586086400a8dfb08023a343478431046e0c64795468f9c063a341618dfb080200541f4813f0c0e35fc6bb8c1119ca3614383828506520f1c41492d30d1e08c475282190ce239f2752cdff0e3d3a366fd80151b2a04fc10c86dd0c16380c38f92830e421924b728cb106d2062ca96954d164e30f2701c21906c137feb9495f89bfb063c2fd4dfb8c1600541168dfb1bea3bea6fdc60b002a08b41618dfb07aa37d45a695a31d6937ee1618015080d364e0db8e109963181c305827304a10b0e65882c323f6364a6facc6b2e6235da6c9cdff0e0e18046c98d8b1aee35845a686832516)))) (q (q (ReplayFast.packedGroup 6 0x45c36e86d50c0e124c7bb94bf1eba3dbc21e953906f63d8c9938f2d01f24c62249cf1702c63a8c0b585fb007a013c3d6846d0efa228436e86d50c0e06441de8f7b092615ac7ae8f6f0be618642d8870b0c761a8ca5144938322045c0b588c302b20dec7b193271e5a03e44538ee088db181c304848b05960b441de8f7b092652ac7b743bd84fe1c6cb8642d189161b7436a8607077a3dda11dcf1702c63a8c0b585fb009e00f436e86d50c0e0b4411d8089032206347bb8ee101e61df416583bd892252fc6bf42d18f2e0214074877d059604140878e531dc2072cabd42cb8c0e0b447b9423b9e2e058c751816b0bf6045c027803d04763cb41658e5301ea1df424587ad0dba1b54303881102ae15ac7ae8f6f091e11b42358f730a122f1a165c0f50f2e2044abd423b82c63a8c3cb823b1ca603ac930957a847708fc11d82411ec508ee78b81631d4605ac2fd804f0fbe1eb401e837b0476320410181d31dfe3b1402387dd2b8218bc3be424184f60b941db93d9085e4a24b094163847e1e5c0c182cb1ec6058c1de8f2d0ff6090470f8add1ca60b9406f802b02bd09063cb82cb1ec6058c1de8f2d102e122c03f87fb04f6060c11f960700aa3c5c02787df026a00f436e860b27c23bfc90d820304b222a411e96f51ef618647b784a509463ddc7b9817704821df256ec79705963d8c0b183bd1e5a205c2458183047e581c78b804f007a03ac0b285a11eee05dc8be48178ff609ec66547fb8c0e18240428103022204247298f731c3e503c27984f715b90ef60c1823f1e2e013c01e86710c0e182417b825b077a0bbc0af802b1c721fec04280db020204142418ee11ee63dbc0b9948e8ff708fc0c1867105ee0ef4177815f005638e478b825b02c6013c3fd803d1d1a3b840b988170ef93a360c1823f0ce20bdc1de82ef02be00acac64e3981d203f407085091ee50ef61de80e901ea03bc71c8e1e877b3c5c12d8163030608fc02787fb007a0ef490a88170efa05cc0bb8ee11eee3a340ff48178c0e122c93f88171ef5485678b804f007a181c90a877d091649fc7ca8f7aa42b060c0b981f71dc10ef678b825b02c6060c11f87fb007a0ef47bd927f10aa05dc7bb857f02c90ef6b9486a30609058e0c1823f1e2e013c01e86070592058c796825b059a394c0af802b01be02140748101020a3b847b981730efa0b4624d94d31eee1c6c7ca42cb830608fc78b8411077a0b441658e531e5a040c96b813f04f60b24208961b076e4bfcb5043bd9e2e1fec0b18f2d04b60ef47b991eb81fa1ac418243bd9e2e058c796825b0ce210441768183047e1fec30395d7077a394c7bd80ef0962205ea608304877b49fc3ef883b0c1250947b786192826005c23a856b02c9058e13d8183047e3c5c02788a1007a0ef40b18f730482205c7bb8177093645f62fd877c902f3dcc38582130e363dbc7bd94d30c32097c355863a82c7060c13d83bd0ece45f4088871d2a9a15fc0b1424181f603dc77092151c3d08fe78b91eb07123d8c1b787df0db61b7436a8607047e019c0b981771dc23ddcaec95351ede00ac1208f7b0e3612cc7ca4241aafa186472982410202502a11fc3891ec60dbc3ef803d0c164a842fd88171ef649fc42a823f04063bfc023949904ee08a41ae92ff1ea24da472980ef01d64d1a9b4c0550c0e1824a8e8ec50786337430c8f6f0a1e161c244423fa88608fc11d8e530c320b24072850f1edd205e95083891ec6060c02a836f009e1f7c13f93691dfe080ca21823b1ca60b2416580df1e5a006c04b954b1c3e122c40b877ca6d309fc30580472a320234b86848b1ee61df407b80fd268f387c9f08f2c8bf7182c031825904b6097c77f8f2d1ef65c949f087670bf6387a950c18300aa181c04292a104b2096c12f8eff1e5a3dec9788898a54303a404283891ec60dbc02787df0c0e1df493f8f7b1f2a546438d8eff1eee080c24d94431ee6041472951eb86de3c5c02787df0f5a00f436e86d50c0e3a8c1cc816b022e32040ac856b264e3cb412d93391022021407492a11eba1df47298f6f059a11b49f64811a3d6204472981cb1dc14ce60b5811702b215ac36e86d50c0e02240c88f5d1eee10f47b752a18dba1b54303808501d204147ae92a10ef947ae4088ee101f207143be8ec52b823dcca9391ea902307fc2fa85f71eee3dcc24d8810a64f4984729810305ca4a2476281c5263348a477052618396313e770896d831a57ea437c27b0c0e182c12893d51f160e2c171836f1ec63a8c72981d719012156027825f0ef91fe6027804d1e2e0e2c75145fb826a3d440de87f904f621543e480ab23f617ec770818d021a21bca4c92c12a223bfc19082a1069a25b4a23486f821a06347b986dd0c0e0eb41b58f950c96276c27a896709661a8c1868f6f1eee178c29384f309ee422c72947f99ee609ec43787c90dba17ec770818d021a0edc90d95e12c0e259c3ee870b0e363dbc7bb85e30b3615ac2b881651d451f7630582770452181c24585811ef61d9c44c94d51ee6259c8f545fb83c253840fa458195a250c424981112b023dba0bfce7f06de271478b86dd0c0e0e6c00291af04723bfc1b4834b16310556086815506ea52d4751415582aa0434118817f0b0207dc77f839b0dba063c0c381810e4639fc1b494050696313a2c0c27d0b02022403d8073139e) (q (ReplayFast.packedGroup 6 0x3dec059829d2dc9049e1ea80470ce2181c1b792091e2e0dd475180552a3a0476177842e8237005c79f8175256e1e8c1d083a7027a050c1b78593022e3ddca978ea281a7005c79f8175026a00f470086010c0e1f243e587cd0f424adc3ff80d31dfe46bc796826701ae0d0c09e83a700161c2c38a87811ef6122c92040d7802e3cfc09a91af1e5a099c0ba803d0c0e182c30493d3045a49641158f7b053a3c5c045853d05fe3dbc16684830a0e394a069c7cb256e1f243ea87a102ea00f4131834b2b7604f41d383a10016004c08e811b0dfa1b9c3c0821d04422164343888d08a9032e0e783bc802f035c79683031dc203e411f80d30196005c3d08d030ce256e470f8127016600346fd82c115e90c0e065810f0879035e06b8c4f047f034c06581b7047d035e06580d301ae08feadc8e1e81af032c088931908da005c681823f1ca60244059829d0196044413d84f51dfe0c5c16487671ef6099406b84930f4200f43388173027a045c751927f0f024ae43cc87b12af621bc18182f4847f11b406b80cb0ece3dec06980170f42014c11f809f1dfe09944b68ee102e6484409e829d022a045c9438ea300f61b6493f815f2cfa0b241b791751e2d11b606580d301d60ef206bc0cb0222035c079931881af032c06980171a06035c0598091077b570472942cb85ca4a2206bc34329323bfc06587671ef60994249803d053a086c45986a301ae05a40c88f7715a21c4c31e40d78686526477f80cb022209ec14e876711661a8c10d8f7b04ca124c01e92c10e161c744538ee102e618f4496858081a7032c00b8d031d8a034c70f81b105963cb41de876701ae3dea1dec0171d8a034c70f81b10232032c3d0813d02ee05ac7bb95491d45035e00b8d031d8a034c70f81b10596035c79642cb81ea049ca7f40d781ae3b841a1862901960634960818d0e3a17fc92a40d79d8a034c70f81b10232032c00b87a11a0605cca8082cb027a0a740938f5106863cb413d81110ece035a069cec50232124c06580170f4211dc77081eb02e604f41a194991dfe0ef4069826104ca3cb43b38f7a877b032c25283bd1ef649fc23644a58216010c7bb8ad105a212447bd81831ede09fc9124493809e1fe44098f1688ef032c085843d8bfa482a165c119002e1e840d9813d06860d34a4c8efe81a7032c0858ec50232005c3d08ee103d605cc09e834329323bfc1a68f5101a63cb413d87670576035e18b8a7b2762101a069cee102e63b1401e80f90f021e640698e532b6a0b341678f171ec60e1c40940d3a9ae032e00b87d5007a032c78b804f02c6034c796825b2afe3b840b982cb05920b347299509087a55fc0658f1701a63cb412d804f01ae00f470f81272a8510f60698f2d01963c5c01e804f002e1f540b1825b2afe3b840b98f7301ae0b2c1668e5305921ac43c08857242e13cca68852685973dcc35880d72405049e305829d053e500477f40d3989e049c72982cb1c3e024400b87d501963c5c0b1804f01ae3dcc681803d02e637d40db8eff2b1609643c087cb0f32034c0e783031ec5034e069851503dd0c0e99381c71d46586476242cb824e394c13d80170faa032c78b8163009e035c01e860b27c2042477f825905960aec87383171d8a0b2404a92291dc205cc0e387810f320342165c60b27c23bfc093827b01963c5c00b87d50f4204d433886dd1ea20dac1a6950d053a51f404c8ec5023206cc09e817302d63b84751970711760bd2093c0170faa032c78b81630f42014c11f8eff12da3b840b981270086025c94381150c723d441a681b90279049e01e80cb1e2e005c3ea8163047e3bfc12c80d7009e25b477081730f021f2c3378e1f09e206dc09380150b91049e77f8259020609ec18b93d905923d8c8ba92d7027e108c093423f80a609ec00b8d030c16011ca4c822927c20d741a1829d1c3e3d440de921129fe05ac762951d1d45058e7b9860b01fa03c407b8f2d1ca6387c31c93e10c6a3d4477f829d2a19032e06b8f7304e23e2c06580fd01e23cb41718e5281af122c16540cb8196204c1c58ea302d609c47c582c90ff200f43c092b90ffa1ec443791eb1e59032e1388f8b0592204c1c38f6307163a8c30580cb0f661ec4400879b02c63cb41718e5303ae55ec06b8e1f09e613dc9f08f6f1dfe379411dc2651ef5058e1388f8b0592204c303860b04c209a477f8f7b2a3208a4325829d0d460c0a065c813070e3d8c1c58ea304e23e2c1b7867110de320479682f1039a074c13082691dc23b1477f8f7b0202549c0238f6f246a10f47bb40178ce21eb400b881304e20e2c1c3886f06de3e2c7518f6319024ce417881cd28723b8200bc135007a3c5c027823f02c63a8c0b585fb08da1df400b8f7301ee129470f4017802e0b2478b81631d4605ac2fd803d009e11b43be80e9022e08fc06584931c3e03d407980eb1e5a3b84729827b031a5c1c0299607063e0054a2240cb859203a43d6883b095e128c2588f771ede3deca9c85710c32032c23b971d1ca5005e78b81631d4605ac2fd803d009e11b43be80e9047e04d411d8e1f094a005c7b944a58dba182c07e80f101f63cb47298ee104f64f8431c818d2435005e11d8e1f02c611b47518f170fbe20ec24984af094612c47bb8f6f1ef615c4a098619002e11d2249cf1702c63a8c0b585fb007a013c3d6846d0efa) (ReplayFast.packedGroup 6 0x162c39088990962129c7b98f6f0bc605fc7298def25de3b120bfc66f019213dc2888d2682b3171459f8d5502fe3b842e1800502b239fa0bfc01503c2058c70f812729c1058e0028e7f035a3a920acc66f030e3224100415580a637ba0a8c6070c125bb20a0c187020e0802065c66f282a17142e1802b002a13c46449212816705b400bd4f91d45002e2cb96810b3500160aa800b000a55fc0f581511c3e3b84adc8f7301963cb407c80171e7e05640ba803d02c63ddc109953d1ede5374751848f2572045c059881d02820e9ca68837c82c7055400580052afe07ac0a88e1f1dc256e47b980cb1e5a179435d852c82ab002c002957f03d6054470f95b91ee6032c79680171e7e17b40aa41518016054400241559eee1c8435d86b10e2e3602065c00b000a032c70f8151836e55fc77040cb802e3cfc0ba86070c1604240a881551e2e09bc12880cb2a8e088c0c08e251ee5054600580051dc207ac0dc90e71ea1032e08d80171e7e04d48d78eff0696002c0ba803d0c0e182c02b826f04a20dbcaa380cb2572207479e40cb8212010c303848b24fe032c0468f7b1ee63aac84a411b809e012c0a8400b802e3cfc09a826704c63cb48d78efe800b00147b980171e7e05d40058ea3022e046c70f8159027a1e9405987d901fa058c7968f172a8e27120acc0171e7e182c1a1834b06923bfc7a882bd0459046e0058ea3022e01340028f73002e3cfc0ba8135007a182c07b80b3027a0d0c1a58eff235e4f4c1168f2d1ef6534c14e86af21b902ce08b804d1ee6005c79f8175007a181c304879f0f4a3b9495c848b29a6123c7b784850ad605641b7837519623c5a005c0051ee6005c79f8175026a00f436e860700aa032c08d881d0f4a088c0058e5300961df43ea80b31dfe0da41a59537027a3b1408a8013043a088408c8e1f053e3cb458c817f07463c2c94d41198c1618240218604816700147b98223007a032c00b8f3f02ea002c729804b0efa340c08d87a500aa04d4338860b0c12011c8d78f2d047e0d0c09e8115001a046401b8ec50132387c059829d2dca3edc7bd86b91e2e0bbc35782cd161108fe00b8135235e3cb40258f3f02ea00f4305925927a608b478b8f7b053a0c02005c0051ee6088c08d87a50196015400b8f3f02ea00f4305823f1e5a002c77f80472a3a3b1408c813d06860d2492c93d3045a3d4478b8f7b053a0af442a8e1f1a06034a005c11b0f4a08fc79680051ee6088c0658055002e3cfc0ba803d069654dc09e8ec50016004ca8e877d00861f5470f829f043908fe02a80171e7e05d409a91af1dfe0d2ca9b813d1d8a0454a8e807b2b7a5c9c0af4223802e3cfc0ba80e901fa03c407b80fb1e5a394c70f8ee102aa025c78b82e301bd046e0028f730fb2046c07e80f102c63cb40a8ce531e2e050e13782e31f15046e01e80051ee6032c00b8f3f02ea4ae40278f170016005c79f811b24b23bfc1a588fe823704d436e860706860da4a0f836f2411032e245849b091e49b47bb4005802e3cfc0ba8135007a1b74303800f000a3b1408c80cb06860da409e91af0f3e1e943d38f2d260a1ffc40f811b1ca6012c07792b90916507c1d3836f0e16482478b93a9059a3a8c6ca927f1ef5046e08280051d8a046400b8f3f01960d0c09a86dd06d2003c303941f06de482478b83751d46046ca5a8ee0823700147628119002e3cfc0658343001e507c09a86dd06d2181c1b792091e2e0dd4751804f02ea04f43d3881f074e1c2c3d087c9235e3cb43d2803d01f207d495c85e1091616547bb818501af15fc2d840cb800a3b1408c80171e7e003c0ba803d0c12032c09e87a50f421ffc3e480d71dc2046c79680f9283e07b41b781c5038e3a8c7298509284a575c08280e11ede0b240158051060a057c57292b90d46287c65d411b802e001476281191e7e05d4065813d0f4e207c007930c81af005c79f8175021e035c0aa8f17138a551c0c08e2481af035c77f80051d8a046400b8f3f02ea032c09e87a50f1e3cb408d8e1f053e034a08dc11b024f13b49fe411b81ae3bfc0028ec50232005c79f8175019604f43d3881f0f4a1f640078607053a088c9f18f171632046c7bd83a92aee32c208dc0171e7e05d431683a681af00147628119002e3cfc0ba80cb027a1e9c40f800f27a63dec38a83a681a7024c07a80b28197001476280171e7e003c0ba8135007a1b6c36e86d50c0e182c304834b06923bfc7a88047235e08ac9e98ae3045a496415e8f2d01163dec14e8f171c3e03d402794ff0f1a1e0429e927f1ede53bc7a14005800a3b84048c5f703f5001600280ed0779001600b8f3f001e05d4305800506860d2c1a48eff1ea2011c1158ae3045a496415e8083053a3c5c70f80cb0166023c04892871ca604a49448ea305920542065c78d0f22200406b400f8c0e095c13582671ef63cb435984b10c9d001600b8f3f02ea034c0f680cb1ec607d4303860b02361e343fe8127001e230478b8005059256f472981cb1d4654f46a9400f802e04d436e83691dfe3cfc0ba8f2d0286003cafe8e1e801f00f414f80b3242225ac00794330ef9050e33895b90581049e00b81350c1646bc7968127045a496414e94c91e2e0bfc16482cd2512394a093c017026a46bc79f8175007a1b743058367024e0e84a0f881d022a002c0068117257222c4751927f1c3e))) (q (ReplayFast.packedGroup 6 0x38bc01d80050efa01b4681885b2996119404284cd016a562c290808f2ae239820f4c0030c1236b205cc0030c1207a405c823b1b5a38ba11dc00303d202e4391800f090a12a424e860908ca128426684ef1c4638ac7138e1900a21c642f280fb047653e4704803d089908ee71180511c561b6c2c48e0b0ae22a8cac741e98ce21b74303860b04ae07a4134826b04ca097c7938ef51e1a08a4b9291af29f248ea0f4c2570c0e182c7a6826704ba098c79a8f251e1209446f691ae817302e40078485000612a424e81e9000a003c079803b0006128411d8f86800b003c00181b7035a3a2c0028ece847701447b041e98172003c3918485000612a424e81e9001e03cc01d8003047606b425084a90c12532c2328089099a0b0c226805129ba53e4741444d80da0ef642d956685873a14a138ec88477000c25482c283d3003c3918003095206dc16140b9801e121400184a9093a283c30081e904763d2c05c84a11f0502e6135800f036e03cc01d800300a214f43c6803b0efa1e8430586092996119404584cd016a02e4006829d027a08a4407423b801e000c2548a0f0c0207a40db85e101e600ec3918485093a012436d86070bca3d1438c826b0c0a18bc7bf80510a7a1df4036878d0f4221dc226858d0476532c72c8077011654741de858918ea3732226c66f089a1664754856b00aa547431ac5110bad18be25080028c0b003c0db8003095203cca8d860509423dfa302c0930076182429e878d074602d2300c00f01e600ec242800309521824a6584650942022426694272a36024c0d680b50f1a180429e8f830bca3dfa300c59504d653c22ffc53f2e5117ee134826104ce3c245ae8f4c84e319c4303860b04e2093c1289231070e044496e45b18c0e182c5ae88711e0609442b8838b1d29165e7088b5d1c31165613582651e8a2d747824581812e54ec18680de82430154090452d8936148497a85968a2b181cb75864f0e161a8c4d444f581f203cc70b44a582f605b4756449380a2013c78c448582f611de0bc8f4a88db095c7c5887088ab03eca89443d9d9e3e3475783a52c710ef636e86070c16093c12882eb07250e967c795231f0d0c0e3038c7d0606086431b8c828747133423243a19dba3b440a18ed30406045404b80ff1cd61b6c33886dd1d2204cc1cc837b21ce503476c836b07be1e7c3e9834d2a1a04f41f88c46801f000cabf84a9001d0d2613f9246860b1aaca4b43038c0e321463e43018bc635a2168c1871c490b363898d8085871ad45bc426f9cee240211fc261059a561a11dc60908ca1334277958b1c4d08ce30386b3231d07ae1c5881282b70fcc39e400fabaa003a0acc07303f10346303864b0a661aea065c609013213bc9959564816701540948118802f14942ed400fa99612b47778eeb01a23b9a002c123299602240a44003801e000c2f88ee08007001473f80171d8a553c7bb800309363dcca7c82d08007003c00185ef1ee5000e0028e7f002e3b14aa780b30a26001473f81551ca603b47bb81eb1d46032c00181591ef6034638e86b50e2608fa001c0051cfe0554729815b10da0344772800302ad056e0028e7f04de585c79f40d18096181c305886d10e64c1477292b902b6055c12b836f001a094406882331e2d07ae00294f91cfd005e059800f000a39fc2f785ed1ee63ddc24d80fb03d609bc79f8017000a39fc5ae94c51dfe08ec28f8f508477003c2f081af13ea4aec0ac823a84df3ddc7b9849b001e17840028e7f07361c5c390859b29f23a8c0ac8f7b0d6a08fe3558d8083d7003c2f080051cfe011498887cb03ea06b40f98e1f0196071c7518e5300aa2252059c005016639fa0ccc6db00aa01642c4416380a64d820acc6070c1215ac2b895691edd046e27685ca8197001473f81c503963b140aa8e52801f032c11f81590e82001473f82211dc2170c2e2873923f613b4a7c851f1c3e3a8c79f816d001e046c2f381631eee553c6eb8ec4823735a43b1872111ca4f3c95b8343074d032e065823f1ee63ddc2f18d690e4200140cc8e7e8197171400a811b047e001473f866f2a5a032c2e1802b29c213c46b492132e5207aa08dc0051cfe046c7bb818b0b8a47ec35a86bb096609f46cb85c282373dcc24d858b0d4608fc0ac8741000a39fc303860b25ae1aec2f1811b118235a478b872116ba4ffc77f94c51dc209640bd80fb00da216c45185290ebe133439c85c6847f1c2c0ac80051cfe09bc1618f7b047e1c4c35a8f7705ff12bca7e42c3a5ae1c2c36d860705863ddc38b8f3f1f2a09fc2538f6f19163a8c2c4951e8587001417f8e7e84df1c2c0028e7f04de3dec1618f7705ff12cca7e42c38e16181c38b85e31e7e5adc7b9426f800a39fc38a81991e7d08fe3038f6682b30564b60813e824304849434223ac7a484a0acc1590b8508860c3944882b305642ed80051cfe19bc43c96ad257a14bc13e9479044235a4b75888929c10886022877b248e1a3a10ec52f0bb5056609f970f027e05645a08755168d07ae0c0871e82b3001473f81590e3e06662e281818a3e47ea0bfd3d12dfd05660ac80051cfe181ca48817f1eee12cc322864f231e3cfc161825704f23cb478b8eff0406060472982cd002e05bc1ba8b27074a1f8c40e4181800a39fc6f78ec50332065ca7c8ea302de0dd4aad417fa92205640028e7f0c0e) (q (ReplayFast.packedGroup 6 0x11243038e3b1daa014c1d181ef02863b4c24f843d1102011c2678ac8887b3bbc74886071dae551c38f83750e2a33321dec5ef00ce03dc00185f11dcd019e03380030be2383a048c4a3297d019e0338e230c0e18241de8151012212221dec0671c46084c0018e0f0c0e18244448483297e02462878e2701e23812033c0670006383c1de8e050122389c07e8e170286384c22685f1087911367048e0b0002112436e818d031e46bc70c954713e238441b4834b29e910f600180b91c1d024600180911c1d0ef60338e0b0006383c07480f101de389c70b85f7077a08040f78e2f1c121b74044818d031e52fc8d78e1906d21c8c7158c791c210ef60788e2701de385c0018e0f0bee15c4a3b8e2a817303a40ff40678006383c0748eca8007019400080f301da000c03393ef1c0a07bc0a18e2f1c260e8c711843b0c3202e470595c11c1a047c0e283bd087a11d43da94da887b0e8c711856b0ae238ac2f984af031616aa1dec06701e602e4705806527de03b470280030286384c0f78e2f0746388c30c95c11c1a07141de80010876014c07486dd0c0e382421e85711c5612bc44091af1c320da4aa38e1106960dd4626443daae6230a05cc0f300ce000c9f781ef1c5e03b470281431c260e8c7118619077a014ca8e80b8877b00043038047087a2b2205cc06701e6000c0768e050286384c9f781ef1c5e0e8c71186190ce21b743038e0d077a386c1f28cdd078602e221ec60d1c210ef603380f3000603b470281431c264fbc0f78e2f0746388c30c80010c0e5c94708860d1add02e670e82e52bad019e00180fb01d219c436e860b00864f841de84550c723c14029809702863d5c78e8067089a3b241f2843d024202e41b58e851eca0d341e181c91721113630593e11e0a5224742950d053a56fa21ec0fb077a3aa4001845502863c7431c8f5701d219c436e8ec907ca06bc09e8f6507320dec1e18b20827b025c05c406781f60ef4305800327c23c1422a81431e3a080c0298043012e4a1c08a863900c203a43e987d90f4a04f475483cf00cd04f67ab804301660484a178e85069a04f21e7c06301d20deca0643bd8c16000c9f080ed0002181c0f794d71cc238fc3068233077a39741e788c11ca210f405981eb1c6e1c8c72481c90e322f8a21ece511cba395c36d8e330b1215c40e68bd2879f03b4a6b83bd1cba08cc72b8001000607bc730860b27c238fc30686071c8218641e7871d1bc10f3e0f787131cc10ef607694d70466395c000800303de398430593e11c7e183402180e90c0e12bcaa48e33077a390430c8acb1102551c7248375198d0ef602b89c51102551a119c50504650e8e2838232871700042248aa70c325d0a11dc70306520f3a119c6070c1256820f7c4b1046507a621d8470800703e427a87bf01f6535c79840018006575400040b985ca037a033c0df05ca3d92000c0030c1255ac000400f9d1206dc715400d9c4e06dc74240058ae62d02000c00f0c0e182c05c800104ae00140338f8f001a09a4132825f1e663c849f082c3102607a41274067800618246d680668197182c3b793e110e1019e00080cb04be001405c80030952003c0f78f1d0bca019a0f7c00f000a000406582650172095c134823b0586018c0f581ee85871f3cb928d931cd908ee338860b1de61844a4c41ef8c0e182c12782c910260dbc1c3800f028607a47368e111df63a5471f81cd2af6478c64041e98c1608a4b92951926fe2de2033c1e900ce018c12b860b1cde1dbc70988711d2e06dca4c822906860a749088dd50f923adc0f781cb039a39040f08f1283d3019c03182570c1607ac7378e1310e252641148343053a06dc11d40cb800a0004033806304ae02e400184a9001e182c5078e8b01965264114834306ba0a747af81b903d238bc11dd2112aa9078608182ca8197018c007800310e211b47848813070e0b24130836f07163db479a8eaf039a050c6408e610f623e743cd8ecf2af6032c7174005800202e400184a9001e18246d68b5d03121284438942710260e2c00681e1141e38bc002843c83c32d7443888130716018c12b82650b2a38442d88e951d6a179405ac1ad13e900367c782651e0d000605c800309521274007860900023e247c780fb016a00346d6818908ca38aca1384cd1d9a16641de8792801b00043178f8301721214007800309523e2407d8f8f093a1824a858e89007a14f43be878d0f42119426684ef001a38aa05ac003095223e40074001800612a400781e10ae6000c30483a3000612a4007844d000612a424e80b9047618bc0008485001e05ec1cd860103d2165c05a877d00da340c42d859905863a0cb0b8ec6858712a430281892ace0b0a302c4f31d0a399c29484f70d5e38c48ef8e72816b1214007817b0736165c036885b0169180600184a9093a02e411d862f090a003c0bd8609007a1df40368d030f42216c0068dad016b000c25495671c4d003605c800f000606dc05a800d027a0d0ca65871d298d0006242800f02f60e6c00184a900921824a65846500ee022427793ef0b2e1df40368d0310b614847bf8e270b320b0c76481b7016a562c0008e590ae254747544599835a55822cbc03d007e00ec2cb8e08890b124c0f594dc889b03a422a93ef012e559211dc0030942003c00184a91f1a03ec507817b093a18247c3805103d2) (ReplayFast.packedGroup 6 0x23d44bb813b08ae428435686b114ee25fa2a3c045008e0be42a38ac1137a086c84985f31509151e02180490b7e151c2f5821b136a23f422c89b28bd7011402189bf125a2a2452c813b01623e922a3c0450086011c0248fe7232a424c2f580b10a8e24b22f5c5eb1499151e22b80b1123113feb638546868f18fc33a96f128e60ab438e92450bf213fc270854680c30d1c030462f86f601e4021804700fa0a3418f82c08c3304ecb1546118dda58ba302c7390e965bf40088a3689470c9425146018dda1a248fa8ffe8be704ec49345eb922604ec4d945b1926604ec4e045958de228a21e7c63f1d0d0dee21e83cf008a007400d80490bd628a42ca897314ae0decae78a33121a279c4d78755027628842df8a031432069c22b85b08b2b10f42f58a290de20f3c03d8079008a010c02380490b2a280c2df8a1914421d545198201121a59d4503869d104a12ec94b878713ce11544d7821b027641fc72f45958be618042ca89c88be728a421e83e9121a1ddc1f889af1d66279a2cac43d145216544c685f28c0318044f38285087a28a43788603079e1c0c4d385551431180621e85eb145211542f9c9af0eee24322f5c595079e28f400896fc8b63066c83a45978d1a4afa2cac3cf2df628f42ca8a3714060f3c2df96f88b2b10f451b8a292cba286229ec9bf0c6e270227ad3b1066e07f41258e8089532acc31b8aaa8947180c98b449da11e3f8c0d8910e89131a24636438b86ea43fa1b6c38b06d911ce309840688b7441c9df90da879f0f3c22d8a4288e31554194819d08db1da42db445b80fe01ec03e8079141a01ec03c801d003628642368201121a06842e291fb25524b5c1f4845b08224dcc441925d0f7a1f1496a88871292288439a807b008a01fc0f38e2d1d62076c1e185eb0b56174c2be924922160c8c27b83c913dd11b696b85cf0ba21044215842d08da23c448f89151212240cb2a936302a615d443e446d88b64dcc43e89491426279c4e48465a6c6054c2ba445b8336065c4a2445988ae02c47fa445588023aca1e7c3cf148511367d49087035a41c21e7ca65079e10f603d807900fa01fc50643cf946e279c465835113910f0e887856320d10ef619796e286f7100c1bd43a38a2e47021d0c45723a90e7609d906887170cbcb44437b8512540a168c05700a619dc17a42cbab1613dc6e842418c1a562422d423da882508ca9b4151987a051620e8c22827b1ebc0f640cd8e661cdc20540b9ae0a2d7a033c2af25f101861a590b08027004c030800303f63a42030c003002617c47484013802617c4030406398d21d2c633406183f6004a00cd4fb1c8a03c479840138026000c36d86710dba182c033806100323b9c07880fd1c763b5404b814300ca54ec9f0863902660a741f280b929663b64aa39751073a311c1fa8b0a8033000c0308eb1023e019c009814500063ac4009860b00ca38ec07780951daa4f840f78ed100c608cc00c40638c164f84000844903de133c758806503ba2714ba693b117522bbc1fa8ed900b70aec09340198002000c771843b1dde016c03180411da6127c10180190ed6210c3ef8473019a08f2030c00300c23b9cadc801280c3004c001806100c603a4305815080cf004c001806100c603a43058067027a3b9c0a8c0f101fa38ec76a806502aa4f8416583a0827b004cadc80678026000c00084490c1604f40a880651c7603bc76a93e103de133c0338163802a049a0a8c13d0026051601594de827b000c758801301d219c436e8ee701e203f471d8ed5028654ec31c8ed3002a3b641f2813d1dba0e641bd83c3192d02e60018ed102863b4c101806301d21b741a18365028a4f8c3e9940d079e0dbc1208edc80cf3ac40ee8be480cb010c305860902c5004e03380f5077a02e41d1809102a2004c7978e9901ea3ccc2b880031daa03a464380f501d639140748001089239cc1bc8b5b036202bc75d845909e6475a009c3a3017202440a883bd00ce03ac00180e90002112430381ef05a2004c1b789c524163a4471d8eeb1dde3b4c24f8ee306f615c476e8dc905ca53ac9448b5d102a2da2009c2d1077a019c075800301d2004c0a1920b1c75004e16883a303de02e40488151077a000c030806500c603a4000838b24163bac769849f1dc610ec2b884752aea2104009953087170b441de800301d2482c74842d1874607bc05c809102a20ef400180e92a8e271421e82d10e46113476b42d1aa8e27140f7872301220544168949b0c0e33246668cbf07160e92226c6071dd63bbc24f871919990b4616891ae887b551c4e2839d087a4952048c6db0122162221ed547138a07bc0448187297e46bc0a8844d08aa000436e8ead1d5e398c74a8e9b087a48f222ac72308aa11942368f2506ea3d32236cda7087a054c5e64465800229142b196811d16113c3068dca88ab3d2c1ba8f20889b0004391860708ca291422a93e5089a3e3a232c6dd06d2181c65b8cb918960e2ca5c44558002158cb40844f197d0e8e05c83bd00ce03d407580f7000603a400086dd1dce3aa472c8f311f12050c78e920b1e8a551c1ba81ff030e3a148d783690ac63c141a58c4a81730e8c03380f7000602e4773444d8c1a331a05cc3bd01710e8e07483bd1dd20e8a05cc18f017110f600084490c1a5d0ca5383751d290e8e257806701ea03ac00180e90002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c8f281f706f60ffc36c8991121a27244a48a21083e079c8ab83d5087901f67df80499f6a072c7c8401f85060fc4b0f87251c4100760248a3d077a25cc1bd8991135e0fe41de84610c520dec03c807d003a0c7c1218049003e011c0ff82f9145218ac10d8a2f2326189496b840908520932230c9af003a012451e83bd12e60fe426543bd86f601e403e801d063e0124317840b2c4507fe00e8a3283e319dc278407f8eb64daa030c1cf03ae4352010c34b228100764d78455148601f403d8011077e0b545148a37003a01f403f865100c2279c1bd801f004201fc3ac8525144217441de92b480c31a0c1bd899107de0a1c9b692ce803b007403089e6803b28a41bd807b003a007c03e81f1145e1894311824d08520cdcac9839283e30dec4c8801f00fa185c12781f113920e7c0ff40618e6a008403f936d00c21d645178a210c4617441dec5cf090101861bd899119e60a1c5148045008e1a6c31694b91c0e25cc34186030e5620a42a5888f2bca12d40308679055a1ada0f8c42903e10b560248a3c80df514c10d806e8023012400841ff84721182024d1fb03fe1004121837b00923a3c1bd801f003607fc200840505361b64399807900fa01fc4c696eb095101260ff837b080a1b6435b8a3303fe01244c68243080a0ef420083e906f626444b982f905a901260ff837b080a1b6435b8048879f06dc0d58fc2877b0dec00f807d25ae18941268387077907fe1e781fe8093012451944d7833a155c23642d586f6264451789e713920a1c16a4049809228dc3ae8a20879f090c2928403079e135c51b8a29145e24344d789c912e61ba43168325073e4c6a26bc07d06f6007c12684030db20f3c121873300f201fc30392d70c4a0f4c254c4d70ca90f3e1f4824300fa07fc9d084a90a4a3a1c1e7862909970dec4c88a29135e25cc4f68a32895307fc024807b00f208041bd824327421b64399801d00fa01fc25483d308520f5474383b702be193c26584d78d76235c33c44cb80360dec03c80df008a011c4a489af03ba18ca21ec04500863b6a0ffc43d07d212a420380151292006c00e819f135e279c03d8079009207fc3998a19144224340f3832708220114023819d21fa0f24834834b1056440c94b83810aa216da254d2d7048510f6121837b1d1d018603091b7069a42aa121c4551485012622a82430b7e28a421e804914ce0e8c55e44598472226a1d1c5ed1ffe1c7443f86292c9d012602491fb0b7e1ccc1bd801b004217442f784cb0d761b6400a8896809328a412185bf08aa01e4010807d00fe012454b8a4d151e17442548a6b0a922a2c241864f0a2e18ac1e291c508de29f2024c455148628a412185bf06f601f403f85d10952193c38e858b074601244cb917113390e8e524917114e1012603e807f0952193c03c85bf0ba2152451480490d4211645298ab3155e115c1d144a98ba20dec00e801f004201fc96b85cf0abe120491092b5071a189a22cc555048628a42df807d00fe193c38e83c50b1645c452f8a511e72296a1a2c3810dc20d5c743424394520dec03d807900fa01fc12189a511ee0d1432a84590b7e265a22cc37b068a268c4ce89990c6e19ec02280492c0a219422b81b121710d161bd899d0dca16fc4cb929f1331090e1218ab5068a16fc5308a9106ff1bc494f434584862ad449a8045009201f403f8d810caa19ec54886f1068a573c4e1813b0b7e298422b84b90ad242e443086ab09ad0d1612189351b022a4403e837b00f20c6c4c482f9068a16fc53043458086012422c4243887a115452185bf0486115c5014243868a573c03e853d00fe19542df807b0092173c2d78243095219b454d42438aaa090c4998913237a247a121c07f00f616bc03c837b00fa0c6c121858f153e29444bd867b0c6e5a2a121c07d00fe195402491c304860dfa29ed5cf06f601ec00e801b009201fc35185cf273a243450c8a130db216bc4f381a70a8e163c0cd9136868b1b9431d8457068a4a7c3028922868b173c1a2437f8c6e18b456a434580fa01fc32a845700f6011402485af0a7a0d1431b85b10be62a7a1a2c457008a011c02491c32172467c7be85610e1a0d141bf453d809214f44dc866d8b1e470a31dc5bf14051816540807b008a012403f85cf137616bc54d813b0be7163c85b45958e5e19b22a3c5bf00fa01fc2ca82430ca21adc2a3424386f6007c010807f0ba2173c2f784810d76090a2cac45514ce115c54b4547951e115c52f44558c0a28f422a872d06f601ec03c8043009201f403f8991146628a434f86030a8e25cc14186870b2a280cb3a8a0d1432281c25d92771049165603d807900fa01fc5068455146628a42a389730d0e0dec36c859508ae1adc35d86290a26518c25c8a188a8f28a42a38a030d0a180c1bd89910d3e1cb48fd93a107d2279c48682870cda28622f5c41b118a4b5447088cc8a8f1154519837b132201ec03c8043009201f403f9675141a28645038555097647ec9d083e913ce243420d82872cf111561bd89910c0a28f43aa87510bd6151cae78a37144225cc2df8455131a280c4f389c92d42243419495f28bd71a8c1bd807900fa0c7a2a3c75500f601e4021804700fa01fc2a385eb2c463f5416083e91442279c140890d0b7e106c5068a032c9228622f5c755008a01244c28969130616fc33d86f312f2) (q (ReplayFast.packedGroup 6 0x1ede1a381930aaa237c40e87b703fa4ec469595eb194d1ede2f088df0b8a100420185c30ea62074406872d0de234ac6048c35104a12ec43f90811add0d1e2f085c511be204c93e885d102e0d1c42085e10b861cdc3aa8753101a100c20087b7108651ac1eb88530de3006c3ca86f1103d214e51a8b4718ca0a642f98d4c9087204c2aa8817068e1d543ff88130aaa205c1a385e10b86237c42087b70802100c3a9880d003634bca2f86bf103d1ede20083e911be1d5440e8d790f6e34ac3dcc4030e6e130429796ad10f209f418b8085020651e43dc8511299648cc1eb922a908317842e187370eaa207414981fd1af2210495e9233098214bcb568879046b08d42c0484183fa0fa440e85e10b8a100469587b7a4fa1edc2aa881d28be1afc6319703168907f62f085c30e6e07f416d82930e6e15543aa85e10b8a1ffca3585c28fff10046968c650bca517a0fec60705261cdc2aa87530bc21d040fe85c328be48cca0c41fd8b8a1d04381870103fa13cc30382930ffe32ac2e184c50496109c7ef41fda83232ac0fe8d4e907732540fe8cf889ff18fc4768c8e868f1d3c67188df103a33743a985e10eaa13fc2e18ce1103a337466f801b80360d1a27fc5e10b86338439985e119be0b6e31f8039003623b433a96ad09fe0b6c922481f98721e546338c0d16921a7c09d821b07ee1d1c3658352903b1a5c97448178aaa237c415880f07d2204e2f08811a3f61712407c46d07961b2cb61480590ba201437a813b099251642b3426dac8e37da102c26d04091ffe39986788ffb157c9f343478e6647ec1a394688f731304a3c8103209a1442383c72f286d111e26184468d0b00ec01f8041007a3e84277909884e31a1450b8a270dd609c444988630ffa282a138c03f00821a0c1384615807e00f430a46c38c521a62342ca3b0b7e1c1c50589712b9e4e848fd8a1707d200fc01e8685120e1ffc47d468587d200ec01f86c313d61a144fb46c3807600f40cd86c30f72070a383c5bf007600f48fd83e9141628044858a170d1a4e9c383819b0dea279420089ac90171a349d64707807601049d692cd0ff91bf638386fc90030fd426f47ff864e155437a96592ca20d4a3dcc7b90aaa217cb2c46c38d8a1b0c01d803d0336070ca7387b68ffb1554b2c461590be2024b2c86d106a509c6375861481a703d412d885301a5004600882708d1f00443474121802204823fdc01125d51fe6008951c8a8300442a047e780225bd23f1c0112b011f7e008968e8fbb00449b347d9802259123e9c0112b511f2e00895aa8f930044a5047c380224d923e0c0111e9d0a6600882988f7f004477647b580223d0a222c01108891ebe0088e3c8f4f0044753433f80220cfa3d2c011255d1e7e00892928f2f004494347938022489201bc011006d0236008808c8f231cdc0d1478f95ee2c0457e869915cd1e1e03981f68ef32aec5528a790d322b6a3b9c6eb21351dc636d86d72d551dbe0b8857109ee14b23b5c19b24091cae39587788d0f1a5434347698e5e472a120c26504811d9e20c89aa8ebf10643e04723807e390a38cc701117d1c3637787c28407013c10146fd8dda5a62379c6ed23591ba65b18000828b10940a246e587d62272182c5130609056e345815a8db31b9c9a945698de215a234cc6992bcd1a1634292748c771d4c40544c98dea18ea0f4c48d03d1037626480dc89eb109c27a46b3810a5c5a23dc55b08f51a6e075957a8d131cc4b1046878d021f9a336c72b2515080e10187708c830fc47aa463b864e5af2319c6f5277918be39796948c571ba46d5462580824a8a30bc36328fd0ae615c95be887b10f41fe83fb17e118161fa944c8bcb004437f8d790e0632a419b87011a9a1b2439b8a3527a20a642f284bb097234b4a358d188bcb2ef42da88830f7a47ec1f493330bc917ce37a93c68bcb2d1c2ac92df1a7d16c61428287181630dc6ad938f1b0616c444192d523f60fa42018cdf10f62ef22d8c0150e6616c468c943b1a5a209469f45b1897216e45a381971779137e0ca84de8b5f01640298055203613dc86f45999ffe51948594581ad5a21e429784c10c12181c000956908921444b3a94790b011586186953a8a9313545df423580021124a3c854901a2022425982348a93004413e949f2dea273c2d18572847b080c11e45478a1a19e229ec1ab2a6d132e2bf9334895312a4b408d690b1a2f52254cbcb179216445e84481830604b41c2930688835bc401c8607006a19d400d82db0881118678f923e88ab00449bb443da7ae2c3a155c4d30555102624a804101f605e43be43f9807603ac3b943bd813206821bdc397270e0e4a1b6c0f30b310b5601e803b1f3d090e0bb80fb0bca06e4a4141ff82e2055a06ec29501ba02a203dc011011a220413e871e80f3004408891f711021c7a023d169208e13dc8b34045872623041ca404380220154537401da67646946fb401b8a72190435a4011803600741b683e90022279c1bd8991050e0b5451486eb0d061cf4464925d23da2864b6889488037004400e845506f626347478a4280231154521852500360074022804723ca0dec1988efd07fe26444b982f9002228ca00dc01d06f6011402391e507fe1b6403d80790036037c0fb81ff0ba226444868949140e033c822804500863e5c0db901083ff007403c807b008a) (ReplayFast.packedGroup 6 0x26fe7fc86ab1fed26f64de80f301f63fda4decfd701ee45724d3c9a7208a03ac7eb40ed81da26f407b80f11f2526f67f080eb20a103b607980fb01da3e624ddd1110d5644324dcd08d0d5642424dac17902da41924d9c05301fe02324d7d3f727e2416a4d6d15d0d5645824d5d0a70d56428a4d4cba1082e2f0a13ac27504f60da24d3c0f301da3e5a4d2ca3f0e9a291a3bcc77912c5260e4c189a38eae578a4c6c6a3131926761428e9e93332e2c6178c2d186a1a64614497192e228924cbc80d2442194a4c8cc0d05f230e24c6cddd1bb61d446c34989932a0be44ba4985976e1d6c5e0417f8d4605fc47749839ad61d746c3494982e625224bfd00d20d2072c83040ef81de41424bdc6532cb602324bcd03b12ef072c866497384c21e0a4b8c75b147d25b6025902492d703bc07a8f9292d31d5c606494982ee05ac871494582da05ec83349358c161b7411483689267301417c8c3088131e84204492d8d62401a493c6b12175248e3db8c3c923f19bc2784269923e248c134825b2355248e48f91a104be46c248fc25d04d6099c8d147718b0a1dc2098c2630261246619b8298922b24545cd8421171924562128423183d231e22681bb118d244e05893ac921b12e4b13490b8d5a4342484c6ad207d241e824910503a24362481d3db161d24060d981b51f3d1136734844c91ff431c88381cb2069075647f81d50392074c80d48ff88b6071c0e2902091fb2cb4575819d167d23ee5c98c5f03ce2c3a47cc3ad24e12346ae78aeb11a20c8c57a91fb050a0fa459d8881167d23de25d819d1e7523461988b2c8fd32d043ad8b4a8e871d745b2472b89ee443488585e30afa443a335c557249a566a32dc6f52755195e3cf92368477067411d4601831a043c22a44ff8e961bb4300872b09fe21fc94b87f511a6237c39e877323e6207432e86571ade1d343a78d711a2a35cc31f87e928e223e4a468c3089ff1cac3a685550e961bb441293730b6a064c0ce81970cd6196c331873d11a223243fa91c9103a590c8fc87431a5a34bc69587e909fd1d0e39c8b3d168a17343a0941b1e0205fa27fc74309fe32ac64d8c9f1e02329a3a1cc39185230b47808c3489ff4ec466e84ff19a11cae37687430e560c8c3a68425083a108c20886010e8223dc464925d26e6064c0cb88fd11f64ebc64648fd884a2c1a47dd3b1165923de39e877311ed23e65fd9471180923de39c8d1525c64c4c6b89635186523d618686ba91e34dcc93291f291db05c42b8859a8ff7014c3fd48e98cde14421a4c059094e0d22472c04d0396274a0c7c18f0b552336654839f1b011e3e3c78afa917f40bc88081cb218122c628b8fea914f576c8ee96429143154c384934c89f341cc88381b71f910eee27c83ba913b2e545d38b851c0e2f7244dc19b08d9225689c85e9221d224e0d881ad2111223e4468aed17b22e9a446c88d1662065c67e488d832a06745b54889911245ac2f19168911317a42f391ba910f1304288439780aa015c1cb46a781621a0414284b92c7e066c344c87f110621243f592d509b6587c353868891030674b3b8d9c90ef015c139808c909b079c9ba81972c76220a369c6d3109921be19385550336539c40243eba79e517211ac19b07da57c411a4207840e08b2037c32707d601ba432c32908d911fe0ec8bda88f311fc23c926e803f0be400f486386520a1447447258e4a222a430d29726e507fe2b881fe85430a843068c0690bb217435886ad2275217688d86ab223d21061f8884090b3216460c8425171d2166210842317112156020803f00763fb2209c8551a0e33142098c4490ab215461284211925215620d841718411a7e0cd869e90a7214c2f385e9237d214e8bd85e322f1210e04580870b552106142868d0b291d1e34b86ff216622348e487468c7b183424c863c85d30ba478f867890771bd472f44e389c63edc4b0481f875a1c7a40bc5171b79204e04083b6901f0fdc09d84f581624e9a213c72f2bfd092e149842704964ec427a8fdf013e0bd2406c27904fe0da206dc0db06161cfa113c35d044d12b6256843f08c51ffe04d9584801705c4248857100151fde35880fd0a5107fe0b8859b1df207fa32fc6630cbe5a7a3dbd6a1183a105c61146f19a320be4613469fa5c2006a2f2c59925ca45c22e0d62b23fe06e494c434790fe220c96a868885b7106c9e0423583360b6a00dc235068e16c400d88df103a34f22d8c63f0cea51ccb2d871f0e3a12bc0c88078868f006c1a343c783364c721a3c7551a7d0b6e46f882b07921b444074235803607f63a98d408037204c46f85e1003608d42e2875505b6337c40e87551af207f461b85e527810b6e9cc8cde846b006c1a3875503362d1a00dc3c70e9e0d1c46f8753103a1fdc2f08741046a006c2d882db0b8214bc6be9473283516c60cd8b07102e2d24143869f0fd108d61e388df0ea620342f085c30b8a100c20082350de21ee211ac8792d5a14bc95e84c10bc208d4958401b8e9e0d1c46f8753103a178466e8ce300360b6e16d85c28037170c00d8ce089ff13cc27f883a878f1edc3ff87550bc20d1c2aa882b103e517c3658cdf07d216c41e3481f99de066c5ac47ff8bc21d542aa87ff0b891ede1a388df0ea620742f087b70b86171416d88170036207a16dc733102e0b6c40fd4f71691205e66e819b1689))) (q (ReplayFast.packedGroup 6 0xc624d0c3f107ea303a1eec6e107ba06a2440cd4304a31d5c6a0424f84a2232c12746258c4a26b23fec9b921dd189649681b7124d063e2f6818e895739dc587434bacb6193a0c7c18f25ae4c8c4084345868a1c7a0c7c5ed031d008601086b10695063e50b84ab09da063a115c0bd0f2e2aaa0c7c4ab095e16ac0c885a90d4647c44218a17031e29c4417418f8e6a16a448084ab095e16ac0c586a323e25c4c284954915b64b5c0c88a170982063c9138843144e204438f822b0cf20b9c40c422b8e6a16a448084af0b56062c56d86a323e25c4c96b819102d2063c11592d709821cd42e28679080a10041048e8f005e00ac3fe422b87d2130438584cd0e6a19e4274828107a63a3c1b78ab304562c3c59f8b3b165a0c9c440422b92fe08ac47d81e7292908ae46a88bf12fe08ac46386251eb22ae409d81d11836318488182fb13412ace5758b9317622ed44378ba095570ad433c49bfa3321aac8cb47e3879e3b6a255d2d723e2210c50b89bf03221f8c2558ad51517221c2eb44ab937e06442d584ab142e59cc2eb49bf8b5226fc8f88843142e1cd43518a7115562a2c2eb809b2876484a545c8430d46285c2d491f1137e29c455592d725521c7c2eb8ab309822a2a538c73513fa0c84a1d85d6937f47c477488430e6a1a8c18f8aab137e558c53889e52b5a2a2457549bf90861a8c8f8831f1556285c39a8add137e47ec2738ad181362b4433c49bf95ba542442186a323e20c7c5558ee925ae26fc39a857a95bb210c35191f1063e2aac2d48a170e6a1c7c2eb84c11eea2a2e27894170a212a264d6885d151206ac5454adb8dba1b6c3da4ad58e6a50f4a8482e5155507760ee97588c4b26d47ac8ab903a21892568c2b52425289e513896b81f225aa548c053287a025c3cb4a13aa12084a22dc45b142525de5488ad1038e25da568d03b038a409a564d055222207448724ac18e3e0e04743496392be1d5c4b14abd80ea01ea55dc15321992ad6172908a951f2ad45a44a71910a4b5a4f3c10900f527964d6885d038a27944e0c6b1138127964d689cf0d5a2a3a4dfc979130926ee0d781ab216124b64df86ad125926e635690fa935726ac31b881514e227924d5c9e7137606c44dc492793561ab44934ab58eae2d2a553c9a317021d745b84a9f831617b428f92830b55080e86a91011fae45048a7811f0126080a54dc35f0e3d285e2f685c291ab235450b81c7038a408a4bcc8bf154e2a6c54f8978952f014c54b4ab38e6a14347ba88cb1391153e257854e955f0c84309831e951f2a3c42e4aab8d46181cb8c830480df2e4c5dc8b8300de2e82553c6b1117d2a9682d86ad20bd2a8e3589058953f071c0e286b1204d2a6e3588a90917f22fc54d81c7038a407254dd04503a2435254bc10300f529ee20088f914f52a46870905103a24432547c1c521f52a2e4d586af124d04de09b8e84951321744d68a8903561ab485d4305a92e0c143568f3087c70f8c2064a89a236428c0d5915c935b46244d64a85a2f243840e9910c9503455c0e9910085372a0414d8fa503764272540d1551fae06f48414a7d98a23164624835118cd0a6e0db81b91fe10826217829b0672082253dc42f12c20cbcb524a79898a02a253bc1a30899298640a8a7120f90f3e53083cf035a3e92538c1b71fa129be0d581b71f9929ae1ea840c948319c45204a6795ea0be45834a658e6a57da4b6c96d177d1e5e36e86db0f2d25b63ab8bc0920301dc03985aa918f01344b6444d918e1134480966d20d129861e7906c94bf3f140db906e8c4b440488491032216099c3124a5b97420fd45e04a599742079c66c4815835606b47d946f9902a383c37c8e090356383252bcb49161e0e7c5914a5397022cd41f78b1c8427084c4744a5187da0fec6714a4d82f216b2162c67105890abe1578678948b42bc0d5912c93df1a8c52249b5936a27ba524d0911fca06c48884a4596e62df2158c2b10cf1290e0d88fe08227044caa54a3d8146039a51dca3b1819206e20e881a94772fcc26a8bf6945f1e942884a0b98520be45fe434b8696423211ed1012106454c8a0823d229d0086841802122a518c63188df31bc50d2e8b4834b22950e0e028804f0096415a115c03d008200ec7d64069845601a450542f187061b8433882f0937b26f4517496d80a225b2513c0e9144e269a4f7c9ef20c605bc8424a37946e07240e290ec946f44640e690c08c6f18dc63f8d7294670b94ad29547085d26f607c89bc945f26f407e80f51fc128a61ee86e091ff2e2c17c8b82858f133ca168c06854300041638e171e523cd41508ef285e30bc47c541d591fe07523cbc1330f2d289e284854c8c6f18dca764a2183a6441250cc3752685285e81b81cb2191281e02080fb140d26be07c80fb2369116e07c89ae83ab116c0ea902d03ae42f2509c0ef135d26d60b989b4941f0984133914281df03f4077422d81d2153c4de4207840e08b4505c60b0dc1281e24a8f6094070f448bc49f7809a27da500c5572641273e8ae911b038a43ba4bfc9cf12fd27de025901a93eb433c0e691349387268c4e149ef82ea05cc0b590d693d703a407680530119279e7f086ab1fc9279683c86ab20f9273e4e781c7038a402a4e7d06303a2403a47fc1d511fe073c0e69018939356dc21749c397da1d745ef49c18d5643ca3e9c7d30a21) (q (ReplayFast.packedGroup 6 0x1ccc44b95b300ea12bc08f85b282af0b7433c413d8c9a184c417411f8b4601e208bc71f0b65044e3518021095e2c84a4240218042044c18286a3022e2df425785a300221c7a08bc02102260c1435184af2946045c2e2944b0afe04f400a811f26464b5a08fc671023e4c8c176413d8db61b7435181330df22cd425786710a9a22f4511411f827e181c3aa82372a423cd208bc81529f9044e01086710dba181c3518a1f29225ca42598645011a21dc2e280150226553c406840707aa0e4496b82ed2a5e045a089c5c300421a8c2599729143e181c32295d510ee17142bf9405002a5244046867107d2044c9e78b090802247c3c48af70ba60bbc09f87551529044e35184b32e52287c1009491011a21dcaea86290ce21b744068113123e54ec17781dd17062e2c5dc89ed1725045ea02813f046e1d547938e031945044e25994910daa528c57b8ada804307ec01040979fe61ac48999001036242d2010c09700424c8c96b8afc81bb19cc278409781ba1a8c04b8021096657240438653030a260c57e873325ae49242be940904160e3495a82eb12f223b407cc75d177d03760108b80816b1edc22989228143230c0ab811f20d100862e180970966168c01086a30142193c06e84e10d4612cc32785c50e6602d206ed2ad0a6221da050c13d004213a4351878908f6025c2e9808300ea07a425994a30b8a1ccc2bf80a101f607542bc80dc816b15f492485db25ae206433c820b071a0b9c95a409f80de413c86f81d1221501be03790390396432a037c1c7038a4092010c0970b4612cc010809f0afe025c35184b30042193c0f485a3016a139c4d989790b8a1ccc2be9249110e176c96b965b08220f44115942b10322b8c03782e714f502d601081e901f225e42e28733034d00862bf80830042139c2e2873315a1008609e80f9137a025c0f4871b136a09e4342827304ae020c4bc80c9016a15f42e28733249213c4089956b022e00840178439139e1f8c86a915322b608f48a0914f0406123c1088a1881f307a409e80f883d32c042e240b589823c52024c1ab0091027e05a8099013d069e04b85a3096603244d9809f2492044c08b87e321aa440454083d111f9045e35890e1142e44340e98a0311f9044e19183e9022628dc4e787e308220f442f48b5f16622dac44689a682271a943588a17167e2cec5a08755169a174c8cd8b3881f714745db40f9944e2baa074c19d134d027e05a809f022502d63c895f6812f02d4351809716f9037659380dc814313a423d84c10b8a1ccc22e8f75014250ec95882910f8200dc2038335026502d62bf836d016a18840748097263e03ec07c40e9935a2dcc0e581cd0f2250f499180e881f72c242e240f986da26b40b6856b124e230c77287c713862bb40d3845b151207b205ac92d0af2025c98f8ee9137a2d8c05a409783f615fc04b40e995462a9204bc13d102a1684351856b012e26b407c80e901f61ab408b40fb95ee2b22074c6a3135a528c07d8fd72202420c46187ad0f62340c3cd883d0a8a03a44b5822d2e2613a4279850722b207a48ad4545aada13342a78545020a13ccaa0904481f703ec356911081f71ecc07a869b01f51ece3568fe48d371ab47f281b1212103ee35186ad1fca424446187ad0f62340c3cd956d29fe133417c854f0d36041482a40f9a1ca1ab486a4097902a1a8c04b80f9022e03ec0e281cb15ee242207dc6a3022e242c0e386ad01f5045e57b88be81f72bdc81540f9902a1a8c2d0809729461ff204bc56b06da2a244938b7311861ecc3d687db1066045c07480f901f626bc4de845b2aa654ec04b9565243a133414e91b3048226fa08bc36d0ad62dcc08b481595364f3a3fecaeb0fc627043fe86ad102927060db81ad0d5a41f23fec6ad1fa114763aa8bc286db27043fe413d8af22d8a08bc11702e604f205ac9ad0ad62dcc42e81ad016a1ff40b6811f027b04f40ab40b5938205b405a811f02ae14741b64af78a122bda5c4d70b1ad12e063518b7dae2a174c57e4b738afe279245ecaf7117a29e42a2438f8e6a06141c748ed9ad20df45e5438f82560e3c0af42cb891e0b2a199d32f066508ee20b823a826305d40984491892223b205ac0f30169218e20a88628c2b1bd430a43f980960fe24a2c259284103be07c80ee8ff305cc4a2422784ee089a263c0530ff111ee263847a80f312bc03c4b69807a39d2165c0f705951fce20f87f280c35a1c030901d039a41125b1c3d903452d6e00a95ee96b3206c6574b358ba62b92593c7b507a2075206ec435086603743ef415191d210d421980dd0a22131c3ef414582a2051420c8ce49643174c0bf4b19880a54ea584c18b279e10141114b018e6656b21b6d30906d908de35182370eaa24ca57ed39b15f735a4b608db695ef0414b8943d98e6e0f62577cfdd053e451a0d3c733025e0264acc8403034d283e507914104c6454a114c2bd243a020c1144aeda80e5424aa9953b0982184a184c30b06120232199d45104aa0ccc1b24ae7a7e6555c7df4ae5969a1d545a04ae38cf61a046034add97422e0c5c98e0717712b5690780de94e3232c18c4a6f85d23dd2485c90b2181269e2aa846c809306dc024496b92d6269a52fca5b15d5290e52f81ad03563e9a513ca170d621f8a50bca1720f229bc8864a17942e29bc0d68fae942f290c84649b9a552) (ReplayFast.packedGroup 6 0x106c09e88c48f23100c9e6478987ea19f4395c6ed0e791c9e4998d668ddf09cc20746bda57a2d8227cc4f911263f740d58faa836342147ec81b12205175610985d480f7260c03d469f8bd2417234dc7f91292423a345c89702ae0c5a342c0010892247a31bc6371ae25b6c6c04673811202042a64623ab6622cc3934095812a2a120e9c623221e45ec0e990e28c77179c31d4653852a29e21c8d39b0721193e20e8cce8c8b055c21a463d93a2054c53f463b8bc6443204ac0950392071487b4095a26607348664093812a024c7cd4623a1f227d2310c5e9227116ce5c98bc107de2e822d7c5af0b660ff41fa8bf88b67305c1f88d048b5f2dc4acf8afe88fb042c9fe92f908f90fce5998b7f07e62c0a2d1cb070b4610942108ae88b472cac20f8af28b43314c58d8b7f07de2cca2c9c0851171162e37686eb0dde31ca08bc68b022d153e20e8423192d15265ff8545980e115c5fd45078a0e34d42c98d4e8a3b4f6c9ee8bf08a0f16442c68d4089ab35ac5a083fd180909ce1da8272887b10f45a58c0f07ee31a2262c4c513422fdc1fe8ce2898b2cb457a83f31695130e3f3871c893314fc29c808c84cb099431e4037851600da23dc82f10d50fe698283f888cf35ac66c83ef18bd11863f18a0f04ce290a08fc52f023e21e21ebc3d71b0106a665184d519b1037606e81a888bb2ad48d386ba88b7337c0cd8d5a88a72e642a48ba0887311f435d44138a7e1aea1eec0d10d690f5eb6b8d3e872318ec6c0438f820a11821a0c34117810e2e86190310396440a1bdc4b3095e1af21a2c001093212347c343418eb22efa03dc07f1b05009e013807b004601c42e28015242600942d181491dd20c56012802300a601540d086f903ba23ca187c42106131bfcb5442e18002082e69f8d7108ae346203dc5a1004e532c33785a30b86082c03d82028417008411e407ba8f201ea0d3c1dd1295054654b87fb0d75011e985840e804f009c010858b008e17142008d670b86069c69c8d5518be2d0441d8d26823f569c288411391560752023c02702260fa42bc857f0416171439986e103460c8c02392d7082205444f48959023e2aa20a8d2d70226168c2d087332b5a0c4c03d8311071d011e2bc857d0afe176c5128046823f03a454340478b46168454b94772de20c4c17089e700f6047c04183110d6a0544314871b06f6075402342e18b46168401a811f152e1f4c370404788262272013c047004e1cdc2e181a724920f4416fd2d70bb50a462aa9144834f1cdc91992bd07ae0a62023c027008e100401082de808f009c01083e9008e0ffc1484047804e044c4dc8308804f044c17b85a30b420fa42c581a70e6a082c96b85d308222ad42bf92550b8a49240d48323004e573c18683150626225c4f488d7008e25445418a6d0ece266a023c04712ee03a42f48925133e481c539404791e625044a7883b12a9009e39a9249064606a4ad685d325ae2ad42bf857d0af210442d185a107d20e44187831111960b840ab954d068a0234aa588d70e36009c4f480c10682234450b83dd12a229b44e881e7032a16bc1c5804687bb285c1ee81e701d2065455c872b14e50f7649e894f12aa0a14136c19b04d90e4639a95ad25ae0e3e53d84068417069c2e2802107d2082c202829084171cd408985a10afa082c924421d83aa252a0d3c1a70226168c2d08a970b8608742be88870bb50db6187831101190c4e189831501190c269e888ee82270c2439a836d02260c2439a83e924920c8c69c8d5525ae10445db80e919b1044e184873502260db61b692d685bf0fa4148411386121cd41f485d302264b5c20892490646334c5d88d3711ee3482089c3090ba61cd42d1839125ae1adc1c7857924920f74314832302260b7c6928d57143a212c1018d1085bf4b5c20883e901d2252c5dc820306fe2eb2089c6b70c921aec3fd957f0b1627a4101846705be2e9408988d487230c2439a802124920c8c66f8d5b07d22ef49b680e8871b2bbc8ab436d87a249221a5c74f17810c260d382eb8b8621e42ed42df999e45c466d42dd883a338a16dc4e10d7509ce1d9808c847b07645de41a784e608f401083e9034e1004148cd3f1ab62d1c6b38bbd045a31920d3c0211a7e337c6ad8b471ace2ef420e81a684e700846c2423d80424f2447742378d061842116c13b1099080e35b86bb0a7e1f9a0f6d3b90ee6301a0d3c5550d3d04f68ee82da822f1a0c603411399fe33a2010c6a30042044c08b8983002a069a08bc117022600842d085a30b860004224866f28f22af46cb411780421a8c25794850ba61a8c01084af022607bc337817f002a04f445981168227080c2e2873300421a8c08981a703da50ec2e141138042080c08985a10b462a5c2be88870b8508464378c6a8407171439995ad0af22d8c0108dfd0afa044c3518211034e0aec1018623135602e43ae8b4884231a8c01085c50bb6170c39992490af22d8c6fe857d0afe0fa42d085a3152e082c202840304221c7c13d8ac10459084654b86a304fa08441a583088423565c35183e9063e01c4108822d83aa2aca108c42f112e130c3ec420b86324aa420392d706ae06148c7871e840712ccae342019e2a0b7a0f6c82f09d616ca0f4d5151ad9038e26280e2834f193498f92c90b650616170862682271a8c01084af290a412c2608113027a)))) (q (q (ReplayFast.packedGroup 6 0x6f473546ad819a0f6c000844907aa0b7cb3a85c28cab03340fd83db0002112433885c72cea176c32a95112ba210f41dc8f371db21f6c0f383408cab03341ed80010892171cb3a83d505bd0f6e2e283db23f50e4e39883928bc74b5c1c843db819a0f541ed873705be164e91985c2814f029c0d0459183b22e5c5f08b8717d232a446683250e1903362e280cd1921072659381c914424362275c63b112900b6016802300560a3c3ee40cd819a2042230c19b17690d061a08bb6873b01ec145d60d02165352066c40b002a0334b29828a86fb2edc0fd80f9060d0ad61c58301221d0a2e2058015019a0a2c15a942b0b850c1e6c08d4d1ace116c2c8889485170a2c20580cd034607ec1c88307142e0df435886ab0fc6292413e92d70caa192c27584a703090df60fd8d811292156469f8c6508b60e72183c391002a170c27082cd093a0c1c52482ad112e1f8a183c4b1258e164c91342cd8b52174cb8a42ad8d5a0b32145c40b002a033414582bb056a1ffc35d428b8816005406683e9034607ec2e1828b142e1aec35a82f7055a225c18695a5246629e499884e505be10bc230849d0bc635a4476837d1b66270467887671b350a2e2e181fb03461a8c20580150e72033414e84e90a5e138416f85db0bae0e3c9bd82b10cf2225caca842f0e821adc4b5828b08c212741839551150a0e02230d5c90af215f403984470fbd0c1e3f181b108c21c5c18388030ec1166e2cd90489657065488290c5039640ca0e4c1cd03924312593d16d21ea07148944b2181ce549407248cd919a2e5a584c48d092e3e0a180c717060127b658489ed035e06e48364b09a2aa42740d59116920f079c4834b038042063a071d08b0a12038a580d16b035a3ff238ac715227a40240d6918a95ef59d4260904d023d2bce254849c95df1a1404881dd09522ba67758ecd035a38aa571cd8112922b8c0cb81951a012b8e89e85e30e2e4492564ce731daa06ac75d45058e6614149b8922a9583161c4748480957b1254b2b85288443126c97b82209567457c2f1915c955303742e14aa5a14a179c8414aa3880e11324fac13b07ee4e9a0d4c1a91ad126fe4fa89be9537167c3904a738e42009c8fd47d998ce0fb4670439187221f62210cc9d084230aa41ecddd1bb620f24c1d3cf0e4101ee4c1807b1acd29867e59077036e442a24eca73093918862f485e7200a06b43104a4994c2292254bc6d70db6594a392c3f10e492a1e50b85e30bd21272487c109150d15862b0890e952b1ccc0849609002a5832543c0672c192a1603987c09503053c0a680812add1ffe08587fe8fb735a43ed8c5e93eb27d40dc961494ff49a4a0242b38e6e577c9e982b28ff3096c13391a881bb1a141ec80dc8d371fe434d4a7ba27e453c12c9140859f0b3c9014a199432317a536ca6d1cb525261be8db48d37252434d817120c529ce5398fb1035a41ea539c1b703563f3a536ca6d1f4606b48354a6d836e06ac7e049ed93da4402507c9c3141d29465289187092e45fa528c49b092a4602071d67301c613c2511cf9b1446414a522c49b0a424bd41104a43a2da44a40d590ac944706dc80b4a1987da3362507ca4522dd280ea828ed893eb41bc0d7908493db06cc84149d1a966053c9e794a92ca5273e14587c09387270c0d781b920f1270e88681b321191f6e1cf8ca28fa71f6c3e949c19ad20df462049bfa24242a40d591628b37404c0d590328443126c2cd40678212019ca1541878442061c92a86ba9027020c40944ef8e6a113427384ef0136537c35a86bb0c9251e41578316937706442d5415980e2056244dc557113504f609e8ce6872f01d403983bf072d04f66c7813d187d26e625d959b0cd621fc2f1945a93670fc414280b10d1a479a247c48f0a4526be68680b117fd14769ed851d18a126b6b808d5a9357130439991fb002a225c43c49a794a231441fa8c68925b24b46c549a19a32267e3a88d1a91a32344688499b8aae155469a48f398b235041cf8c9c91a3300c62e88d11a6d224669285171a2114d64798d40863b14d4448831d0d691a1e05884b90d0d25661fe8c0c92673174650839f1ab924b61fd8c6a924f356c491c7571ab90eee23783ba923f31ac952890b8cfa3612369c6f507ee1b4a484c1ed1a7523de69a96d91a9d231665e8da506a2371a3fecca1118a34da344c681050a066c3fe84b901621a22479c7511a7d210625c884107e221da477c3f11805236e17c8c2c91a31ddc6ab42a78d020be414182a6918b0d446ae47ed8fda587a461c567117b1c3c264466987da0c9c37a866890df0fb443746d38c06086c36946a787e21a9a45ccd2118ae2ff468587771a5122ce62d95cf180122763a88d5c8fdb1fb494245958b2a21de36088768c6318c46f348939a1a0d4464c488784e61c82392c2850e4a587a43bc6cd0d8e1b3c33485ba909b1d2c6ae484b8e963382319c39b0c651996acd82390cc920f64c68d82848f091c313483b8e9a337a417c74d1ab504f61f6813c8e27155c37d846f231a19ac43f92d30e2623aa336c7090cd91ee68fd94690f71206607891d327e5205646d88d92d061da2398d601073119a639886688ffb155c45b41b1948606c23f3d42b018d1f6e3ed81af036642423edd07d037244423eccd692d46359a3e9d131137645ca3d9d42f1db11eb60cd8718827b) (q (ReplayFast.packedGroup 6 0x4b44cb8a88812716a4183406f8b8a170c064840106e6123410485d300de53e424085850afe161c09581b1243e515c24e815f0602285c339826925ae0a5453c406f86e608242e985c50b860324200848d07d202841af835b06c656b402f922b02d201bc476816b111213ac31082b50126460c8c2914d20a63f8c8c3954504c60fe20b5c4e125ae19e42088281175e2e845da826d176101be10480c901420d6c91585c50b860dcc02f95ad06c60d7c2e98401091a0d0c163806f12ee2e2418085e909d60b6c1ed406f83aa231c0b48081010e13a427086730d16215403786a312d622fc13392032a660b24abc40a1891a05ac050849d177e5a045d842b58e2e2efa050c5c50b8605ac47682090ad603242008373091a49242be857906b20d5c0d889b5056a03b450b85e91eb22ae405087b10f362b9c27b85190896452215ac32f059a138413492d70cf20a5614a842e82d708242b580c90b861334246834312fe01247ac8ab902d607447df80eb056a0d5c924922b093a298417388d509d225dc31d84f71ad25a0429642e7a86a1ea497642b5891a25fc0248f59157207440b589f7007a0754104856b0192170c1a181b105ce127415a8717142e13a446a8563092e4944a1a42e7891a2ae47df80eb06e617142e180c9099a100458192490afa15e4197835914c210bc87e865304c60a8450b826905990a8627b848e84d30cbc19a84e90a72111c99f80730f950826246820929f2141a104c5c30b5203242eb9331091a0824254854706be0d6c2da812500be1b842af80890886047c96382a1177d08262e285c3266203242eb86790b52100424680cd068607542ee835f06b60d8c0928149058e1b842af808902d200bc221843f0412047c46392c710aa01bc0ab82e7054209a44b585ac8bbb1234283459197422edc5c18bad13662ed21b8c3710e2e0e5a283c5a90a0e2e222a3c5a915e5141628693010a8d0dce2e1941b0192176c26085d9080212341c88373023e21e428685050b0e19140ea832f0e19143628685092b4e1aea283c50709391236064848d0802068a246c48d019a29ac96b448d8192068c200941a87b73ef487181ad219d0e760828a6e85b7074482942558e6a0952159c0e503a9095616d867883b70cbca1f406f91aa125c246806f2309033606484050b89032606481db0dba19c4066839d07ca0954afe95bf0c0e566404180850ca21ae48fd83051bb257442c8425583b603341ce80c9002a01ec36e867107ca52741ed81fb016657441dc89b5245a181c3058255053a004c04c8001089219bc15994031cee23ec7688ed329be276c39142b385661ada1edc01528350e76066839d03f6076c00a860701922a0409383db0bba4aa42f183190c962a2411e45e38d6a592c35d45dd8192076c1ce8015024e2bb430583910d761ad41ee80c100ee129c0158a2f0bb50f6e1ea90e70d76178a1cec40f01920aec064807b0717046c35d41db871647ec0ed438b8716076c066840301921cdc29292a908fa032409383b903f60e741cf88ed11122c0c5de439d863207645818b8903ce1d744c88ab28717076c066840301921cdc1c8966706e6176a0edc3db0192033439b943d03b6506c9da839d024e177466193cf07720e2c1a045dd81920e74093843d03b60f6c066941b276a0ee40fd8737287a26fc1cf87db120e132c7a3439d8192033439b828d28560e720edc1db0192103c15d80cd051a1cdc21c807a88fb11f4a3786ba86e751bc43c4207921e1aea0edc07b0192103c06687370515032606682070192076c0fd86550df2330c1a080150bba0dca32ac3b9073e3b5c75e81ad1c3117769d885dd0d6a1adc088961b2a8d1776b968a7e83b703240fd82070df2330c0ee80cd0dba19c41f3860703b60e44325807b08560054590831903b214244f241db8dba19c41f381db0bba10ac590850907ba02140448ad48bbb330c21b82e50d764f3c284850b812217720edc6dd0ce20f9c9d885251642506c284801507ba1aec04593d88193076c0648375976e03e45de43738a4a0e421b8d17b226a06b480142eb85d60dcc1b88fb9217e06b486942eb8a160dd47f79151035a4452064c0c905d60332064c1db07224b5c10381db03f60e4422680cd08520ee406481b08a8f19e42a38a3c83b7033417581da8b6b2c0489342eb8e6e594a0edc0cd05d614941dc81fb040e06c41cf81fb040e113406682eb0a4a0ee40d892d701931f6c0f383b9019a1cdc20883d107a619e437084b50aa21dc449985b5032e220c3e281db0192164c92485c309c20e2a2c9d3310b850bae17591fb28350e7e5c98bbf073e2e62285d0db1f7606b486343979ff6448a175c5db0b260e5c66180cd0e6e176454b93cf05d6142c33c42eba836164c1cb80cd040e0bac3c88cc30caa07ec39b86772b4e0754386c36125a22efa32ad3b12c3a053a1cbc1fb040e13e41cb83b903620d843ed86550ea6108c6554397840e03341cb83370bb224641f34593819a0f4c39b85930bb519561b087db0ea62efa1c5c1fb058e1f6c499819709d50b1e1c582c7208e074486b42c7838e071480f42a18e2e1c52103c0cd0e6e07ec1ed86070dba19c436d80010892195432583910d5a48b4ae89511037a0c641dc820728f60a84163949b169e1c9a356c3d525ad195632a86ad23f506f63e78e0f1db2) (ReplayFast.packedGroup 6 0x537c059869b00261c8438e827f0002112405a85e10e1619c436e86070c1618242e484cd03fe0f7c455825b2b7e042415c925303c20a748f282cd0d46527c186966b086e173cab482a11db229447358ed11da60d3439142a19236004c0008041059e0b6c7c18f071cba3c8412c82a085b7004c00082210a2a158c22742cf9d0a06e47ab42cd84fe181c44c92792b3a32d212dc12b000217240ff84cd0132537c059871d0e4202d430386bb052a2264b948a1f27a65464904896709160d0c242825b1cd63b8c77582e71d21096e35d825b1e5206e4739425b899a08a436d85890dba19c41ef869b002617840008041059a10ac2ef84f30a42580c42b825b0f463c8474b94351cdd0b3634d85e1000201041668b8b13a60bec5de42cd8d620762114c0011d523dfc7c482e71d0907fe266812b0132537c059869b0e421c7413f80b50bc21c2c36d86070c160f54873822925ae1aec44c9729143e5244245929d2b3204642428589053a5b7408a85df291613cc72782c90292004c74c8f331e5e3cc40d4c571148905260098001008205240d48f071f120984b0141a98026000402081a90a42580c522885704c2113c41a92ed1e0506a675481ff1efd0526000804103b248e413086b11e0902d62f687210e3a09fc2f781a3035204ac2f0870b016a035ca7c94b3031205245ae851f270600ac08a91fb052a0424b5c83490986122c16681dd1ba64b5c0e4813f10363b740d78ec0859b296c7ad8e9d03fe3d4a14ac6710d765ca490c40b5834606a40958281016a042415d8275081902d60d1812b050217b438e85ef03521aec05a972904e90a063d9942f1d6206cc73542758b7e005406340b5816a1722136c26104b63bc205ac5ed0e3a17bc35d9491143e068c0d4812b0cde1b54205840d270608ac0b285cf0b9a501c38e860708164e0c21982f3016a3b7476081ab1cf506a609581a30bda06a2134d5051406383c0da8eb083531be43908b5d0a3e47ec0d48a028413553cb0b8720825717d438e812b0e4106a616284c4825706342fb92292bf60472090c18d2bf607dc08ec6bb2e51035e0128073029102a6022881081170fc41fe8baa80df35a4561862d158901160fd806f01920114054839100f6005420081211632049c96b94f90dba022c13a88ac8117181c3258671060a3604045838903d60472045c9352936022c04380d68243032403780a900f6100402281a329f21be2054c04500de19c436e80c90b8a0054095972501522c6408494f904ea0da418b8c8b03d60bd2054c401002a19bc33881a30df20d7c09080a902064d2cb9383172bae5992095c06f008a03242e280150dba182c05086b72dca5d3a022c06f008a0e4403d8015025606a4538963083530324095835f00de011403d80150c0e192c1c892d726461be458c812703ba0c145de412b819201bc022807b080200541c886dd02565c94326831906d24b5c99182e503ba06a4ae6807b002a0004224866f09e216420d4c07b002a0c641c892d705ca049c96582ff15dd04ae0378169008a01ec00a86070c960e4400080410892032496b93230c6e3cd47a68eaf1dde3b3c13381ad1c5e2c640938e6129a6533c472404580de0324095804506be06a400a92d726461be409383dd0bc610b467a41a9819201141af812b00de19c4104827b04d206a415d90e70212103418b842b07c509a603792d72646016c37c4209808a01bc050c0a10d6d024603b80752dd50116095806f0cde1b6c96b8091008a1ad41ee885104fa129c2c48209002a4f6431a420980de1ad41ee808504fa04ac0d482bb081a076e954831683530004224866f02d713c42e34045819201bc36e80912e4a0da409592d703de011400a8401024e0bfca4d8d692936000422486d51466068c0ee8ae917c6179c267404580de02440f786dd0c16181c022806f02564b5c0d483d502d506a6206948d085d0246037812b25ae1b7406486b70d760ea4b86940504f220340d4840105fe0244338842f05de14242eb41a9823601bc33882c1081a29ac0b5d2a90682575c0ee412b80de0324095816b06be5c9409f941b0f2a00540d486b510a215cc57d41a9800211240f784cf024e0b0c30694a482db3b4c748801300020104a6e877f0fca127c4a2416b819201bc09586dd0c16181c022816b0d6a21442b9941b080206a20b5c06f0256182c30386dd008a0324b9281ef2836100409f8001089206a43ca870d03ce133a095c06f025603220b4c1691dae05bc748416982da05e474d412b8dba1adc35d83a90a8612c4b86940504f22034a0d8015080228ec09394fd285a06a4070c5e713c23c1c14f8e2a819b246c00080411e6639743fc82ce8143150c35d406f83f601ba049d4550b0a492a037c0cd00de1ccc98a406f81921714037840106e6123404985d3014203840958b8909d60dd40afc197032a335a095d1a705d24b5a070d2d7073a1eac35d40a1a63e03947b580e08127175c2d485090a1a024c1ba8b890eba13ac0ca8ce080df1714064840106e61234066806f08fa049c050837502d253e424085850afe04aca2b815f0c9a58dc5448ae282d3170c06485c500de139c066812708fa1004246806715a225e498f8d811292116c27540a18b8603242e2806f09ce0334093837308fa100424685a906fa019c56880850102024c4bc94f903b6))) (q (ReplayFast.packedGroup 6 0x2d415e813e801f010c0d180430246026414a95bf000e1b741b5800f061a04248fd86290c0e4c3c455966b086e173c15ec5d105572cfc5a28aeb167a1a6459c425b93d226c41f78a3e80871c2c2f0812305561b74305825b27c20dac084867107ca47ec13f80071206003c186949f008654240ee85b28557000476c8f5b1cf2183c75f425b8ce2048c36e83e50bc20aaca8c8cb104b6174496b842f280e0bba155c67102460afc36e836b0d76287c1f2827f0c52486c155813f0b9e4b5c2169509110a10440ee8adc85571aec09191fb000e02d2150c81b1dba3b040e28ea082571294095417782ee11dc775427580a2012c72b426d8002125424b8f8884b719c473e813f08621edc12d42418daa015c0a181eb15b5085ea85950e8247048c2df80070e3a18a410b41ff800211242b7417d884a2baa091c72102fa0004224866f03fe5cda007c27f143e37fc007886b002a232c091417d800e1c84303871d0d7605f41af835d270632c400084492e5218a4337867104da13c416085c90802068c12085cf0ba21e3c47e9754848319c4219824105da168a136c00704ea02d409f85cf0ba24b5ca36940726460774575425b800e1c2c0008f691cf61674760417d8d7605f2120c6bb00021124b308f651e561ac45b2417d8e3a1c8450f948b0c52001c0be85bf042f2cfc59b8b430b322cea0bec40b0a4a048e09f80b5816a043e0ec8af0816b1d345a54007816a001c0fd40b5816a05f40878123042d043e05a817d0316043c25780070397009c2d541b7839607ca0bec10f02fa06f4adc828082fb048c37c80b5000e06da091c0070236043e05a810f0e3e048c0be93cf06be085eaa7826882fb048c087817d0e3d078663a85e9093d048e05a80070246009c4084123800e07840de81230df10786087871f016a001c0f080b5000e068c2eb85d92552284a0f0c6b5050222a40f082138426175a0f0c6710daa542454881eb110a0bb2087c10f016a1c6c0038001089219bc0f084f1042e29cc2e54217816a043c0c584b3000e16aa0f0c0b5031612cc38d80070dba181c0f080d70b56279c01386bb06ca082613c971883c34f3c05a410f816a001c08781bd0df206de0138123a6465562087c0b50e36001c0878a730b89043e05a80070c0e210cb8c86bb021e16042eb410f952a172a05ac721021e1c8405a81b70246062404e871d000e47ec2e386850bfe22ac22a412382460ef20dbc721016a06dc28f826882e31c7413f893906be48bc012818902e24bf420781ef2762058ca23800e836f02d40bec1a902f9042e276810b16c211520d4c01515020d7c8fd40b58e4202d4087c1a9010a01c408785410e3906a6003920a82c71c74a6a9728816b001c30380b5023606f437c93230b861c7439091e925ae07bc2ff827f1132010c43c850a8237058c08d40c19c6e38ec0d58e30816b001c00084490db61c7405a85c5002a47ec55495992b7e047205ac71d0e4209fc0be81a90df20054a9d8281000e1b6c33886070c1602d46f285db0b124b5c1279591117600ac47c80c105dd02d638e85730e4205f40d4856b0df20054a9d8001026e12543058281016a001c38580410daa13cc4748ac108f2170c009869b03ba1a8c266822112ae2f745c28f71042e3c1a0d4c6f9002a54ec00386070c1255a447485d682fb001c2e2417782fa05ec76b41718f7e103a0a4c7d510660902095ceeb02e23a4206ec04f009a3a5a05ac2bd044d006636e860b2dca37a2003c5ed000e082400c408f9e3a096478240198e420784003400fae520c7a003c71d003202d409585e10002112436d86070c1206f437c83d50bde4b5c06e85c9002a001c6ff86a3293e003c6f285cd2ad1003e37c87210e3a09fc3858001090a023c75582d903d627ac2b5800f1c1e3b9c7358eeb09a605dc110400f801a542c161800f00021254020958f044209641bb408f80021b6c009869b0b12177c27988e90286023c7078ee71dc63bac74884d30351023e00980010082003416184950a4e3dc442b825926223c8474b84911e31001e37c8001089206f436d80dd0b924e7438e860b002a5b94390827f0e16181c35d89bd143e2264a45848b253a121400382d903d604a42b581a1011e05247078ee71daa50b426986b1273d0526006950b029239cc0db8e1682930004020826d0f02597c3c68e2b05563c1a003c48506de26f435d86f9000211240de86db01ba17249ce83d500821b7436a86070c161a6c1cc83930b120bc416485df278a13cc08a8149000e39ac7758ed129b225ca0a4c00108923a647998f2f06f20f02003c00d000211240a4861b0756134c2b68261000e38aa0a4c00100820524b0182fd041500662f6801904121c8400c81e1816a19c436e851f07c900662f6871d003216fc00a82752d1a5ca200cc12b03c217bc33880b50dba0f9439083e70e3a09fc00085e10082181c0ff86bb15922264b94848b253a121412d80c72aa6584c15e8019117632d434d81dd070e09b43c0879913a63ac47488ed3275238ea12dc7210e3a181c33886dd07ca0f9c0ff86bb11324a74242848b29225ca413f860b099a096c1a1961306ba4e0ca9d921329020064015826d24c60004020869b04521e0442b87f684b719bc36a840f117608aa0ffc0c1021222a415d8023293e1bba0f0c1e10b7e2d6a0f0c12b0132) (q (ReplayFast.packedGroup 6 0x4f841b58137017a010e35a804316f2168452993df0eae2c7a09bc6dd06d6001caa38e77161a2c4c5858351163902f6003926880d3001c30386bb00d2192c02180bd060a0fca099c4d300190486136800700020104303864b293621c46c087831f121aac7c7404f809e058a08ec5d1156a4b5a07ec74b1691032e13d93f481831be416c4069800e181c35d864b028d013e003804f0a3e019415d81090446022404383dd0641019600386070d76192c182971a809f001c30385c9009e439c99186bb25ae192c09f830503b20472027c6dd009e5c9415d810900ca51c44548de880cb001c068808900325d84b03404f899a085c13685e1000e000422486070d76192c1828d81293601a403281eb019603040278acd2e863c92060c0070c0e1aec325830501fa0004020806d10b614a477381371ec1019626683e904da178433786db0dba1b54099822b00ca07745788be9179e2e1c5f08bdb018204dc34188f10c22206208ecbe7000f001c2f8811d02b2001a08ec11d000e07ec2fa8006823b1c74003811d0c021c8208ec71d0e420484003410b868a00440b48ed702da3b4203cc0011dee18347af4011802209ac12f8f0c80233d3412e8f24801f000458b8b1308ae2c42003c11d00221b74003836700f2014c02a800f2a9e069a003c07900e600940a581712806004403c811d000e09ba03cc17100221c7c00784b313fa047403c86dd06ce0d940c592f080f305c400889fd023a001c00084490cde500c03c94790d1e12aa03cc16b02e2004438f827d03de003c25989fd023a47ec00386dd0c0e18242f0859f0b4e55740a892f10626279c1b2843d05950046008800f02e209ec03c81112b0501e608e800f002247ec0b8827b0e36001c00084490cde1ad4104947901ae07843d387e8802305c4305811d0dba00441b593e1001e06440038001089219bc104822709e100460b8827b001e064400084490cde0824a3c810b04ea12bc00880790ff605fa13ac00f02e209ec00084490cde51e438d86b50641042e0b882092806047400791fb04f61c6c0c88007058a13b435a886b24f2042c5a3417f84f606441cd82f710d60c5c51689b112ea1ca437289e88217232c085817e8413047400791fb0bda172a0b8c00f02e217e408e881082e3047400786dd02e209d41b286070d76082438f4275801e1c6c35d830503c3001c5a34171823a05c413a8685001e19c48fd86bb0e3e4f4c15f85ed03c22a048fd8e7718d21d6c6324171a932003c38d83050d76001c0858b7502e22dba109c5490001051e182814683c3317c6b58d63114a30120b5c11d2b5d051e0008b6516ea115c5a9411d801e0474013c59f004d047608e8a9f001d0476007811d0bf2051c01380070bf20004224811b05b259d42eb411d823a1c7c007811d042605ac0f08001089219bc87384f104e9084e30391af04f21aecb8c416b801e09dc01381e104fa05ac96b85c5002a4f64109416b801e09dc01381e104fa047436e83690ce205ac00a840707ce4f642ea416b800211243378019057605aa13bc1e104fa003c25980010892169c6cb8275800e0b620f0c6bb0216051e00780070287050c5a3411d801e001c0c8811d028e0784113c91100f107862fc871b000e1adc99192d703532b945a34147801e1c6c03480070d6a042c0a3817102862dd20b8c0010892133ca66860d299d0476007811d0bf2009c25789ba828f001c0a3411d8216181c304800f004e557438d86b500d2001c08e88a90482051c0f08b44828f2dbc0a1cb0315c90476007871b0d6a001c0008449060a2dbc5ba8559099d042e2f6800f801e1c82069c2750286124a04eceeb1cd63ac40ff89b716d1005e36e836903fe52c2007c2270312005c0a383ad02aa027408e8b5d001e001cadc871d0c0e182ca40867103de47ec17780d3069e181c5838b4504722c8a069c2c509aa5c4457f4017844e062408e91e900222d7438e81ef000e003c085801701a647ec16286710dba0af200bc18906be052c012810b16ba19c438e81ef04fe115416086b31272005c20340d3800201047ad8ebf052a386c77b8f291e1e125c14f804f01a504761139617000e003c08e857302e219c436e83e523f6089c5ae82c50002112433784f116a216bcbae41718ae60004224866f023a13c41138b5d001e001c1af8b1516a22db41d5821b15fe00540b8411d844e003c2b9871d023a062400381a91256130c5b780070fd101a636d86d504ee0d7403442db931228d2113c00f000e0b6c8fd822716810b6e00785c4859f000c76a80f51c1d089e00a800f059e046c003860b044e1c740f789e105b6179c78395b11c550b6e0ff942d15f10b66a5b8000859f15cc0078007168103f60018ee701fa3b5210fc001008221c43be958f0faa3c1c790821f1f1d003e2f7800e82171c740c4810a859b2c24000400f801e1c82165c00108925d747ab8e1b1c9a0b2c7a942599d2a096474b42bd87ca1312091ced104b23b4a007c12323f6003c0b142959db205ec7ad400f801e062438e811d0692048c8fd871d0c52001c36d860701ae53e4a23829485733bdc3918f0e823b042408e400f801e048c8fd8163800211243379736801f003c38e40439eb63d7c3748e78801f048c00386db0c0e182c314827f23f6010c059800f27a65b9415c83b502c61aec3c982958b12) (ReplayFast.packedGroup 6 0x22ac0ee8962801b0664003809100b201543038aa1159e2b5c10c83a48003000400b4005800e1ad45538b7916de533c7774003800e1b7430580c9037a4f841b54001801a07ec0079725001a001c02280050002010422486070022032c00982ff046605dc069949b1ad22ddc26780030bce3e3c78389ef04c9004e003800f0022032cb92800d008a001400086b516f23bbc7c68f091e9a533c0bc826300a10046006804300224c8c00992d70bb614bc2e14013a5ae001c1c8401180220054007804300b608ccb92800d000e011400286710dba181c305801306d2101c1f388c100ca001c36a8deb26824f6456d4065800e0004303949b01722dec5b38a2b0ac64f92009c00d001e010c02d8011002a044433880130482586c96b82f50a12176a021c00d000e0114002800f00021ad45bc80431dde3e3471794cf0d0a134c5a84043800218e48739725000e2de44548e8b1dde3e347678f091cc23d3429e804b04c61022002c005002d004600685c4800b003c00680070a66022492a8851008a07bc002400f808600440068065001e47ea028c929140d003e00380450d6e2de400781fb1ddd003e00386b716f23cd42fd806905fe08cc7c782cd1f0e05ec2f38051001d01a600386b716f20c14a678b6e80cb0044021800d23f6005400386070c961aec17f8127030e001c02280150c165b9457a8b4101c250b2021c065001a001c02180070dba181c32586bb01425c3413c836501920062032c00d000e011400cc00716962d243ac8b40802300648fd800d000e0044032837b0d6e4d04b754065800e01140a1401980320034027c00700871adc03d40198032004400680070dba181c25996eb1f2a203413c80c90955006600c800d000e01140038aa70d6e4cb200cc007002212ccb758279001a181c7ca80070c0e192c338801907160b02008c011002f00344084011801a001c02280110d6e001c00080b916f23e3c74585630e862d9a008c00d000e0114303864b0d765c3404180870172046c0fc80070c0e192c35d82332e1a09e416683a901421a8c10b8017059e00442f395c1264603347b44011859e001c303864b042e1aecb86827904ae0ea405086a30002010416684930efa00443d0800f1456278486e928d2eaa179ca9b8f06801b17bc2f6800c802709ec00386db0dba1b5464593d90f69004636e836929260272007c0010082000c7b0400d8be2003c00885bf002a47ec006818129f20194aa3801302aa509c9918a412c39004ea7c82d900ca551c0bb8ae90026010c96b813f0542001c22940438bc2001c00084490daa28cc0ee82b51dae47bc70c878b1d79004e003939d0caa010c0ee400d801e47ec2df801101824c8c0278193002a003426381a302524e7416c80072cd25c9496b813f000219c430380130d6a0f74314827d010a058418b82f50462084ca5688d11172524ca4382c310fe086c969861d1add004e00380010c0e192c31b94b92959003600791fb0b7e00440609323009e0b642df81a323f61344009972525ae04fc10b801504da178400080410ce24e740349547138a037403582f523be13cc287806d0d46084ca5694930586003410a8f7080db03740098217000e000422486070c960484a4d810b13e204cc68d406b800e0004224891510b215b48f79493039a0e7a034c007017a1ad4961404f800e000430386bb00d6192c312820a8087040c00a86710dba0f9c4238ab5063a0c62008c5bf002a582400380c701060214b7586b9060a0b82007c5f102c6003ca7c800f2912013c13685e1000e000402086dd0daa181c30580130256010c9f0810900d2551c1b289c501ba01b435a949b00221df40a7814d15020224015829d0186087c266856b1eba0e943188b79060605241fd8ef680db001c0688089029d01a6027800f2912010c003818900d21ad413d9279023a581a034c04f001e52240218109031252cc1a1812b04da001c36d86070c52192c1a4858904460c34a8488e90556042430593e1002619c436e83e50c0e01b42c082230ac201a2036c60b27c2004c33886dd07ca181caa9960900d3077414e8e3514b60ae2021c6710dba0f9400386070d7601943258b5d060a0afca9d81dd00862de41f98f5e8087001c303864b170e2f840458078801f013c2f080690ce21b7405983e50502085c13680070c0e182c03593e106d6010c068864b04fa129c35180d3017a39dc00b800f163e2c7400184cd0e9601b4127813e80871b741b58007008501b6036812303ea1f3441f8529011d01b6000804100da3d8442d85291dcd01ae00380010c0e1aec3258b79060a3e3c745856316c901a6027806902320454009821704da001c33886dd0c0e182c2e484cd01324f84adf836b053a01ac35a81371cee48eca4d830305722c7477781b91d1504de13d86b50dba182c9f0800727d249e408ec8cb107901ae14e86dd06d6004c10b826d0bc2001c00080410ce2181c30580d10c9602f425386a31c6a39dca6e8229057214a4031885710b604fc3c087d1023a048c12c806b036e3d0204cc0070002112430386bb00ca192c182809929320d0c09b8b79028e07fc1bc82ad1eb606e47444147800e181c6dc4137800e181c35d864b1ebe3e3c7778f8d04863a2a04cc099000e19c436e836b29e64862034c04f0ce21b7414083e50f2e001c36e860b00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x65c05080870b9a038494b88df11061ef443e885f10fe213c2b585e100a234c434e84bb26ae32b419b8c69002a104421296631a8630ec2aa813b0cb6567422483e9037e073c05384fd0aba05749b74015832e1c2c979881d0d921afc00a813b0cb6159c6be80bd049630ea00ac01528e636fa028d38300a20314348815481c3521c9b98d9e817b125c25d934f019e10ec23a91db107221b424840638142038442685c901420384000874b1a82048c27f80bd07d20fec099884b2446018cb098737025e195a079c1c3037e03cc749410b87ea335a070c0870b9a03840858a5b0229042e00080e1034617240508121006a04744d3840b02160444a38952900ce0c44226966b1305047600080352706047439084810866131420681c8824320bc05e883a81c3021c2e685c901c205a4028805b022b2ed45dc8bb1046e2eba028c00127060cc4985811d0e3a1c8414c855d095a048432383b5014e01441b6952881c3021c2e685c901421d340ec947301c20454094816307f631720b1c5cd0e9a0764a3981290e9a0764a398d370b161c841cd8c5d1aae356409d87730dfe233c464880923920d549e19529237220da094c12907d20fecace8c571836318c62c8425061104a627f8129252e234c3b98d3a8253065ca438d20822b000439b8129022a058c958840f067e4c0a094d473251e1c8465a84630906029c2ae81290b110386000947327064c2c08e855102420fa40b3929701c206060cb85b682cf234c0784121866257b498140bd832e4d62050cd8b0b9202f40438d61178626342e680a1099a17840cb8d450aaa4dccb48887f10fa220c94b854b109e217c3de92d511a636141b08d33182258d461e933b269e2004672833702ce24b463587730276048432d416780021cdc1ff9613261635dc91196df025e1114341820f077a34742784121837e10ec0f28abc817b358404385c91786065c05e8d452d224dcc94b88d31822047449687731aed047638e87210c8e0ed41398313082502f60cb8d4526e64a5c469891f0e3a361400081971a8a4dcc94b88d303321e24672930b2c26157425680a7814e0ef427840878b92021c05e811d1abe048c08e85df0982065c4c68d871b06354400086f729c64a5c46f93c31876350c95888f50b1e068c262840d225d04762ef884d024600043a58d4109fe04749558132817b177c6c58d61131a2f0c00080a1034e220c94b92d511a63f4c6c28c112c6a4aac112812081431b8c3768dc2810f00042e485df010e00d443c947300ce2bda043c5c90142021c6c58d5f03024e0c0b482dd030e1a446c14087817a20bc3a68bbd010e065c900887b19bd02f66b082251786069c94b88d312161cac6a240a182ce02f40628d5f1b16177c0b48197014206446a886910e32109461d419180021cdcb4940bd817a20bc6b040bd817a1d3411e40bd817a0644464925d02d2069e0cb81a6832319f49528c6a82cf177c9c1819102ce03140508d8a82cf059c6b080a108fd059e0b380a10479059e0cc8166834f4dcca718db083333514b488c108323000439b92ff287610da0c3c18717561eb45eb4187832e1c646d78cfb18f60c9c1f680e8830306043488dcf17d2342411d8ca8830306045d58bd7173e066c20b87188303065c2a787191b5e33ec6608555238d05fe40a91f882f7105492b417980024e5a0bbc04f160d0586000867702c10066aa9801882e30004985416d833621020b5c0b1101505a65e18bbd0e9a2f020b3cbc301422ef20b1c73711ea584c08a41618a1a14420accc69270632b20aad1f9195905460008735145105260af814788c22e820a1cbaf1a4a33447c28bfc827f327c6508699194d04de1f485cd11ea34c426293571ca904ce4ac8d868257163cb158135093901ae0358bb082475a5c5df4121987a137c672411d87ea212a08dc19701a504661978394803300640ea4115800210dc390848110260aca085c40b086a051408541118866206c085c1c929f2290a081c97f0ac62352078c773121103865da8d591aae300cb4d881d0dd64a047e940dd99aa181464f40d991b212e49ad40d3a21244342698fbe81a3054c9e590cc819b1c141dd40cb8c0a337a062c1d917d1030634b8718817b07645f540b980021cdc985920c8167480430240a18d221d345e08cad1abe354421181970e3102769548b06813300040818200812332844488abb1a8d023e18c961308f5022e1a88b2280db5824036408787ea337a03cc8db180101be00095c480db031406c80c680d72efc2c78bb280d32bac20e8b2c80cb2bac2118b2280b72f041fd8b9280a310dc1f1404f88362cb2021c41d19a501060098720803305946d48166802f02d45a640159a861d3469f401380021202008c3f10d11003e54d8a72801b198432f40078e0a187a002c0f10edd000e20e88a6800300140018159000100162f88003800201c40118077000e00340018015000a53f400740058002001c001800d23f601140024003801a006400080230006537c0068001000e01144558268800b0664003809100b201543038921126e24bc498862d0749000e00680070002024403b8005008a0044a7e8003009d0046003809100b2015430381990ae62a7403783a4801b00040388023001a005406b800fa4260c52006c007000201dc2f685ef07ba00340298055000e) (q (ReplayFast.packedGroup 6 0x2cec07e80b50e6e0054a398555168a1bfc59c945f00ca05f45758b072d9a13fa00ac5cd002900760038b4c802b00042ef84c1246621e408f8067094207c2003c01d1abe172400a801d000e068c2e785d11a6e018c5da80010dda042c39a80511196011ca9492d705ee243c2088cd7032a4e043f88d47185e20041438827268a217c0958da280a3328402d805080c700745da8001002a172400e8007034634dc39a806b11964e0c2058063008f335c61780471ab501ae00e8ca1002a007400385cf1a6e351c02dc17b19ad01464628cf6800f00746af80150a4a00745da85c9002a00740038ca1255200042e88d250b9e34dc39a80512a5214144878d4702a630bc067805b0b1e357202dd02929f2288a028c92303b1001e65085d1255234942e78d37000e4b5c35a94732a52104431482f700a2310c9af8dc480a301446ac400780024aa42e78d370e6a076433e8d470aa6001c6ac92d71aae180c3368c5d26161c8404386430ee201bcb09808f04e65c0445f80ff0fc5001e0a985530d2611bc0038239185d0146450927b11d5007600e8bc1003a00542e480510a4a068c52d84cd0bc217442e78bb100b61bb45d98bbf00d62ebc5d086fb0cd612ec308819b08d60a4433e910f227204e492d405b97624e0c02d406389de5714390405b974221bc5c9405180a2007400a85c914b617445d88baf104a184494b867d11a62ef4a9492d7085e0c340f64051803a00542e485d10b9e01445d780010b92007400a85cf1762209443e885f0e6a4b5c02d8bbd2a52243c0438bbf02562eca028d2a917622ebc412887f25a601442208bbd00b70004412929711a64ee433e861117060fa402d92372c26488c222930a80a32ecc5cc8b8b08b22eea00ec015003a018c05080510ba2232c2e78d87032e038444192d50f8a21f442f8d4319c634c461d85c11aa1028600a801d0a4a018e02881970ba2173c070887d10ce35446c38d43276e32b2028c1970ba2038444192d500a24e0c4658525134e30ec94c8ce280a317440cb80e111061f1443e85cf00a24aa496b84111aa232b44cd8ce302a61c242ba932080a3065c6a88c3b195a34c4067841f24e5007600a85c900a2173c0008063003a068c0cb873513360284a9492d71196174417b890f082216dc43e888310be4b5405e80c50976032c1fa8f790cba1daa065cce102563352062cc291002334205eccd31a4230ac1fa87668143266c0cb88cb0b6e220c94b92d511a60284b7788010f1230da031c5cf003a018c0008197290e220c96a887d10be068c39a88f7017a54a448780c5025633843028caa818b334c3028c9c817b065ca43929711a60f5c05087892ddd007629285cf003902864408d3e803b065c031948710fa202400e8d4f193e34d46ef969118b63004b0992ff010f4e940a8401d80021cd40439529121e065ca4388830f8a21f4433885f09e6028496b92a90822117400e8cab183a163cb1580cf026a288a00ec557032e490c9e5801d1871028664e815325ae4aa420893511855021e0008197290e4a5c469887d10ce1cd40ec867d254a021c95488812d2218444b4875707d20a3491b8c672856572cb12408784a21d5c65588a11af5018e2e88d23032e538c43e8867193634bc9db8d2080a3065c00a87410b9213342f0870b0b9e01440d180632706269c2059105225a44bc0f2849b1336162c2db929711a61cf433e876511ce14a2031c1a30b9e17440cb808708824b5c2088063290e220c96a80dd032e521c44192d50142032c65440a18aae065ca4388830f8a21f443384bb0cfa1dac6468cd32796034430894f91385018e0318d22810f173c0cb80a1290e4a5c469808725ae54a4217830d098a03c2043c197290e220c96a85cf01ba065ca43888325aa21f4433855725ae10440438ca902a61c2430296f30aed021e0cb948710fe12ec33e80870ed63372050c5d10142018c74785d125ae1044b1a8142814336846598d990dfa33b2031c19729c64a5c4698d2d1a421e2466840518a4a173c2e8819700c6521c43f87f5109e0284067933b2d8a11a4028844125ae189c0ec8411014f08c435882d280a3065ca4388830f8a033c43f87f50b9e01440ec92d70d6a54a4208862905ee077c169813f02a608e46a54051832e521c4cd887f109e4cec06780511a96327c35886ab0fe50146a43887f109e4cec44187c510fa219c0438051194d02860cb9487252e234c43e92a9014e110496b81d9082219f44cd8c2d01423072053d2a9014e076435a86291331029e0cb948710fe30d461680878cfa12ec39780cc80c74aa40cb8c2900c6076435a94730c52021c6d08cb31b321d247259372810f065ca71887f25a6326c3a48d2a80c74aa461480631a4619f404381970aae538c43e929711a6326c050c8672552054c38485750aee1cf423483e924464ad2031cc2900c6348a043c41f1935018e0cb94e310fe4b4c64d8d2b2bba34a2028c41f2795011e33e86f2802b018c6af80631782005403180a1010e17240cb8d871a861bdc9b98883252e4b5446f87512786360c61d804719c604dc43d404780021d446c186f725621304698935725e632b42089635276256740188445008d00560318d5f00c6028404380151782065c2e680e111064a5c96a88df05ba34c467193571aea056200ac01500c62f0200ac5c900c6) (ReplayFast.packedGroup 6 0x2e845c1963f11064b540de40438b7e065c036804326e6220c96a81992b9e07343278ccf2bb631520e6c19726e6220c96a9395032e4dcc43e885f18a204ec2b48cda8333065c03681a300864dcc44192d510fe21242df92a710f62fdc6678197016207340b5413dad1a3f3a021c1970b7e1ccc02195cf033206042dc86c9096a12e44ef80c50279066644192d518b24e2c6694043832e010c6738c1323c20fc44159297030216e436486631059010e0cb84b90b72220c96a804319a64c745ff406d8b7e347c0cc95cf1a8a15540cb961110fa217c40481cf18ee31ac09d856719ca01b46c441cf9a8a0664ae791fb07d2084467241998b7e347c6a281a3254e065cb08887f109212e43998c1101621a3448993a709b6158c289817b1f9d01b645e866880d306442df8069167e2cec59b93a1273a3ffc587887f0a962bd41d08b4280d306440f5801f032201a403685bf03322eb42aa93a1273a060443f887d252e152c42f880911be2fec0e78c5502761bd41fb85671a36345410d9685266d073e2aa872d0b62315437a8d170dfe4eec40e93c31932104461381790062037422293b0833316fc9d0939d03be12e42aa93a1273a065c0c0887f10fa220c424885f0f7a06642cb816b18c20fdc0f641cdad1a3f3c2b193a6836f47ec1f481ec833315540c080f390fa217c0ee406d832216fc6868d3703224e845d884b9273a065c2dc887f0a96212462c8bff01621a3426d85130d6a18a499b8d3a80d316fc5a693a1273a2f0c6a28d611a3e31ac6088197101d007e0c881cf039a007c03481910b7e2bac5a38b3f166e2cec596869123fa1b2c95380e8803f07342df85e1003e2e845da8bbd17622eb40cd86a72c7e15545c1887d1106573c42f87bd1726196c1f6813b0dea19a422885670dee1c04079401f8b7e06646ad8d37113a1a4466b841d02be007c62e83ed064e576c00188271a8e20243198a9a803f335c68881a32b9e4e0c6018433194202c400f8fc900da30ba0ccc15f0b7e06dc68c8d0d199e193c9b99349110632643a892d5033235d49c18c54836f057c25c85b911064b540f7853503fe06dc66f41ff8ea23384353887b181a573c3ec41ef82be12e42dc81a303de337c9a4841d195208d49c841ef8972057c2dc81ef0aaa4a5c46f888325aa21f442f87330d2247e40ff95cf23f60fa443d8c510276196c9d384d313a217bc83c41ff83ea4e0c64841f5991a1a9c5f941ef99a6010c9a48235193a4e0c62c41cd969a16fc68f81ef178635146c28d611b1233942aa86e72ce21a9c43e8c1110be2024ae781cd18d507be5e18d451b0a358467285552ce21a9c92e8c112b9e201463541cf839e06442df81ef166e2d1c59f8b3b0ea22d242f28b4283df2d340e7c191039e16fc68f8d110b7e2eb4686819726e621fc2a589a127422fec9ce8c550e3a18a499b8d14839f06440e781eb8b7e07868fd8403080223420e7c1cf032247ec0c88403080207840ef8bb083c3100c20083e9097216fc0cb85b910fe21f4441929710921fac42f87bd11be07842aa81eb03db07749c694ac83d715540b5865b17e107864d78bff1a7e0a9c9428691185634848fc85cd193a05e49d293b083bf2ee45c18777172507765f885450cb5073e0c88d61274235148fd83e908022f0c0cb8c6b027613d460841999b1a2f146758d910aaa065c20e85b70332220cae792d52bb631ba0e6c62f0276230a0cccbc50332305444192d523c106f60b68745078d06de44192d52729069e14393850d9e1c1a0cccd8d178a4dd46c841918bde001a0c3c153195905f65ab8b55164a3fa4597400180021432049c001012500b6000802c82f700041034169800209520b3c0010871058e0008af682bb0004145415b8002243a0acc0010fcd055e00087aa82ab00049f3411f8002047a0a8c001055d050e0008156827f0004568413980022d8a09bc00107b104ce000953e825f0004b06412980022aaa092c00114dd048e000889682430004532411d80020ac208ac0011391044600095a4821f00041c7410b80020e1207fc001243d03f600095ac81e30004a3740e380024aaa070c0012ca5037600092b0814b000405240cd800259ea065c00128750316000937a817b0004919409b8002026a05ac0012419029e000812e814300041c0405f8002017a047c0012879021e000945680d700042bd4067800250aa032c0010249018e000924880b7000491b40518002574a027c0010cf1007600086e0802f065ca434007800e2cfc0038b4b002e001c2e485d10b9e007459d804f151e00042e885cf16762ce4412929711a621f442f84bb0dda068c39a8b3d11fa2d245968b4706a2163c92786d902b654a4591913909ee112457a94d5121e232c071903c809f2bac59c882511064b5402788cb27064b5c2088b2d160e33cc587404f8dda2cf45919363165900762e785d1003a2a3c08786b52a5218a417b8b3b1672209443f87f515d62ce415592d7013a10449a780cf25b60b4a00ec52515d6173c04e8b3b003a2094350934f019e21fc234919b0fea013c96b84410c4e1044053810e809f2cf4023c46f168900762e88b38802f001c5a580070b92007459d804701fa15543768017006a51cc00a8b39165a2d1425d88250d3a1bfc43f929728be213c4698411009e056c58384fb15e9011e2e48007003a))) (q (ReplayFast.packedGroup 6 0xf606787f5109e4cec35882d6803f028c0274011807a2cfc01e8bb5007a064400f80431a6e01a40ca87330b7e004404585cf034601b46a381950ffa35742e888cb0b1e4b5c6928c2f08ba033c81e406d8b9e1ccc2d885d10e3a1c840378d471ab21f5c0368d2480d3010c66b803d832216fc01e8b370322007c0218011007a068c57587330b7e022c2e78b2d033a2cecb38887d10be01a45a48b3d0b1e1b647e785ef09a644e2034c3a3168500f60c8801f008600440d1803d00d101b62378a6080d316fc5d685bf0b9e333c0cd806900da021c2e888cb25ae342c613845d1a1e346c067858f2079021e2df88931a3501b62e785b10ba21c746878d170d86342a034c5bf1a1900f60c887330b7e007c02180110116173c0d1806d007a58fc43e885f00d22ecc0958bbf07462ee2034c191003e010c008806d007a58fc44192d510fa217c43f87f50e6616fc04585cf034601a42e888cb25ae0dfc2f784110d7635d41e382f7010e024409588b2812330e49ae8d2e810f4e0c63040698322007c021801100da00f4b1f887d10be1ccc2df808b0b9e068c03488f7010e04ac655408b82ba5a32043d63f11064b541a8944d10c604f43ec4069ac7e220c96a91fb07460fa4a268ca4807b2ec40cd85cf03461ccc01e85d111964b5c6908c2b08ba266c2f78411050e1d7c067817b121a06ec7c8403d8b9e266c64e88b711063a7c96a828500d200f2036ccd306fe336a008c011167e00442df8d1100222ed400881a30e66335c0ca806d0ba2232c69b8d5b1a4a30bc33f8693096e0a1c04395cf18ba04ec1f6832710ea03847324087985e0a1c6ad89ad180623bc3f6406d8b7e004466b819503461ccc6ad87fd0b9e174439080130bde0242008c5bf00222cdc0088aeb00222cec596819d2ce221f444187c525aa01b404388cb160e0a1c20c938523a21b1484f8b1a810f219c0ce8555010e022c5a4408783461ccc2e887211672173c5918013167a10542f780d080db2d1cb38888325aa21fc33f8087119601b45834087ace2220c96a80872b9e022c58288631651021eae7938315ea218c59140118b7e00440438ccf1a1a2eb462a86f507da0c9c05788cb184e106407440af975a333c2e78c9926c6343a043c5bf0346004425c808706de174446580af17262ef45d08baf17160fb433f819b0d260a1c2ca40af832e03cc2aa961110fa220c42f88090f7a4b540b5819902761bd41f683270c2a196c26486690ace4a641a993a7037e1144131870f132602bc820419998ca315c40b8c1a82d733440b58dbd184503ce0cb84b918b2334c69f8d2118560fb433f8877212d021e00885cf1336021c5c98b9917422ec45d986f507da0c9c38488ae810f266c0cb960f10fa220c42f92d5007a021c0798a7d11ee1bd430c9363195503ce4378c4918b610542324087832e1ccc6288c8d19aa04ec19292430e121da467089d11cc900f662c8c9d2d66334a008d5cf00222fec01e85d11196342c61386f1199e2eb41f88766807b573c0088bfb1a1a15546678bad133a3262008d5cf0022174446580870aa200f45de8ba117061a9c5d8403d8972065cb07887f1106212496a80f30d1a02c426d803d02d61a9cb648c3682d7334428b8cde807b00f469f40f397de2ff45ff881718150046ae78011170603cc5de86a7174103ceae78b8317462f3c5ce819b0e4a1a940b64011ab9e004407985cf032e584444192d510fe212425c813d0d1a02c443184db19be145c2e88cd0827b065cb08887d2b9e2fdc6008351082a4d8c0a98575181903ce0fa8ca880db1a540d340118b9e01a46698d35002234fa034d5cf17fd010e0c885bf0086078459f404380d22bac0c8801f255201a458380430b9e14942df939d0e5e2cdc59d8b0f16462cf44cd86f5064a107c0a987091ffe21f44038df927262d142d88b4880d3064400f85bf274214949ce80691762077c5d640698b9e065c39793a1273a266c036806901e6315464c8d0f064a1c243698d1481e7266c0cb961110fe21f4441884910be1ef40db816a80db266c0cb872f1a6a316464e94e30e1221f42518d3a8087010c59f85bf00862cec5758b47166e02742e888171671010e2df93a1273a23442df8043176201b439793a1273a2ef45c98bad02760fdc05892a911fe0c645c586871c2a2a04738406da7422e0a021c043032e16fc9ce806900da4e849ce855500d2315409d80f31a3616dc43e885f0c32173c68740f39a321a0439787330ba24aa44e897091a160c643788c270b761a4c738828324ed01b62aa8197016217440ec88b113ea315a034c55527424e745fd80f32c21010e0cb85bf274234fc5ff8d0d0972211401ed2852529007e0c8801f00d200f459f8191003e01a401e92a715d62cb40ce8b4d10f620ac4308b3a807b010c5da80430346358401e8cd71a6e10740ca95cf18ba04ec1f683272bb6209c41592d510121eec47084c903860e6c055806d1aba1bdc1b894af086a1594692406d8b6220746ac403d8b7e010c6b092a71a6e335c6018d11083a06540d186a323c202c434682850b7a20a4320813d10921fac01e85631436587c8ec84dd09b20984b2640438b7e010c5e1806d17622e845d695cf0bc258fc44187bd10fa217c0cd8555172604ec37a83ed0cd2196c9d38567037e1bdc3808451015e3a4a036cbad1762) (q (ReplayFast.packedGroup 6 0x1640618a690182263c0588abf032e01f202cc0d1000a052c56380e913c6005432c8ae0800b052c074800500b2275c0af80150e9627720afc0e900b2014c02a894b03aa001448889cd018225bc1fe89d5032e122437589d880b3001439c81dd0e06014c02a894b03aa10440028059257a0054504874b156e5aa45494059800a03a44a5805300aa0754208802300e2030c06080590e9603440af8a63006a06f42ef4059800a1d2c02c40c181a2077c21b4059922201644c589812de200d40cb8987018225f20afc00501a2244402a80b1036e28740a981971f69052e06881a7000903a607480d1037e0012074c0e9032210440398025122204640a5805500a6596c068894b12fe057c4e3813b1531057e51880050e72244440e88d90eea077400a89b10f0a2812074c0050e7203a40e681d102bd073607480d1000a1ce4029805503aa10d40ef840c81d3034400280e902be07344fc874b13fd0736488805300aa0fd4595415f81a20014039807100ea01dc0f5896481d3596c08c891100e600940a58023089a537c507807700e201d447181df16c2005435e80d1000a014c4f483f50b3603a44b2895d128217ac49f40e99222014c02a809f120e13dc53a40d1800a1ce4488807300e203444a581f9015222ac07481cd023206644f4840b04b659ba074c0d112960664039807103f2596c0af80e900ad066648881e71449057e4a580d100e6244403881f9000a1ce402a92d700a610ac0ef84c5081a241c51240e9833228c2068d65b000a1ce44888059004a008c2e785d10342057c069895d12a6253c4a3895508de0fd40cd912b01a224f438981df12be03a40e8c1190815034e2e885cf2cb6034a0afc5d10b9e596c0e680cd01a603a64a1895d12a6253c49f866512a9034e038807303ee008c01281a1013e28c450a846f1411015e02b805300aa0742002ca3f004a008c0f6819f01d216fc4f4802900ee117c01180710186035c03981f712961784488805300aa027c4bf88d5032a17bc2f68049142e034c88783c3205a001485e40e9944a252c0f6891102be079c0128023033e01c403981f7005201dc231910913d22874029805503aa10448fd83e90e66035c2e18a11257a03a41e185d70646018a0f6d39d115607b4039807103ee014c02a821c83db01cc03a81ed23f60f4410083b7001e1ccc01280290abe0072100c025005205e410080350abd080629281ffa74207d606c85c283db01cc02b805500ea0efc0f68337072907be20183e483db2444064873300e20094011802900ee16fc061845f00a201d403983bf004a24440a5807103ee014c02a81b1073e23cc08185ed093907ae3a5895e83c31d044d28a3483a3434c82181d121fd077e144830d1e21077651f874f1449033621580cc83b325c451a41cf948e1d5451241cd88520642066c2d1019906de39c81bf142a00d40db8a24837f291c3a58a388233015c02a8118837b4af450241b7947e069e3a78a468333272c11c899483230cdc56c418b80b2014c54540c58e66031208cc3ad0231027e02c805300aa027a0bfd6d31ad505f6027828f139d05ee1238249085d031647a948d018a0c3433a8f1b0962235a0b8c3e923f6119a0b0c4a102c103ce0ce855706521054079873b08d905ae3278d1e82bb11cc217415b968205465a6813d8ea62d22006c6f50aaa1c0c192800c8267065c6aa4117a73a032206cc5db098203743dc406b8e6a4b5c21783ad065e207c9c1864700d6018c1ca80d90b55044e258808111ae013a087d31f004e47c2076c0630bad026e284810e806b00d41e2405fa4b21cfa01ac5f1006a167c0084035802a18a42cf809b0b9e017c02a80590b121b7c2a885cd0c7e00d45258a5d14aa1bfca2f841108462b644e640358b3e00542e7862900be015402c85890aa218fc01a841101da467443f92970a96237c40e8a8d21662b2a076caad15621d1c5414035806a0054314809b00aa014c089409b929a25444aa859912b500d62cf80350e41017e5348a99157e1664569403580e248a200fc4c110f2026c0a8947c802b0054a94803502b5005602f853b28e616fc38585ed002a007c2f8853b000e4af406b80ed123a24144988925122e24ec1878b0681db14ec02980ed00aa1a6c95e84cd0d4617842ef88ab0ad604ca00fc05f0a7651cca38801504a617b432382710b7e133401a86a30bc24b5c2e785d1003e17c424380ed0706001c21780550052009403980d711561a6c2af81712916244424e8a1714da06c424d825d25f500562f6947100be18a429d94730b7e58d400a92d70b9e4aa42e884110be2068c262840d000e035c3bc844d022e05f448e8611124900562f6853b0b7e133401a86a30bc21c2c00a85f1000e0154029802501ae1a6c07680511222127450b82210ad6177a09cc07300e207da099c49d0442285a02fc09100e6009401185f128e2191c32480350bda4e0c02f81a1122201cc0388a0d00a601544a5897f027626c2048c5f1012104ae4d48423082a3392079c7091401019603283ea81cf3aac09940d9831608144b0400d801a05fa068c3f524020a14b7483cd252e5b3a00fd301003e039a057c3272709028e68c899f031e347a01bc28f006d02462f6801081174e9409c40879a7a343406c881c80db5874b91960706c901a62118bb0808723d40628f1f1fb5) (ReplayFast.packedGroup 6 0x55fc8fd802d2646003c00988f900de34e44bf813b18bd018604882c9176e2d042e285d30126355403081a3010e1c9cae781711a4e521c66c888325aa137a043d57f0ba60b245db80872202422c81680cf1a4d021e5db8a591a4e021c3b34061812217142e980931aaa1cbc1648bb727421c9c18c80611d72349c6b38c05097637c4a434061aafe174c90b809723f601842c28136812f4c8c8fd4093976e04cc5a04091976e2d040488c312552232c04f8cd881230244618809317124aa496b88cb23f6009c38e87211ace015e8fd80c50c8e015c20340938ad605fa048c09118624aa466c40918122268c5a080910cfa2edc6188097012610b404f40938e6a024c04fc3f5032a35540598ca281270eb40494097976e2d040ca8d5518be4a94464925d290e5a9a048cc31176e35ac96b88cb082234e48fd8ca31aaa0fa4238408787d20fd48fd8d6a80e7299c5a34069899a170a033c2bb25f20562023c4190976067484b86cd0d821b1c3679628806b011c59c4031a73a00560438d3f002a024403881fd1a7100568fd85b1012234dc3998067002a00d468680691676025c94b88df1a7a2074208842100620cdc073839280d301cc0348b3a812f43a48ce85571791019e03381fe81233514033c0710122021c69f8009a3f64e8495487330a4a16c496b85c326460f4c1e8802d0f7205a40338a79003a175c0049191041a0142048cb3b011701c40644087a742022c69d4069993a2ec40348197010d022e04580711a71022e0458d3717fe351404887eb255230ac14182f923f64e741f482a518b102465ff867b0c061a8c397873310d22ec4048957f25520c64615869505060be404b8d210a3612ec7c0933a812f2ec42e985251a6a039c64e8153267a179c86a40918eba3502045c7550115023626080dc811734e433d8d370b7e343425c939d01162ffc59d8c5901622ec4874887f0a96212499b86af09b5022e6868bff1676316405883f704362ec415187ef21d101d600f85da805b055c03a86ba8007000c2df8caf0eaa328a008cbaf028e37dc5d84003899a000c2df85da8007000c00885bf005a35b203ec43526f100b62df8733019607ec57293a101f610d40a281e719ca068cb3f4011a742000c2df80112b9e00b45724053a20e06cc844402d8eaa336462f8d3910de3552008c5bf15f9000eae793a1166e000c3998011011e00b421a8bad00fa507491481d50306014a03ec08f0102041c02980a72c81014e0ea812d021500b6097830b1b76036a008c00300fa1ccc04586130346023400884f902d601c407d4011889a00b414486a3070e028406d8091056e091402885c30022028c2d2805281231f8c17786b10a06285a046c18d245257ec0808dbb0e7d022e21a807700fe07ec2fe818d2bf6068c04b407f834613e203ec733031202d2001d1cf1a3e1a443a893a1166e333c68d800f175a000c6874077828a3c8c5e14075820a0492039c08b2761007e05e852f003e05840f84057a3f60ed42e188f900b2015a002c00502f901c60028090806f001401b4011800a0042036c005110d018e002827280b7001424c4059800a0db202bc00504050156002891880a700143e44051800a1f02024c0050f5d00e600287a4804b00143cf4023800a0232003c0230e6a001c96b83d309c2013a003c02307fe1aec35a827d000e04340ed400786621cd40038063000e008c2f68024800f00149ce80070b89009639a92d707a64cc40274023800a0cc439a80250072008a012c00506621cd4012803981fe1f0c2ae8050804b54a443c86b70d7612c429f80390a4a009201cc00506621cd4076888680470cc491685250072005422093310666008a01cc331245a149401c94292c2601b201cc735014a0482012c7350bae4cc405e80dd004a0f4c96b40258e6a02f414b80e3004a21e2014c01f02c50096198806c80471cd401c85d70ef63d7408f4005929600140398071004a008c029805500ea01dc01481f90092015c06680590a9a140402d81a106360b6c45f40599156012402b80cd00ea00140388059063601cc01481f900a601544bc8a3480b3012401480052742076202bc02900ad0126014804900af073c0028a34809300a400281d90052170c01480490332035c039807103f2014c02a80250046067c39a800500ea13348fd8059217a40b4b5a807d1f7e03ac02b84070642046403f8901031618f488784e9020501fe024870b004a008c0cf807300e200a40fc800500a6015403b856b0ba6009c2a6910f09d625dc4bc822080af0094011819f00520664039807103f2016439a805300aa47ec03e8fbf205a133404f8077053a02dc3c6883100ae235c99884e512ee15ac46a84f72abd015e0128023033e00a40cc807300e207e402c873500a601540ea91fb00fa3efc266902d053a02dc3c687e12b9e015c0028075155e04740ae88bf21fa0dbc11f407d80e601c403a807711c6139c094404992220094011819f00e601c401481f9000a01d403b80452cb625ec06b8b890fa601fc8fd86308053034c014800500fa0304014c0530272015445585ed0bde24440388023005201dc2df80c308be035c24e897f02060124541811b149d030606989a480fb078456f40599222065c0ca89f2800b01c43c388ab01a2244403980710046014c02a807500ee03a4002896503aa)))) (q (q (ReplayFast.packedGroup 6 0x4aa418c8c2f2e02033c8ae95d72089027628d8011014202746e08030814312ec28d8011032e16e495493a110fe213c99d8bef013f0fdc1168030813301c40ad400180e2000404f8b4080031c2c01d8001013e2cfa000c09f00e20004b408b3a8003027c5a380710e660264016800105bd026603880990022170c04f8b3b0aaa07ec39780a10146414c34f852f1672209443e8883014a4b5405340a380e22cec2aa872f0e160d0c44f85a90ba62ce4412887d11064b540538a571646391c31540a1813e2cec2aa80110e5e0264385834301424dcc43e888325aa029c05180a4814f14944658b2d015e2c1a052c70b06860ee452b8b231e9218aa051c07103f6227c2d48deb0ba62ce40678b07013a232c0d18a57058d028603881fb032601bc0e385250772295c8b584cb058d027e038809e813301c404c809f8e160d0c06440998e16054200ac01518b20fb46694097845e518438f4093a58a060202bc0570b85016e8fd85e103f6068c71485c30122009c00784eb0762016a035c8cb0b6201aa02bc091085e47ec013800f00ae1c72046c01103ce355201dc03b0eba00f60388b88807700ec01e808d181900f6008803d00762d2404986931aba12ec0cb9487068e045c67040939692357404990e924d64a12049c5bf1a350236ae7807b81162d2201ec03b1a5e00f42e88b49008f01148fd403d8d4601c41c8403b8d4620f403d803b0eae00f42e88d2e807b1a8c03d883d0b9e004401d86a3124e00ec3ab8d4f008e32ac0a9803d0d4620f42ab84bb25ae10442158c39019e0262023c03d0d46149441e403d807619f43ab86a300f620f401e88cb0ba230e4023896c807b00ec3ab8ce10d4632ac01e8d4f12da03cc493403d8d4601ec2e7883c80771a8c41e803b0b9e01ea01dc6a300f620f42e886a31aa220f496b8411012625b46c3872f0df634c425d80972dde58cc43f887d10ce00f461d88cb007632b49598711011900f6143803c812f1a8c41e809325ae10a4351807b107a025c2e88d30812f25b404b8c3b195a107c6a885570076033c25d8099a3b6065c54740978d464aa441e40938d46249c6af408d865210542ab92912c66155c63840479aba33840238d2e80eb0d5c00e403b830e3542019cb4d01262c8a00fcd611ada004463583e9045a3512008c01100e22eda008c5e10b860044038801f006600ec04b8bb100e20044019803b176e2ed4412929711a601d45e0875b177a001c5c98bb90d064a94575407597622ed4038882510fe12ec008803300761cbc9d092a917062e2c8408bb88077176c5e18bb70696023401d80fb177900ce0388011177e00ccb608bc280672efc5db875d177a001c019401f80e2004400f8bbd01f601d45d784c1130a013e39b91fb25ae0f4c027401f80e2004403a8baf0e6e007a03ac4f30bad0046038809900222ef403a8735003e175a048c7350b62024204cc07517422ec404c8bc10ba62ebc5da8bb90d06297c3084099976a174c5d7882511064b5457592d7082235d41e391fb172610145c14075978600445de8071176e1d3c5e0873300e9004603880fb00e226140388bb7002203e204bc5d3175d00465d88071012e01bc5758bb5174247ec2e9886f07d22ebc0088b9300ba1a4c25d887f2b9e23745c14097976e2ecc4c28097176a2bac5d094e510fa217c2f995cf1725025e5db8bb30b1a063c5d08b8315d607ec1f8806f034644bc2eb8045080e13ac39085310a56018a04ac12b1731024e20b8b2c812300a42eb408fa3f6170c4d580d9080d02260a18318810f2ed465081531a8d002e0f4800a81074e0c07e84e280df052447e40618b9e02a2002c6d700090176333887680a701c42e2403b93561ee2019c0c915d5008e0138720803312c42988022801707ec0058b89176e01845a0803329f213e4029808f003100ce5a08bb7220e078c0f2870b00c20754863808f1f9213e401d81bb225200cc1cb806f00ba026c07e80950936074a037c26704c6097451b91130c2e445202ec04d24be29340a983432b1e4f3c0e9400b976e01845a0806f03f613e49a580910392025c0059165006706241af80b480172edc03081fb168201bc27c934b03aa025c7ee808900ba2e2438580910392027c01d90db009a020c0ca816f0066451c131809310e6021c933838d00160b2491c400ba1b62edc0ea80e501be143c01591772a5a002c0e94087976e0754088884705c6021a044c0f501ee455c8bc95d70a120262019d0db02de3f7401d81d5168213e41b193cf03a6028401980f5015a455c30b82b705d62fd2019c05d009a563c2b58571029e05348bb8089006654aa050c26704ba455c30b9150813f2edc5a084f900c20d6c0704097838a06b47dd4093a1b6112c8a34091836a06bc7ee4083976e07ec5a0806f09f2020404186df01722232041c1fb168201bc27c934b0106328c44783e7052613e419e83e1049a24e41758396810f0bac649406f83f62edc030808f010e2d040ea8053003301bc0b28a4300320204998813e810f4d2c0a081d480c31cdc030406f80de07ec5c48bb703aa15fc0438edf0081021e5db8b41010e06ac0e39014810f2edc0fd8b8903aa15fc761804080a7014c0d781b920e501be5db80131ada109420e8423186233649d88ca280c3223476140139712171403092d701220b245db87351682) (q (ReplayFast.packedGroup 6 0x2fdc6018c111606026c390807500824e0c816835f0aa23d645f981d710c9003e00380051815003600380050076302a001c01b001e01c400081fb000a005c01c844d080e4aa4006801b001e01c400081fb000e001400187e2801b006c0078071000207ec00380050e661934006801f10d600842ec89d100461132010c00d000a001c0388319001e00040fd87332552101c0328a76803f001403880070c9a0c6400d800f000207ec39993b1016a2a8a00dc01703461ab4002800700e2005c00081a301924aa418c800f03f61ccc032829b0007000c994400f80e207ec00f8005001e147420381a300de4412007c0710036176496b800f000a10a440980c72662013a00dd1fb00e2170c2738733003604fa00bc0070006005c63287550085006e0068005012e47ec0388407004e170c38e800f000e204cb6580bb02f201549aa8050801f00340388a73001a01c400385d9001e1c82004c7330212019c8fd4007800e1c2c0044007800201c4023800723f61004038801b25ae01ac02b401b800e01c42ed801b0102021400091fb0802068c03881fb000a1ccc411853700b203c421a8077010613e400580fd10a5006e2d891fb00e21ccc02f877b00c6008c01485c2801300040388046800f000c633800500e247ec2038009011e176a000c001000a2bd2000cb3b167e000457591fb003615540018b3d161e009c2009383165a2674591400180362cf40008079013100065a4807116822cfc03f815100e22d04412888325aa1d740008b0f168e4b5c003841100de008200dc01b26da01c40018b0f003610449ce8b41169a00cc012813c805b0014afa4025800a1ccc041401b967e006c0018b0f273a01ba00dc01b0aae16dc44192d5004300145968af5050a4a9c1e5401b80064e745874005803601c400285d880370014038801b0b26184a00dc00500e2175c00d93a1000a01c4ae7809525ae10bc01881a3003e1ccc03291fb2afe13cc03485c3266204a408e812305aa3d6402680210e421c7434d849d07620ebc1c3801914f6285c4de8a270936148a010d5cf000a0084007c18f001d00860028071003602442e1401b810e0252002d5cf005a01cc8fd95cf000a00e400f807103f60fa4201801b0026174c0378025000600446288c6518ae481c0108c1b09d6170c2708612804b01c400992d700c2016c02b401b880601c400d82bb0bb6006c576807103f600dc9be807a803701c40fd805f006e13e400d802500ed00e639980e0806f10d421980258c260ce419d8038800b02540028086801f000c632400580e201f404593a10aba170c2c1800f25ae00140bd8024801f573c03e8071002602549d0873301c2003c8fd8027011607ec04e855d0ab600dc38e85c303460124a458113150e0aec0b388988093012405f8a870a7e226204ec71d034601c40fd84b100de13aa04ad5cf0059022e399801c810f573c045407d80fa01fe03885c280fb01cc03e95cf003e01c40fd807f051201ea03fc733017a017a03ec28d03dd01ee03b806f00f901ce9d081a280bf01c42ed404380e2000c62f40358eaa573c60540318e66039a016c003161d007e038800311f5006e0958b590129005e0018c6a801b000c038800c802b1ccc07e400d81922c3a001c001068601c40398071001a4e84001801503e9003600191fb07d216c40388011002a00346b68d6519b21bfc34b882d1aa900361a18017000647ec20383e900220034669822d19ad00361a1801103ce00540068733064e065499291cd105604d43dd81c10156006c21a89fb061a00b402f401b80e207ec03f400d8e6610440218076800708f48fd80710686005c00a801f0eaa005400b801b004e1c7431480710022358c69c80691aaa344c0cb9373001a21fc001854b266e301200dc071002a176200bc071002e2ce400a8343011e01c400a81a8802f2cfc00b88251675005e0388015169a2d0443f92970a964b4c00d8017167a00c45a285b1035100c62088071002a2d345a08755168e47ec013871d0c522d0c30e933704622bd497393a102ed005e34e84f300e22d043aa8701168e26e42d88034802b005459f803100de005c415929729c6521c59e80798ba62ce200bc015006201bc96b8411165a0c9c9c44015a5ae00c41a18149034601e439980652afe004403d81e720d204ec69b841100620d0c0a481a300f21ccc032957f002201ec0f390690276021c2e98cd31a42005419383c925b2005a043c41100620d0c0a481a300f21ccc032957f002201ec0f390690276334c1f6832709ae34d203dc031068601c466c80131a92355450c832725ae104444d407980020d0c03d403180e200041a18031001201ce0648b48801301c4004403180e200440188b471ace356c9d0809f181500c6038801100021ccc0188d691682004c6a48d5527424aa40cb80e725ae149460287270632328c1fb815321d64c8c860403180760274008873327424aa418c803103ce2ce403985d30bce063c0738525167a43c40a98b2280634aa49d080110002027404380a100e6282c0cb85d300f2538c43e885f0be600c2050d3a10022000404e80870142174c59c809f17f9028603893a125520c640fd818f0bae2acc280804e810f01c40fd80110e6634946ae96d50ba64e8495480e70a4a0c64b80808721a9027603881fb0022146c04e96d52742) (ReplayFast.packedGroup 4 0xf3a006c00d001e00140008003024e001c0388019002e30145fb8035033630442758b031021005e002800d0002049c00780190d521ac4352953b01de01c417c801700de296488640198d620004038806f011a443200bc00107e20a1401d870b000a000c093953b015601c439c87330336017442e910d207644b400b882910561fac46e87bb055212fc25d81c3041e035409a817312c21e643ce9305256e22d43e38131224a0d5c38d801d09d615446518763238e07ca00bc04b00020fc40cd805d050a02ac1e686d1065a0cac21384bf097612f406a85b70f3221fc3b687eb007e0aa2007c0050002000c093800700e2337c22d8c0b1ab6359c14283f109d647ec69f810f008a4dcc9098027110600bc01592d50abe222c0aa8ca8801b01c40028001001a00440f38c05000e359c3408a59050a0fc4393808d00de000c399805d007a1a940b68d1323f634e42aa8093084e35b425a84bb16064b5c00788cb022a349c020871d076a0ecc00c8978801b01c4000806f00063efc8fd800d053e43f41b1835d20d206c40ba8267008a00441f480030686001c39c870b00460e9c41088a3002e356c66f87611a9a10740d24017804601c42ec800f80e22c0c390400da3f60014038806f001e1ac48868c05001a000c1f48001000a01c439987550022))) (q (ReplayFast.packedGroup 3 0x4022800f000a001c0068001001200443118a868023001c016800500e219340e5400f80061ccc1af800f00e20114000400f81fa1c82006c00f001a000c00080050076005c00a801100321c8400d835f0fc62a9409381ab1565006e0388810803300040388733160603f44f64011800244040f38010802b003c00b8755001a00040028d6119ca066c88085e90bce446c88e8127002a0f3a00bc00f00760034000800500e2301466c8d5507e2066c88b8d390aaa005c6b68093176d005e0388005180a0a146aa8003160600449c18e9f1945003e006800700020014038873308b6359c88085e90bce446c88e812701fa) (q (ReplayFast.packedGroup 1 0xf4003802d000a01c418c80030e66002400992d7011200447e3871d00da0614b654009800e00b400280710c9a072c001938300e210cc005400180e2) (ReplayFast.packedGroup 0 0x14c001939d2afe068c8fd800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40306 : (runProg 6 (evenMask 217) (s40306,get4 s40306 0) p40306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h109 h110 h111 h114 h118 h119 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z6850,(R u1 Z4 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4421 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1533,(R (R Z5118 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2507,Z5923,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z168 68),Z3739,Z7069,(R u68 Z168 68)⟩,⟨Z1023,(R (R Z4558 u106 106) u109 109),Z1023,Z1023⟩,⟨Z1813,(R Z5405 u114 114),Z1813,Z1813⟩,⟨(R u53 Z2757 53),Z6140,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3988 u78 78),Z7295,(R u68 Z365 68)⟩,⟨Z1205,(R Z4763 u78 78),Z1205,Z1205⟩,⟨(R u111 Z2005 111),(R Z5562 u109 109),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z3011 57),Z6372,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4160 u109 109),Z7463,(R u68 Z577 68)⟩,⟨Z1368,(R Z4901 u78 78),Z1368,Z1368⟩,⟨Z2224,(R (R Z5647 u32 32) u96 96),Z2224,Z2224⟩,⟨Z3353,Z6632,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3587,Z6908,(R u65 Z23 65)⟩,⟨Z888,(R (R Z4442 u32 32) u96 96),Z888,Z888⟩,⟨Z1571,Z5215,Z1571,Z1571⟩,⟨Z2649,Z6000,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3794,Z7110,(R u65 Z213 65)⟩,⟨Z1093,Z4608,Z1093,Z1093⟩,⟨(R u68 Z1848 68),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),Z6198,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4016 u78 78),Z7343,(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),(R Z4799 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2052,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2052,Z2052⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z6430,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4228,Z7567,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1415 u32 32),(R (R (R Z4966 u32 32) u79 79) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2276,Z5720,Z2276,Z2276⟩,⟨Z3413,Z6734,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,Z6932,(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R (R Z4465 u32 32) u96 96),Z942,Z942⟩,⟨(R u65 Z1698 65),(R Z5270 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2698,Z6050,Z2698,Z2698⟩⟩,⟨⟨(R Z275 u78 78),Z3854,Z7176,(R Z275 u78 78)⟩,⟨(R Z1125 u118 118),(R Z4650 u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1900 117),Z5479,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2916 57),Z6258,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z464,(R Z4060 u79 79),Z7399,Z464⟩,⟨Z1282,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1282,Z1282⟩,⟨Z2073,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2073,Z2073⟩,⟨Z3211,Z6506,Z3211,Z3211⟩⟩,⟨⟨(R Z676 u46 46),Z4298,Z7806,(R Z676 u46 46)⟩,⟨Z1447,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1447,Z1447⟩,⟨(R u110 (R (R Z2395 u106 106) u109 109) 110),(R Z5783 u106 106),(R u110 (R (R Z2395 u106 106) u109 109) 110),(R u110 (R (R Z2395 u106 106) u109 109) 110)⟩,⟨Z3462,Z6766,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3712,Z7037,(R u4 Z152 4)⟩,⟨(R u4 Z982 4),Z4502,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1761 u114 114),(R (R (R Z5346 u32 32) u96 96) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2727 53),Z6094,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3886,Z7196,(R Z329 u79 79)⟩,⟨Z1160,Z4728,Z1160,Z1160⟩,⟨(R u110 Z1952 110),(R (R Z5518 u32 32) u96 96),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6318,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4114 u79 79),Z7432,(R Z541 u79 79)⟩,⟨Z1328,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1328,Z1328⟩,⟨Z2140,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2140,Z2140⟩,⟨(R u64 (R Z3286 u32 32) 64),Z6564,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨Z758,Z4366,Z758,Z758⟩,⟨Z1496,(R (R Z5043 u79 79) u114 114),Z1496,Z1496⟩,⟨Z2454,(R Z5854 u114 114),Z2454,Z2454⟩,⟨Z3501,Z6787,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z6876,(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R Z4428 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1548 u96 96),(R (R Z5122 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5958,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3762,Z7073,(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),(R (R Z4566 u106 106) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨(R u53 Z2761 53),Z6150,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3994 u78 78),Z7299,(R u68 Z372 68)⟩,⟨Z1209,(R Z4780 u78 78),Z1209,Z1209⟩,⟨(R u111 Z2012 111),Z5582,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z3015 57),Z6394,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4178,Z7477,(R u68 Z586 68)⟩,⟨Z1373,(R Z4921 u79 79),Z1373,Z1373⟩,⟨(R Z2239 u123 123),(R (R Z5651 u32 32) u96 96),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3372,Z6654,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,Z6912,(R u65 Z27 65)⟩,⟨(R Z913 u114 114),(R (R (R Z4446 u32 32) u96 96) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1592,(R (R Z5236 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2666,Z6008,Z2666,Z2666⟩⟩,⟨⟨Z225,Z3805,Z7118,Z225⟩,⟨Z1101,(R Z4624 u109 109),Z1101,Z1101⟩,⟨(R u68 Z1857 68),(R (R Z5439 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2874 64),Z6210,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4023 u78 78),Z7353,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z4810 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,(R (R (R Z5602 u32 32) u96 96) u114 114),Z2056,Z2056⟩,⟨Z3105,Z6454,Z3105,Z3105⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4248,Z7583,(R (R Z651 u79 79) u109 109)⟩,⟨Z1422,(R (R Z4973 u79 79) u114 114),Z1422,Z1422⟩,⟨(R Z2289 u106 106),(R Z5756 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3420,Z6738,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,Z6936,(R u68 (R u65 Z65 65) 68)⟩,⟨Z958,Z4470,Z958,Z958⟩,⟨Z1712,(R (R Z5314 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2710,Z6058,Z2710,Z2710⟩⟩,⟨⟨Z281,Z3873,Z7180,Z281⟩,⟨Z1129,(R Z4674 u114 114),Z1129,Z1129⟩,⟨(R u117 Z1913 117),(R Z5496 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2921 57),Z6270,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4070 u32 32) u79 79) u96 96),Z7404,(R (R Z488 u78 78) u106 106)⟩,⟨Z1300,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1300,Z1300⟩,⟨Z2079,(R (R Z5618 u32 32) u96 96),Z2079,Z2079⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),Z6513,(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩⟩,⟨⟨Z708,(R (R Z4318 u32 32) u96 96),Z708,Z708⟩,⟨Z1470,(R (R Z5012 u79 79) u106 106),Z1470,Z1470⟩,⟨(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R Z5802 u114 114),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110)⟩,⟨Z3470,Z6770,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3721,Z7053,(R u4 Z156 4)⟩,⟨(R u4 Z989 4),Z4512,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1765,(R (R Z5350 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2732 53),Z6108,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3891,Z7220,Z334⟩,⟨Z1169,(R (R Z4736 u78 78) u79 79),Z1169,Z1169⟩,⟨(R u110 Z1961 110),(R Z5524 u109 109),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2950 57),Z6328,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,Z4126,Z7438,Z546⟩,⟨(R Z1338 u122 122),(R Z4871 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2161 u46 46),(R (R Z5635 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3317,Z6582,Z3317,Z3317⟩⟩,⟨⟨Z771,(R (R Z4372 u32 32) u96 96),Z771,Z771⟩,⟨Z1500,(R Z5052 u79 79),Z1500,Z1500⟩,⟨(R u64 Z2474 64),(R Z5859 u114 114),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3530,Z6796,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,Z6889,(R u1 Z14 1)⟩,⟨Z871,(R (R (R Z4432 u32 32) u96 96) u106 106),Z871,Z871⟩,⟨Z1553,(R (R Z5126 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2581,Z5974,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z176 1),Z3780,Z7080,(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R Z4578 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),Z5422,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),Z6174,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7305,(R u68 Z379 68)⟩,⟨Z1218,(R Z4787 u78 78),Z1218,Z1218⟩,⟨(R Z2026 u119 119),(R (R (R Z5590 u32 32) u96 96) u109 109),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u64 Z3064 64),Z6412,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4202 u32 32) u96 96),Z7492,(R u68 Z592 68)⟩,⟨(R Z1389 u123 123),(R Z4938 u79 79),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2248,(R Z5684 u109 109),Z2248,Z2248⟩,⟨Z3378,Z6715,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z6921,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4452 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1601 u96 96),(R (R Z5240 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2671,Z6030,Z2671,Z2671⟩⟩,⟨⟨Z248,Z3823,Z7135,Z248⟩,⟨Z1107,(R Z4632 u109 109),Z1107,Z1107⟩,⟨(R u68 Z1863 68),Z5453,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2879 64),Z6234,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4032 u78 78),Z7360,(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z4819 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2060,(R (R Z5606 u32 32) u96 96),Z2060,Z2060⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6470,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z657,(R (R Z4264 u32 32) u96 96),Z7641,Z657⟩,⟨Z1430,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1430,Z1430⟩,⟨Z2293,(R Z5760 u106 106),Z2293,Z2293⟩,⟨Z3427,Z6743,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,Z6940,(R u4 (R u1 Z92 1) 4)⟩,⟨Z967,Z4478,Z967,Z967⟩,⟨Z1723,(R (R Z5327 u32 32) u96 96),Z1723,Z1723⟩,⟨(R Z2716 u114 114),Z6066,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z302,Z3877,Z7186,Z302⟩,⟨Z1146,(R Z4690 u114 114),Z1146,Z1146⟩,⟨Z1931,(R (R Z5510 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u57 Z2928 57),Z6294,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z493,(R (R Z4084 u79 79) u106 106),Z7414,Z493⟩,⟨Z1311,(R Z4842 u78 78),Z1311,Z1311⟩,⟨Z2083,(R (R Z5623 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u64 Z3269 64),Z6538,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z716,(R Z4332 u106 106),Z716,Z716⟩,⟨Z1474,(R (R Z5018 u79 79) u106 106),Z1474,Z1474⟩,⟨(R u111 Z2435 111),(R Z5821 u109 109),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3475,Z6777,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,Z7058,(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R Z4522 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1787,(R (R Z5374 u106 106) u109 109),Z1787,Z1787⟩,⟨(R u117 Z2748 117),Z6121,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3974 u78 78) u79 79),Z7233,(R u4 Z341 4)⟩,⟨(R Z1179 u119 119),(R (R Z4747 u78 78) u79 79),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R Z1973 u118 118),(R Z5544 u106 106),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2954 57),Z6350,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4137 u32 32) u96 96),Z7448,(R u4 Z555 4)⟩,⟨Z1346,(R Z4887 u78 78),Z1346,Z1346⟩,⟨Z2198,(R (R (R Z5639 u32 32) u96 96) u114 114),Z2198,Z2198⟩,⟨Z3325,Z6604,Z3325,Z3325⟩⟩,⟨⟨(R Z781 u32 32),(R Z4382 u106 106),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1508,(R (R Z5075 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u111 (R u110 Z2484 110) 111),Z5864,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,⟨Z3538,Z6819,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,Z6901,(R u1 Z18 1)⟩,⟨Z879,(R (R (R Z4438 u32 32) u96 96) u109 109),Z879,Z879⟩,⟨Z1567,Z5193,Z1567,Z1567⟩,⟨Z2623,Z5986,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),Z3786,Z7087,(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),(R Z4588 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R (R Z5431 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),Z6186,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4010 u78 78) u106 106),Z7334,(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),(R Z4794 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2035,(R (R Z5594 u32 32) u96 96),Z2035,Z2035⟩,⟨Z3072,Z6422,Z3072,Z3072⟩⟩,⟨⟨Z606,(R Z4214 u106 106),Z7510,Z606⟩,⟨(R Z1393 u123 123),(R (R (R Z4953 u32 32) u79 79) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2266,(R Z5708 u106 106),Z2266,Z2266⟩,⟨Z3385,Z6725,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z6925,Z35⟩,⟨Z935,(R (R Z4460 u32 32) u96 96),Z935,Z935⟩,⟨Z1659,(R (R Z5244 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2680,Z6040,Z2680,Z2680⟩⟩,⟨⟨Z254,Z3837,Z7150,Z254⟩,⟨Z1114,(R Z4642 u109 109),Z1114,Z1114⟩,⟨(R u53 Z1879 53),(R Z5468 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2908 u118 118) u119 119),Z6245,(R (R Z2908 u118 118) u119 119),(R (R Z2908 u118 118) u119 119)⟩⟩,⟨⟨Z453,(R Z4046 u78 78),Z7383,Z453⟩,⟨(R u121 Z1276 121),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2068,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2068,Z2068⟩,⟨Z3158,Z6496,Z3158,Z3158⟩⟩,⟨⟨Z664,Z4278,Z7699,Z664⟩,⟨(R Z1442 u96 96),(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5775 u106 106) u114 114),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3454,Z6751,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,Z6973,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z4490 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1734,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1734,Z1734⟩,⟨(R u53 Z2722 53),Z6078,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z310,Z3882,Z7192,Z310⟩,⟨Z1154,Z4702,Z1154,Z1154⟩,⟨(R Z1946 u46 46),(R (R Z5514 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2941 121),Z6310,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z517,(R Z4096 u79 79),Z7426,Z517⟩,⟨Z1319,(R Z4855 u78 78),Z1319,Z1319⟩,⟨(R u57 Z2102 57),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z3276 64),Z6548,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4348 u114 114),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1479,(R (R Z5029 u79 79) u109 109),Z1479,Z1479⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z5847,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨Z3493,Z6782,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,Z7062,(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),Z4548,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,Z5387,Z1796,Z1796⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),Z6130,(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3984 u78 78),Z7260,(R u4 Z351 4)⟩,⟨Z1186,(R (R Z4758 u78 78) u106 106),Z1186,Z1186⟩,⟨(R Z1998 u47 47),Z5556,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3001 57),Z6364,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4150 u106 106),Z7455,(R u4 Z563 4)⟩,⟨Z1355,(R Z4894 u78 78),Z1355,Z1355⟩,⟨(R u111 Z2216 111),(R (R Z5643 u32 32) u96 96),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3337,Z6612,Z3337,Z3337⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4412,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1518,Z5108,Z1518,Z1518⟩,⟨(R u110 Z2491 110),Z5870,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3545,Z6827,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,Z6851,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4422 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5927,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3741,Z7070,(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R (R Z4560 u106 106) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1814,Z5408,Z1814,Z1814⟩,⟨(R u53 Z2758 53),Z6142,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3990 u78 78),Z7296,(R u68 Z366 68)⟩,⟨(R Z1206 u32 32),(R Z4764 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2007,(R Z5564 u109 109),Z2007,Z2007⟩,⟨(R u57 Z3012 57),Z6374,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4162,Z7468,(R u68 Z580 68)⟩,⟨Z1369,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1369,Z1369⟩,⟨(R u111 Z2226 111),(R (R Z5648 u32 32) u96 96),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3355,Z6634,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3589,Z6909,(R u65 Z24 65)⟩,⟨Z890,(R (R Z4443 u32 32) u96 96),Z890,Z890⟩,⟨Z1572,(R (R Z5222 u32 32) u96 96),Z1572,Z1572⟩,⟨(R (R Z2660 u119 119) u123 123),Z6002,(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,Z7112,(R u65 Z214 65)⟩,⟨Z1097,Z4609,Z1097,Z1097⟩,⟨(R u68 Z1851 68),(R (R Z5436 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2859,Z6202,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4018 u78 78) u109 109),Z7344,(R u65 Z418 65)⟩,⟨Z1235,(R (R (R Z4800 u32 32) u78 78) u96 96),Z1235,Z1235⟩,⟨Z2053,(R (R Z5599 u32 32) u96 96),Z2053,Z2053⟩,⟨(R (R Z3102 u122 122) u123 123),Z6432,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4238,Z7576,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1418,(R (R Z4969 u79 79) u106 106),Z1418,Z1418⟩,⟨Z2278,(R Z5729 u109 109),Z2278,Z2278⟩,⟨Z3415,Z6735,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,Z6933,(R u68 (R u65 Z62 65) 68)⟩,⟨Z952,(R (R Z4466 u32 32) u96 96),Z952,Z952⟩,⟨(R u65 Z1700 65),(R Z5277 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2700,Z6052,Z2700,Z2700⟩⟩,⟨⟨(R Z276 u78 78),Z3861,Z7177,(R Z276 u78 78)⟩,⟨(R Z1126 u118 118),(R Z4652 u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1903 117),(R Z5481 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2917 57),Z6260,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z466,(R Z4064 u79 79),Z7400,Z466⟩,⟨Z1288,(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),Z1288,Z1288⟩,⟨Z2076,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2076,Z2076⟩,⟨(R u64 Z3218 64),Z6508,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4302,Z7810,(R Z677 u46 46)⟩,⟨Z1450,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1450,Z1450⟩,⟨(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R Z5787 u106 106),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110)⟩,⟨Z3465,Z6767,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3713,Z7038,(R u4 Z153 4)⟩,⟨(R u4 Z984 4),Z4504,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5347 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2728 53),Z6102,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3887,Z7197,Z330⟩,⟨Z1161,Z4730,Z1161,Z1161⟩,⟨Z1954,(R (R Z5519 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z6322,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z543,(R Z4116 u79 79),Z7434,Z543⟩,⟨Z1331,(R (R Z4863 u78 78) u106 106),Z1331,Z1331⟩,⟨Z2151,(R (R (R Z5632 u32 32) u96 96) u114 114),Z2151,Z2151⟩,⟨(R u64 (R Z3287 u32 32) 64),Z6570,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩,⟨⟨Z759,Z4368,Z759,Z759⟩,⟨Z1497,(R (R Z5044 u79 79) u114 114),Z1497,Z1497⟩,⟨(R u64 Z2471 64),(R Z5855 u114 114),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3503,Z6788,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,Z6884,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5123 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5962,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3763,Z7074,(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R Z4570 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨(R u53 Z2762 53),Z6162,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7300,(R u68 Z373 68)⟩,⟨Z1211,(R Z4784 u78 78),Z1211,Z1211⟩,⟨(R u111 Z2014 111),(R (R Z5587 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3052,Z6402,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z587 68),Z4180,Z7481,(R u68 Z587 68)⟩,⟨Z1375,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1375,Z1375⟩,⟨Z2242,(R (R Z5652 u32 32) u96 96),Z2242,Z2242⟩,⟨Z3373,Z6656,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z6915,(R u65 Z28 65)⟩,⟨(R Z914 u114 114),(R (R (R Z4447 u32 32) u96 96) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1594,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1594,Z1594⟩,⟨Z2667,Z6010,Z2667,Z2667⟩⟩,⟨⟨Z228,Z3806,Z7126,Z228⟩,⟨Z1102,(R (R Z4626 u109 109) u114 114),Z1102,Z1102⟩,⟨(R u68 Z1859 68),(R (R Z5440 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 Z2876 64),Z6212,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4024 u78 78),Z7355,(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R Z4812 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2057,(R (R Z5603 u32 32) u96 96),Z2057,Z2057⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6458,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z653,Z4252,Z7586,Z653⟩,⟨Z1423,(R Z4977 u79 79),Z1423,Z1423⟩,⟨(R Z2290 u106 106),(R Z5757 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3422,Z6739,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,Z6937,(R u4 (R u1 Z89 1) 4)⟩,⟨Z961,Z4472,Z961,Z961⟩,⟨Z1713,(R Z5317 u106 106),Z1713,Z1713⟩,⟨(R Z2713 u114 114),Z6060,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨Z289,Z3874,Z7181,Z289⟩,⟨Z1134,(R Z4676 u114 114),Z1134,Z1134⟩,⟨(R Z1919 u109 109),(R Z5498 u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2922 57),Z6272,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7405,(R Z490 u106 106)⟩,⟨Z1302,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1302,Z1302⟩,⟨Z2080,(R (R Z5620 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u64 Z3265 64),Z6514,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z710,(R (R Z4320 u32 32) u96 96),Z710,Z710⟩,⟨Z1471,(R (R Z5014 u79 79) u106 106),Z1471,Z1471⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),(R Z5804 u114 114),(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,⟨Z3471,Z6772,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3722,Z7055,(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R Z4514 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1770,(R (R Z5351 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u53 Z2735 53),Z6110,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3892,Z7228,(R u4 Z335 4)⟩,⟨Z1172,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z1172,Z1172⟩,⟨Z1963,Z5529,Z1963,Z1963⟩,⟨(R u57 Z2951 57),Z6330,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4127,Z7439,(R u4 Z548 4)⟩,⟨(R Z1339 u122 122),(R (R Z4876 u78 78) u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2189,(R (R Z5636 u32 32) u96 96),Z2189,Z2189⟩,⟨Z3319,Z6584,Z3319,Z3319⟩⟩,⟨⟨Z773,Z4373,Z773,Z773⟩,⟨Z1505,(R Z5053 u79 79),Z1505,Z1505⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z5860 u114 114),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3531,Z6797,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z6891,(R u1 Z15 1)⟩,⟨Z873,(R (R Z4434 u32 32) u96 96),Z873,Z873⟩,⟨Z1564,(R Z5128 u106 106),Z1564,Z1564⟩,⟨Z2582,Z5978,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z180 1),Z3782,Z7083,(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R Z4580 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),Z5424,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),Z6176,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z384,(R Z4002 u78 78),Z7311,Z384⟩,⟨Z1221,(R (R Z4789 u78 78) u106 106),Z1221,Z1221⟩,⟨Z2030,(R (R Z5591 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u64 Z3069 64),Z6414,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z599,(R (R Z4203 u32 32) u96 96),Z7502,Z599⟩,⟨(R Z1390 u123 123),(R (R (R Z4939 u32 32) u79 79) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2254,(R Z5696 u114 114),Z2254,Z2254⟩,⟨Z3380,Z6716,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z6922,(R u65 Z32 65)⟩,⟨Z922,(R (R Z4454 u32 32) u96 96),Z922,Z922⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z5241 u32 32) u96 96) u114 114),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2672,Z6034,Z2672,Z2672⟩⟩,⟨⟨Z249,Z3830,Z7137,Z249⟩,⟨Z1108,(R Z4634 u109 109),Z1108,Z1108⟩,⟨(R u68 Z1864 68),Z5455,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2904,Z6236,Z2904,Z2904⟩⟩,⟨⟨Z436,(R Z4034 u78 78),Z7364,Z436⟩,⟨(R u121 Z1270 121),(R Z4822 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2062,(R (R Z5607 u32 32) u96 96),Z2062,Z2062⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6474,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z658,Z4266,Z7661,Z658⟩,⟨Z1435,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1435,Z1435⟩,⟨(R Z2294 u106 106),(R (R Z5761 u106 106) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3428,Z6746,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,Z6941,(R u68 (R u65 Z115 65) 68)⟩,⟨Z968,(R Z4482 u109 109),Z968,Z968⟩,⟨Z1724,Z5336,Z1724,Z1724⟩,⟨Z2717,Z6070,Z2717,Z2717⟩⟩,⟨⟨Z303,Z3878,Z7189,Z303⟩,⟨Z1150,(R Z4692 u114 114),Z1150,Z1150⟩,⟨Z1937,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1937,Z1937⟩,⟨(R u57 Z2929 57),Z6298,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,(R Z4088 u79 79),Z7423,Z512⟩,⟨Z1313,(R Z4845 u78 78),Z1313,Z1313⟩,⟨(R u57 Z2086 57),(R (R Z5624 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3270 64),Z6542,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z717,Z4336,Z717,Z717⟩,⟨Z1475,(R (R Z5023 u79 79) u114 114),Z1475,Z1475⟩,⟨(R u111 Z2444 111),(R Z5838 u114 114),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3488,Z6779,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,Z7059,(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R Z4524 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1788,(R (R Z5376 u106 106) u114 114),Z1788,Z1788⟩,⟨(R u117 Z2749 117),Z6122,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3976 u78 78) u79 79),Z7236,(R u4 Z345 4)⟩,⟨(R Z1180 u119 119),(R (R Z4750 u78 78) u79 79),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1977,(R Z5547 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2955 57),Z6354,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4138 u32 32) u96 96),Z7451,(R u4 Z557 4)⟩,⟨Z1347,(R (R Z4889 u78 78) u114 114),Z1347,Z1347⟩,⟨(R Z2210 u47 47),(R (R (R Z5640 u32 32) u96 96) u114 114),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3327,Z6606,Z3327,Z3327⟩⟩,⟨⟨(R Z783 u32 32),(R Z4392 u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1509,(R (R Z5089 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u111 Z2485 111),Z5866,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3539,Z6820,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,Z6902,(R u65 Z20 65)⟩,⟨Z882,(R (R (R Z4439 u32 32) u96 96) u109 109),Z882,Z882⟩,⟨Z1568,(R (R Z5195 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2634,Z5990,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z3787,Z7098,(R u65 Z207 65)⟩,⟨Z1070,(R Z4590 u109 109),Z1070,Z1070⟩,⟨(R u4 Z1836 4),(R (R Z5432 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),Z6190,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4011 u78 78) u106 106),Z7337,(R u1 Z395 1)⟩,⟨Z1231,(R Z4795 u78 78),Z1231,Z1231⟩,⟨Z2038,(R (R Z5595 u32 32) u96 96),Z2038,Z2038⟩,⟨Z3098,Z6424,Z3098,Z3098⟩⟩,⟨⟨Z609,(R Z4216 u106 106),Z7512,Z609⟩,⟨Z1394,(R Z4954 u79 79),Z1394,Z1394⟩,⟨Z2267,(R Z5710 u106 106),Z2267,Z2267⟩,⟨Z3386,Z6726,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,Z6926,(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R Z4461 u32 32) u96 96),Z938,Z938⟩,⟨(R u1 Z1663 1),(R (R Z5245 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2691,Z6042,Z2691,Z2691⟩⟩,⟨⟨Z258,Z3839,Z7161,Z258⟩,⟨Z1116,(R Z4644 u109 109),Z1116,Z1116⟩,⟨(R u53 Z1885 53),(R Z5472 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R (R Z2909 u118 118) u119 119) u128 128),Z6246,(R (R (R Z2909 u118 118) u119 119) u128 128),(R (R (R Z2909 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z459,(R Z4048 u78 78),Z7386,Z459⟩,⟨(R u121 Z1277 121),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2070,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z2070,Z2070⟩,⟨(R u64 Z3171 64),Z6497,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z666,(R Z4282 u109 109),Z7718,Z666⟩,⟨(R Z1443 u96 96),(R (R (R Z4986 u32 32) u79 79) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2320 u46 46),(R (R Z5776 u106 106) u114 114),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3456,Z6755,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,Z6976,(R u4 Z144 4)⟩,⟨(R u4 Z976 4),Z4494,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,(R (R Z5343 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u53 Z2724 53),Z6080,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z317,Z3883,Z7193,Z317⟩,⟨Z1156,Z4704,Z1156,Z1156⟩,⟨(R Z1948 u46 46),(R (R (R Z5515 u32 32) u96 96) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2942 121),Z6312,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z518,(R (R Z4100 u79 79) u114 114),Z7427,Z518⟩,⟨Z1320,(R (R Z4859 u78 78) u106 106),Z1320,Z1320⟩,⟨(R u121 Z2123 121),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3278 64),Z6550,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z729 u47 47),Z4352,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1481,(R (R Z5032 u79 79) u109 109),Z1481,Z1481⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z5848,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨Z3495,Z6783,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,Z7063,(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),Z4552,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1802,Z5388,Z1802,Z1802⟩,⟨(R u53 Z2754 53),Z6134,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3985 u78 78),Z7281,(R u4 Z352 4)⟩,⟨Z1189,(R Z4759 u78 78),Z1189,Z1189⟩,⟨(R Z2001 u47 47),Z5557,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3002 57),Z6366,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4154,Z7456,(R u4 Z564 4)⟩,⟨Z1358,(R Z4895 u78 78),Z1358,Z1358⟩,⟨Z2219,(R (R Z5644 u32 32) u96 96),Z2219,Z2219⟩,⟨Z3341,Z6622,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4414,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1519,(R (R Z5115 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u110 Z2493 110),Z5871,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3546,Z6830,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,Z6869,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4424 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,(R (R Z5120 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5954,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3756,Z7071,(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R Z4562 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,Z5409,Z1815,Z1815⟩,⟨(R u53 Z2759 53),Z6146,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3992 u78 78),Z7297,(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),(R Z4765 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2008 111),Z5570,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z3013 57),Z6378,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4166 u114 114),Z7469,(R u68 Z581 68)⟩,⟨Z1370,(R Z4914 u79 79),Z1370,Z1370⟩,⟨(R u111 Z2228 111),(R (R Z5649 u32 32) u96 96),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3357,Z6636,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,Z6910,(R u65 Z25 65)⟩,⟨Z901,(R (R Z4444 u32 32) u96 96),Z901,Z901⟩,⟨Z1573,Z5228,Z1573,Z1573⟩,⟨(R (R Z2661 u119 119) u123 123),Z6004,(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3801,Z7113,(R u65 Z218 65)⟩,⟨Z1098,Z4616,Z1098,Z1098⟩,⟨(R u68 Z1853 68),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 Z2868 64),Z6206,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4020 u78 78) u109 109),Z7347,(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z4802 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2054,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2054,Z2054⟩,⟨(R (R Z3103 u123 123) u128 128),Z6442,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4242,Z7579,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1419 u32 32),(R (R Z4971 u79 79) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2285,(R (R Z5753 u106 106) u109 109),Z2285,Z2285⟩,⟨Z3417,Z6736,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,Z6934,(R u68 (R u65 Z63 65) 68)⟩,⟨Z954,(R (R Z4467 u32 32) u96 96),Z954,Z954⟩,⟨(R u65 Z1703 65),Z5297,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2701,Z6054,Z2701,Z2701⟩⟩,⟨⟨(R Z279 u78 78),Z3866,Z7178,(R Z279 u78 78)⟩,⟨(R Z1127 u118 118),Z4656,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1907 117),Z5493,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2918 57),Z6262,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z469,(R Z4066 u79 79),Z7401,Z469⟩,⟨Z1296,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1296,Z1296⟩,⟨Z2077,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2077,Z2077⟩,⟨(R u64 Z3220 64),Z6510,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z706,Z4310,Z7821,Z706⟩,⟨Z1455,(R Z4999 u79 79),Z1455,Z1455⟩,⟨(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R Z5791 u109 109),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110)⟩,⟨Z3467,Z6768,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3718,Z7042,(R u4 Z154 4)⟩,⟨(R u4 Z986 4),Z4506,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5348 u32 32) u96 96),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2729 53),Z6105,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3889,Z7200,(R Z332 u79 79)⟩,⟨Z1163,Z4732,Z1163,Z1163⟩,⟨(R u110 Z1955 110),(R (R Z5520 u32 32) u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z2948 57),Z6324,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4118 u79 79),Z7435,(R Z544 u79 79)⟩,⟨(R Z1336 u122 122),(R (R Z4864 u78 78) u106 106),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2157 u46 46),(R (R Z5633 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6578,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z760,(R (R Z4369 u32 32) u96 96),Z760,Z760⟩,⟨Z1498,(R (R Z5045 u79 79) u114 114),Z1498,Z1498⟩,⟨Z2472,(R Z5856 u114 114),Z2472,Z2472⟩,⟨Z3505,Z6791,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3569,Z6885,(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z4430 u32 32) u96 96) u106 106),Z859,Z859⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5124 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2576,Z5966,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3775,Z7076,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R Z4572 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R (R Z5418 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z6170,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7301,(R u68 Z377 68)⟩,⟨Z1212,(R Z4785 u78 78),Z1212,Z1212⟩,⟨(R u111 Z2018 111),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u64 Z3058 64),Z6406,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4182,Z7490,(R u68 Z589 68)⟩,⟨Z1378,(R Z4925 u79 79),Z1378,Z1378⟩,⟨Z2243,(R Z5669 u106 106),Z2243,Z2243⟩,⟨Z3375,Z6666,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z6917,(R u65 Z29 65)⟩,⟨(R Z915 u114 114),(R (R (R Z4448 u32 32) u96 96) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1597,(R (R Z5238 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2668,Z6012,Z2668,Z2668⟩⟩,⟨⟨Z242,Z3808,Z7128,Z242⟩,⟨Z1104,(R (R Z4628 u109 109) u114 114),Z1104,Z1104⟩,⟨(R u68 Z1860 68),(R (R Z5441 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u64 Z2877 64),Z6214,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4026 u78 78) u114 114),Z7356,(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2058,(R (R Z5604 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6462,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z654,(R (R Z4261 u32 32) u96 96),Z7597,Z654⟩,⟨Z1424,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1424,Z1424⟩,⟨(R Z2291 u106 106),(R Z5758 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3424,Z6740,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3682,Z6938,(R u4 (R u1 Z90 1) 4)⟩,⟨Z964,(R Z4474 u106 106),Z964,Z964⟩,⟨Z1715,Z5322,Z1715,Z1715⟩,⟨(R Z2714 u114 114),Z6062,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z291,Z3875,Z7182,Z291⟩,⟨Z1135,(R Z4679 u114 114),Z1135,Z1135⟩,⟨Z1924,Z5500,Z1924,Z1924⟩,⟨(R u57 Z2926 57),Z6274,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4076 u79 79),Z7406,(R (R Z491 u78 78) u106 106)⟩,⟨Z1305,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1305,Z1305⟩,⟨Z2081,(R (R Z5621 u32 32) u96 96),Z2081,Z2081⟩,⟨(R u64 Z3266 64),Z6526,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z711,Z4324,Z711,Z711⟩,⟨Z1472,(R (R (R Z5015 u79 79) u106 106) u114 114),Z1472,Z1472⟩,⟨(R u111 Z2432 111),Z5808,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3472,Z6773,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7056,(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R Z4516 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1773,(R Z5353 u106 106),Z1773,Z1773⟩,⟨(R u53 Z2736 53),Z6114,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3923 u32 32) u96 96),Z7229,(R u4 Z339 4)⟩,⟨(R Z1177 u119 119),(R (R Z4744 u78 78) u79 79),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u110 Z1965 110),Z5533,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2952 57),Z6332,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4128,Z7444,(R u4 Z551 4)⟩,⟨(R Z1340 u122 122),(R (R Z4883 u78 78) u114 114),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2191,(R (R Z5637 u32 32) u96 96),Z2191,Z2191⟩,⟨Z3321,Z6594,Z3321,Z3321⟩⟩,⟨⟨(R Z779 u32 32),Z4374,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1506,(R Z5054 u79 79),Z1506,Z1506⟩,⟨(R u111 (R u110 Z2481 110) 111),(R Z5861 u114 114),(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,⟨Z3533,Z6798,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,Z6892,(R u1 Z16 1)⟩,⟨Z875,(R (R Z4436 u32 32) u96 96),Z875,Z875⟩,⟨Z1565,Z5135,Z1565,Z1565⟩,⟨Z2585,Z5981,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3783,Z7085,(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),(R Z4584 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z5428,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),Z6178,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,(R Z4006 u78 78),Z7323,Z387⟩,⟨Z1224,(R Z4792 u78 78),Z1224,Z1224⟩,⟨Z2032,(R (R (R Z5592 u32 32) u96 96) u114 114),Z2032,Z2032⟩,⟨(R u64 Z3070 64),Z6416,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z602,(R (R Z4204 u32 32) u96 96),Z7504,Z602⟩,⟨(R Z1391 u123 123),(R Z4945 u79 79),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2259,Z5704,Z2259,Z2259⟩,⟨Z3382,Z6717,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,Z6923,(R u65 Z33 65)⟩,⟨Z924,(R (R Z4456 u32 32) u96 96),Z924,Z924⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5242 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2674,Z6036,Z2674,Z2674⟩⟩,⟨⟨Z250,Z3833,Z7139,Z250⟩,⟨Z1110,(R Z4638 u109 109),Z1110,Z1110⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R (R (R Z2906 u118 118) u119 119) u128 128),Z6238,(R (R (R Z2906 u118 118) u119 119) u128 128),(R (R (R Z2906 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z440,(R Z4038 u78 78),Z7365,Z440⟩,⟨(R u121 Z1271 121),(R Z4823 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2064,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2064,Z2064⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6486,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z660,(R Z4274 u106 106),Z7676,Z660⟩,⟨Z1436,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1436,Z1436⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5770 u106 106),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3430,Z6748,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,Z6944,(R u68 (R u65 Z116 65) 68)⟩,⟨Z969,(R Z4484 u109 109),Z969,Z969⟩,⟨Z1726,(R (R Z5340 u32 32) u96 96),Z1726,Z1726⟩,⟨(R Z2718 u114 114),Z6072,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z304,Z3880,Z7190,Z304⟩,⟨Z1151,Z4694,Z1151,Z1151⟩,⟨Z1940,(R (R Z5512 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u121 Z2939 121),Z6302,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z514,(R (R Z4092 u79 79) u109 109),Z7424,Z514⟩,⟨Z1314,(R (R Z4849 u78 78) u106 106),Z1314,Z1314⟩,⟨(R u57 Z2089 57),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3272 64),Z6544,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z719,(R Z4340 u109 109),Z719,Z719⟩,⟨Z1476,(R Z5026 u79 79),Z1476,Z1476⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z5839 u114 114),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3489,Z6780,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3730,Z7060,(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),Z4528,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,(R Z5379 u106 106),Z1789,Z1789⟩,⟨(R u117 Z2750 117),Z6125,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3978 u78 78),Z7248,(R u4 Z346 4)⟩,⟨(R Z1181 u119 119),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z1978,(R Z5550 u106 106),Z1978,Z1978⟩,⟨(R u57 Z2956 57),Z6358,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4140 u32 32) u96 96),Z7453,(R u4 Z560 4)⟩,⟨Z1349,(R (R Z4890 u78 78) u114 114),Z1349,Z1349⟩,⟨(R Z2212 u47 47),(R (R (R Z5641 u32 32) u96 96) u114 114),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3331,Z6608,Z3331,Z3331⟩⟩,⟨⟨(R Z784 u32 32),Z4396,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1510,Z5095,Z1510,Z1510⟩,⟨(R u111 Z2487 111),Z5867,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3540,Z6821,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z6905,(R u65 Z21 65)⟩,⟨Z885,(R (R (R Z4440 u32 32) u96 96) u109 109),Z885,Z885⟩,⟨Z1569,(R (R Z5209 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2635,Z5994,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3789,Z7108,(R u65 Z208 65)⟩,⟨Z1076,Z4596,Z1076,Z1076⟩,⟨(R u4 Z1837 4),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),Z6194,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4012 u78 78) u106 106),Z7338,(R u1 Z396 1)⟩,⟨(R Z1232 u96 96),(R Z4796 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2044,(R (R Z5596 u32 32) u96 96),Z2044,Z2044⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6426,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z615,(R Z4222 u109 109),Z7522,Z615⟩,⟨Z1397,(R (R Z4956 u79 79) u106 106),Z1397,Z1397⟩,⟨Z2268,(R Z5713 u106 106),Z2268,Z2268⟩,⟨Z3388,Z6732,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,Z6927,(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z4462 u32 32) u96 96),Z940,Z940⟩,⟨(R u65 Z1689 65),(R (R Z5246 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2692,Z6044,Z2692,Z2692⟩⟩,⟨⟨Z264,Z3840,Z7173,Z264⟩,⟨Z1119,(R Z4646 u109 109),Z1119,Z1119⟩,⟨(R u53 Z1888 53),(R Z5473 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2911 u118 118) u128 128),Z6250,(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨Z461,(R Z4052 u79 79),Z7390,Z461⟩,⟨(R u121 Z1279 121),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2071,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2071,Z2071⟩,⟨(R Z3183 u46 46),Z6498,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z669,Z4286,Z7754,Z669⟩,⟨(R Z1445 u96 96),(R (R (R Z4987 u32 32) u79 79) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2321 u47 47),(R Z5779 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3458,Z6759,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3707,Z7022,(R u4 Z147 4)⟩,⟨(R u4 Z978 4),Z4496,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1736,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1736,Z1736⟩,⟨(R u53 Z2725 53),Z6082,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z323,Z3884,Z7194,Z323⟩,⟨Z1157,Z4708,Z1157,Z1157⟩,⟨(R Z1949 u46 46),(R (R Z5516 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2943 121),Z6314,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z535,(R Z4104 u79 79),Z7428,Z535⟩,⟨Z1325,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1325,Z1325⟩,⟨(R u121 Z2125 121),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3281 64),Z6552,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z730 u47 47),Z4360,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1485,(R (R Z5036 u79 79) u114 114),Z1485,Z1485⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5849,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3498,Z6784,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,Z7066,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R Z4554 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1803,(R Z5403 u114 114),Z1803,Z1803⟩,⟨(R u53 Z2755 53),Z6136,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3986 u78 78),Z7293,(R u4 Z353 4)⟩,⟨Z1195,(R (R Z4760 u78 78) u109 109),Z1195,Z1195⟩,⟨(R Z2003 u47 47),(R Z5559 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3003 57),Z6368,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4156,Z7459,(R u4 Z566 4)⟩,⟨Z1363,(R Z4898 u78 78),Z1363,Z1363⟩,⟨(R u111 Z2220 111),(R (R Z5645 u32 32) u96 96),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3351,Z6623,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4416,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1520,(R (R Z5116 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u110 Z2495 110),Z5872,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3547,Z6834,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,Z6872,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4426 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5121 u32 32) u96 96) u114 114),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5956,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3758,Z7072,(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R Z4564 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1816,Z5412,Z1816,Z1816⟩,⟨(R u53 Z2760 53),Z6148,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3993 u78 78),Z7298,(R u68 Z371 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2010,Z5571,Z2010,Z2010⟩,⟨(R u57 Z3014 57),Z6382,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4172,Z7474,(R u68 Z583 68)⟩,⟨Z1372,(R Z4917 u79 79),Z1372,Z1372⟩,⟨(R u111 Z2233 111),(R (R Z5650 u32 32) u96 96),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3359,Z6646,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,Z6911,(R u65 Z26 65)⟩,⟨Z911,(R (R (R Z4445 u32 32) u96 96) u114 114),Z911,Z911⟩,⟨Z1590,(R (R Z5235 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R Z2665 u119 119) u123 123),Z6006,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,Z7116,(R u65 Z219 65)⟩,⟨Z1100,Z4620,Z1100,Z1100⟩,⟨(R u68 Z1854 68),(R (R Z5438 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2869,Z6208,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z422 65),(R Z4022 u78 78),Z7348,(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z4806 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,(R (R Z5601 u32 32) u96 96),Z2055,Z2055⟩,⟨(R (R Z3104 u122 122) u128 128),Z6450,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4246,Z7580,(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1420 u32 32),(R Z4972 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2287,(R (R Z5755 u106 106) u114 114),Z2287,Z2287⟩,⟨Z3418,Z6737,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3674,Z6935,(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R (R Z4468 u32 32) u96 96),Z956,Z956⟩,⟨Z1706,Z5313,Z1706,Z1706⟩,⟨Z2709,Z6057,Z2709,Z2709⟩⟩,⟨⟨(R Z280 u78 78),Z3868,Z7179,(R Z280 u78 78)⟩,⟨(R Z1128 u118 118),Z4672,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1909 117),(R Z5494 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2920 57),Z6266,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4068 u79 79),Z7402,(R Z487 u78 78)⟩,⟨Z1299,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1299,Z1299⟩,⟨Z2078,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2078,Z2078⟩,⟨(R Z3237 u47 47),Z6512,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z707,Z4312,Z707,Z707⟩,⟨Z1469,(R Z5007 u79 79),Z1469,Z1469⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),(R Z5793 u109 109),(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨Z3469,Z6769,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,Z7048,(R u4 Z155 4)⟩,⟨(R u4 Z987 4),Z4510,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5349 u32 32) u96 96),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2731 53),Z6106,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3890,Z7205,(R Z333 u79 79)⟩,⟨Z1166,(R (R Z4733 u78 78) u79 79),Z1166,Z1166⟩,⟨(R u110 Z1959 110),(R Z5522 u106 106),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2949 57),Z6326,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4120 u79 79),Z7437,(R Z545 u79 79)⟩,⟨(R Z1337 u122 122),(R (R Z4865 u78 78) u106 106),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2159 u46 46),(R (R Z5634 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6580,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨Z762,(R (R Z4370 u32 32) u96 96),Z762,Z762⟩,⟨Z1499,(R Z5051 u79 79),Z1499,Z1499⟩,⟨(R u64 Z2473 64),(R Z5858 u114 114),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3527,Z6794,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,Z6886,(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z4431 u32 32) u96 96) u106 106),Z864,Z864⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5125 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2579,Z5970,Z2579,Z2579⟩⟩,⟨⟨Z175,Z3778,Z7077,Z175⟩,⟨(R u117 Z1059 117),(R Z4574 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),Z5420,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),Z6172,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7302,(R u68 Z378 68)⟩,⟨Z1215,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1215,Z1215⟩,⟨(R u111 Z2021 111),(R (R Z5589 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3062,Z6410,Z3062,Z3062⟩⟩,⟨⟨(R u68 Z590 68),Z4188,Z7491,(R u68 Z590 68)⟩,⟨Z1379,(R Z4937 u79 79),Z1379,Z1379⟩,⟨Z2245,(R Z5671 u106 106),Z2245,Z2245⟩,⟨Z3376,Z6682,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z6920,(R u65 Z30 65)⟩,⟨(R Z916 u114 114),(R (R Z4450 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5239 u32 32) u96 96) u109 109),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2669,Z6022,Z2669,Z2669⟩⟩,⟨⟨Z243,Z3809,Z7131,Z243⟩,⟨Z1105,(R Z4630 u109 109),Z1105,Z1105⟩,⟨(R u68 Z1862 68),(R (R Z5442 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2878,Z6226,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4028 u78 78) u114 114),Z7357,(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z4815 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2059,(R (R Z5605 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6466,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z655,(R (R Z4262 u32 32) u96 96),Z7621,Z655⟩,⟨Z1429,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1429,Z1429⟩,⟨(R Z2292 u106 106),(R Z5759 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3425,Z6742,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,Z6939,(R u4 (R u1 Z91 1) 4)⟩,⟨Z966,(R Z4476 u106 106),Z966,Z966⟩,⟨Z1718,Z5324,Z1718,Z1718⟩,⟨(R Z2715 u114 114),Z6064,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z301,Z3876,Z7183,Z301⟩,⟨Z1137,(R Z4680 u114 114),Z1137,Z1137⟩,⟨Z1925,(R (R Z5509 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u57 Z2927 57),Z6286,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4080 u79 79),Z7411,(R (R Z492 u78 78) u106 106)⟩,⟨Z1310,(R (R Z4839 u78 78) u106 106),Z1310,Z1310⟩,⟨Z2082,(R (R Z5622 u32 32) u96 96),Z2082,Z2082⟩,⟨(R u64 Z3267 64),Z6536,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z713,Z4328,Z713,Z713⟩,⟨Z1473,(R (R Z5017 u79 79) u106 106),Z1473,Z1473⟩,⟨(R u111 Z2433 111),Z5812,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3473,Z6774,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3726,Z7057,(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),Z4520,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1782,Z5360,Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z6118,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3970,Z7232,(R u4 Z340 4)⟩,⟨(R Z1178 u119 119),(R (R (R Z4745 u78 78) u79 79) u114 114),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u110 Z1968 110),Z5538,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2953 57),Z6342,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4132,Z7447,(R u4 Z554 4)⟩,⟨Z1341,(R Z4885 u78 78),Z1341,Z1341⟩,⟨Z2193,(R (R (R Z5638 u32 32) u96 96) u114 114),Z2193,Z2193⟩,⟨Z3323,Z6602,Z3323,Z3323⟩⟩,⟨⟨Z780,Z4378,Z780,Z780⟩,⟨Z1507,(R (R Z5060 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 (R u110 Z2482 110) 111),(R Z5862 u114 114),(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,⟨Z3534,Z6809,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,Z6896,(R u1 Z17 1)⟩,⟨Z877,(R (R (R Z4437 u32 32) u96 96) u109 109),Z877,Z877⟩,⟨Z1566,Z5176,Z1566,Z1566⟩,⟨Z2613,Z5982,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),Z3784,Z7086,(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),(R Z4586 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z5429,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z6182,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4008 u78 78),Z7333,(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R (R Z4793 u78 78) u114 114),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2033,(R (R Z5593 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u64 Z3071 64),Z6418,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z603,Z4206,Z7506,Z603⟩,⟨(R Z1392 u123 123),(R Z4948 u79 79),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2264,Z5707,Z2264,Z2264⟩,⟨Z3384,Z6719,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z6924,(R u65 Z34 65)⟩,⟨Z926,(R (R Z4458 u32 32) u96 96),Z926,Z926⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5243 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2677,Z6038,Z2677,Z2677⟩⟩,⟨⟨Z251,Z3835,Z7147,Z251⟩,⟨Z1113,(R Z4640 u109 109),Z1113,Z1113⟩,⟨(R u53 Z1874 53),(R (R Z5467 u106 106) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R (R Z2907 u118 118) u119 119) u128 128),Z6242,(R (R (R Z2907 u118 118) u119 119) u128 128),(R (R (R Z2907 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z446,(R Z4040 u78 78),Z7372,Z446⟩,⟨(R u121 Z1274 121),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2066,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2066,Z2066⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6494,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z663,(R Z4275 u106 106),Z7695,Z663⟩,⟨(R Z1441 u96 96),(R (R (R Z4984 u32 32) u79 79) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5773 u106 106),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3451,Z6749,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,Z6964,(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,Z4486,Z970,Z970⟩,⟨Z1729,(R (R Z5341 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u53 Z2721 53),Z6074,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z306,Z3881,Z7191,Z306⟩,⟨Z1153,Z4696,Z1153,Z1153⟩,⟨(R Z1945 u46 46),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2940 121),Z6306,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z515,(R Z4095 u79 79),Z7425,Z515⟩,⟨Z1315,(R Z4850 u78 78),Z1315,Z1315⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3275 64),Z6546,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z722,Z4344,Z722,Z722⟩,⟨Z1478,(R Z5027 u79 79),Z1478,Z1478⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z5843,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨Z3491,Z6781,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,Z7061,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),Z4546,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1790,(R Z5381 u106 106),Z1790,Z1790⟩,⟨(R u117 Z2751 117),Z6126,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3982 u78 78),Z7259,(R u4 Z347 4)⟩,⟨Z1182,(R Z4757 u78 78),Z1182,Z1182⟩,⟨Z1984,(R Z5551 u109 109),Z1984,Z1984⟩,⟨(R u57 Z3000 57),Z6362,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4142,Z7454,(R u4 Z561 4)⟩,⟨Z1352,(R (R Z4891 u78 78) u114 114),Z1352,Z1352⟩,⟨(R Z2215 u47 47),(R (R (R Z5642 u32 32) u96 96) u114 114),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3333,Z6610,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4397 u114 114),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1517,(R (R Z5102 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u111 Z2489 111),Z5869,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3542,Z6823,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,Z6906,(R u65 Z22 65)⟩,⟨Z887,(R (R Z4441 u32 32) u96 96),Z887,Z887⟩,⟨Z1570,Z5210,Z1570,Z1570⟩,⟨Z2639,Z5998,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3791,Z7109,(R u65 Z212 65)⟩,⟨Z1088,Z4606,Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R (R Z5434 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),Z6196,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4014 u78 78),Z7341,(R u1 Z398 1)⟩,⟨(R Z1233 u96 96),(R Z4797 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2046,(R (R Z5597 u32 32) u96 96),Z2046,Z2046⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6428,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4224 u109 109),Z7544,(R (R Z646 u78 78) u79 79)⟩,⟨Z1398,(R Z4964 u79 79),Z1398,Z1398⟩,⟨Z2274,(R Z5715 u106 106),Z2274,Z2274⟩,⟨Z3412,Z6733,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,Z6930,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R (R Z4464 u32 32) u96 96),Z941,Z941⟩,⟨(R u65 Z1694 65),(R Z5248 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2697,Z6046,Z2697,Z2697⟩⟩,⟨⟨Z270,Z3841,Z7175,Z270⟩,⟨(R Z1124 u118 118),(R Z4648 u109 109),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u53 Z1891 53),Z5478,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2914 57),Z6254,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z462,(R Z4056 u79 79),Z7398,Z462⟩,⟨(R u121 Z1280 121),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2072,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2072,Z2072⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z6502,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4290 u114 114),Z7782,(R Z675 u46 46)⟩,⟨(R Z1446 u96 96),(R (R (R Z4988 u32 32) u79 79) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u110 Z2388 110),(R Z5781 u106 106),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3460,Z6764,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3710,Z7025,(R u4 Z151 4)⟩,⟨(R u4 Z980 4),Z4498,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1760 u106 106),(R (R Z5345 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),Z6084,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,Z7195,(R Z328 u79 79)⟩,⟨Z1158,Z4720,Z1158,Z1158⟩,⟨(R Z1950 u46 46),(R (R Z5517 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2944 121),Z6316,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4112 u79 79),Z7429,(R Z540 u79 79)⟩,⟨Z1326,(R (R Z4861 u78 78) u106 106),Z1326,Z1326⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R Z5630 u32 32) u96 96) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u64 Z3285 64),Z6562,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨(R Z731 u47 47),Z4364,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1495,(R Z5040 u79 79),Z1495,Z1495⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z5852,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨Z3500,Z6785,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,Z7068,(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R Z4556 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,(R Z5404 u114 114),Z1808,Z1808⟩,⟨(R u53 Z2756 53),Z6138,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3987 u78 78),Z7294,(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z4761 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2004,(R (R Z5560 u109 109) u114 114),Z2004,Z2004⟩,⟨(R u57 Z3010 57),Z6370,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4158 u109 109),Z7462,(R u68 Z574 68)⟩,⟨Z1364,(R Z4899 u78 78),Z1364,Z1364⟩,⟨(R u111 Z2222 111),(R (R Z5646 u32 32) u96 96),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3352,Z6630,Z3352,Z3352⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4420,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1531,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1531,Z1531⟩,⟨Z2498,Z5915,Z2498,Z2498⟩,⟨Z3548,Z6848,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40306 ok40306)
