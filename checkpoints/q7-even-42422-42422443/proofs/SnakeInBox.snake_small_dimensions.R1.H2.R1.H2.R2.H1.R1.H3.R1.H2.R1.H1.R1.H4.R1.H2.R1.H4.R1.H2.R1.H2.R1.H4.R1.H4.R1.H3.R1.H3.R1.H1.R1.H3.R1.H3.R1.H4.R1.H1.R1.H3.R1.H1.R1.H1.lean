import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s31481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 1144040757645852700) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1022421578413490188) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 91268994875406) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 136347495137285) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 9297996778346138517550) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 1022425977399590938) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056371) (lf 6493947550754970746902) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 963883579015348302) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 9372080995515052818484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110882003) (lf 124807724630084) (lf 122610110882003) (lf 122610110882003)) (node (lf 14020088513050675347548) (lf 108861986488346) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18143888187405) (lf 1035923578652311580) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150149804) (lf 1035941170838716494) (lf 138551150149804) (lf 138551150149804)) (node (lf 999920078052524192) (lf 6493974566855176880140) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3211569) (lf 12617908272) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 810742497637990444) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1022418280012775438) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 7674728318260832927758) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 1116987274514333740) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 95664223240238) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 1022425977802244128) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980549813) (lf 999890386807996438) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836931263069331460) (lf 139646433181701) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819308695) (lf 1035930175722438714) (lf 12819308695) (lf 12819308695)) (node (lf 9076798001593970114710) (lf 1022431477910601798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555360443547838) (lf 8560118000500578123808) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 4228079631) (lf 918836583665713180) (lf 4228079631) (lf 4228079631)) (node (lf 139650796044462) (lf 1144031961552732246) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273252903) (lf 101164465455116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 999903583229427768) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 963864884297777196) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1022418280415428628) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 6493947549655459119124) (lf 17114718439) (lf 17114718439))) (node (node (lf 3154255887) (lf 1116988373152940039) (lf 3154255887) (lf 3154255887)) (node (lf 3288719377) (lf 1135002771931398190) (lf 3288719377) (lf 3288719377)) (node (lf 6107586579) (lf 1022435873675477028) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 118757322850326) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 1117019159478976517) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 9371873843126332932172) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 124809469722716) (lf 16711884953) (lf 16711884953)) (node (lf 3244301) (lf 999913477223612448) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 1117004865827602460) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 138546787516506) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 127552744914956) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178833) (lf 14899724350) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598057) (lf 95666571690012) (lf 598057) (lf 598057)) (node (lf 103915728511141) (lf 1116987273641852972) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 124807187447830) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 96766955749396) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1116994971095728186) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1116991671688183860) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 1022431476434206768) (lf 16443449493) (lf 16443449493)) (node (lf 1121531563521802424) (lf 7674593216869081333786) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 927836086473162780) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 1035940071998275660) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967038159) (lf 6051198665889813790732) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 122058408493092) (lf 3490079) (lf 3490079))) (node (node (lf 810742502202318980) (lf 1135024762163740700) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486430125394151096454) (lf 9372063008604333998182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355079848104) (lf 6493947546356924235790) (lf 136355079848104) (lf 136355079848104)) (node (lf 3359067) (lf 118761215164496) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 1135043453861691420) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1022438071088152588) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 96766553096206) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 138546786828295) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 918829989012013102) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 1022438072027676698) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056518695862450) (lf 8559982887014198624278) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 117656670388310) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 918836585276473402) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 15235530940) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054572732) (lf 8560280126788628873242) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10477894764999764770828) (lf 1144009971319816220) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8523341883) (lf 113257214672974) (lf 8523341883) (lf 8523341883)) (node (lf 120960776274080) (lf 999887087601975308) (lf 120960776274080) (lf 120960776274080)) (node (lf 3277113) (lf 107763951239216) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 837764094731173932) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1022435872199081998) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 114358739402766) (lf 16980484269) (lf 16980484269))) (node (node (lf 80999653353768227677749252) (lf 810743599364210734) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458745999) (lf 1135002771931217966) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226540220432) (lf 124809469231136) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147495) (lf 999900282412793878) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 126452897726564) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 1144016568389943354) (lf 12819259543) (lf 12819259543)) (node (lf 12691900403601495359512) (lf 15235334214) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3416479) (lf 12617777184) (lf 3416479) (lf 3416479))) (node (node (lf 1288063580033433614) (lf 102261292744732) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 3825606689) (lf 9371981935014948159574) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777063) (lf 7674701295563557027852) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 14899675192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 9371909854331165917228) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 936830092997951508) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 84672327663636) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198713999) (lf 963869285229969460) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288702993) (lf 9372080992216517935150) (lf 3288702993) (lf 3288702993)) (node (lf 14430134467) (lf 1022413883576811558) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 14899396630) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 138546787516421) (lf 5972959257) (lf 5972959257)) (node (lf 8120639513) (lf 963882477960216652) (lf 8120639513) (lf 8120639513)) (node (lf 104576584816600607743361050) (lf 16846127196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 8560280130087163756576) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 113255738097692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 1144052852273938522) (lf 13758963909) (lf 13758963909)) (node (lf 62129454227497) (lf 8117234003248553295886) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293521) (lf 114362363281476) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1384583) (lf 113254932381701) (lf 1384583) (lf 1384583)) (node (lf 130304812916909) (lf 810743596478529582) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551566) (lf 1022438071759241238) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111830139851395718072385586) (lf 990895282047385620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 963882479369502796) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 98963563511860) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269854691524) (lf 1044959919931719728) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1024123) (lf 999895884634652698) (lf 1024123) (lf 1024123))) (node (node (lf 6107127827) (lf 1035922479140667420) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 1135019264605814860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652943757518) (lf 7674512144379207122956) (lf 139652943757518) (lf 139652943757518)) (node (lf 3162407) (lf 14899511332) (lf 3162407) (lf 3162407))) (node (node (lf 56628003266595) (lf 7516930076) (lf 56628003266595) (lf 56628003266595)) (node (lf 1646665) (lf 1144052852273938544) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 84671925010446) (lf 909387) (lf 909387)) (node (lf 3490139) (lf 120960775323736) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 6862972516317008347180) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 16845471756) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1044938477173276686) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 94566926204972) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 9150512897748741242926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 15234973722) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131061) (lf 7231844335302459260950) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1117010364258517078) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9298077849736501100602) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 2056380) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 127553684439066) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813719) (lf 963869282075574300) (lf 2214813719) (lf 2214813719)) (node (lf 4228341807) (lf 1117005965339525198) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 90169349013516) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 999920075367219248) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 90067113590792198824411146) (lf 7896125292435443646508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 15234875406) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 14899331086) (lf 8523751535) (lf 8523751535))) (node (node (lf 112711552835723) (lf 963865986695086126) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 1116988373153382446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448521) (lf 16845635616) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 8117423158830949711894) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 136348368306276) (lf 14429659287) (lf 14429659287)) (node (lf 16577454231) (lf 1135009369001164858) (lf 16577454231) (lf 16577454231)) (node (lf 16711885015) (lf 124809469624400) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 8560145022098342395936) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 1135009369000722460) (lf 270365) (lf 270365)) (node (lf 175925618933792) (lf 9298276023513268551766) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870068535266394310) (lf 107761535320076) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 13289095238) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 1135001672419590188) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886822541) (lf 124809469132820) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 7969714097152671875092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 927837190414786694) (lf 1116991672560844852) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 91882494582086001678942224) (lf 9150503893848021368884) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832787653) (lf 1022425978204897318) (lf 14832787653) (lf 14832787653)) (node (lf 136905775456473) (lf 7010483408616565243930) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393367) (lf 1135043454465704056) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 1035940071327088716) (lf 16711622809) (lf 16711622809)) (node (lf 51133398229021) (lf 15571116136) (lf 51133398229021) (lf 51133398229021)) (node (lf 3277077) (lf 127554087092256) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 1117005965339246620) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 139646433362020) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 5903633721598635327502) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424599) (lf 127556503011396) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384581) (lf 6040027141) (lf 1384581) (lf 1384581)) (node (lf 130304812884109) (lf 9371756733043346669614) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300559) (lf 15234940950) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007251) (lf 104463537258516) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 1035940073407561804) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 1035926877858742324) (lf 1466515) (lf 1466515)) (node (lf 1098999269451923604) (lf 936849884207251512) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072827) (lf 122058408411162) (lf 2072827) (lf 2072827))) (node (node (lf 12483518610) (lf 1144008871808172060) (lf 12483518610) (lf 12483518610)) (node (lf 9224227823600260169882) (lf 9372081008709192351820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967054545) (lf 5903633720499123699724) (lf 14967054545) (lf 14967054545)) (node (lf 3375405) (lf 8560118003799113007142) (lf 3375405) (lf 3375405))) (node (node (lf 10847144907794593103878) (lf 126450683117596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028807) (lf 1022399588180606988) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 7674566188674247294990) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3514795) (lf 127558113624156) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 783720900679024684) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022405085873045518) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 7674701296663068655630) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 1035922481221517356) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 963865985285799982) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1022413883174158368) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 8560009908611962896406) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 8926396506) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9298086856935755857978) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1044959920871243838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310257855) (lf 999895885037305888) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228128791) (lf 98963563118620) (lf 4228128791) (lf 4228128791)) (node (lf 12819325103) (lf 9372062995410194464846) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 8117360102938608271372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 127555160834096) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 918828889500385324) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1022405086275698708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 6789077440436839301140) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046280383705464964) (lf 95666437914670) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719405) (lf 9150620984139798331438) (lf 3288719405) (lf 3288719405)) (node (lf 941365585509941392) (lf 124807187562532) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 999906879482658838) (lf 2040055) (lf 2040055))) (node (node (lf 1677910037) (lf 139646903238756) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270038) (lf 927853679464792140) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2040025) (lf 1022438076188426328) (lf 2040025) (lf 2040025)) (node (lf 3293449) (lf 999906880153747488) (lf 3293449) (lf 3293449))) (node (node (lf 10805772432) (lf 112156226453532) (lf 10805772432) (lf 10805772432)) (node (lf 13624713411) (lf 126451354222682) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 999920072951300108) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408207) (lf 1818812) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598023) (lf 126452897726469) (lf 598023) (lf 598023)) (node (lf 103915728511147) (lf 1116987273641754668) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707800064226900869260) (lf 1022405086409916438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 7231916391796985692180) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 1144013270325116980) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 9371873829932193398836) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482329) (lf 1044959919260631078) (lf 16443482329) (lf 16443482329)) (node (lf 136905641238713) (lf 8117288053041151606810) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14563877013) (lf 783720896249823260) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957909018) (lf 1144026463994593356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810637) (lf 7674485122781442850828) (lf 1810637) (lf 1810637)) (node (lf 3375389) (lf 7674638258362913259556) (lf 3375389) (lf 3375389))) (node (node (lf 6641602578041397330052) (lf 117654455762972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1117019159479058534) (lf 127008023060679) (lf 127008023060679)) (node (lf 136355080093864) (lf 8117243010447808053262) (lf 136355080093864) (lf 136355080093864)) (node (lf 3211609) (lf 8560262136579375169606) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646737) (lf 6711115783) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 837765194242801710) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606508239) (lf 1130494776270176282) (lf 131406606508239) (lf 131406606508239)) (node (lf 2023635) (lf 120956211920916) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1135019264605519877) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1135006070466281524) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 124809469427768) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347548) (lf 8560145018799807512602) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129505521691) (lf 927837185984806940) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100905971885) (lf 9150548944137946316878) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832836769) (lf 8117261023746805940236) (lf 14832836769) (lf 14832836769)) (node (lf 3522861) (lf 999900284157624368) (lf 3522861) (lf 3522861))) (node (node (lf 15503581351) (lf 139646433263644) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 1022408384273760268) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 6493992582353198022670) (lf 1941707) (lf 1941707)) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 136347495825436) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1022425976460066828) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 7010555459613533536270) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 136348368306204) (lf 1138699) (lf 1138699)) (node (lf 34637904994347) (lf 9371783754641110941742) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609439694991) (lf 1022431474957811738) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859795) (lf 7010456384819777716246) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 113258623959118) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 7600977394952135344186) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 124808529936464) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104127525053) (lf 114359544709146) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129505521685) (lf 95665028186140) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 113257214591054) (lf 1564735) (lf 1564735)) (node (lf 122060556402848) (lf 846764700271378444) (lf 122060556402848) (lf 122060556402848)) (node (lf 3424565) (lf 999903582692556848) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 810742498443296812) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 1022425976594284558) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 999906878945787918) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 1135001673023848492) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 1035923578652672046) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226540220488) (lf 1022431475360464928) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2007221) (lf 7010555464011580047382) (lf 2007221) (lf 2007221))) (node (node (lf 12147925139) (lf 139646903238746) (lf 12147925139) (lf 12147925139)) (node (lf 16577454265) (lf 102262098313274) (lf 16577454265) (lf 16577454265)) (node (lf 1777753) (lf 1022435875957178438) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 101165807632416) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 4228046863) (lf 927843783054671900) (lf 4228046863) (lf 4228046863)) (node (lf 4228325425) (lf 1117010363385938006) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798918) (lf 855787292689154060) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 104465953177656) (lf 3522881) (lf 3522881)))) (node (node (node (lf 122887) (lf 3539325) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 963864884968865836) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 124807187431444) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 846761402273316884) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 1135002772535476270) (lf 5301985295) (lf 5301985295)) (node (lf 7583703087) (lf 1144009971320356910) (lf 7583703087) (lf 7583703087)) (node (lf 1761491) (lf 124809469263908) (lf 1761491) (lf 1761491)) (node (lf 2023655) (lf 999920073622388758) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 1117019159478976519) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 963882476483821644) (lf 3825639465) (lf 3825639465)) (node (lf 12765696388745191374922) (lf 138003609256028) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260685) (lf 114359947362336) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 1135019264605519900) (lf 3422871587) (lf 3422871587)) (node (lf 11953832472922519257092) (lf 139646433362010) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243881) (lf 5682263785514463297550) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211601) (lf 127556100358206) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014184452) (lf 102258473926661) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1135001672419770412) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 1022425977131155478) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 101165002326036) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1144016568860000314) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1135006070466101300) (lf 3959857203) (lf 3959857203)) (node (lf 16443482309) (lf 936845487771353136) (lf 16443482309) (lf 16443482309)) (node (lf 9187586568371679461560) (lf 91269800181786) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3959660571) (lf 963864884028997660) (lf 3959660571) (lf 3959660571)) (node (lf 105016045559963) (lf 9150621000632472748108) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587351) (lf 6493920523659648335884) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 12617809956) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 1144031961552699420) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9372081023002843512934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 7010456380421731205134) (lf 909421) (lf 909421)) (node (lf 3391835) (lf 120960238452816) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1144050653250650140) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 124809469067276) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 999900281875922958) (lf 2056363) (lf 2056363))) (node (node (lf 5033271307) (lf 139646903238684) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994319) (lf 9298077843139431333934) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491791) (lf 124809469181978) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007157) (lf 84672461881366) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 117656670470230) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 8486421110491804434490) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 16846143676) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 120956614574106) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164982626875818004) (lf 837768490630152220) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516143) (lf 1144027563506303054) (lf 516143) (lf 516143)) (node (lf 827491) (lf 87970325725196) (lf 827491) (lf 827491)) (node (lf 3309881) (lf 108863462883376) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 837764095402262572) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 1022438071222370318) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 118756785979406) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 837765197128482862) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 1144009971320176686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226540187664) (lf 138003608764448) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 101165136543766) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 8926396516) (lf 5838675991) (lf 5838675991)) (node (lf 12013854871) (lf 102262098395194) (lf 12013854871) (lf 12013854871)) (node (lf 1549304248486395928) (lf 16845946950) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3514795) (lf 7674701306558673305632) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1035930175722176540) (lf 1318945) (lf 1318945)) (node (lf 175926021652528) (lf 1117010363386036310) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108608413863) (lf 8117423153333391573004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 122058542907454) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 94564711612460) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1022431474555158548) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 6493974571253223391252) (lf 16040714415) (lf 16040714415))) (node (node (lf 783705509597364358) (lf 98964972798004) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583703085) (lf 9150422829054728552500) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 1022418281623388198) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164312) (lf 127553416003606) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 138547391594608) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 9150548943038434689100) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388194831515674) (lf 127558584352872) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 120957017227296) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 113256409186332) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1135033558256894052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 999880490666328078) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342673) (lf 118760409858116) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646727) (lf 113258623778844) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 810743597954924590) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920480632667160590) (lf 124809469149206) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023669) (lf 122058408362004) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 112159112249420) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 1116991671688265780) (lf 12148170899) (lf 12148170899)) (node (lf 990910679371776148) (lf 15235153968) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1040507) (lf 96767358402586) (lf 1040507) (lf 1040507))) (node (node (lf 6107389979) (lf 94565516541980) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 1144026463994773580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967087321) (lf 8117234002149041668108) (lf 14967087321) (lf 14967087321)) (node (lf 3227943) (lf 6789194543922755797030) (lf 3227943) (lf 3227943))) (node (node (lf 10846892702916925472774) (lf 136347495645212) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 9372081032898448162936) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 6493974567954688507918) (lf 909355) (lf 909355)) (node (lf 3539291) (lf 14899937368) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 7527055302971760164908) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1022398488803180558) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 12617629710) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 94566926286892) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 9298086850338686091310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 16845586458) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566565) (lf 7969714098252183502870) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 1135024762768031830) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 9371864826031473524794) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 936853182742134846) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884832141374) (lf 6493992592248802672672) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214813711) (lf 98962086723612) (lf 2214813711) (lf 2214813711)) (node (lf 69823216705583) (lf 1135020364117442638) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 7674593209172499939340) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 8560280138883256778800) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 918828888023990316) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140365) (lf 16845488142) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 127552879132686) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552868493) (lf 95663551791109) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 1135002771931299886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 1022408385884373028) (lf 14027448465) (lf 14027448465)) (node (lf 17114800375) (lf 999903580947726358) (lf 17114800375) (lf 17114800375))) (node (node (lf 14429642899) (lf 136347495727111) (lf 14429642899) (lf 14429642899)) (node (lf 16577257623) (lf 1144016568390123578) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 1044959922079203408) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 104464342564896) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 1144016568389681180) (lf 270361) (lf 270361)) (node (lf 1597507) (lf 9372062999808240975958) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 108861046964236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 13960183888) (lf 3375437) (lf 3375437)))) (node (node (node (lf 139271) (lf 95666437472263) (lf 139271) (lf 139271)) (node (lf 11068532859376786292748) (lf 1144008871808548908) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960629901) (lf 1044959918052671508) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 999887088138846228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927837190347636870) (lf 1116991671687872519) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524526761) (lf 9298077846437966217268) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832787605) (lf 936839988602601510) (lf 14832787605) (lf 14832787605)) (node (lf 136905775456441) (lf 7231844337501482516506) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877015) (lf 1144050653720461432) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 112157702963276) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725718605853) (lf 5460875833932270125068) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 7674593222366639472676) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 1135020364117164060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 1135043453861691492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 6493929531958414721038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473751) (lf 7969930297422576746566) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646725) (lf 8926216220) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 7527109347266800336942) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609573945543) (lf 1022405086678351898) (lf 122609573945543) (lf 122609573945543)) (node (lf 2007219) (lf 107762072190996) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 112159112429644) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9150620987438333214772) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854576788) (lf 1022431476971077688) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2089211) (lf 1044938477978583066) (lf 2089211) (lf 2089211))) (node (node (lf 12483518602) (lf 810743593928343580) (lf 12483518602) (lf 12483518602)) (node (lf 103916399665325) (lf 963883575995449422) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967054497) (lf 999881590043754508) (lf 14967054497) (lf 14967054497)) (node (lf 3391789) (lf 101166210285606) (lf 3391789) (lf 3391789))) (node (node (lf 11745435815) (lf 7517011996) (lf 11745435815) (lf 11745435815)) (node (lf 5436416069) (lf 1022401787203895308) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 8117288046444081840142) (lf 1958125) (lf 1958125)) (node (lf 3375461) (lf 15571075176) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 9150368781461153497132) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 1022407284896333838) (lf 6107521091) (lf 6107521091)) (node (lf 8389501029) (lf 8117423154432903200782) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 1035922479140667399) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 9150548926545760272430) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 1022418281220735008) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040053) (lf 87970996813846) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 136348368306266) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819308723) (lf 963872582355566650) (lf 12819308723) (lf 12819308723)) (node (lf 9076798002144061571222) (lf 1022431477776384068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140203773386943) (lf 96767761055776) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228128783) (lf 1116991671687872540) (lf 4228128783) (lf 4228128783)) (node (lf 17114325179) (lf 9372081009808703979598) (lf 17114325179) (lf 17114325179)) (node (lf 107598678058756990325784612) (lf 8560081960708442816524) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375425) (lf 855787295641944120) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 9150503889449974857772) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 1022407285298987028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735119) (lf 7969669061156398088212) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891447050372) (lf 1035923580733145134) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 9298194936729743179822) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1022421580024102948) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 999907978994302998) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 139646433263623) (lf 2214797335) (lf 2214797335)) (node (lf 1107986675349635222) (lf 927853680941187148) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777817) (lf 124809469689944) (lf 1777817) (lf 1777817)) (node (lf 3326217) (lf 107762877497376) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 112156897542172) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1117019159478976602) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 8560280119092047478796) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440975) (lf 15570796648) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204817) (lf 126452763508743) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 1135001672419672108) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1022407285433204758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 7674638249566820237332) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 102263507599418) (lf 3288473615) (lf 3288473615)) (node (lf 97318457409680) (lf 9150548929844295155764) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832836757) (lf 1022418282294476848) (lf 14832836757) (lf 14832836757)) (node (lf 136904835801273) (lf 999887088541499418) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458905) (lf 810742494416699420) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957843482) (lf 1035940071327170636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2072797) (lf 8117206980551277395980) (lf 2072797) (lf 2072797)) (node (lf 3490077) (lf 8560081973902582349860) (lf 3490077) (lf 3490077))) (node (node (lf 774711505958748292) (lf 1035945568885194780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023044291) (lf 1135033558256975974) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108541313192) (lf 999881590177972238) (lf 128108541313192) (lf 128108541313192)) (node (lf 3227993) (lf 14899789894) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 126450682527751) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 837765194913890350) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 1022418280818081818) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023603) (lf 14899380244) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1135019265209892940) (lf 14027071633) (lf 14027071633)) (node (lf 64324987297813) (lf 1144013269855240244) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788998) (lf 1044959920468590648) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436586065756268) (lf 104463939911706) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15944730714125) (lf 963865983540641820) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332548268) (lf 9298122896727891165262) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832771233) (lf 999883789067042828) (lf 14832771233) (lf 14832771233)) (node (lf 3359023) (lf 8560118009296671146032) (lf 3359023) (lf 3359023))) (node (node (lf 8486285992611741450374) (lf 126451354222620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1022413881831981068) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 7674584203072756809742) (lf 1941675) (lf 1941675)) (lf 3539301))))) (node (node (node (node (node (lf 90119) (lf 3506535) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 138546787516444) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1022431474018287628) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 7674638246268285353998) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 136347495137287) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 7896125293534955274286) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491847) (lf 1130517866014703642) (lf 131406606491847) (lf 131406606491847)) (node (lf 1859763) (lf 7231817313704694988822) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 113258624057422) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 7896125300132025040954) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881991) (lf 124809066807384) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054703836) (lf 118757591285786) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129505521677) (lf 1116988373152940060) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341807) (lf 1117005965339344974) (lf 4228341807) (lf 4228341807)) (node (lf 122060556337312) (lf 7010483400919983849484) (lf 122060556337312) (lf 122060556337312)) (node (lf 3473717) (lf 104465416306736) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 9150395803058917769260) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 936826794463068174) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 107761669537806) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143932939) (lf 1144008872278605868) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015105872015) (lf 95665028546606) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 1022435873407041568) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 999895884366217238) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 139646433181703) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 1116994970223067194) (lf 12416508055) (lf 12416508055)) (node (lf 66526426882073) (lf 124809469542470) (lf 66526426882073) (lf 66526426882073)) (node (lf 9408965512754617893054) (lf 990895282852692000) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288063580436119574) (lf 963872580610506780) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 4228325409) (lf 9150621006130030886998) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798886) (lf 990895281510514700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 999913478834225208) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 963864885774172204) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1022421578950361108) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 8117261028144852451348) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 1144009971790233646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688721) (lf 9298276001523035996206) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728707) (lf 1044959919126413348) (lf 1728707) (lf 1728707)) (node (lf 2023639) (lf 120956346138646) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 1144040758115811430) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 963882477154910284) (lf 8120639541) (lf 8120639541)) (node (lf 12765696388745191374874) (lf 1044959922884509788) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326221) (lf 118757993938976) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 1144026463994478620) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 1135043453861691482) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500754985) (lf 5903624714399380570126) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244369) (lf 999907982081310788) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 102258473926663) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 1144008871808729132) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920481182758551622) (lf 1022431474689376278) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811059) (lf 855787293226024980) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 927853682350473292) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 1144013269855060020) (lf 1482931) (lf 1482931)) (node (lf 14832672917) (lf 1022438073504071728) (lf 14832672917) (lf 14832672917)) (node (lf 1121531562716496056) (lf 7010555466210603302938) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6107144219) (lf 94564040146972) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 9298194953222417596492) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587343) (lf 846758103201513484) (lf 17114587343) (lf 17114587343)) (node (lf 3260709) (lf 999903581887250468) (lf 3260709) (lf 3260709))) (node (node (lf 25841275035683) (lf 6711623708) (lf 25841275035683) (lf 25841275035683)) (node (lf 8486466157489772093574) (lf 1135043453861691504) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 7231817309306648477710) (lf 893003) (lf 893003)) (node (lf 3440987) (lf 14899871824) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 1144052852273938460) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1044959917515800588) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 101164599672846) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 783720902088310828) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 927837186790375470) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 138003608715290) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389599349) (lf 6493974572352735019030) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1035945570965700694) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 918836586081779770) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 127558584074344) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 1044957169676255258) (lf 2089087) (lf 2089087))) (node (node (lf 10478164982626875817996) (lf 918833285130780700) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8523341871) (lf 1035941171509903438) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 7674584201973245181964) (lf 843875) (lf 843875)) (node (lf 3326265) (lf 114361021104176) (lf 3326265) (lf 3326265)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 837764096207568940) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 124809469083662) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 120955809267726) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 918829990421299246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1035923578652753966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 1044959918857977888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800679) (lf 122058408378390) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838659603) (lf 7517011975) (lf 5838659603) (lf 5838659603)) (node (lf 12819161239) (lf 9298194943326812946490) (lf 12819161239) (lf 12819161239)) (node (lf 1777879) (lf 1022435876628267088) (lf 1777879) (lf 1777879)) (node (lf 3547567) (lf 8117423164328507850784) (lf 3547567) (lf 3547567))) (node (node (lf 2214830105) (lf 102262098051100) (lf 2214830105) (lf 2214830105)) (node (lf 175926021652512) (lf 1135024762163953750) (lf 175926021652512) (lf 175926021652512)) (node (lf 131407143297191) (lf 999903580276637708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 12752224318) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 59926403915789) (lf 94565516918828) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 1022435872601735188) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 846764700808249364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927820697673220230) (lf 98962757812231) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703081) (lf 7896125296833490157620) (lf 7583703081) (lf 7583703081)) (node (lf 14564352197) (lf 124807187578918) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466164280) (lf 6493974574551758274586) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 138546787516423) (lf 10268893333) (lf 10268893333)) (node (lf 16711622837) (lf 9298122895628379537484) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1859806) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 1044957170078908448) (lf 3195157) (lf 3195157))) (node (node (lf 55528357437477) (lf 1035941170838618140) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1144040757645852772) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 81373390077966) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359063) (lf 120959433146436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1187973) (lf 113258757996572) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 9150395804158429397038) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 138003608682518) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056437) (lf 12617678868) (lf 2056437) (lf 2056437))) (node (node (lf 10805715087) (lf 112156897542149) (lf 10805715087) (lf 10805715087)) (node (lf 1532083) (lf 1135006070466183220) (lf 1532083) (lf 1532083)) (node (lf 1098999269854691476) (lf 16845766704) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1007707) (lf 101165404979226) (lf 1007707) (lf 1007707))) (node (node (lf 102264984453258) (lf 1116987273641295900) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150619963546) (lf 9298276018015710412876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967087313) (lf 999880490532110348) (lf 14967087313) (lf 14967087313)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863))) (node (node (lf 10847144904496058220550) (lf 138546787336220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 1022395190134030348) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 7010483402019495477262) (lf 811051) (lf 811051)) (node (lf 3195229) (lf 127557845188696) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 783720899202629676) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1022399588314824718) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 7231979438893234110478) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 94564711235591) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9371873826633658515502) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 1022407286104293408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566517) (lf 8117288050842128351254) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 1144031962022789206) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 927843783860142138) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1022435875420307518) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884832075838) (lf 6789140497428692369440) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228128795) (lf 98962757812252) (lf 4228128795) (lf 4228128795)) (node (lf 8523341883) (lf 1144027563506401358) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 846773496364531724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 120958090969136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 918828888695078956) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 1022399588717477908) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 5682272796012252938260) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 95666437832750) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 1144009971320258606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 1022413883442593828) (lf 14027432137) (lf 14027432137)) (node (lf 16712130791) (lf 8560145016600784257046) (lf 16712130791) (lf 16712130791))) (node (node (lf 963853893275631750) (lf 138547391594596) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855785096216887446) (lf 9298276008120105762874) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711885015) (lf 15235416144) (lf 16711885015) (lf 16711885015)) (node (lf 3227913) (lf 7674728328156437577760) (lf 3227913) (lf 3227913))) (node (node (lf 270353) (lf 927853678659469340) (lf 270353) (lf 270353)) (node (lf 4765294659) (lf 9372081014206750490710) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 114358605185036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 14497054808) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204807) (lf 9060515845) (lf 204807) (lf 204807)) (node (lf 11068532859376786243596) (lf 1035922479141126188) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898132676) (lf 15234924564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312604388730732592) (lf 87970862596116) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187857) (lf 1116991672695062580) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 8486430114392524308532) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14161584277) (lf 1022431475763118118) (lf 14161584277) (lf 14161584277)) (node (lf 136905775325369) (lf 7674566195271317061658) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805780629) (lf 1144050653250650119) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 1117004865827717196) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 5903597691702104670220) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326229) (lf 6789194542823244169252) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 1144027563506122780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 1144050653250650212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 7010438366023221690382) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490135) (lf 8560226107782356140102) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253521) (lf 6040027143) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 7600896323561772761134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967751) (lf 1022407285701640218) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056439) (lf 114359142055956) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 112157702848519) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 9371981916323250487348) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1022435875017654328) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 12617728026) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236565) (lf 837765192095219740) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100906021045) (lf 963883576666538062) (lf 139100906021045) (lf 139100906021045)) (node (lf 14966988961) (lf 82472767504396) (lf 14966988961) (lf 14966988961)) (node (lf 3440941) (lf 12617826342) (lf 3440941) (lf 3440941))) (node (node (lf 11745419427) (lf 136347495727132) (lf 11745419427) (lf 11745419427)) (node (lf 5973286981) (lf 1022405085738827788) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 999887087736193038) (lf 1941731) (lf 1941731)) (lf 3391845)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 9297942734051098345516) (lf 12416524453) (lf 12416524453)) (node (lf 6107521035) (lf 1022408384407977998) (lf 6107521035) (lf 6107521035)) (node (lf 7315693645) (lf 999903580410855438) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 94566926385196) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 9298122879135705120814) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434513) (lf 124807187529760) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712114357) (lf 999889287296352278) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182728842672787832836) (lf 138547391594586) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606359) (lf 9150548933142830039098) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 1044959921273897028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678942) (lf 7231952427191074488352) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1812127759) (lf 1135006070465789980) (lf 1812127759) (lf 1812127759)) (node (lf 140200551866543) (lf 117655261102166) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 96766418878476) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 122058408656952) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 9298077842039919706156) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 1022408384810631188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735087) (lf 82473304375316) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891648401540) (lf 95666438012974) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719401) (lf 9371981913024715604014) (lf 3288719401) (lf 3288719401)) (node (lf 6107619411) (lf 936838889090973732) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 999913476552523798) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 139647037456484) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287171734) (lf 9150512914241415659596) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711885001) (lf 1044959922616074328) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 108862389141536) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 1035940071326973980) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1144040757645852762) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 120955675049996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457359) (lf 114361960628286) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335889) (lf 139646903238663) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 1144008871808630828) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1022408384944848918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 8117360107336654782484) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 102263507681338) (lf 5435957263) (lf 5435957263)) (node (lf 97318457376912) (lf 9371909858729212428340) (lf 97318457376912) (lf 97318457376912)) (node (lf 16443449541) (lf 1022425978875985968) (lf 16443449541) (lf 16443449541)) (node (lf 1121531563521933528) (lf 87971265249306) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563942553) (lf 837764092583575580) (lf 14563942553) (lf 14563942553)) (node (lf 11585104749883086422042) (lf 112157703045196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353229) (lf 999877191997177868) (lf 16980353229) (lf 16980353229)) (node (lf 3522845) (lf 96768029491236) (lf 3522845) (lf 3522845))) (node (node (lf 810740302977712260) (lf 117655261069340) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023109831) (lf 1144040757645934694) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129196200) (lf 82472901722126) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277145) (lf 127556637229126) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 8926396444) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 837765195719196718) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 124807187480602) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056419) (lf 127553281785876) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 1135019264605519879) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741530148) (lf 9298276004821570879540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419557713788950) (lf 15235219512) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065756252) (lf 107762474844186) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 51129237069845) (lf 95663551791132) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198964) (lf 9371909873022863589454) (lf 138551150198964) (lf 138551150198964)) (node (lf 14564335777) (lf 8559982881516640485388) (lf 14564335777) (lf 14564335777)) (node (lf 3457327) (lf 101166881374256) (lf 3457327) (lf 3457327))) (node (node (lf 1384489) (lf 1117019159478976540) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1022418279878557708) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 90169483231246) (lf 1958115) (lf 1958115)) (lf 3359079))))) (node (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 139646433361948) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1022435872064864268) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 999895883829346318) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 138546786828293) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 918829987535618094) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439662223) (lf 1022435873004388378) (lf 122609439662223) (lf 122609439662223)) (node (lf 1728691) (lf 999883789738131478) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1135020364721520718) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 918836584605384762) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 124809335242844) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139548161054703804) (lf 999920073890824218) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51129237020685) (lf 1135002771930857500) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1135020364117262414) (lf 516155) (lf 516155)) (node (lf 122060287901856) (lf 7674566187574735667212) (lf 122060287901856) (lf 122060287901856)) (node (lf 3522869) (lf 7674728336952530599984) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 7527109346167288709164) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893197963) (lf 1022431474152505358) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 108861181181966) (lf 16980484301) (lf 16980484301))) (node (node (lf 42334217805837) (lf 1144008871808172039) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 1116988373153300526) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 1022438072430329888) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 96767089967126) (lf 8523817079) (lf 8523817079))) (node (node (lf 810731505810817156) (lf 126452763508836) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 1135009369000984634) (lf 16577405079) (lf 16577405079)) (node (lf 1549287205854838808) (lf 1044959921408114758) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162371) (lf 122058408460320) (lf 3162371) (lf 3162371))) (node (node (lf 1288063580436119566) (lf 102260621656092) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 4228259873) (lf 9298194958719975735382) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563297027211302) (lf 12617613324) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195205) (lf 120958627840056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 9150548925446248644652) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1022425976996937748) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 999883789603913748) (lf 17114718415) (lf 17114718415))) (node (node (lf 96216999387275) (lf 927840488210939956) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288703017) (lf 9372062977818008420398) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 15235055652) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 1044957169407819798) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 1144040758250029158) (lf 3825475609) (lf 3825475609)) (node (lf 8120639529) (lf 8486466156383682871372) (lf 8120639529) (lf 8120639529)) (node (lf 12765696388745191309338) (lf 15235514460) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162383) (lf 999920074293477408) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 963883575726948380) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 1144050653250650202) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642341) (lf 7674512145478718750734) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260753) (lf 999913479639531588) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253511) (lf 112159112134684) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 6862999539014284247086) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364581849158054887438) (lf 1022435872735952918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 679987) (lf 972880883537870868) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 963882476215304197) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 1035926877187637300) (lf 12550840499) (lf 12550840499)) (node (lf 16443285653) (lf 124809469362224) (lf 16443285653) (lf 16443285653)) (node (lf 1121530463204868280) (lf 8117360110635189665818) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 50031738724379) (lf 94564711235612) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 9371981929517390020684) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699579599) (lf 7010429357724455305228) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309861) (lf 120957285662756) (lf 3309861) (lf 3309861))) (node (node (lf 56628003282983) (lf 126450683035676) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489704943750) (lf 1144050653250650224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 999883789201260558) (lf 892971) (lf 892971)) (node (lf 3473755) (lf 127557308317776) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 6641611587432091074604) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 15234859020) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 122058408312846) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 963864887183458348) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 927837188266770478) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191291231262545068174) (lf 1044959918455324698) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131109) (lf 7010483406417541988374) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 117656670568534) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 9150503897146556252218) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1859772) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832141422) (lf 14899429402) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10478164982626875768844) (lf 927840484519739420) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1040447) (lf 9371981930616901648462) (lf 1040447) (lf 1040447)) (node (lf 1892579) (lf 8560027917512914272268) (lf 1892579) (lf 1892579)) (node (lf 3359035) (lf 118759067680816) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 7600977387255553949740) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 1044959917650018318) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 1044957168870948878) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017453136398098436) (lf 927837189676056622) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 95665028628526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448525) (lf 15235022880) (lf 14027448525) (lf 14027448525)) (node (lf 8523800663) (lf 12617695254) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 136347495727109) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454247) (lf 1116994970223247418) (lf 16577454247) (lf 16577454247)) (node (lf 14564384969) (lf 1022438075651555408) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 999903581618815008) (lf 3383707) (lf 3383707))) (node (node (lf 2214830097) (lf 1116994970222805020) (lf 2214830097) (lf 2214830097)) (node (lf 175926021586976) (lf 1144031961552912470) (lf 175926021586976) (lf 175926021586976)) (node (lf 135805189808295) (lf 104463000387596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 13154877508) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 1116987273641672748) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1022438071625023508) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 7010483405318030360596) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 98964972896308) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703057) (lf 918833287546896436) (lf 7583703057) (lf 7583703057)) (node (lf 14564352149) (lf 1022421580158320678) (lf 14564352149) (lf 14564352149)) (node (lf 13872496543863466033208) (lf 846764701210902554) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 139646903238768) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 9371909871923351961676) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605901) (lf 2056414) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227925) (lf 14899478560) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 113257214492700) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 138546787516516) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642281) (lf 5682272792713718054926) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408215) (lf 14899773508) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253509) (lf 117653515763717) (lf 1253509) (lf 1253509)) (node (lf 130303739076749) (lf 9297969756748374245422) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945547) (lf 1044959918186889238) (lf 122609573945547) (lf 122609573945547)) (node (lf 2007267) (lf 8117423157731438084116) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 112159112331340) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 1144013269855141940) (lf 1466531) (lf 1466531)) (node (lf 1098997070428668052) (lf 1022425979412856888) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1007675) (lf 990895282450038810) (lf 1007675) (lf 1007675))) (node (node (lf 10403070090) (lf 1135001672419213340) (lf 10403070090) (lf 10403070090)) (node (lf 9224218816401005428890) (lf 9372062994310682837068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967087265) (lf 81373255860236) (lf 14967087265) (lf 14967087265)) (node (lf 3162411) (lf 96768163708966) (lf 3162411) (lf 3162411))) (node (node (lf 10847144907794660253702) (lf 139646433181724) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 1022398488668962828) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 7231844330904412749838) (lf 614443) (lf 614443)) (node (lf 3318163) (lf 14899970140) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 783720899873718316) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1022401787338113038) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 7305766415188206534670) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 94567060504620) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 963865983809404974) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092016033906830) (lf 1022408385615937568) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564533) (lf 999887088273063958) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 8926298202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 927843785336537146) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 138003609010238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544902529086) (lf 8117360113933724549152) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214780943) (lf 1035926877187244060) (lf 2214780943) (lf 2214780943)) (node (lf 8523341871) (lf 9298276019115222040654) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 7674638245168773726220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 14899609648) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 8486421102795223040044) (lf 12550774955) (lf 12550774955)) (node (lf 59928551661581) (lf 1022401787740766228) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735143) (lf 5903633724897170210836) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 95663551791111) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 1035923579323858990) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1022418281489170468) (lf 14027432081) (lf 14027432081)) (node (lf 16712130775) (lf 104463671476246) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 139646433263621) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270054) (lf 7896134317226884448332) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777865) (lf 16846028880) (lf 1777865) (lf 1777865)) (node (lf 3260681) (lf 7969876233336327274528) (lf 3260681) (lf 3260681))) (node (node (lf 2214830105) (lf 963882476215304220) (lf 2214830105) (lf 2214830105)) (node (lf 13356277955) (lf 7517012058) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 14765490268) (lf 3359055) (lf 3359055)))) (node (node (node (lf 335879) (lf 8926298119) (lf 335879) (lf 335879)) (node (lf 97318390292645) (lf 94565517000748) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1022401787874983958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 846773496901402644) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 1135006071070359604) (lf 1140973581) (lf 1140973581)) (node (lf 97318457409704) (lf 9150512901047276126260) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832836805) (lf 1022435873809694758) (lf 14832836805) (lf 14832836805)) (node (lf 136905641238745) (lf 7969714100451206758426) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416393365) (lf 1144052852743716988) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909034) (lf 1135019264605634636) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1567303803656044572) (lf 7010402336126691033100) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3162391) (lf 846773497975144484) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499043) (lf 117653784674332) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 1144052852273938532) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093896) (lf 7231799294908138962958) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178841) (lf 114362497499206) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384593) (lf 8926298140) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 7896044228741662457902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 1022408385213284378) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023651) (lf 999920073488171028) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1117004866700378188) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 1116991671688364084) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 1022438074040942648) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 999903581216161818) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236557) (lf 918829986595848220) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021037) (lf 8486466157483194499150) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832836817) (lf 846761401736445964) (lf 14832836817) (lf 14832836817)) (node (lf 3457325) (lf 104464745218086) (lf 3457325) (lf 3457325))) (node (node (lf 15503515811) (lf 138546787418140) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 1022407284762116108) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 87970459942926) (lf 2056429) (lf 2056429)) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 9371729710346070769708) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 1022413881966198798) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 104463134605326) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 94565516541959) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 9371909855430677545006) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 1022421579755667488) (lf 62127843418185) (lf 62127843418185)) (node (lf 2072821) (lf 7305658333195195957270) (lf 2072821) (lf 2072821))) (node (node (lf 10182836929063844724740) (lf 138546787336199) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308711) (lf 9298122885732774887482) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002144061472918) (lf 15235317828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443678910) (lf 999900283083882528) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 4228079639) (lf 1144013269854748700) (lf 4228079639) (lf 4228079639)) (node (lf 17114325167) (lf 1117010363385856086) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 7674674273965792755724) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 12617973816) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 9371864818334892130348) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1022413882368851988) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 5903651739295679725588) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 1116988374025961518) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 1116988373153480750) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107586627) (lf 1022431475628900388) (lf 6107586627) (lf 6107586627)) (node (lf 2089207) (lf 114359276273686) (lf 2089207) (lf 2089207))) (node (node (lf 5972893719) (lf 126452763590758) (lf 5972893719) (lf 5972893719)) (node (lf 1107989973884518550) (lf 9298086866831360507980) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711885001) (lf 15235481688) (lf 16711885001) (lf 16711885001)) (node (lf 3195149) (lf 7969930276531855818784) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 112157702848540) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 136347495825498) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 14899314700) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490127) (lf 120959030493246) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598033) (lf 95666437472284) (lf 598033) (lf 598033)) (node (lf 103915460059277) (lf 9371981911925203976236) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 1022418280549646358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 8560081965106489327636) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 102263507779642) (lf 2214731789) (lf 2214731789)) (node (lf 97318323159184) (lf 98963563429940) (lf 97318323159184) (lf 97318323159184)) (node (lf 14564237461) (lf 936845486160740400) (lf 14564237461) (lf 14564237461)) (node (lf 1121531563521933496) (lf 90170288537626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14564139161) (lf 918828887084204060) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 1117004865827799116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 78074720927756) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 8560118002699601379364) (lf 3408159) (lf 3408159))) (node (node (lf 810742502000967812) (lf 1117010363385823260) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7896134315035445444742) (lf 9298276032309361573990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129196200) (lf 5903651735997144842254) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342681) (lf 8560262142076933308496) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646761) (lf 7516422151) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 9150422825756193669166) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 138001327013914) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056403) (lf 5903651740395191353366) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1144026464464650316) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530132) (lf 9372062981116543303732) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419007622332438) (lf 124807321976894) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436586065690716) (lf 999907979262738458) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 51129237069837) (lf 95664222879772) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551150198956) (lf 113256409284686) (lf 138551150198956) (lf 138551150198956)) (node (lf 122060556402896) (lf 84671790792716) (lf 122060556402896) (lf 122060556402896)) (node (lf 3522863) (lf 990895283926433840) (lf 3522863) (lf 3522863))) (node (node (lf 2751782949) (lf 1135033558256893980) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 124807187365900) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 7674593210272011567118) (lf 2056431) (lf 2056431)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p31481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc512838f03622bdc84ec6eb0c620b2c84e511b84420d4a822c511067d20364cd8ae102ca20341c6863d0dd606c48228afd06ee289415c909da0521c52822c55322352036570863d0dd61bd484e904515fa448c39487e3101a403c88f5123871a18f43759122a08b42748228161071a18f488d511d9f22151c2a28419097a2b5c2b08adaa2371bac87b8714a13b0e3431e86eb2236184488e8afd15d61a4c84e8714a23b446c1c6863d0dd6447440687292247212438a511b8a9a1bd486a8ffd15f9411637a90450a9a448c57e8ffd0dea17ec88d5123a1464112890c2b9075d42b620f8454a08b2b841c6863d0dd61c544248729215a411457e50ada15a0e3431e86eb0e2a2124394880d15c21bd488fcffd223b1844313862915a2289457584170456162c2f850ad871a18f4375871510921ca43f18ae1215a2bf4807c55f15a2403c4cd50ad871a18f4375871510921ca45709045a15a411288dc2ed06dd446683e8062a22f1bac8815115901a20ec3dc478b8fde1e2a888d0ad0a89442625e84fca11714b48844f9195c2422c7c88afd21aa3fba871c6bf0e391c8e37a839d0e45422e7c88afd15c21bb487188370e5e1f84856908aa09318c4824508fa11e1c3a870c6310e1d422e2a686ed0a8e105c8704f918ab62b8437a911106ee3e448455113901e17c27c8ca25133623443138ad115ee154405382cb1b723e4407a80bca2231bd434f8708a21f1af438e510d8dd21abc38948398e5220e2885c49b0ca5423e2a986ed108a21243978729106e1f8c84785e50dfd42ae37684170c4242aa824c6ed21ee412485e51098986146a883d0d515f941263f0870f0e5e195c8245105908e1f8285ec6ed0a8e15142f490bca08b1bb43f188392089440e1c78714a2031bac38a50ff8d5e2bcc5368adb21fb0f747fb50fb8c761c5287cc83910761e7287bc6e9108a21243978729106e1f8c82250158dea405287ac0bf034d43ce086816ea1e31a7c27642db898a131c01642d785b601dc16b50ef8dea0e6c7fa451f8dea147a876d0c515a1147e1cd87248a33147c33c8518a1d7109c212802c8df31bac37c90e9a13e439e37586ad0c6e1c422d3c58d0b4d439620f9068a1c7153437f862121c3156456850df873a1c7a86ec39f0e3d436e2c7859303f54036806870e8fd31cbc40585f08e571cac3f450d9a15a151a86bc6210a9e434a86ac5531335434e37590cf0df2434641b872f0fc2211481750cf883218ec37586570cb61c3c81a8542a19b20ec3f144218846108401650cb87320da281ad0350fc54326014816ea18f0ddc3148274a18b15544cd50c385ea00b2860c2cb0ca142fe84c884aa17b198438750bb8b22164c01650af8c4e2bf48578aeaa1731bd41768370a16f1abc38747b5903a1ed285ac8391076205a859cfff102942c64238814a15f1a4c37d50698c5641a2856c165133542ae42487290fc6211439788370a9e1be432d8542a15318c4853c6eb0e2142961658652a147266c2a98ae0a14308f4158509fa106211284ec8450eff1cbc41b86fa8e5b1cb43bf509b8c962b5a849c6eb212542664178800a12f08ac15d828ea017402c2f8509587a2169a849c22b071a0ae4848c71721020a3a847c6ed0aa6150c32d86fc8e1f1bac387508d8ab6422e34f8704a113150c21d90878fc2211c3d950858fc2420e42388368efb20743be50818efa2074426507f81a603440108075026941f640987368b530bc4344811106710c661db83e08537013c2d4829b03f50c3e01e8213038a0772085c30f0ce60c6205ac03904ce02d2084c10b02121a2283dc2e706d141e63628134a0ef0b9419c507580760b9417881269fef1b0c7fb4475880211d425c50738076055c04050718b1e16b4307506f838a076a836c6a3062541ae02883bd083e0f7a1f3c3e708fe0f941f18473076e115223fc3ff080211521f3c47f07cd41a637a82370c1d419e321841f0c1d0006007800107853c4e107820b1e25419602782170101418e0838126a0c3041c0ab8126a0bf056c0dc505d80a21014040505b9ea219347a15059822a05ba82bc58f0de61aec344505584da4132829c1070616049a828c62b04e9413e07981b8a09b00e405a47ad90661eb2825c4b501011e463c8883b0ebd412641b8700a08f1ba43c787950e5e1cac41b87e9208b15142a3865b0bca1c02821c3912083030c0d3503f86ba40f63338548a077103c04050398a72160a816c6eb072a40b480e8716a06f211c3c750358e522122819c2e7062d40c63628688a05f1bac31d84190e1e19842a1500f82ca403a816c6eb072a058c815c22d06b540a642883af0f471cb43d1502782d60d7a812c2ed0d11408e34a86230df5408637a82ed06d1407e375901ea0331bac80c872f106e404c3c887291092407e38987150cae178c37d501386b21974809501d9092406e41d8790a0331bac3c7884506b2198c389501785c60d5a80ac2ed047a0da2809c35b0bce1bea808c6eb0fc21f8c3978729106e212437c85e30e1d403e20b8546a01b17c4424900b90762032804c68d0c421bea803c691068a1b3a802c6ed02d60d6a801c2b90c7a0e341d5871120031e6c7ffc84710893ff634f870a9ff71cac4274ff9814e06327fbc58f0c8a07e42da43e7877a0f9a7fac6bf0e49176603a807b05bd175e2eb807f0bb1) (ReplayFast.packedGroup 6 0x9428afc6ed0dd62f22893c5930c0e077413b4ba78d5a1abc5d34f779c3e0a247bb50ed86a2457a737c6b70d3614c43704427804a109c8764dab898613ba373c69b224d1b96372866b0dcd15066d58e6f03023cb229fc53f0a8145a60ba81811af1459e0a981510dc1459634d916389a21a228b0d0df004e04340fd833ea2bf0d3c0404e4f9c9e060c0c28d6c9c9f39dc0c08db89b0b361472781871e593a466ef8d5502f637126f7cdef1d220674769515d803a007c0b7515b8d3614f436e477f8dd21dfa8accfff0fe5455e11791538726454a8aac54d2295454e31e88458dd221128a5c03b007e452a8a8c6930c361bee37486faa29f44e446c514d8d66202a3bbc81d0eed452e29c84eaa29306c461c8bf5228f05ec63947f98d26186c3fc51459d9a392c0bd8d80a00340041d646fd8dd21bf280bc22f202d450e12c860ea28306c472a8d8b02f63b72841c4bd0a89211637d908310891ef640e87bca27f0e341c488aaa27b0e3c3fc478f8f1e360c0bd8ece8f1f05d40c08d768eff1dfc3c750e990861e8c1d547f98dd243a437d47858d3620023bac1d10ee90bf617e87f9103a1e123bac6970b16187c15c822b0b3209443fb882f0ee944e634e9138a2771df43c95139807600f417291388ef7211c3bd5139869a0c5289bc1ff19b143de87b80629e43018c87b80ae9e3b01b403882d49e2b00f401f8f151e42165478e5135a06e1e6a899c6b7226314d436e48018a721b723ddc801105e1eea897c2ed066d44b61a68380a25714c428b5129903a1fe2893c53909dd449631b85a28e6b209c39a8062a24712ac56bcad700c5447e3fb882f107944760a88080a22b0a5c0fd5111a1aa431437051078fae1d5e41987568a83150404050c582b64312881c4631865240623184f9120143fe3ec874d906a1d3287bc73f0e6543b61f18496a1c70e3454050df809a013c19f4825905e209433447db904e1f6a3a3c8330e8d43663e1873f906a1cfa86ac15d218b03e404050c3809a013c19d508d881a1b7283ec0fb010119b633f866d09d9407e031907d0fb94036184837c9f23018c2568ad795ae1cd256dc7db15af209c3e2473780c61cdc40987dd0a5524f649c893d01012b4680083aa9597057c04041738a62146a0b8c173004205c23cbc35b0f2e152a279c33f066e04340a8813489d713ac33884f2944b0efc1db84e8901b188c37f480b8de6192486f47978f2e1e943f547e18de61aec320871e8e531bc484647158e2a2b2c5708729101a2bf2394cae121aa2b84376871515961ca457f8f910c221bfc41b88470fc2202c20c8ad70ace2b6c25e911090172b8437690d88fa320bc3e8471595c21c548068adb1016158456b480ba01a2b6c80f8afd0c4e2b4420b8629144a08b4575858b15ee1bbc30885f50be618cc24d90c30be20f344058847102a193c2db85b915e61b042d8500da03e2bf43138ad1082e18a4512822d15d6162c57b86ef0c22403457f90c521c62b5c319849b216317c432790b11015438e30886ef203e2bf457b8aeb0b1618a4512822d0c4e2b4420b900d15fe159438a50c58e2a407c57e862715a2105c3148a25045a2bac2c58af70dde18442fa85f30b6e16e457986bb0b620f34861856515ad430e319849b0be2445423248d18fe21efa38ad01f15fa189c56884170c5228941168aeb0b162bdc37786110bee17cc38a85b915e6234456d900d15fe1aec38e48d1a03e2bf457b8aeb0e2a16e457985b70c4e17d42f988d10d8216cc2d8830f07b60f641e5880f9f9e16547b44715a03e2bf43138ad1082e18a4512822d15d6162c57b86ef0c2217dc2f990c315b6443c57f86310be2202c4078847103a2054426864f09361c52861d01f15fa189c56884170c5228941168aeb0b162bdc3778611201a430c57f500d8c621abc806503f8dde059c2a8903ea15f1e943cb501fa15e28943158ad10dde431480f8837108e1f84570841702d6151a38ac71515ad430e2fb85f321c5200e40e8802a15f430c42388370dde184480f90af21d9430e570878f045a17dc2f9900521860e0c57f86bf0e3d430e1ca90048e2b1ca456586eb0e1e1c5484d839321fd2116422878f0e231bac388866306ad42f681b8836a147194415b82aca12b20dc844c8470f1e1f8481ec6ef070e05ac80783590bde40f280fc6ef0c221bfa807c387200920363948aff1f22158c56d84bd0aca2b5c20c86ed0c22189c3148ad115ee289424d899b0aa2029c84447b7908e1eda397c58d21291ca640687e30e5221243f0872f106e403c57e838f203d20368078afd0dd6203456890a3222e17a48628ae10a8619841c78712a1472034568900f15fa42ac570509b8d5a18dc387480d901a18443758af70c6242bc84f910291ab03bc066480da01e2bf44068a6d047a1bd485190bd11aa163c3428aeb15e60dc4349861b07061be246ac6eb214642f457086f5101a29b411e909b0a86198432d900f15fa235446886fd106e1cbc422902f222e1c4c56b862d0706183c1b88425084e0bcc86150bda17a2b82865c3d10b4542f68079106a147403c57e90a302c21bac88e8ae0a13b43dc85e500fa01e266a84dc4130832426c307500f871e06c457b900f0c524274512500f8dd62bdc318910310921ca43f1900f223e2034536823d0dea1c2c33990caa01f15348078ae0a23f)) (q (ReplayFast.packedGroup 6 0x48e62a3923782ca2812916d22d0a8d48d63109192894f0fec253523382d605944d652318b6e16ca917c5470a8a105c25e8b48a45b106420b8b3aa4571a5437e5229818618fc14852278832030c31f8468a44b411c1ac52238832030c2a39221834e1d8c3f5521f80f20f2a90ec3cb09d5486e2f7854aa433130c2765217878e13a290ac16306b1484e1b18170a4231d34399520f846e0da2906c2e70d112b5e1c391e4894f2b5c253520b871e1c4a904c72b109e1c4a903c6a70d1a47c2902c8390e01480e30d86930e01480604c80d2a3ff08dc83d42438482090c16d51fd812641328fdc5510a8d47e63ad818ca3ef0f7424651f58d76190438e51f38c461bea8f8d0110a8617942f48701213e1c3a8d4c41702d646a28f7c5b7079a16c28f6d09f0df547ae32285b0a3d303c415851e7876e0f7a8f2c6fb217a0d628f1c6410d76100c20885b0a3c3190435d85b50b6208642f051df898613a28eec1911d6d031e11f80c70561476e1e584e8a3b3210438051d782120c0c09351d5a19a150a8e9c3c30f32018a8e8c7d5108d473e3f88828a39b3d1479e84f91d35472e04b80caa3931a648b084110dc114f634d853d0dc1471e41c882aa38b08942ed51c38d1e16ec36651c1844a177a402c7ed0fc91f5620c84bd0ffe201486688d10faa152c235819d09fd46fe2ad84eca37b055c09351bb847a0da28dcd1930a8d46de1718358a36b025c06951b38212049a849d0931fe546c609787570e6146be3138704a35b025c46a51ab812e03328d4c22d0f2d469e257841f0919469632491a38d661c728d0c5390dc9467e324910ea33b19247fa519b8c421c028ccd0850df9465e34691958c42153c8c29193a10a1c028c8c0f101a1463e3de87e6a31b191c887518b8c4e157c3825185897a153c8c1c4170a85460632385650e3945a66fb81991bb9458634c86dea24b088c2ed51158832150a889c16521bf105c2a350dd845e0d7a865c2230bbd4316323871ca12f03bc068448f8c02123a849cfa90d923faa848c3b707c5420e2dd86caa0ff04ac09680130e6141660249184a0a701248c14f2180623c823cbc6ef0f2d40fe3759090a057012c8c04427803a109a813c2f122c1405e20b903e89e7437c27950138dd2404a801c6eb2005211e35890ca907718f484943e780a20f9a41ac6ef204d1efe2c687be90671bcc86e482f830645a2416c6ef202d209e2c691249047013c88a481d8442431240dc6eb2105204e377902a901b1ba440648118c6a425a404c04d20fd201e0ab90528ffb024482c435b8dde0d6a2cbc58b0b2d046e019811a8b4716342d141d5806a07520e9c03503a50f0e01b83c2815b00c405640a9806202a2055c031015502be01880ae825f0114097411f8066047a062c043018907b602381ec83d7011c0f541f1808e07c2090c03302410f1601b83c483df011c0f7411d806604721eac04907a90f4e02483d287af01241eb47138dd61c4a2d2c58d0b491dce41d87728feb20ec3fa4669908e19a23f8c8470ff91f3642387cc8ecb204c3b2474390261d0a3e3c813100d1ec640987c68f5f204c3d847a9904e1ea23b5c8270ed51d3e413874e8f4b209c3d747878f4a1e1a3bcc7a50ef11d8e3d287628ebb1e943ae47d58fe21f523b0c7f10ec11d6e3f8875a8fef207488947ef903a206a3f6c82f10591e0e41787828f5720bc3fb47998f321eaa3efc7990fbd1f2e3cc87ca8f4f1fbc404476d8fde1db23b3c7ef0ecd1dbe41a87ec8ed320d43d34231906608c2009c83300251cee41987688cd3208c33445f1902217c2118c76f0461018e39d80628e731ce403147338e66018a398c73100c5462642890a6a30f0e540b583590cce1bac1ad85ef0cc617ac85387e3909220ec3f1854aa1f71bac87d43578dde0d5a1afc6ef06bd0d66377835886bb1bbc1ae47018dd21c0237fc6e90dfd402637490088a8f1bb42a3454b8dda152a2a1c6ed0a85151637685448a931bb42a445998b1616622cdc58b0b3516762c5859c91ab012c46a47238c921c8a887c6f3221d41e602690788537085414d40b581ea02d27fec6f11ff90c660288318a18f08dc863516f8c7642da83dc6f520f541be109906ea0c300ec83050638076418a0fdc04f03f50f8e02883e287c301441f043df80a20f7a1f2c05107c91c8637987208e3f1bcc38f471d8de61c72392c6f30e493fd63798ff483b700f40ed43718dea0dc2384c6f10e1102ee01c80ba816f00e405b41c98b260722093c03b024d033e02580ce81a7012c06945b58b1e16d209ac04d0269034602580d08197012c06540cd8096033205cc039017102f601c80bc8b67163c2d945b18b1e16c20ecc03d03b1078601e81e083bb00f40ee41df807a077a1e5c03f07950da637a836886d71bd41b5436d8dea0db21b7c6f506dd408e37490228e171bc438547078de21c1a382c6f10e09457e025916ea1b71ba48af4727809e436a009c72700254616074918387da448a8c0c0cb013245fe04d860ea2fb38cc0c98f10a2f745ec16182cb143945ee56082b914c545e61f18591077e1a228bbc6070486090434491758992132c01651738c0e181405090ba9ff73ca47cf83a91f011efe31b85a48e2f1bac31d84690e2e3fec3df516f81e211c48b751718cde19dc36e516f813603328b6c23d07320ac28b5c61f03a2) (ReplayFast.packedGroup 6 0xf0499a859d09da1fec08c878706020b8498753378d1625fc3478697130a25cc29c925ca66b19e426286dd2667102c1e551618d724582998c56512f14cbe1e8916f109a1ef4232532d8e56210437f532ba26a0eaa994c6f30d7e4b32993c2cb07554c963618688a6470b2c7c250ad895e42b298fd151263d4c4e989884ca64306c41c79029214d4c7e98e855315414c7630a86fe8feb1fd440b531b8b8e4c662cc93150d994c5e2e38596a62b1fd441541cba252072a989c7ef0ca141de35c834d20ed4c46859870ea61f1ae4344530da61e054c09a850306524c32987c10f02224c3636b86d10d114a2e17c81d2a0d70f8c1ef906b25151b5636d86d5064a16ca985c111021e1a22984c08f01d6413405b92bb0196495620f864b24a94c1e0a681270d4641e483a8688a60b1914156530381da06e291fc101023d117e2ed923f0bc1115e22f85f908ad110e22984430c1d4c06179824106dd4bfe07387c5094a118495d52fd800a02aa97dc73b03d609fc06552f9888e0f2a97bc0df0062011408087330e9a4bca97ac5fb0c1a116a057c181015d4bce0c0811ca5e31cfc056824503c14bbe0818175023912561da83c2891f123c24a4ebb8092011475d52ed8c821c923ccc3c30f321d12937c07b24dd4bae41982d6a5d30b7411082230dc94b9e35f8720a5cb10141f252e38cd619e427652e18be6180422d52df8d7e431292ac62b24a94b763cd83aca5b719347f952d98e7607aa96bc3f10e694b5630a92d38d2a1bea957c2e5255d1e2e361864503f216ca33dc7ef0f41113631486a10e150cf621f844d0c1d0cd61048035008a04f488c41d5867a19ec19a405b837a016c02e876d0f161d9c0f6834b0b76075226ec4cd09ba1a22089c1130d114b4632186c30b654b3e080811ca59b0b943444327864e0c7434452cb86561a22964d28102394b1e081817b02394b16239851107bd4b0e04880b6813b02740b752c18ece1d4a95fc2f100594af604280c4a577023c07580cc8e233ffc81b8710a5731e743cd901b1ffe1c4295bc6850cee0cea32fc6ef0cbe1fdc3c9884d0e21197e32f8665256b429c959d01d06ad4ac610d81dca55f1ae419b52ad87f2039c89152ab811e4132954c6a305b613ba953c5e3214d4a9688f85968953198c1ab44a382ae0c241a9405f8946017c25452a38d8616d23e4c3f91a651e9e3d387c8a2eb45d428d52a18d5a439c85f8826852308bc148509187fe424294fc7ed10954a760de81d2a537098c0ed4791872208bc821879106b54a663038688a52f08dc94b9162a0631bd41769030a52f19cc1b75295a13e1bfa92dc2ed24b54a4e84f86fca52303cc05e528f81da0342946c64303ee16d2945c6430c1d4a26048816e9daf156c76b522b812e05ba76bced7178227a49448bc3071e06c491588371ffe443487d8b9d0ac22e0a915cbc10a9a48ac406856f15be29341b98f289bdb06746f652899dae27a40d8856f0aca0e6c5c19271106646d4552838b018637b2943c39d047a202c33d8370a50b1a3437e527185da0e6c9389272a5031d0c3a84ed388623b4a937c07505b93b5e2ad8ed6a4b70e6411e8370a46f105c21e5107a20e14a23acd1050eb148b63538712a4471a6436e51638c520ddc3834ed79dae458c9168b310fd605ac857922324d22fa2911c83324ee2b028b1ced70a9a458c5f492371dae458c2a68a050e56213c3f5876317d20e3c0b281b1034a04a49118561175a492e3578712a4470bb45f4856917261b1431d9223214e2b04356839917b649060fc833ea2c73b5c2a68565172620cc5028ac102ca06c49374ed78a9a490491687eb0e5642bc4208ed724662ccc8b1865d244b05ac9125233871e49ea8b1d25b201d3b5e920922d0fd642bc3ae856f0ada15ac37985650d7e20cc2a6923302e2492c0d8818d1daa31cc76b8ecf07f20df41bf82e5048a4a0494284311da61a8c8b1528581c612b486c80aca503020c04280d31bbd492e4d6927713054906940856f0a9a15649208165140e48f691e838f2156435c88689cf0ac22772920d24b0e564274920524b9082492c1c78b6b2507188437f524ba4f6492c50352818ac60bb435f839b24e620cc3f0860306e213cc813807b042e0ce493fc10d0269409e81381fb004605ba93ec38b045648a293dc84f1082440438985e30cae1c0293cc16b070e404a93bc22f201d48961c39224a4eb05c476e52738d7e0e6c38f52718c060dc2937c38b244549b6351925d8d724972923c6a7248d49ae3518688a4d31fac39590af109e49a281fc63d207d49065b59113140d072e0e58598a473190c36083dd0b6148be0e886970b3148b62a6922d0ac2490425e8b1b0ab205ac917522d8a9a1564919922ca46f48dc5d685611726106491c4397872e1c4a934c39522021c4c2f5866306bd499e1cb92658c7a4402931c6a10e0d20ce35f86491065498634c86e0904b1aa4412525f872208bc41a525d869a1b8292dc5e70e014966172834d0621495e11982b0a4ab08cc30752538c36188c52b48018d662002928c649073a1c92925c1b12495493e20c863f08d549361b28688a4934924799524b9e663b741b18f28a4930d8c76e52478e02427c3895245895e107c8fbc64323ed490e3598720a48315349198544a47f1ad42da52378a9a48dc40d523d8ab226fa91dc6950e01))) (q (q (ReplayFast.packedGroup 6 0x11149bbc40707954b2e0b18b24a18719dc34290c28f1b00ec3c651798b1e441e4fa8a030b7227f2846c84920360d6282cd059181206046275059830606145f7501f99f60ea46744e2b994e33dc1d48ce49c4b19dc337840f211937f610e81dc986732bc4aaccfd075233aa469cd251a7613e463548cd88c64162460c6830cde13b23c6c107012242ea36ac58f0b5f01f403d85da8b5b01dc07c80f3224d14f689a83ae8a2b18c435390a68a1f0d4c3639107025d015602280551bb90cae80f8526860717cc2fd82b080ab01240238e271c020c0c2d585ad0b5e145402a86dd0daa1b7a02ac055008e38041928e0d186230cc0248e27060616bc28a930b0b5638cc1878dfd065638ac36488d326ee0be40938dcc8657011c7008055061e37f46188c330092389c18185af0a2a16ac719832b0d121374267850e8a2b012471380471c020c0c2d58e330b5e01546198c310ce60c941878e0d1bfa145471584dd09c2143e712937b1b990c0e02a80471c020124713804d186630c4199832b064a383418185090a1e39bc715830f0f1a37f428a8e32860738340238e010092389c8488e250a7a1a6c1878dfd0f1a38cc28a85951c56233427083028f1b08643c6453d8092389c8488e0d008e380461991790806101429e8e2b061e38cc712937d1bf91e3620285dc8a2b1a6c9be86c91c4a234c273830385f2373202cc105024d01560238e010092389c6198c310d464b2c35180471c0201247138c331862015402c815102a64de47068e2b0b561b2471940598d46011c7008c3318620cb419983250b5204d202ac0550f1a1a8c0238e010092389c0268c33065a0ccc1958e1f22f207e43f0851480ab1e3435182f7008e38040248e27000e01546198c310d8e0c0c6e6811f0eaa1f7c4aa80491c4e015402c84f50a1214a471543038d462554351850f060639ba3c6c0471c0223040248e27080a38cc2018e2b05ee015402c80570d920d2c3c687df0a554df6364859512654dee17c859511992556026833306560c9436f85ab22f123061928e0c8a2b25541c688c08a1f143c28a8688a597143c28a92caa6f301f41f183bf06664b2a83cd07925954dde0a681511b9a0be47065375838a07629b9c69f23154dc607a904ca6df0bb43618338a6db056483153178d1e4c5a9b5c69b26994da60b09367897a152a9b2c52d0b0d4d8e424883922a1458e34c9162a6c30e3c916535f8b1e1b04935535d89de113c276526b898649aa9acc6b906714d5e2a5872b109e45ba8e8c54f24690f761ee8982908f163442343dd87ba25f23ffc14f02690f763ff867907ba26249ab91d1106e44143ff868709760f744c4885f10c210642a5816104864d629a9c701210a445294cc7ef0e051ffe1ee89890ffe26048fbc64124e5474618089870c2a4cdc37d4985a3e642d438147ff8602261c94c898526a625ec355897d07ba262431785bf23a24d748fb85bf0c5e16343ff8846a6bb0f7435f8988a3a316342b2897907a247429adc701238e1b2a9abc9790a3f191c2b2851ea53325f41ee89890d664a6420c918112f14a661ee89890d664d5c180898712fa4d4c4bd84bd05da4d6c94c89810e56415c420869d25aa25ca9adc97d26a625ec25e8301130e0f744c486b326ae0bb494c87e70c2a1bb42c6862f0fee08a49ad52998dea152c0b0836f0d364a629adc39b06d14d661cd8370a6af1a6c9a9897b12fa0c044c38615266e1bec1ee89890d6612f437a935705ce0dcc344895905ae0b2c67553578d664d5c2a685390dc213b48309270a6af20dc882854502c249c29aac6bf20494d4e1ee89890ac64d4a8ecc72b0c2a47629a9c3dd13121af41cd8720a6931fc441b528d907e1fbc32751f792f2191c28f43dd8602261c30a93370df620dc7ff93530c620c044c388371ffe42dc4bd93550cf2218442f84cb269220fc2b087ef0c2a0f7491c85b70c9e12648fb928d21d54d569a48631106e3ffc85b897b0ac214b49a89353a13626029a8c3dd0d82145a9a4c301130e185499b89792692130c4bd91ed22dd4d3635c9024a6930c044c3861526924cdc9a689810d5a426c426884b109244a43f688390e0215349a9935109d14d4e99b85230a7226142df86caa6a34d442dc897ea6a30f0499b859712fd4d3636193490b1e40923ffc615266e4d343ff53498602261c30a8631266e4d249a7d1ed0e1d4d3641c86faa697171c36553498d4e1a6c4c253478c4e157c7fe53458d364d0e2619030a0cf163c833534182d63c2a812c6f520494cfe42587ed0d954cf68579188a6771a8c18853198c3e0d140e89318a66318bc38153158602261a3c0c74101510b46168873f0f01430698a86ca86031a7c18047fba14e17ac1ab47878d9a1fb440c477385960942381c619218110b61c490a71092406c8c3430193060c042ad87088603462c4bb861706021ca4314870312b225fc3c389750dde08b44c2897f0b8e162c4ac861705ae4cc416585d71f2a1fec32888170ee6402c21682528f0f26142e3933706ea1e1c4b9881903a21eac2cc53398fd21dc2998c95905ae0b2c7cc530fa53e429a3fdc6310ff549762b291f48ff72624319933123e91e1e16586510c5a18c493989888603462c378855b0a721ca42fa86110c5225644bf925d12e60744180859d89d213ac33c84c7237a1b82180c97f266e) (ReplayFast.packedGroup 6 0x8ac99c82528f0f1e1c328548da53e14529fac22b0576408c3bcd16b0ef2210a8f6d1ed214d4cd696990bd105948561719214a0ff011483f43eb87d64fd20f6c20503d90f4e02483d2899b133499a53198d2e4c62956c149255945de37a9176a8c30ff4a3054518c2a5142a26c6152899508e1029422a64b1c9c992543b8d4e50ea3b4c0df0ed14bde09d92f6a60f0414983532f8c764cba893c5f5224d50b61fe942ca8b3050ca2c507d809a41f29eec14327b94f6e07093daa73705249cd52f382824bca945c209251551e607a9478a91711ec8c852f9880e4be283dc37520f54aa609192a8a80f0534a0353d9843e4f6294ec1ff253916b62fa85aca6ff17d49bf53178c264c5a957c34d255d211e31c8846a58b1004962529786ee4a5a95ec0d725794a6e10d929aa4a7185492947bf8d5a1efa413c6ad104d208e10a8822900f00ec403497587ba25d2a36c0eb28d94f9604793e4a79b03bc9e64055808601529d3c0eb274d4bb635d92eca3cf0ffc8f3431987fe0c62837c03d20dd5226161932aa90f0b0c87492d4a6570e1499593e0a90b42bc42186fca90740dc1ab548183620eb2931c37924c54cf61c48167267a0d6aa3fc6bf0e3d51f681a90a68bc7178c2f392b4a08b3fdc0fc904495970884565547b8796009405c54798436098c16f547784461782a3ac3f901d21cc2a39c0f7017951c6200847307c951be20585dca8db023c95d864b019551ae8d5864b239551a603f807905b945fe022813f0e690a9e00780c4847f08fc153917ea8cf03c423d91aaa8cb17e42495463820605140be811ca8c30844a2fc14b0e6950b60a5942c801300dc3d4873500120f0aa2ec0f52879516e07791caa8b30be4090444b81ee112c96154578ea2047aa2ad1e10bad40ee111903aa84f03dca1344398c42105c2a78438a0fb053c83e520d8dea48328e1c34522a2471c8e15453882a10e2a28c2cb23e6513e85a8652a89b0b0c328544b8d32462aa24c6710cf21b82159c4eb09d21a8c83142ab8566180c15554478b1a18bc3f4507ba0f61a84a22c5fb0e15380e0618e02a88703b48d554418ce60ce2a1fc0f3287b0244826543b8d1a4d3a7abc1d11ead4b3e09c92cea873144409a54378d364c2a0efc24503bd044e08a8112a86b10cc0c39433810a50caa11c28d284550ce06b80aaa86306f40f5542f88c213d41ef542d8d9214aaa15c40108ee0f7aa14c4872575509e22480b69a3703dc68d542588f603c406654238b4207ba3ccc4310f32505a13ec477019909ce13985fb04f94aa6010801f002e009c9545325804e07ec1789324a843057ca00541f82f65052a0ec44f016d506e07980b6a83303cc826541781c610c40555415810e02aa2b3c6bd0ace1c92a09c225010150469858134a81f057c832540d86520cc4344540b88060f7aa04c08f01d602daa03c10502690c6e191831b0d114ffe08392888ed31cfc3b493fea80b133c2708326a807191c7fa5401844a0d4a9ffc435030a0f0c00780aaa7fb012496b53fb802e007c04040118022002c21a879901554fe621a80aa87730ee41e553f7824e1a6c08453f580920ed48e953f3861246f2977c14125dd025618490608127024c04a860ea7e3141c9f3537584264dd29ddc03327754fbe019814507f24eea9f6c26905ad4fae2ad93e98d3e1c229f3c15324fd4f96075904ca7c700e4079808088e311c423e860e8e4b191c39253b7891e107c24692e10c964eda9f0c38510594f7e34686faa31b0e2411687108903159c8c6444d86f2113214fc4810912183a14ac295053e183a9eec10305f2046a9edc24b0159095603d807d0b56177a127c24f0bce09529ecc40b0bc14f5e0a98507026907b602383f10b421ce43b681eca7ab040c0be90ff828a047487f8526a7a714340888134a7a3121c1ef53cf890e46aa3d7c4c30a621a6c27743d38f5e446400183d2a79b026414a80cea7970ffc24391e6a07703f481d53c9806e0fd488c53c78d4207729e2c27504f603d405b53c389f231ba057c0df015d4f0604b90baa77f036461351378c9a328a68ec34d1bf92bae341866f078213ba56ac5a115a92ba62dc8b6295cf163c5738aeb0b7e2ba21fbc3f71a3a0fcc6994cb3996644dc66253bd8292050462653bba2321d4408e53b981d64ede04780caa76b31f40bb8bfea76700f401c827aa563021c0544af78b264ac22afc55f07952bce57b8af29a37112c05b4cb38416081465943f787f60fdc68d53b181be039c60253af81de0a7416e53ad97fe060462153ab803a019405b430b861637f29d4c047008630729d3c08f019d4e969d28ce9040233629d2c20f040a33229bdc40326f54e8e62384f918694e8603b807506a54e7e03e807f06a533963268ce4a73b35040bc8c8aa2f3163c8bc539b82760504633805918994e662bd8704a72f053c0dc45ad80da16b29cac6830cde13b49c3c155037145e68bc938713e316fc2e389f095ef16e457b4059829a01629c9c6290e5137f62c98dfca7231a0c33784e8a71f008405b538d98f631d417c8c3698c701240228c62a71719dc341858f0b22147428d847307c14e266a88d3f0d9233f29c3c58f13f616ec4f95385843e07729c1c47b25754e0625e8544a6ff01b403b80f701fa449a9bec58f238a4494619537b8b1e164428283e290c3217c4308080a6f3)) (q (ReplayFast.packedGroup 6 0x49404055b3878213c2ad8d0cd0a8d56be29685610afd498e3149262a4af192c92b5495a30e4074a4a55ada15e21443ca872b097a429c2f4854aa4230c64277411fa422047aad5c5bf108d56a626194dd8a5a4d428fcc55129b909968fc879484af095c132860ea48b158492255a78b7e209aad2c0c3249d568e2f191ecab43059478547f58b8e1fd2a6ad4d50b69567e30a8700ab3b00fc01c845c82db009c0b651ef882a193c8f78464ab3708bcac450c18b8e430498b55998dde08b4a79c41529e509362df85a28493092412687f6ab2f1a9c87055959036564e81a90b6ab2318c485b558f8b1e175c6a8558da0de0cea332c6c30cc9506e048941aa56b0e4c31e822f2569562e81b87f2ab1318fc20a87e8aa931064aa455879ffe40dc3fd55858c761c3a2d3c6370b4d454e116862322a5560e30987f6ab0303b406652bf85de4afaabfc389203155f60b1952aaaf73ed47dd86c91f3d55e635e8688aaef46343b85575868a1a9c80155738d4e0e5a18bc03d00760c5a93ec2b924f955c630c90a4aadf18f485352a7868a4a9ca404ec19e8a3b040c88f04aadb18c430a91eca90b521441652938c7a0e3494990a6aad7188c8f65569810a035c05644c98a36146426483e085ab085416a55678f4653f2ab2cf4b1cf206046de5487868a521a3c8c1630f21555eaab837086b70e1c1ad4f2d9c363ac40cb8f2caac710640b583870f2d525e1bb9496a9af0bb41cd920f86ee483a17ec34505f946ee1ce91ba8b6319042d848218586535a3bdc385102e2054410901b0ef61e8c148556185865582a44c3452911558631a8652aabf1af428b45998c4647cc15c822b0b3220fa412c58d104945de3629176aabb1d3c3e2555b82a2446aa7cc22b057253e2aacc163036206322f6d0370bd9555e11b83808ccb190c2d845ed8bda19941ab555582d6058c4f75553a0de0c5234ec6b90d3a0d34371436d86e20db41738380aaa343dca19554f87f61cd252fca5d0b72297aaa6d50d1549552e20a87f6aa9318fc3fb54a3845a0b2c40994a32975551e02780510b690a4616186352a560a440c983ae86930d2496cc1c325b251d2a75c62f29d501fe03f81fa94d71af42b19250944729ac15c8a22aa8b293415c8aa4aa87058492d5541871648a286cd0d9094954fe0d88165031554f631785bf0d521692a9dc2c329f954e61cd91fea64f47cc87c93268237040c08d55378b7e1aa4366553582c2538aa99c38b290d538e17694e2aa6316fca26552f87064bb27fac3831fe954b624d9452a4b31a7492c552b870a08bc1ad55298b1a18e43fb5507845e0e14a8355278a9254962f7835aaa4718cca8c552183f20cdaa8fc6c303f20ceaa59c78b29663fdaa8ec31f0561546e33182fea63701f403d85e08b331ddc12942fd8c3207442e3931b0b32198c17e55198936193a3fad3170fea193a918c6350efa1fbc40892310e050a3e3be87ef051e1944918c1e32461075e17481d68b67190435d85b2aa2f191ca74551582d61e5a97fc73525fd1f561e887d5108d544e35d95118aca1c920ebc23503ad17e62fc860d04f553a620f94e8aa1f00f401c8272aa1b19241cf8ff4aa0f058ca8394fcaa17058c0b589ecaa1310ac32955078f3a406c1ad5505895e540e20f845aaa030dcc80a54ffa742417aa7ec38b29f706c41d754f9814e189412954f780f601d416a504183624102a7ace691b4a060479254f38c4a1fdaa78c1871e49383e75681971c1d53be11b82e706e60dba8ffc37323fd53b620c854aa21718cc88554eb8b7e1942a74c4af0925539e5f28bcf0b762f6aa72c5c717bd538e1cd83710c0643ba220c44108a2183aa70d26f29994c6e309931aa9bf06c44fc54dd882e1522a6dc093016d53669e2809104f5511607a80bc9dcf17cc30084549c8351141b74d679dce39040c18d66a9af18d4328501587324052864c0252191532603187cb0949361603c807d0371359e720817d1d9915062a08d85030606146b34e419c8205e47254ee79e2e39740ba8ee6a97f5324a5f8a64a9ab01441ed802ca9a7085c0fd54d182a604d2a67c5d9299b03e40dc530583f24c12a65c22305bd532616582b9158549063619240a63316ec98c54c78b7e2f32a62c09f0122116aa61c2792812495aa60c0fd05bd52fe1618a1ea673029c99c48d5855a235415a54bd804a0332179c2f3291e0dc2a5dc61904a552e631c83d10faa169aa5bc0ef05bd44361c7910ca02f105c2f887f7215e1f9c80b51d5a16e12f48ea8848a96b024405d46558b8e184c89487770fde4c5c12984310ca9072e2e3868f0c264c4c28a82b7109a072c13a54b3844a10142f054b182a204d2a57c1f90d861e2c19b85b706821b32a56c2c32625467e2b1919ea957171ca2654a9a2a220dc81b8fff0d26186c8f2835b0cc617ac85354a78c361a4c2cc54a58c3e0ae412994a382ee0eba953c6a70d1a1e743cd88391ffe4a9c37d544d8c6a51320e4c1f70391075e0eb81c8a09712dc82554a18c26171c89487ef262e10bc327509d8aa6059484e549fa91e4c02989c6310c2614542e39312a93b0ae4a4dc22b22d55266359871ea14719143c581f90b6e428aa41c8370bd6520aa4bc237204152560b591010e2617ac2f486610f2d524e7fb878b292310141ef548f8046009c0b751b9882e153c8dc53398576) (ReplayFast.packedGroup 6 0x5e40c28d7eace359c472a81851add59c60c19670acc7598c42456739ed23e5c1258dbe85df426c85f82eeace3061c6c5566f871a59b61618f84aaaf555c1b554658be65192b35c381202959a60c083b0accb0ae416588bcac8b12f4903562d8c421a342df928d23354d6e346935aabdf3f947ed84631c61567620a932ea1071aa484155478c7657baa76c6410d76551a8d7c699235d36a68be8f509b3f1854346964527bd19ee161867b2ac1364e6c98da9063e367a8fdc699269942b60538b6aa08b0d14a404be58c5642b25ecc6bf23012efe20d854a972313e47644b2f874e3eb255fc60d0bf65672385c6290e15099605382651025298617681f924b6490482283371407054493f472f94061cbc5f28bab177e427439591fa8e5f2eac5df872f292a2cba397c55b140658b45d58ffd14c20e3c397885129d91cbe3d1876305da2eac1c781b129da06940d383af075a213409480bf056e0ae41a08803157e547c1cc916d17b2075419c862d0c961ab40f186c50e5e2e428fdcbab109e0e3ca764be7882e47ea5d5cbe72cca2cbc1cd8baaaccb2f9c5df83870d7e2eac1cf8abf23022e44b32875eaccf08bcab148458c7a2112ad6c6af2b59597e15c8f84a4a3153c8cd5019872a058c80c4bab8e1a1afc92887e70f7a597c5d59511172220cc38f87e1157e18b45ec8bbf07a2030c20c846aacbf1afc38685632cbd59960d88a02acc74334b284da38302368ab30c1931c3953b6880871321ce43ec31e86af17b22e4455f90fd175547e641b910523f149469288b2f29da05ac5df565f8e422f9aa76cbe729da1c82928cbe72a224944b2f816129da2afc5c8838b018646d470e565fa9c653b4b16d62d177d4946928954329db158ca888bab177e2e4425e94ecacbb195c853565b8d5e429aac1c64103ee4a8aa92c3890d5e12f40b3854b2b5a5492914c58b2b0544ee117922922764012b19c0ef05b9411e35f871c8bdb1bbc37d883f106e17b4b19503d82d6411c81e477f8efe0d722eec58f0bb94ace1c48845908a596c32e92b2acb7429c32b8844acb31f840fd56578c2a1beab2ac72b109e1fac857838909511d6620b8758a6873abc0cb8e129ff31a7c9a147598aa2151c3ac8ff8aca712f435791f0aca310642a355678586559c421564f8aaa188491d564d812200b2904d2090a8d568e1ca90a6a907199c330865b0bc70e242f195a329061beab17c6a3007a00ec18a467b8cf60eba828c23706e64142821c6ef2085566e25e816b0a9542f640990bd22a154668fa962ea4bf162c0e98815048d410e0b584192c661e4c3f3904324bd43762b2950ca087199c2a5475f82d61064821875f219a406c2a5866721b943e68f990f92241091e319951883a71bbcacd41bf840e091c0df81d2ac973e242ca8f5cac931e2c4d5548d8d4e5232b23c3cd0b76209aa46d48d2695591631886a7107e20f441b87ef0fda3ffc32886cd07461452a8cc5c72a31590e10494a6ac833f942be8f4ea48b2a4c54e9245157558fe0f184f2ac7b18ac22a563b8d4e565c94f934aac731abc4ef509fa13e4402b1bc171258608dc13c563581ea4b0a254d1010e2617ac2545633845e5522b18c84d24cd4796357903e8cc7058c8f6866323c958be2eb8ff2ac5b0594501562b8c624402b14c4bd26a51f5635887d4965b2cb48cd5627a8d2573e07e84b8aa4316e4ae754b3a9665482397c72f175554aea9590bd27bd5896202821f0bc15486339866b2a41588e1f99122ac43012402382eeac3f43e4a40535b8d5218542df935aa6931854a9e93490e0151f6a3e881aabeb1064afa504187164102b0ec83f0fde51325e9c5bf0b722f4ab0dc5392c331a6c3705617833638b2b0ac6470919584e31891168477100c1f141f583ea08ec15656118586442a94ad2952219583e35b86e2ac1b0d141c790012459582e33086ccac1303e416f55a1a5024b3a596d0b52ac12c8631882cb26412c2e1c790fa93572c8458595a1165a580c4d556078ac2501ab02c4f91e01580e0b285532c0305c47854b0bab422cb42a68559164226ac58581650c42105c9968546a827103ca0955ff82e257f60b28f0eabf738c40cb8ec8ab434dcc2ad8b0b2b4226aaafcc55123a9568659081710aa25682afbc3450d221b32afac63b23a957ce165910aabe31ae437155ef8d4e1c3aaf6c2c3075d05ce261817282db008c0b655eb871e26caaf4c26728b9579e0239118abcb102401f804b01de2b2a7fec3771ff9578e0aa90629f470e9c7d1411f828a040c08f55e1804201d409355df897a4452aeec3f507f210e291bc551246d576e27c854b0bd2168aaecc4eb098a0f2aaebc101277553c62f386faa92b0e54a4a42f3830253c2120c24105e552b61c694ac8b4f1584ad442ef8d5a169a0e4c2ef039148be30f922e90031a6c400450f827e143aaeac0770bc13ff63148ffcaba705049dd4e4f9c9e3d1c72981871b11443e2b1910e8b631aec2d846a18d4246baae8c07d2ba10a5e14b82d4aba301d425c55cf8c5e193aae6c22f06ad442e30b910aab93572452655cb92e2498c4cf55c9a4c62b7aae3d11f0e0157161db83caab871d3c96755c18c62193aadac6a309d213b41e495b4ab7f14dc1e555bd838a4e12aa5c6212a9556ee300845cab731a8438455b7a62e4d2c1e0852309d14d2e347934aab6b)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc6454069817e00fc2c78497063201a403584072d0e45cc08285f50c0a116c337870516ea32046418c8908c62ce2034c6050bea16441e5845b0afa163c24b83190d06010c05f803f0cde13b4186806903fa45cc0828b75190e2fcc6408c5707de00c406b93fb827e4e5627c832a96eb2dd40bf819d17e12dd60ce8c68861b1a0c33784ed0bea18142c883cb08b603ec698858f092e0c6401f907d16ea02041868d4702fe2ffc18490c2861b010c6438bf31902315c1f7803101ae04fc27c8c7d06120c3463d8c751a8308241954d31807e1a0c2c8807d00f6019c03a815d1a620f2a24bc6050bfa02fc6a084910aea125a6a0c6050bea16441ff83cb095e116a466c0bf1a3e17f4302858f16e623345ebc3192122158424948cd920223342b7857317ad34c6ada8b7497af03cc9ca4b758d0619bc1e484ed02aa4fec0934b3996ea2cfc2a98b3896eb15442aa8b86919b347c5b980f3191634946988d092d1a3144019817d1a82135c2278cf91a7602f46a5814504da099c6618ce7040e19344664b738b22101c5eb4901817e347c2fe86050b1e2404a6f96cf16ea0244a13849306325b4433b8b752d961a0c2c78d1f0bfa181405f8091284e124c18c8521243e50fc9c98b7311a65b4e0ae904e96e717f430280bf09262dcc5bd85531a812dd668f86050d0617d42c8866f16ea5a1c1e584ed0afa116a5bac0bf1a3e17f4302858f26f2124c18c8b752da334c42318d2496eb347c26b858f06321a0c33b851716ee234c5ba45ad8d26186c2d64b759a3e135c2a696a316e92dde0a7927e96eb163c5ba8b7716f6186c3498701107e44a42cb85b70b7216ec8b8872ead9f537c654521f8b220244227921f28395b2e026810d2c9959fe2b884eca9bf240465793db8d0619bc2b993daa99719dc33782232cfe444403394cca7b715bc2764cf98d061644337840b29bd240605f8d1f007e19dc2fe86050bea164433784df020e139467c93db194a329c651890121761e34a628bf5079610cc20583ff193a32b42488ca1012a118c64d86e30d922cf2480cca3194a02fc2fe8605009a0144b658c590922240465053db89ca18142fa859102aa424c1e5904f08b5424e0aa8ce499f3137c021858f0b22101c1e5842908925b3c18c96d11a76302c6548d250062021406b815507de34248318095061a33e4661814b04121cd403187410fbe4f6c0568ce7048a14aca659092ada315d465756cf8b22101c25783caad9b4714b0d56cb8cee1a0c02680510a395b2613b838097135adc5c456c7820a42eab54c04b2d5159362c9859100725932b62c21505321c9ab61c29d23955b06079905eacf703b482f46db844a1b6cb3d56bf808e081439943138d0a19bcb40831315ed5af613382d68d2f1a5c34a8a5aad7740a48734bdd8bfa181c5ee9696ad730864b3d56b78b7616e439756b5832e305a60ccc192d6706440c98c14ad63194485ad0b52cad5abeb1788d8ad5b01ec0dc56ab81da4e1a60ccc59033a3062b54c03b0b26164404b81070059532eb4a94caad4f06045fb56a58a7245c2b51c5f50e515a66b4c8ca0ad43118418c47c98f920ff41fd8d2c8f931f2469e569f87e20fbc69e53798b224de2b4ecd330b423352b4ccc970b4232b2b47c22129814e3e8de8559271d451e8a39689830205dc61b567f84461772ae3c5932cfd51be2c7822528dd537e9ae83ca9a032ffc68084311a05531e0ed830704f14e6e0ad94cca6ff1aa48e15331843207ea95bccad18de064464747aba45e1eac41e9022a28f451c61c50e9829e5332672c079037131c6104820d19692f8633b866f0dc12f5e22483ca979b1a0c33784f095eb163c2c8850907c52bbe2ac83ca927743a48a849378cee1a142c785930672208c95b45a58d6216922d6d5c70b2d143e2c7968f0b5a175c36a91c50db608941a683e9080a102c341866f09de016409380ff1a7e34a463884f90a1d16b6b478af50b5a19dc337893712761b724a3c0eb010124ee4a38d50926f0d3436383410bea1ca429c8937127614e42fa87291a3a0d3430382b7058609d413b8ab50bfa1a0c337837d2d12496a49dcaef17ae4b5442187a329be0ec249bcaef17ae4b5442187a3107e1fbc34a858f179a18bc49d893714ba4cc416594510b860fec1d880e707024e6c39b8d0495eb531c2d64a5f99ca35124a3cbe11a3a331c1a686050bea163c2c885b90b2a251c4a28af51a3e074420484d70796297c876937f0166116ab47d6992d1d5a6e6638cfd05f23152b4cc58f0bae19dcb0d569784321c9ab4ac58f2d2701e403b85daa663163c52e933117995a462578318ad1f16b433b866f0dbe531eac78be18b1e2f8252fc58f14bd2f86a6385c70b722f82a63c58f298e2f52675c64d19d55a360799386ad1719dc342829d05320cdab40c59304c259fe10d81daa26f32b489b8c9897bb0cb415845adacfe16b457d8bd10b1e2f741a696808b5b0bdcb3f8dfd2d16281c0d88caf0b5a417ab45cbd114ca07446635689a0c245b49ae9408acff19dc2c7967f2c36175ab3fcbd10b1e2f7433b866f2cfd5a1e341866f2d0b1024276568380164bcab40c72f0b76563a9e0c10d278159fe36f872f0b763542208c4110bb559f6362839b2ced59ee20785dca37f130c296869f237d59e629a9222acef158c3905675acea3b740bf8d8aaceb) (ReplayFast.packedGroup 6 0x137c2c7846106321a0c33b851d080e12642fe85f50cde15d4469939912025a9438e850f0c7627644f089dd13be186c3fa40c58b1e118418c86770d0616446508463194632a4203937916e60f2c5fa84290062035ca1987410fb6031426f8ca507de125c62c851d09f245fc09f89db03fa14a42e286c70bba32b224bc76b17ea035c0188043017e125c656886917ba326464b8289040207ac2cb81bd19360c2c64a40c58d0619bcb3f406b80d2347c03580c51942155c2c883ff0796163c848831900a202fc2fe86050d0619bc249937b0a2231644bc935d0f1a23346394979885218142fa8bf508b650cc27287412b8630e22abc5910aae3282062cd1f0bea163c2c880c5080e4de45b983cb12f2541448089cd13965a94b5b8d2692f316442abc407079614862c79690818b02fc68f85fd0c0a163c5eb86050bfa02fc2488d1f018a148468f840b0b1e176a290c0bf0bfa181c111821919ba3344157828912f1031605f85fd0c0a03142488d270b1e155a062c5fd0c0a163c5eb406b80d202fc68f85fd0c0a163c1e6806b0a42031459c84911a66155e4e6855713952ce6341866f26f2157c460c15510db03ec0dc474996ee19dc34184df0aea145a2afc57d09d905a609c95d6818b0f3420580c501ae036c0b48b7310d22fea062c59108160f2c21483cd018a1d04a19890102d3164420583cb017e17f43028491180a113c698886d27c6088c10c816919c20a2466a40c588160f3405f855f118203140428b38818b02fc1e688c10abe164420583cb085203143a4873f01562ce60b489018cee163c337857d0bae471437041698b22102c1e585fd0c0a181c2488c05089e21b4698897902d24f8a460c40b007e532a2afc40b007e09fcb4b855f19aa0a24a658ce08abf09fcb4b840b16e621a42af803117f20a245fd48698b1e44922afc55f04fe5a5c205804319921dbc665820d0b2e15f466b476f8b1e47122afc74f0512157a2cbc3ef28bd157e20586770b1e19bc2ed85d7238a449410f8cdb196a516461f84df0dc114862c785911946101c9bc8b7307962fd42148031010a035c05587410e7a1d1c062827f0a425a5c64b8289224a3262290c74f008632b41f88497194a137c61c92cf18b2148464d814304221cd2290c325192e0a341908c9e892f0fc43b580430d0619bc291946109da326c1858c95041645fc62c8321064a327ca118c9680d70f3403480bf0bfa181424c849100d6125c68f8ca709ae0f342c889cb0b2e14842db840b0abe16b44e94597994a0f3433b868318b2147427c89c68a43163c4e689cb0cee19bc65696990b76274419286e2892f01ac30283cd0bfa02fc24c849100d2347c24b8d4701e619dc2fe868309ae13942278cf9017a4e4c4e9856f0a2e1c748b889c9138e143cb2289d0892f347c034806b0c0a0f342fe80bf0932124424b852109ae15bc33b86830a2e2ddc46989c68a4318142fa859108b634c467283ca892f18141e685fd017e12642488d1f10da00fc2fa91730a42125c22d85bc892f347c1e686050bfa02fc24c849110da00fc8b98521092e03fc06e804309ae165c2b78d3a8b2f15bc4b089cb0b2631449f781fd039a076c6614521879a19dc34184df020a14744e384e51a7213e463444978c0a17f424889cb2726274c349861b0b1e2734380883f2252155c2cb406b879a0fb40348d1f00d6148424b45bd8d0616443379685079514862a68605079a17f405f84990922347c2fa858f0b22272c4e6852108b60f2c4da840b086630342abc5b9139d148668f854d0c0a0f342fe80bf093212441f680dd008603cc29089c90b7a34c443683c927c607f421488690b1e27344e586830cde12943e287350aae30dc27681430a7231ec4e8946f0b76323a2abc4df0aae321a2dec9b5017a153c9c989d28aaf10a41e484a527c61f140fe873522fe052c62b8c7b00b20c2463e45218c0a0f342fe80bf092221b42a686830cde50fcb65878d2726274c27689cb0d26163c4e686770d06148c9ed8521138e1ac429c89d12182273a24bc6050bfa02fc24c849101ba010c2c78c73092e5b2c62c89cb139a21b43c6964d187203fc09c855708124eec0fe85bd0bb632b22abc54d1181125e06e8bf5010a10cc86c80aa82d30864157406b8c0a0f342fe80bf093212440358433085202342c883cb00fa01e44e99393017a06e45fa408d8a9e2722035c3cd07da068406e808d094a1f043a380c504fe1f0c0ce876f0f8a1f6c3a781610c0a17f405f84990922181c342806b02d20dbc6848c6119fe34141d094630ac6501c62141698a9a18142fa816908b626d20b4c54d02d203cc69881b882d302fc60c8ca528c630e402c9407061213d464d814b0a4d01ae2a686050bea164426f84090796116c2ab81692da6306464f8c39023a0c840a18c9a80d302fc68f85fd0c0a163c480806918e601ac5b98ca3092e329c0be8c9d187223342488ca108c632a40d0816302ca306458a8b7f17020164a0383750ac6143c3fc8b86919b02fc2fe86050b1e0c6484884930a22306224bcb73194603742c884d709ca113c6528cf918720f2c0a28cad006601e41ff8c9d017a3284136826708c63c4c89b905280d731cc5fa914702fe139465340699202347c466806909ca01aa186cd5119d634d2035cd1f00d201ac2b78c5102f6302a035cd1f00d2)) (q (ReplayFast.packedGroup 6 0x349bc80c519ea01a406f80310cee19bc3718aef0f924e2415740c580d22bbc68f800d26f21f240ef80c509ca3132062c06901be00c468f85910d92031427287370092311a0efc06901be00c433b866f0dc62bbc68f800d26f21f240c081ed03be1b24157c8850e6d077e0ef8d2283db164406241df842201a40c080df0062164c02493fd0e661d043a692f30242516400582f71982077c05440959a3e1394006c00d0d0619bc276806903da00c406f818502ee34e46448d0702925aa404a8c2b19ee010c1578d4507fa1b241088736855f01a400681850d0619bc68f8979080e13b40bb8c891a0e02540d588691c5507b600686830cde347c4bc840709da1dbc0348c07181205240bc8bf317fe5aa404a8bed17fa010c06c81ed10d20ea45fd41ed97fa301c33b858f0cde303437183fd0d92084439b80c792825adc497400d8d0619bc68f8979080e13b42c883cb0ede01a401f86770d0a163c2c98311055e031c25b859712fe037c00681ed104608548398081029a0ce20f6d17919d1003668f803f12f2101c2c883cb062207b406380691a7e05243b7858f0b2e25fc018859b0a521c9c006835f21ed166e034876f12f2164468f8407079634fc188803f018e165c4bf803103da05245ba8af10b361cd43a0800c818f0c44341866f12f213b4026801f00ce430c579830b018d003618880691a7e05242c88d1f12f2101c1e584290ede00fc2c7859712fe0034055909101064e2c09990ba83db1a0c33784ed0b2607f465993a50616077449b804d01fa56d2006c031015650cc0068c2f183a07b4611459b862201a469f81490b22347c4bc8407079610a4341866f09da1dbc01f8593009603c42cb897f01be1cc40fe8cb32b6a07722cbc6770cde21e2157c31100d234fc0a485911a3e25e420383cb08521a0c33784ed0ede00fc33b858f01ca165c157804b01e214a45ba859b15e21cc44bf8879a1da1b8a398d6a900621cd439887410156020c006808725f631da2cdc3110b1e347c4bc82af0a522dd4341866f080e13b4b54859700d2039469f81490b220f2c214876f007e21fc4bf859b009221e443d88850b76349a2cdc0311e421cd4122824b0e8241bca0a8c74855f1a0c3378d1f12f2101c27683110b2e01a40728d3f029216441e584290ede00fc157872710fe25fc1af859a92ff45e4606487f8cee19bc371835116c51cf62fa95048e4f163c021887910f630bc2dc887e8b3700c439a8f210e820914125943320de306a2cbc20f040e0834662830b19f50d7e68f858f16ea0ff418c84731a950abe03480e5056e0c4469f81490b22347c4bc8407079610a43b793a527520abc018835f19b230741fe955086bf01a43b789790b22347c20383cb1a7e0c44157803127520adc9d280e5029210a41af8c2f07fa5afc79087310e7e0ae439d80ab001a07aa1afc0310b1e50cc14487410e7a1cd43a38b752d424af2157c6070bfa0adc157858f181a2fb45fc828912fe26042dc8982862301a469f8d1f12f2101c3b785fd0c0e21a45bf8b8106220abc1af8bf917da2fec14483dd032605c45f9435fa752347c20388690b220f2c214858f00620d7c6648c1f28661d043938cdb0406165c66e8ce708e60c62188cb81080e21a4341866f09da16441e5803f0cee181c34285f50b1e012c07885292d521c9c19d8059280e56d428b821f291609dc188925b0e0a0dfa1afc0691a3e0d7c39383a919950d7e30385fd1a3e101c43482af0b6e16441e5842900d208045eb943305121d044bf8975266e1dac0f58193037a07040e1819b06be562c2cd4bd79a3e01a439383a918412e06b5c872717c12d8e2fe86070b1e164c10b81fb20ca0c7c07e91e892f325e4034492997ee0c2c5fe485990b232240ba8c4e90b305e40c18c3690ab34bc0c18c4a8b9701042e585bb0b8a215403145cb8082163c49488590b96018a59cc04d2d8d2b6e1fc84a515b6149a4bcc1ab0b111dbe68f806903562dcc2c4472788161dba063c06901b2163c68f8407271642445ba8b6318c62dcc4bc80c7181a301c5f88c0317ee13e4105832a818f347c5b9897900d203642c88407079610a401f85fd0b2650cc3a0873503fa32cc393804f005a020407e80c7032e31c418f8c5e95e7163c68f8407271642445ba8c630b220f2c21486830cde13b45b98069007e164c185897915e6012c07896a9005a41cc04181fd04422ce45bfc0e501be2fea59ccb6316712dd6b4f8d2307fa349a5b1c1490276319a59cc7330e7e02ac5f8819117e52bce4bc8c63185e30a460d8bed182a308c1fe81490416037c9ca4af18092011c6684aef82922b9e0a38cf492f300d40188bf68e4f07f43938cb2928f039c9df4901806600d461d48d39a7a4f0c69348cd8b1e2d845b185c716b5125e2c78ae7092e5adc2e38af08feb13941894749889e50222abc04b007e18142fa85910812135c0af83cb128e116a034c069195e347c2ab85dd8ade35322afc59108162bba2abcc311a624c0a294c4770631125e2c78af315cd03161ff8aee80d7163c2eb40699a3e01a403580c51a3e125c294858f08c20c642ab86770b1e5b34b5245298b1e118418c840b0a5245e433b915a8aaf175c8bc85299a66118c69344979a3e125c34193790cde157a24bcd1f16e6163c2308319017e00fc24b804d020a1d248b944979a3e) (ReplayFast.packedGroup 6 0x135c26f85bd0c0a016c22d800d08520254a1980031a3e163c0638529018a3202063cc2326f630b2062c58f0a52519c69240af9a3e000c20485f509ae137c2de860500b6116c434800d085201a460680952866323c61794671a95002e0248069028200cc2fa8d1f0006135c26f85bd0c0a016c22d80fd001a10a4204803f07e202bc0b4873327761d34005812101560bdc5f88af7009a2fdc565945917f902be2fa8d1f0006135c26f85bd0c0a016c22d80fd081200fc108820b040a02bc5fe940f17f102be68f80030812135c26f85bd10d200342148069286602bc12295c719665b1460d409581be4bbc94083d480b7343caf480f50b264a6c68f8b730006137c2048069007e1a0c342809501ce251c6258cbf1906012c04796c52bca4bbc85d8cd519e61d4c08b82f902a60204111805b1a65025668795e91a3e000c26f8069012a30dc15785932536347c00184df012a30ec5b98c4b1a1e57a448084d70b7a10a42048069007e1a0c342804b011e5b14af290bb187a310408b804703fe051c57a8c4707da4bfa04ac0f51a3e000c04a808f2bca5a2c06540959a1e57a407a85932536347c5b98003081201a401f809515960314063819318ae164c94d8d1f0006137c07a803f08122b2c68795e9271a2dcc64186850cde0c542fe86050b1e054c57a80810922088c10a8c771902323c2318ad4818f01a40a08d1f000610246108c17184e306c60a820915ea308c02483ed06bd0316034812901890256034804d012a0316b5996b4812b01a460a819318ad003668f800309ae137c0349059001a57a46218d1f0006135c03481831a0d003668f800309ae137c42c80688007347c006855f000607f40628d1f001a01a42fe86070bea163c2c980c7041602542278311063e07ec19285971bfa076c94d830729850c462c993a5253632ca04ac003018e08140628069062201a404a8003018e082c06281fd041e166c2e5832507a5172e9d696812d4e30ea2cdc6070bea164c65a94c71bf90f4e18f806907a6165e65d819918b50f4e68e917886230c449d28c5d032231dc0cb8199183a077c6674311864a4e941928cb32d023332063c003018a031c6fe83071a19077e07796c2818f01a4659831f064a34640cc8c6e8007347c00684e50006313403493bd018a077c0f68d1f001a4de469680e70f920d7c64380c7243e301a063c00300d2347c00693790f924ef46268d2d01ce03140ef81ed06be321c01f92f718ce01349e083211852066c68a40638e661cfc1ea4003818a347c00693790f92077c0f680c700d205241a08591000610a41e584e500fa018c1e98311065613d42cb93a324fe30dc0ca83211889165e0f6814906820c4439b832b00fa0d7c27a85970b36060460184f924fe2fc22cdc6c722f1165e3638bf32d1245e21e9c00d1a3e4de43e480c503be1644001842909ca018c1e5807d00f207b40348149243e502405b802107a600cc1af832b190213d427c813518ad0f4e61b82af8326304a031cd1f26f201a44a394092761000e68f800d26f201a4157800d1a3e4de43e480c5018e077c00181ed00d205241a083d30b2e0c44607873300c61cfc3e583d50b361394623459ba6f213942308c4b186e12b4231864d182646b461f45979a3e4de4272844f1896311c231940918250f4e0068d1f26f21f2406280c703be07b4034814900661ccc031873f0e9a1f2c2cb8c0f089e0cac39b83d30d8e12b42df88cc8b2f01a40c083d7ad0602aa1eac17728290c460198035006224a45f741ed95e20c94631400380d2052468f9379007e07b418883d3094a1f143e5874f0fb614ac2e5800309ca311c01992ef00c632040218c632782308a001c7a527fa000c1ea85bb0ab223b21e9c4f500d2052468f93791a42012427c8c6502a249fc641835f09ca312a1afc17506bd0c4668f937900d20abe06a89472762023ca0e41ed8292149c3eb87ad03da039c07289471a4233841eb96c52d3907b629387dd15b60f4c69041df9a3e07b400640c780d2052468f800d26f2163c2c88d3301ce031c18c83ff212211841e584f508522b6a063c0690292347c0069379018e303469980e70f92349c02480310e661d3406284e50656314c27a88d325e6054407f8134818f349c02480691a3e00349bc8d3301ce05243e484e518a600cc15740c59a3e00349bc87c900d2164457781df018a031c69e8d33181a039c272844f18a60f2c01983ff1a4e0124157c32b0e66234c3a696cb25de323a063cd1f001a077c062806915de4de43e4859109ca031c67a8cf317fa3104073844f00660f2c1ff8cef00920cac39984f90e9a317c97796cb18f5031e68f800d26f2139406381df018a01a457787c906220aba1afc10327750abe0068d1f09ca4de403482af01ce251c2ac94091809031e33b866f0dc6163c0198c4d0d92031a188cd1f001a077c06286770cde1b8c2c7804306221b2449996b712850c46603874918510abe00680691a3e1ccc031874d0fbe50b46268c0725de487c64341df83be083c108820b19b61fd465b41df99f608341048ce90fea3312062c06901be00c433b866f0dc62bbc68f800d26f21f242c78593018a34f467d81df09ca0abc62983a5203e0d1468c812110461d44af38cd883bf01a468f818109ca314a062c00d00d2347c06281df0302139462041df9a3e))) (q (q (ReplayFast.packedGroup 6 0x169c2b0866b11e2591c28b4529808a46c2290c039007e37047e884311fcd125e92d82ed21fa07e436184f2854324642e38916817320cc24b80b911fe253c4a9807100e61784290803b007200fc2ac84eb08ae15c47f940b99066125c4a9893900e201cc2f0894f0a4200e401e82a10a5222940e880b91b1d14a6419894f00e2125c03985290bc2254c29082a10f162514317855f12721a3c30b8039007a08cc3148277056e0d143c342a180e2125c03985e10abe20cc4a989390d1e253c2908557105643344198923082e0a842a8888a8abf20cc24b89530d521e2c4a245299066248c2948833129e125c4a989570d1a148420b854f24a220f441b87ed220a155c33085428aaf2364351803b007e1b2c3668523068213bc34396ae8a5320cc24b895312ae1a3403880731246105c2a79251106e441449c85e10a861e2c33091c312891486037806d00e201cc2e3893c854320cc2a3816124b60a8447144d78e5621049414497906600fc01d87af122a452c2a685590ab6248c47f89570c42461439588412476453a244c61b0c2a24aa23bc16b0d1a111e31091b887af067474b43d58ad61c7218bc03b007e1a8cb1783078d0e13c2177c03b007e0b56335867909e10b467688ded1d1d0a860b3888a853f359472681771c8509be1bf805283e7162c3f4877122d502e6053888a815b00ec01f80998a5a13aa03fc16f24b5014e35182e5062d010602380431d763a846ed807f0082014c6b980b903e641bc0568e9d1d8e09bc752824b113e225404c85951d7a111c75c426f81de0b520f9c0431bb63aec0f98ebd01e20f5a0f9c0b900a635cc0238ea11d7641bc0568e9d1d8e026449688f50b2a1224ae28eb88173014c6b9807f008e3a8475d862b015a3b1c05c840109123af404c88f4817301fc31580431bb63aecae28eb901723af407883d481733aec0238ea100fe02b4763862b00a635cc04c843111e9014e020807f0086376c0238ea11d764e9c23b8ebd00a618ac1378e9d015a3b1c04c829f125902b610c84050b56176a029c04327ca376a020c0431bb601046b980eb00a5010602082451d5a010c6ed80471d420a9475982991d4a092c74e9375060e0e8c75440538082091402192ab1bb50106756807f0086376c0208d7301d6023c13882a1017101060238ea103e607e4a8680431bb60a9475982991d4a09fc75d800500a6015c02083a707463a5c75480ed02b60bbc040905d080212247638ebd015a026416842ef808e012442e82ef10b5122620083ff1d7a10c475c42a1808e3a840fc950d00fe012431588a705de226a14fc5951d7208fe1ff95c480ff010c6ed807f01da3a5c0778ea5008e3a8411f831f07523aa211fc0431bb601fc0768e9701de3a941d38eb280ff010c6ed80471d423aec6368c6b047e01fc244902a8133125c3268ea480ff033c01280230132026c838807f07c108fe0218ddb008e3a8475d8c6d18d60a8411f829f0199125e0238ea10086376c227c299042a58ca1ebc40107ab11dc25c43d3a5164b049ee4313871e0e1c54143118de21bd41be42af899e138434441ed83da1a7c4d841ed8d3626bc0f689a90d46262c35383450d16470c8a889ab107a20dc3f68fff0d9a0e5c2db878b12e907b64d489ad0d46262c1a286c713661a2c2e386130d3e26c49ef883f107a1fbc3f6944d2a6e25d44d5839f2965031e7e384631f89031600183c1179902be00183c1272101a6575800280b715ec00183c10d0619bc2be84e8801b0a74065400b881e21a2001c0691a3e000c26f84d700b62dcc82c800b16fe00342de8429015e1d3406292cf17f60abc5f883a706423002057c069001a050468f800300b62dcc0058b7f0622031c2db8033081200fc057815f16c64e940f6873307e234a2188c05b1a3e000c26b84df0a4216f2157c00b00d22fec1d48bfc818f01a400581ab1866000c02d86db1aa1031639f874d07ad016e02d80af80162554034405b8bea002c057805b1a3e000c26b84df0b7a181422d8069001a050401984290b1e031c18982af07f6031429681832122297c0f68f90855f003468f800309ae01a46a282af030601241f683108627002c0018d1f0bfa181c2c7859303fa4e942ab951d03f50c46034800d02820d7c0b48c8f2d9631ba062c0c522f10abe0018d2726f6352a063c0c5000602bc68f84d709be01a442a91791a65031629c8002815f347c0018069081206ac9be405b801601a407380e519c1003668f800309be3152005cd1f0006135c26f85bd081200fc30285f500b6116c07e88690016314c0578c47001a08441028c41281e30f2006c0690016347c00184df018a31040a3805b17de037c01884090bea135c2de860508b621a462980fd001a10a49fe8741074a50cc1ea8c4518265b0c61b40c580d2016c68f800309be002c5f780df006210242fa84d70b7a181422d886918a603f40068429007e57945658c13009a01040289433186a311c3a0813b25ad002e68f80030812137c02d886900d21a14337800b01be03646068bed2bca0c4c18a8bfd17ee0be429c84968017003400587410e9e01a40a0812105ee2bdc68f800309be14ec29c911b2d3502be68f80030bea135c26f85bd0c0a016c290845a8017347c00184d709be16f402d858f015e002c0628c030e7a0c62062c0af001601a468f80030bea) (ReplayFast.packedGroup 6 0x1c416e803d007e184c42687ef2c96208221dc6a70452237c21d88ce805f10f405c806d007a01c401782dd1eb900be017894b058608a221ec02f129608a4161802f129608a405c806d007600f401f8071087a0b741c68e612272235c17c83ab0f4224d43f786132c96157a21ec02f12a200bc4a58229295a24d221dc2e325690de617186a7256908a611480b9005e230c45c88bd059222341bc837511560e24b329313227222fa1bcc05304510b2605c806d00e20de416e950e845302e445e80b9115200bc46188b90dd601bc0368039007a01c403986310c261b6c45a82c903a22234314886104520ddc16e843a845302e4036807300e201bc4308629116a22e42c59347276622b41148237202e22aa164c0b900da01c416e80b9005e230c45a86db0c6201bc0368039007a01c403982c9111a18a48638861087709dc455822926790b2601e82cb1eb90b1e309803b007e19442ca8e5884df18ac30a8039007a00fc13985f9056e117422c854d0932513cacf41b7817201b401c803d00e218ac11b82dd04ed02b61c98668805f00ec01c802f003600f401f807100e609bc05684fd058e13ac8a581b708ae178424c84af0ae259041ef8ff31ed236fc73d8fcf02823f6c10580df07d506de01d803f058e13ac291826f229606dc47b963b11dd0b1e05684fd04de06dc318855910ce23ac47486af211d02b6137869b015a156426c88f70aae23ba056c69b0d1606dc0569657036e20dc7ff9597036e18c485b891084df06dc13782c70d16567c928843a858f09bc0db86150c620b1c2c982c92b3e10ee2aa887285931a34393891a858f13f4484854f0dfd09be13782c704de105c2de88371ffe20fc3f781b70c2a18c437580b900de01b4038807310c221dc44192290b8e14541418650858f20dc7ff80b9116a55cc48d426f906e3ffc05c803b007e1ebc373914b0976153413788b512121abc1cb426f906e44148c141b78d921cc40db86f704dd06de173962f0682165c05c802f0b32214c44688b910be1b6c1c7915110861e8c41f87b50aaa029c34986212ad624ec1d685e90c760b2416381b70876588c21e459985ce58bc1a085970e66224c43b9003014e195c2cc4733871a18f4173962f06821bd42cb86210d261fe449d91ed05721abc44c935f111d1cc601d803d0d921a8c398837320651cc636485970c4202e439888ab11ba18f41c6869323da1a9c89c88e08e63165c31080b9227e19a445c885f2952059c45a46db817200ec01f86a70d5e22fc3d788b08b2f165c364c03b007e233c495861b0db61b2435386af0e5e1ebc48746db81720e3445e46c98d2a02e445e863d23d919a611788448b2f165c05c806d00e223cc44e82dd007a24ac3498489017222f4828915711bd165e05c8669117a24ac349915311be0b9cb1782b9071a165a334c0b9117a233c115902305721de449545d3ac42174a2cbc3411275157e3188650854308f41cc930484673e242188d9c81730a8405c803b007e19a43d7823312261abc2af88491072165c11989348abf02e42af870e84671b6c01f82a100761ebc364892b0c2a08cc393d1550dfd1b6e36482a1007e00ec3d7861b0b2e08ce05c883f106e1fbc7ff909b0db61c9c31895912c56223c1c1823321451c9e00d94930172243c357871307060e2424b88de8db71c9c05c46c9854200fc01d87af01721b2436d909b0e4f2434ac8893e8db70a8489c86da8d930a8489c80b90f1616dc36486db909220e4811915111951b2636487ab119e564446446c99256564448546698542172e2ad914a82d301140b44597854202e401d803f0f5e452c2a685590ab6480c48e891311f6105c8ea855f8c62252a290c6310c2a4d3a27ec03b007e130c29684ee854313f42cb855f017201c403982a10bc214842cd90d70a9e59142e54521807200fc2908fd11b8210d47f8856d1fe5172e2e585bb0b8e24fc48792391209172e4958903121616fc2d38926854313f42cb80b9054224646cf891c8b3724d42e3894a89fb13f401d803f0ab613ac29185970172166c48b891911223ff4a46838911b5166e01d803f0ab613ac291807100e617848df85970abe02e420b86691256242c318859a89fb00ec01f855b09d6148c34f84f1097601c403985e1237e02e42cb86a70abe01b401c82450c4a0b7c2e584170cd2215c495890b0c62565c16591d5109a212c2a887ef0fa21c0c32984fd0b9a173c21984a102d2358a334c0b90d4e1a3c334878b127e16ec99f909a8cd358ec05c45cb8172245cb1d89188b3757e443b45978abe02e401d803f0b2e15342ad891b12a2220c2cd8911098614b4277868b24a216f641b91052139166e35784bd23e21a4c4984597815a24442af80b90e5e246c318841723aa15444414593882e153c8ea455f807600e401e803f00e201cc2af88f70ab2164c498455f8abe23bc01d8039005e006c01f807100e615642758457015a12642b884af0bc224ac1ef8dbf2c823fcc73d8fcf1fb6050406f85cf07d5157e01d8039007a00fc03880730abe15642c9c4eb08ae15c42f0880f1fe5157e347858b01721a9c2ab85230a5a157c414934b11e5157e47480b90dd63ffc3e688eb097a4424389909b0cd204a41c188f105c249022abc68f007600fc275854d0ab623ac47d96450c361c0447490d3107e130c472880309de)) (q (ReplayFast.packedGroup 6 0x244a01cd139003308a405c806d002a00f403885bd0b96033c00c82dd0072230c4a5890711f606dc1618935114607440618df8807300640e988ef0032074c47980b9115a0b0c01c806d00e20b7401e803f2c95074e01c80b900da01c416e803d007e06dc0e9889d111a224c161964a83a700e405c806d00e20b7401e803f03a622e4b32964a83a716f40e982bb0456172c96a883f27ea1df4aa0890283a706dc05c806d00e20b742de8229007a24acb3283811ead00e600c85bd0072074c47981b7113a1dd449541d3807200642de8229018e23ec0db88a30eea24d20dbc0b900da01c416e8229036e1662063d61d25a900e605c80190b9616f411488c3117a22bc45686950c66261444681b706fa09ba00dc5f30e3d006605c806d007200fc038801b00320b7411940198b96006448280b9058622ba00dc5cb0032241405c88af058601b405c807105ba172c0368073085212e47c640198172006c45e849b0c6608a44618621082a01b403985cb085212e433485bd003200f403881f303a620fc3de87ef08ca193c1e685b7018e16c40fd88bb0b423d4a0f9c03f1f91074e31092d2818f02e42ca88b880370a04312822b018e105433485bd0452006c24d894b0dd2408c41f952923ea24fa00dc06d017201c400d82d900e6172c21484b9002a033c2de803903a61c9c12582831ab1074e312822b00da02e4038801b05b218fc20a80730b9610a425c85bd045200ec01e8ce31cb63d6466f82fb201653cc40b883f0ca61bec4a540c780da02e4038801b05b218fc20a80730b9610a425c85bd007e031c0e98283050208ac15c8ce31f0e337ca79883f03e50a0600d8229113a0a0445140c78cd216f4114849b12961a5406341f3807a01b403985cb085212e47ac85bd0076396c17d8ce3045210dc21a81f30e0224d2141c03b007200f46b48d8d1b2e0be414582891b25074e03680b900e2006c16c863f082a01cc2e584290972005406785bd045200ec01c803d007e38846ac8dfb1b8e0a147028469086e092c17d87b9240a228a00dc6690b7a08a4233894b0d2a074c14183830186006c063c563121e465448c401b80da01cc2e58429097219a400a80b9019e00e400d803f25da0f8406384311ab90a0e23381d30452252c31085bd266a237c061801500da02e42e580cf00e20a0c16e801500da02e42e580cf00de00ec01c950f10fa0d8c0dc81b11d210a0e01c803f1c2a10c46ab41d38452119c4a586210b7a1a54374863f00da01cc2e58429097219a400a80b9019e01c40618c25050a466c41f88372a96074c16e88df1c0a0e6c1418e188e4f01b403985cb085212e400a80b9019e00f4393446780da01cc2e584290972126c2334727818637ea233c0b900da01c416e82c31f190a0630b85bd0dd21a5414086fa850b00e401f8e21086a3562140c49b0c2e18fc20a806d00e6172c21484b90cd2005405c80cf0b7a0064038883f106e1ef43f786530c9e16dc1428467184a0f34ac485b1050207ec6ff42858936185c01d803d05160a14144958919a6344c6248cbd063e0be46784669805e19a236dc2bb29351b2634a959e8b9700bc2e58669929e08a44ab80b9118a16f416192d510861e8ca7e888a8b97172c33486c90bf202e416188be8d9316f436386690b9601bc03882c3068a0d4c05c806f00da01c403981b910be06c42f08f15117119a62e582b70b7a08a405c894b0bf21cbc3349665068a227436488df036e23cc43e961f20111b262de822912961a5405c88bd007200f499a94850c2218842a68277157e23ca334c0b9071622f230fc6bf2a21172e11485cb017201b403882dd0b7a01bc2b285f906a625441a28f788b97172c2fcc6b32301172e2de80b90c8e172c39788bd068a4cac46f856521dd172e2de869501724b5441e88430fda1e8c2e588bf068a54dc1d588bb0706544a2e5c5bd25aa20dc81b93e12a6616f41a288e10a3f1afc28f45bd919e02e445482c300da01c416e8015019616f446380c31c1116f601788d90aca431401786bf11b116661be950e8b2f1afc1cd912e8aaf02e4b3282c311191176382862906f510f6309925e88770bb419f42ef807600e48a242298b9608a2063c0c71c450b263519328845308a443b80b9117200bc038806f00da01cc49e803912564dcc47787290ab60bbc314918105b2224c48184b90576029c24d8d96845302e4037806d00e201cc11488bf10c21784164937311590b2605c88bd0b8e22d401c85510e52156c3148dbb014e2232114c229005e162c5d586130c6a246c376888326e61ca447b8629082e4ce44504229817201b403882dd04520b0c15c9393113908a62ad802f003601c403985e10592253c43e82290b7624fc2d8925d23ea158c1ef4229807600e46cd82291cbd0b262e38f988453061c7c940538c3e07ca017c0530b9600ba029c02f045210f4353845d109a2124428877720361e8c1c685571256014c21d88df059208bc44e8813294a21f2029c557087a02e4036807105ba00bc114803d218e2274aba8053119d155e21e80b900da01c416e802f045200f4a56855711ba431c449957500a6232a2abc229087a52b41c686a708ba21443d18849203621343bb802f2912232c1648893294621da22ec397045110f6114872f071a10f4b15405386ea014a21ec72f04520b0c49880b900da) (q (ReplayFast.packedGroup 6 0x1fc52d8381255e292c0fc855314aa494c37c407fad46496c34c86f50d72044c4b388a914ba227c03f81b114aa025cb5d82b706061ca23cfc5a314b2285c3cf8a5b1496285c34c88a914ba18f44b396a3268a4d3452184bb216e2124866888b289628d23cfc5a314b2259c4548a5d1496154cb29929314861ab49a2858f14a9168e4548a5d0f3e168c52d485391520e3c52e479f915229741c78853142e0dac1ba8a21068a22a452e86a705da225c3cf879b0fda3ffca5788ba912f52044b3485386d60dd4510834511522974353838d072e21443d183ab0586295a1b5c8a914ba1a9c1768897202a40841b58a1702c218f41c6839710a21e8c45f86a320f6214c5218a4b0a9a565245fc6c712ce28841a28f9b075a4e84830943d1b46399245ec5532ca50ba617481da9177439c52a48b98ab640e245ac8a914ba285c16b966e915f12f4b3348a994ae20cc50b82c3115e22a2458c6a3069a1b7a457c39b145620cc50b950712cd22a64198a17115220cc1c58a16915b0e6c97348a984fe295c16b966c8b47168c42490cd115122ae34484e90782000a454ca4b104b42744b345a3a4ce426c50b889f14a913de35590990fda20942d184f70d95229e73582f91ec12296318822d05960e248c6887f0cbe2054a8448a3906e1bfa450c5511e15227e322823d073207e492d849711aa025c15a489d845a4aca44dc21f044a0b1a312c625214922661c490a7203a46da139c6c50d86424210ec221043a09ca44ac0ed279d224e071941e9123159c09a488f85960ae4544488d8422590a445c4170aa2150a441c21b2675175635a85d522b50d66333835890ff08b431882cb2aee52ea43ec7290be61c722f6c3850bd920b61d79135105921e630a86ff052320fc41b88430efa40dc3d1829090ef42442484873882e4752435c5530dfd21a634d853910cf1acc370424f806200d4165824e90c303dc25c485f9aea36dc27c8db290bb101c25c475389361d4a423c847217e45ba084c1092379216e2a986ff210a577a00ac0151671216600a93c090af0054a6a4855802a4afa429c01522ed211600a904a9057005483e4829802a2b2a411c0152075090e00a8242903f00548ba481d802a449a407c01521d914fe00a853e8ff3005488847f5802a43523f4c01510391f6e00a90ea8843005421042db802a0b6a3eac01520c91f4e00a905c805b00540164081802a02023e6c6f502e11f2631e87328f7714e493647b992c225a431c89648f5b2a1415c8a308f570d8c1be47a58d0656cc00147878de655e23bcd09f2cad1dd641996588e0f4f1c3834773a2d2068c0cd8e9a8ee304fc27c846315b51dbe5bb875f89864c1a3a9c62116591d261c8913a8e7b0e443af42478c26091a399c6af28f9033e24d80ce8e6318ecad146398c721f52393c68d269109f6078827c801b03bc00644978732125a334c1ff2861194635e9676897f12fc5df45e38d464832020c0450081172e351938485230e4414845bd8dda552217ec69105f9166e30c87728b33059482043eb806e0faa266c6710999006630b952c800b10c400487410156001400780188b2b1a8c187455784c651722a4cf4f1f82066c71844fd9e520e947cf448b8d5e178a244c4bd09fe493c3de87d289070cfc19b81112961119e1ba9014886f41d415743d39d8a06747164357ab2e456498b4317898614c40e943158aaa466a17dc19b0332376a177c4af234e123ca3692e0837b06f41e942d98916120c30742c78d460c52144c15127a60c9a142c8d1103d0a06172828085070054a0942818d8a49aa031c03100c500be0178a09178a15445b6402f805e15542a789ea84ef509c68d84ea84df06c41a2812084a751cc05b826b0125094626186b72255092e03c80770bbd08ce355863307a216fc2d187bb08c908a600a85d9207507ce35386ad1775074e34d84ec83a30d3435182ed20ee4abc8ff94072aa506de31987ef0f7a126c8f740cf882a18cc23240b98b7e54f4a9b86cb0ca2570410083f9029603a419540738d6e1a6c89840719cda06046d3406f80de3ccc1d18f2280df0ea47d1406d8c5608e40588276807f1e54857872b108615242f286fe807b0d8c086833e80770054026911c807305ec9ee402f9382154c5aa4019806e10c41f991d2802f15941ef4015807202e400b801905ca58bc1a080151172454442187a32902217a00ac0150172005c1c388aa802f00e400c8489227200bc00b872f2a5621f40b38918802f005c017c019227200e4244801511be23849ef88dd107e1fbca55401785860e1401c822f0032122400b86ff0df6153432e95cd206e1e6c1d58341062d005e00c8837108640dc3d1835707560b841a0962e802b00e400c86a3005e02e4037806d007600f4038807305ce40ccb17837306823c7400a88c5114a222c31182b90456248c2a9893d0d261c0441f88430eee1fbc3d1825304a2253c31a9669058d00560db81b1003201b403786a3007600f481981b9019e02e41b98f1d002e005401f41b78d7e0e6ca888015017201b406580cf00321a8c01d803d20660dcc78e806f00e201cc430886b0716380a067c0190d4600ec01e903306e602e4b328557113900fe0b782ee807308a44a582290172230c1618229126a184c05c88c30c6a0064351803912a21a3c2cd82e52c5e0d0427e87870d56) (ReplayFast.packedGroup 6 0x99ca224b5b924e2d446f481971d1525469e9927112a110462c7841106192d460c981911bb923464688b51032606446e94b519bd60674746482face220ba59cc2d710160dfa496c92d1dd520be4178f4a965b49c41be4af786da0dfa57ace6102ea3baa579d05b1e352bbe78381911d852bae0c181791c8523a6a47915d02de1f6c4744ad59d2a068c6f94a2b94563be40c88eb4959716e44b448ff91fe38ba211c423014129760d88980949738440c98ef28b6b292c6d281771ddd042e32086bb23c61a8c27885b10b6a0c7c0854307805e154c2aa85bf16a1042e085906d27b20c1a4a9c95314ba06140c18d62957f1e2c4c04a5fa3ce47824b3c9671b9129766cc81811cb911562fa860508a90ba683682e90215296e1b1837e94b33a940c88ee894af09a48a1482f905e39140bb8d6a942f054c50b4a4b830a05e46bb42af94960aba52ac6f30b1e1aec82b8a4b860a25fa521d09105a928d69da8c9c945706540cc8e8892a73c5c4a98e4a84f717d4303827a9443013c0ea448f91c606c44c0848e942f1bcc09a86bf2615283e16493a085e70bcca7a8183030a3592179cd8305e639324f8c5c70b7e2d6a4c0c9f1220d0f9620183e492ff05648d943bd8de616cc2d883bd20e125e6315845a92cf06040c18d5a92af14dca3b495585ca0b1a4a9c1871b012546164837c929f253c1d183a91e5d253e7c183a51e312446165891092970b2c1618a0e905b0b0c416494782864eea4a2c615251a4b524a1cbd329ca2f2a1afc14106bd098613082d6886b10d40ca81911d4510d677281991d010c6e27084cf0635026e07788c705a6032c068802501360f8cb0a4009886a002201ac033006a00c46b0448f9e1a06447634425891e100c21248e9812e124a168c8e905a10c1e3398306928337940cb8e84884b191c249848f084a0f8a49ac0451269239630a85c712250b4616888e51bbe068c73f493d8322066477b436186c21a22004c009127a24fe01b87350e8210d49fc800f23a524f63a092fc927708241088f5a877b0ef41ef4939847e0edc83549358092011c74f404f809e085404049339c123bac0ce8ea6926349fc775492f9e3638240cb8ea6925b3c6c0c88ea68b931dcc70f8f33032e3ada002c431282e00143a085c90f520f12495c0e301ce362a48cc0e712311e661f9879881531d443a1941e810b37dc6c580850151231e02588c691d32394474819b0332373a494c9291fce0fc47eb492987f60fb47ee40d79252035c07180dd1aa9035e6c380d71be124a606f80e701b23562493cedd1bee067474d490987ae2422458c6b91161248e0cb8e06923b38a40cb8ebe9237012c07580809233036471449178436088416349158c2a1a34b58460985960b0c50a40a99b1639540548e9a8bef17dc304845a9227454434992a492230b0c50d490f827a38f2486c2b71ff5242e7818f4303223afa47dc14111f524266e18e3f032e38d2483c5df29da02020f5c449266506ee0dd81ea920b0fb47ec43ff80a20ffc040412f820204ba278d1e707be0efe1df84f0920701149fd49019d96065c71948ff832e3b1a47dc14502723a4a47bc13b029238ea340c03723a519d63408675067123d60a7815d0a350ed61f983b50f3123ce3e6825691e323c4479820f04023dc2479c8f11ed608147bd48f1840608441068f6c91df3dcc1008f7c91db0844aa7478f882e545214fc78f053d23ae0d88edc91d33a0c76881971bc5239647281a1032a067c6e848e585a2064c0c88dd487af238c1eb81911bb5238e76d83d71be902a6ad080a886f7156c35986990e0a1c242f9862929321c742b986e1069a0dea470c8e111c636f42178db086f70e6c1bd48e3886210cc7e648e19f9236d421a8fe291bf36dc2188fca91bb38242318f8a91b708241068f5c91b30fcc00248d78b6e16c246acf4b02fa3952448c16b220a40dc90d90048ebf1a8c2c786c3259914be2c1857f0817056c07d82828773130c29784ee800310bc1f980e3094a1f143e187a90e7e00049fc429b81da4f4424394bc84af1d7ca034095879610a404a41c5838a0a6c027840b20de095c21083b8856b4c2c3ff403da02a496c176823d073e1afc3248337067e0ab415a803d02a203bc44891aa89170b8c34a848a91a75954a92482d870a20b2423d32f0c9a211a1ebc19307ad1ee63dc896291a3378476681971d01233e90a901d2cb52336357902c919705e40ba8e768b3b1a642ad85390b3923261fc852a918f03bc04048c5918a36e46b6817d1af523164628f07030e391a462c17b02fe39da461c41f0c86124245fc04d009e075210cc04f0432020245dce7b02ea3d3a45ac4b3096202020b9c6b702e522a6514816512b9225e7758f031117193478848538c6221ca37cc543082e15140b289a08d2f0a8c8af860e80ff292c03f869714b5044e310929480ff01fc0898a2b0df20d8c9f54825868a145442887a329011e7e35182e706ea390237cca4b022628ac03f8399142e259c0b28a5705ae0b0c7754697822628ac03f88a914ba0e6450b926710924334412436b83625832089c8a90226297203fc8a914ba01fc5158113a92a292a03fc11300fe2964346869114b628841ba836a80ff1a5c4548a5d14ae22d41c7807e8d2f044c34b87bb1441168e35c961a8227214c2d18a5912ce22a452e879f202a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f4a1b409b84a6156412980eb010a47d414e94030aee026a14ec0c501d603d49618bbb010a2f345074253818a03ac07a808523ea094c14e88e321890a7629c808523ea175c0758bbb179a0a748fa8981055f06c47a74253818a03ac07a8bbb010a1bcc59c90c50c8e19dc129858481d72eec062853907ae15dc04291f50de6109c95d946d01d64ee48629403054619dc22192c30bae0aba213c08523ea175c27043d7818a02141f583d7218a24241eb8085218a19dc32383eb081a03145dd84dd23ea1bcc984842687af0fac2068085018a14e45dd84dd23ea0f9495d84b9124610a42eb8449053a3d3c2a4820f01ca0f5c90989419c1e3d3a471c8e31213112416a48e394864eda213c427016d0fae5dd8b7e87af24241eb88e3128205041f58efe95eb2bd478d4bbbada6031250bc1031d150b1e1bf837d04da0b1a47fce6d03063ca246ac0dd01d2382226ec0f70b09043e12c8b7302fa225a062c0850de6031446a94d10d7e043c38e85fd142e17f426e84d910512356062855911aa031404291f511fe2f34a0184af013523fe29c808523ea175c5dd842513020a7246ac0c50ab2021429c80c523ea175c5dd88d50b0a12dc25791f5130223fc8d5829c97770574a668539010a47d42eb857d0af20b4c12c8b73030e2bde8fa89812a31292e2ac858491ff26047a88ecb03223c4246ac8d50aee1096b389564853b23fc7a640c5810a2bdc062829d0d7e1c748628bbb0e450a7604292df1495026e212829d05ae51a4937809a949702140628a4b179b0ef48ce90969497021457b8a4b02e2283a59cc0850e47161429b95ce818b2bdc04287230aee2ce4a6888ad25ce1afc1908111018a21f41648bcb86fa3fea59ccb39177f021496f4b398e4615dc2068af7010a12e40788a0f1c9e20cc0b8892305860f72391c08516721c8c41986bf218a2022391cbd90a7202148fa85d7010a2bdc59c82af02e21c8c8da4b7f810a161259cc08516722dfc35f871d177717f45c0c4d9142d2dfe04291f50a72175c57b84e09673021457b8584965b03840718f8c95ef15e429c857d02ba02148fa81b9299a03b412582d304b22dcc0c3808523ea10941f2853915ee26047f34af7abde10cc4da407180e23ca246ac8d515e5297e07884b888bb117434f837c88bb11741be4a598c2a185c4e14a4b810a22b2491cf1912463a92507c3d71e1d24be7858e7902f636f248eca591e3124062f181708e334d0c79440858e3205c404248d585a6060412c47a59d4e06647c24719873602142b9856527e2172441991b489c32bcc480892f0c9a0b42204c1811b390b4648e8f42812b0e6c0b84085810a15c42b5809505a21c6426f84e1099e115437987a485a302542b585710ae6159404282d12576292a168d40705a10f4e575817d1d9d025629c80950ad615cc2b2853717024f5c014940b28aa16c495d83d3078f283c46a8e7902f2392204ac0850ae215ac2b2857308ae479c2048539078e297ca2a882f130237047a88e7d012a3c42307c1751de9097e315825f0c1d295609c81431d55241e4838f98874b3c6c1d28f7c9497137c22b4a2b9a8e32bc0bc8c90941f23540ba81831e15235646a8edc92ff061c6bb495782f6369a493cecb1d4e193475f49079ede16847c548c78c9a3f0a414c5f32b751e9634482e512fd1c6e7f18e7502fa3c0a2dac19d1de913c67148f03033a3afa1e9c9811b5109ae4e1849b13a5042e1e98f0a810b15ac29c8571010a15942b9853704d6042c27893d70052502ca3b91e113023eea278c95106360ef614e909686374d0c493410b877a01ac7fd86f3238250843f0831b02150ef657982af27ae00a401088332816034c8f08a5d149509ae29b853b0ae615940428539077a0c1ca2293ab01ea51e4135825b278a20a401094d109e219bc34287a52676049a278c5390aca15cc29d8537077a02143798307288a4eac07a826b009e536c38d882903a90ef62b88085077a01ac27884cf0b6a089450789068b6b243478d8eeb02f23e52278c3bd1ace24348e0942102161f821decaf3112e05e45b943078b6a3ca2157caf3112e0644485892d0c9a3b2a042c08509c215cca0386f3060e1ca42fa82af0e322542183c3bd0a7214dc04284cf09c229548658b630ae6501c26d86f3060e26044638719256e0aba183c4f114ba250c1838f4a89e3255c2788d7d030a3c224abcd8b1dba05fc7a4495184d23b7474d819f1e65231e5158f311d32067c76e44f182ee05e46dd443589c20aba1dec0850a720ef427084cf14aa175a1dec5710ae60c3404294070de6138421a8719055d0b4e6ce8dc10c9a36d2134c2691df606647454269832a4772042c56b010909665dd8e60810b13c4042872910664fb2042c5370a76159406284f112a202149e69097053a231c1698af6810b14e42b884f10ae62d8c06b85370aca20bc168871916720914134825912ae02141de898122f913c629c8b2d0d3e15cc06285710aca14dc2788a1723c2515444b8b7315e605e45bf8896886b10d45794bbb9cfa193473a4bab8326387a596c5370a7615c42b98565018a14e44a88b2d17034aec5ad4b2d965a1a8c27891e10d4613c44179455112e2bcc5bfc19113023b2a21ac897086a28ac0ca864d1f792dd605b827101252dce7f18f950c9a3fc24a0cdef1282064c0c88dd696c7) (ReplayFast.packedGroup 6 0x288e1fc832a9297252c511417b82f639a262dc15527ed31661a286a70fa9315e353834505c60e24ac392dc98ab0b5c6254c5388ba4fa2617c6410d7630ba36fc5b70dbd31469488c51078d152e25e854a8fc712f43f14c518176578405e4bd797ae3e5a627c88f1471313641783630a81312e1c6965e805700ac1f14c49a3f2593a371c5390d361b8a530c6c314c1311e1c69120988b08f48514c43814e15446de4c41a53e401a61fc42526da06f2147c22f051d197e8e79536872708bc1c9865e987b36bc7df81871ce130ee4a194e6851f0b0c30b828e949712bc5254c39a9060e2401f9013210a1dfa61bc5b7116130d6353956e977f1e4c5df4bbb8aa62eea618c84910724c7a617c1b70fcd1dfe1ac95268ccf1bec41b910502ce154c2a385450bde199c3bf41178246045a616c4c5242d30aea69833e9853171c91741b78c2e06da60cc6771831309e8a886fb0c4601fa612c5bf1229308630a868d0c624d3a60ac0dd2991183e736860f1e511c2e1bb870a96eb0e24846910092771cac420931c91ff20e498e42e99b4e0ba47db47c9871a1f22453c8a71f3922ee45d8f0e918f23fc7db445385da4d62105c93b04163d7c1038f7a861f231c7c2409381262dd405e409388a6024a169c259061e0b4a1dfc23b21220efa36ccc150db23cba45fd1a525d1215645f8854983f23dc47d8e50983b080c1068f6e838f071c2e5424385da090a12ac40504aa0862105c20f0415090e1218370983757648784c198cde1a1434188aa84475304b4782230dc52dfe5bf8f4e982b1b6460a4c1789d6101c90e4ad5827e05140a58e3884fb09f4012942a927b24f40ca9660927b3bdc0cd8de68db32b5449e8e868da71b64369868897a73b746fb81a11e652cbe5978f8095ab06540c88eb284ef3f040cc8ec8832f387475981971e5d0246048827687772f4c56a8f2c85d30614794426384c60ba219ec3bb26ed03de07b947323fa0cf260acedb033e3a5a609c4bd08324d5a607c64b0561303634d915b181719e42744c098cd65102603c6150c3225ba602c0f725851fde03c95d487e316dc950408b87e23f4a044c08b01121fda601c6a3259930061ca90e297fb1a349234bfb8d1e1b322a5c6312b26152a5fcc6312b292fde172834d24b21ae4ac6489d8c4622725f8c6a309d908d611a802c864f0c9caf84bef8d36485a5f6c72b0a952f866fa81a31d2d060673d8dbf03023d3a5eecf0f1b7e05ec73d496792ce37ca3eac38d20020e5a0afc2ed0672057c9d0939f0faa10ea5ebcfc107463ea25e9cbd30332065c70d4bd39d62066c6ec4bcd90662a925dfc3852b992eee86790d10df90d86188836106f92e0626f88e096ff06547e04b738c2a41225afc615289e4c7259cc673066d0a1e7bb828705163802478c8f11672067c0d08ddc967337a40d18e8a91e3387c75b819d1df510262048e60861f05ec44b420b84160844478830f1ea9253e4a78caa95ef57ec7a748f3837a23cc2124aef821a4a223abd2cf0e9604be3ab812e95d73efc76281a31c59215642a833891b3038c46c47798c621de2241c6870905244e30d8912914b185c4524ae98d6252e2530c39914c12b2e09c923e94bf1594a8b412f827204ba49dc20d127523de0a088f694871adcb3c485980962162147c635051d27c625e95da8cc70e54331411f8066047a031c0df00c525fe317962c90af1b0442b494f9a2e065464648c7918e3ef2471c17902ee3022189c8e302e1097e1c583128127024c12f4923870e57aa1d2c06f074a3e12484c6050bfa124a471c6f52499232e6b881871c6d230e6aa81871b8902a607180a884bf097c82648779fca4b6c7cb482996e609640c382d289bb39ec0c38dbe874f253c7bc8fa1074e3c7a04dc9f10135133e85490b30abd123e26e848f099e4c22391d40917ca4f92156c5f30bf60ab2247c48f0e4605e40c28d7a8e473b6c0bf8d8887a70f4c7268aeb1cd10f4e1e98f2502ea3bba270c4e10e463b6c0be8e528e47232c0c18e4689c33c1c73b81751e8d13769ce8ca8899f32ac6a181791919123e6dc8f0702ee3d1a221c8c307ad0ba610d82e8884f4c443294411959601fa174c2e903c10fae0be897e87af107c970887708ad0a765778f46844f089c7a7425381e2472a113cf0f03223b220ded6751e9636f40bb8f0a810b2efc04240eba5aa471c803409b95d22d7a042c09b01d60214a03822727fe4aec50740eb844e026c26d84df010a03ac0de8722844f026c07580f902b206e2075c0eb01364ffc075809b010a089c95d9407141d089eb6980eb8136136c26f808501d606f6414904681d706f404d940709b614e404291f50bae1614075848f115a05c20dec5390afa021404d81590372136c03b8411099e06e48fa824b05a62dcc57b817f112e0b2483140eb881a297a062cb7305a605fc44b409b837a026c0a980c5026a008407580f50ab202da075c08523ea06f404d80eb0bae15dc1868b80837b20cc042809b018a094c97393e702a604d4113832d00425af49b8824504c60c840de4253844e026c06280f502a606e20dec3c71ec63dd47cf8e6d037a3bd2113c09b02a60134062808523ea094c07585d707d610342be80f70892020416a8721026a0084190832d044e41547fd4253818a0fac2068bd910c103ae04d8153010a1bcc35991a3026a)) (q (ReplayFast.packedGroup 6 0x35e06b84a30213000c34d926d0d720df4b0d8d110211128e00180d709a64daa22cc8ff109111564f689c310e6278206bc0030d3636ac22a85870dce19e436e867f2c360a2426386c70b0e16dc24f948f02e231c440f822514b219fc25d80d708b2120a24fc81f12163b0446487d90e9a127c08e92cf142d127e72a8e49032238f224ac80b07b9120e50689c505a3278c4f791950d2627e206bc54d0e1a18c42b4849502c24a2491580550ee6035c1689101109a21243f790cd0abe15144dc88df093e120a24ac00312162d6c4a88ec111de4c24243831f275e24ac49a892d09070b3439b445987361dd406844558dce000c26386790cfe1a6cb0d858707ef0a241fb440d8fce1fbca9143f787c205c4944922b00e20d8c2e443e1a28250245ad43b982e2189a126c62f04990e4e50689c50ea62752193c003064d0cfe3078b6322810c36353963886172d3424d8b7a86130c2449e8edb034237d2184c93d1e5d05d6001914102ea5024a068b5a82eb45040ba940904e90b76001940c84f731d473742758706230a137c3fb18c908ee2578722830b18f41c9414d881a0ee207ac341121d03be2628bee81a319e424140a18a9e42ac8708657082e198491a8542800b0fcc002409b8d6227c2035c14104dd01a606e877080b70fbc4814001830e0002005c395119d000e034806b0016000c1e0805b08a901a6050806b000601a42be827b013501ae034806b0ae2353204dc0f50136563a035c0690b1e1644068806b0142002c00183c108aa03bc6568ca3085e026e07a858f01362d74b5b8b6081df06d403580a1000609ec00183c107ee002c22a80f50b1e354469a809b01ea000c2c7842f015e2d745b087c52d6e1ea424a8d2680d703d403540d18a5a08ea057c42f095902860058d4680d3002c0574015aab60cfa005cd0f0ab60054050800b0aee03d4034830b27120adc2fe86770ada1c7424c854d0a1e03d42c7872f0c6235445af8c3a814300540348d0f0af602842ad8185186502866878d1b00424fcc6194069802a15dc0344015802a15ac6a640158ab619dc341858f0b2203442b7814d01de053c034801510b22ddc484851719ca0f8200ac015029e18143039303014103be0a680691a1e03d40778308829b0344b46806881a3034468740ef861624da068c68501ea161c16e806906125a04185881d01a25aa406b8937029a49fc27a851104ea000c01b8d3f198e350467e40d181ea0b7403483090616161c49b86050c0e005405080ef2d16581c068430b8442128a184c30b030b0c240c242dd80d2156416e430b81ea163c2eb830d27121cba16ec0f50b1e2d8c2eb830d0e5e4e2418493a1271d09ee2178d3481eb14e433e8c190bba14e407a42758daa5b1457841858c0e17d46fe96c881eb19dc33786e101ea19dc2c7866f0f1a1b7207ac6770cde1b842fa82dd030a0c2c455827b00060f04302845901ea34046818bff197209d44dd895f039a236213ac275193922ae0c285890cee19bc36e969517a5207640e8ae719491b56024804318451a1600183f307ea34b216ed26d0cee19bc36e96950daa1b842c4818520c64e3c2ad86770cde1b7411283090d0a0b7480640f58a7203d433b858f0cde1b74370878d9c4a471207ac0f50cde19dc3c686e0903b052c0a48c9a81eb03d42c3478d8dba5a5482f4685903a0e0213ac1491a0903d607a856b11c503d633b866f0dc206140ab80f524da418a07ac66f0cee1b840c286dd044a09d407a86070d0a17d41b783090e520e0440e82dda4b65a5416e42758a72061445582750f1a28d42ac93aa84eb19bc33b86e10dba061407a86070d0a0dbc05783092d2a4e3a0c2c00307821a0c37340f58cee17d43378185145615ac36e86e10ab201a4394830b201a09d407a8bd3a4da4e3a13ac6070bea09d4b4a80bc945705c44558a2a946b19dc2c7866f0dba1624370840f238906164558171030a15ac51a91490cee17d433786e10e5240320c2c18517ea329c0bf8c7291c719f429c8c18915719dc34186850cfa19bc2b78573115506164718c89030a2fca4b3c5130a1a178a47dc417241123be48583f91d810b6e16d84ec82f3324c65881791a91232e60e88ee91872f4c0cd81951bd115066158338813f027c0b741fb83aa4dbc0fd43bb918615040cd81a311960eea145c28b1187259c47d88c298ef4dcc63b41759e6639c40ba8efa81a7034caf080d098f7008c0ec43eb87d635940bf8e42920b0fec1fc890498ef1a7c8ed4c7582e601cc128840500751b3e353930f0d9d29563d7823f04a1189e1be860e8abb15743139504921f29544874c71806600dc7394c6f9f4e398c0c38da098d731ac7db4c6d846e47f2635cda7030e39b2634cef51cda05f47db43b98986100420385170cd60ee2294c203027a14a20bbc17719610a1e1438f851ede0a347044177992605dc6084c5d89863172274c51d047e13a2633c5ab26612446633921891f706140c18d5291ef10c456d41438296050c733481f91ee23ea28cc9110e5d014628c8051103d1c8e22b8ee70e4653a2633c66b0ce2146a0bdcda502f63bba60fc6290c4e52d23d3c13b0a5117463d385d091f723ec60f813f1c6d319632684ac84ab09542d5824a98c7318c79f83f51e69318e1fc83f31e6d31862df85c71559317e26192112abd317602c84db0a35) (ReplayFast.packedGroup 6 0x484c976410982ca1a340848447169104260b2868d23324e02067c68d0a9a15942b191990cf9031e06b80950b0e0594397868d0a9a3b5c0b88efd1dba3c1478181ad035e0fd406385270fba1ec425584ad23a25942063d645232e2daa04ac00301ae153404a8a59018e27b450489c302121bcc11980cf13c2130c35e955f21160f3412b8dab0d161a8c4ce83450cbe27fc9a892ed04d60c847d240cf882e12f42a187e70fca1ef440187ef0fda075c4e980cf2b56548c1e688d713fd075e3f788030c8e075c4ff86bb25da0e0ca8690ef130e0a3c4d841d78d5618bc2df85a5049a57dc38181e3079a26744b781d72c2a4aa43ed42339386105c2b2856313a609ac4f082332bbe30bc4ff410993da270c20b8a090a9a283431886a72b2e115442490cd0a8e0e3c2c3856113a609ac38b81931e85031e2a680c713d626e419f868d13de567c41f88030fde04244eb84c30ac6557c1e6824d13ce4d444f2824713910426346959f107e1fbc43888750942279c32081092a1a43bc4be8879134d042632086bb0aca06dc4e440c782120c2c06344a1aa621492185c0030a9a1a34acf8837220a20f43f6883f10061bcc52c84a1061619844db84c30d7a557c84583cd04ae09346d589bd0d464d444c689bb136a0d142e3960b26a5198625e9381207a54d437c430b8aca158c18544a180061534379818f09421af484582571b561a34acf8417106e44142a3816102d6538c0f644a18d1a567c41b9105230a105c2a3903d02c2538c4d2418f8a9a15942b1818e818f000c379854d1382128428a89df09861af484582571b561a2c351959f133620dc42187a3211226bc53583dd07160b0c3a980c7075e27449a88a5c8a2b465434989f48943221444085650ac627444ef849b230a3d0c7f08fc90fce06cc0da83f50fde1cdc166910a821304242c3433f93d61a34acf88371ffe565a185c9b52bbe26da0c7c68d2b3e20dc882883f0f7a105c8cb8547031e271a084c54d02121a34acf883f106e1ef48828fff2b2e271420b91970a8e278c2b089d5031f18cc24d8f43032611a2084c9c10142282a04ac0d7021202545ab81b1031e0c2c0d8950d15520e2c1619507164e0e6c797430b8aca3d0c24d8b86831f042404a81b118c62f1448f8b571792161c7a28f3b1e860e3c218849b09423ccc6c58b87281219ec2b08b5b1dba0c84a038f23067e39541968c1d068a047a04ac10902ca14540d88661012a3b6c0b8950d07362a2c1c58f2e812b000c0848515031e19840d886f302ca189c18584c30d7a557c84583cd04ae13bc34586a30d0a0e2c76d80951e5d1a16a868a6f068a197c55d8f1f06424bb232fc65f04990c2e0d886bf2a1a2a741c582c32a0e2c7c1cd872506163caa330c1b102ca15342b285631dba3cec7a1867d0cf61fac6c5876308622cfc2cc8833151514560c78165021215342c381b11dba3cec7a1867b1b1610c45b88661071e158428a467bac6a4b0c3fb8af2831f000c0b281090a9a2db40d886170cde1bcc0c7862717621af484582571b561a8c57e950d158a0e2c416867b166a126c1cd8567172d189e0d881650a9a4e0479c8f410fd610c43ae818c831f2db42b28b9709363d0a084c109031e1534313868d2b3e210c3d186852a761b54a868a868dab1a34acf88430f4654ec41f87ef10061b54261955f079a0934a868aa315424d441238a8c8dab1a34acf88430f4654ec0d888410eb6543454b88b3116e1494551864121de05c453c81632ab23b4c76a45258d1a567c41e87ed107e1fbc30a86e90c5e16fc9ad872712fe53aca9b84f70a4a080c96c46858a9a1a34acf88430f4615940d8953b1e861a0c24d8833150d1a0e4198a8c8c4f15345aa81b1263a210c3d186272a76543455346278aca189c7a1418f8a9a1a0c346959f106e21047ff875b2b2e2d640d88f3b1e863ca42189559031a063c6c58b2902c204645b1925b15ea0b0c5554683978e0e3c118c631213e4c72084c54d0d0604220e0c68d2b3e20f43f6883f0fde20dc30a86e90c5e16fc9ad872712fe54c4a759537288e26140a58047040607041189474849b1aa412646838d1a567c41b8fff220a161cacb86770aca158c33ec165270259442a38417166d19de0b293812ca2151c20b8b410ac22d3a084c54d021117d684488a28213161c08485650ac618540b285f5167a216c5a545f58c2a105c2fa8546817313d431886a72b2e2134425884910061fbc3f690cd0a8a59442a3865b0bca105c59f88fd11f24d4405c8b648cdf2fac5b684170a8e1cac934884f166a426c9338bdf113e2b12330cbf92b2e2d3442484172b6104260b28b7302122dba28ac6612ca2126c3958b71109e1452330cb9b167e1a9c47d462789362e12303c16523b259421fbc68d2c51044e083922a8213105c49d854681af035c2a6810913d226fc50285871dae26b40b592250cba111a084c69b021236ac2a683f702262f045d68b6902ca1abc20b838f2411044e3028b5302262e72302d09d0e5648ca1fbc10907ee161a2fad08510d50fde00186e7098e19fc34d8dab0bea0fdc43345fda47a27a2269c16b2afd042600184d30d364d3408445f597862fa45b58baf02ca12f4624926d15f5177686980a11369164634d86f30d66200428788688b1f126c642450f8006055c8eb86d28947000c37a85e32365))) (q (q (ReplayFast.packedGroup 6 0xad600182b4838b000c0e242578006095a144c00305110a0600182808883000c22045dd80061dba16cc00305b116a600187868b47000ca02458f80063fe22c3c00321c9159e00192548a87000c2f14471800611c214ac0030529149600193f68a3b000c935451580064c2a289c00320f1139600193088593000c16444e380064c32268c003206112c6001902a8957000c8b244a1800616a224fc00320d1122e0018688877312c425983b888ef1854ae0442b82ca59421fbc16511d50f860b7921307bb025c2a442af803215b415743b9901e168a1b0c003268900662ac80188383567c503418faace4c72067c8330d6649cc938839b05da1904a4784f329a6033a084c3d12b49035e84d961317b5033e99886e480a304cc02840a384661cbc04ac16516e501be318863717b5006600180a30de6025427284d109c600642b186bd038250348454019812a028c037836107720062063c0c713ae277c4d290952509031e06389e9134e21e4a86897c818f031c4df950d01ad031e8ca91970cba48944d740198b0e159400c89ed13c226c44e984bd2cce20cc4c3401982e20f0405280190e5e26fc08489e88033153406380cf0c66063c24d80191e86064c78143b98006028c43486f3012a138c2c3828906c2139403781710d8e127a1b0c09509c61344051834780064d520c7c9b907ee2702067c9d7136e063c4ef40c78aca27244e8818f1369006620a801909361ecc3db8468814b185431089be814701bc04a854d09a2028c05280c7019e0d1c25589c313da28244d884170d4e0e24a859208868f153450689c513de282c4d986210d1a425438040cf8a9a1584067851513da28244d889d30d4e1492067c4771419031e05280a300de153413584a1138627b44f08a09136212f41c49183206a48b2052c0a3012a01bc06385870ac202941a380cf1386274c1b08a04819f033c4dc89e913920d8624d8d36819f153406789bf14b217721a3c171138a26cc4ea95550b1e281a063c0a300de15340638347138627b44f089b1097a460c3f5872b215e213c357926d133a0b8c1c487fa868f161c03780a3018e49b41a389a713ae122c4c94347819e52544d040cf814217f2063ca0d138a18844f789e30a9a4cb48c240a38006025427184d100de153406780a3206209ac06384550c7a0d1a063c26b061a031c4248713071a0d1e92d83dc835f0c340d780c710924382185d0d30bba273a0d7c9e90e5e2814b2289dc819f000c0b0809509c61344037854d0c4e40c4001826b019e212484d90250d86150a067c26b219a031c0d789ec818f20e48668347018e1a348cd40b981720c2c4f480cf137d0c2e5b9833e817328144f680b9141109ae4f18a0d138a27bc8cb8a0a83834bb42b38c5e82eb245ca5b406f800601bc04a84d109ca05d416483b882eb000c04a84e309a24d5403740a589a2138c0e085688147000c30e809480df029403781710362171476e406f812a02942c380031dae1bd40d883c10a9a139426884e300de15840e0842b04d60e3c9b086a71e66212459090cd0616028ca7783e10c1e144c1b040a38362028a037c4e309a2139476b86f503621534037838f02ea028e79992131e5101be00181b107822dc45e48bb50c2e059433b87e70f6a1fbc91b80a3269a409433782730d86450403891cd17c6280c909806f29d510ae5b88be917922e6c33b90870031070600186b71cde0a2411f851c814b02543308587036202940b884d109c632c40ba40a58362153437a8ed71e86395401984d109c6189c0ba8003263a21043ad8837220a06c4794835502c20c4c924818d071e19dc5ac8bc7014a10ac36181c11779198627280948c4f000c30ec4e309a24d322e2c1652a162c9a2a1d36113f912ae2a68923062a12ac4dc89a102d630e2255c54d0c422ff218ac9c113d612ac310838f26a242ac18a4525aa16598c39845158956248c5fe922d0c4221244dc89a1203620e493c4477941627144f784771365128625089230a2a2ff431080c68a2b27044f5851513bd031e06389b8895727044f590d713a1128650589c513de465c4f14347938227ac8c289de862b439c5fe89fc861729448898a3c851f1aa41a385c50d9909ae5e281650cdd091e0718ada84671a9c34690112139075e09a8b5a835f151c40d8417169906b628787ae81af268443c8976818f2714b2289b6812b000c06b854d012a1cbc0638bc1140a2da40b28417035a2fa437981af0362189c5d686bd2116095c6d586a315f20d14a868ac107160eb4ad8879c835f159476b8b9316622f3c2c5861d208620cc56041ad82ca15342a3872b109e4d82063c00301ae0254397854d0d1a031c4f489bf019e1bcc0849251107e20dc3de9105230a277426186bd2abe422c1e682571b561a8c4cc89f326fe42244fd89ad26a229ac4e795a5130504262b1919713b9033e3978a072c8a435c90390ab13ba273c25d909b0ac24d444fd40c781ae0254397868d018e2d4c31080cf1786042418a883f106e210c3bb90370f4655341c5957d29f241145918a4d2a722b7a084c54d1dae2c8c3808837206e55f45e640cf8c421cbc346854d062a20dc7ff86a7072e2a945fe909b072a2ee444f8b22818f035c04a80c700061bcc397854d019e042435e908b04ae36ac35181650d1a111c5678b5d03624dfc76d8f2716c2) (ReplayFast.packedGroup 6 0x156c34f87050c5217cc9b9852d043602144f489dd137e25ac153927313590a9e25e822d0d7e1c7c1c1878e843714b429c830b0ab61a7c38286290c221c249b983e104362704397863113ea25b438788a505960e3c42689af099e1ddc1ba85b71302266c3c5949d0601086e1f0852d0a72156c34f87050c521c249b985230616086c1ba840084374d8442587ed200e086c1778995054e2662200c401067f0cfc4f44401ac762794a4a89a887c314b429c830b0ab61a7c382862926e6148c5058a0712e227144fc82a78b8e0b2c9a582a7106217ac94c421b92da256c620821a867f281ca4a89ac862b1a441a286ce86170c344f186ab14150bbe4c6900713810a9e9a58655106108e646a80e327723672051c4af0ab256bc9b9830b12ea0bbc2b282a70b120c5422b82390146139c26a8155094606e407682730885028e2ac9373095e0c2c4ba82ef0aca0c5420f897908ae0f0405182a718d649b41c040a388da028c5608ac908ea287218ac559095e0a9c2c493732b5e0c2c4ba842901e64ee4b4681b920be13ac33692e300fa053c228961b08024c6c63690670bfa0c547f38fdd1c663b2c0348fec854f4dcc2578559061625d417785650ae6120c9dc84930a72148c21484610802112c1f0833f085a0a9c63686430881124e257830b12ea4dcc2ac82ef0aca15cc24185370a7614e4291842908c201dc48d844b085a0a9c1e080a28907156422b84df08490bbe25785592b5e15fc525853b26060bba23fc155029e244223ac2cb0c6206c41c79029222d11b65508aa515560d5c55340a38aa6028c55a8ac3158e171c2d640958aa60252051c55301451156811911f18510bbe2ac84af083e0bbc249946508fe17fc30185fd1dcd0c5618a96b7156e171c55c433f8a4614e42eb842d0896154c19f8ff0847329e453d8a81150608e453b444b95662b04562963b15910a9e2a982a6885b2a845528aa72c762aaa153cf4b1fc638b47e6891907e612943e287c10f521d1c15383c2880329e4b018a8087c325d43e6817887731abc9a743938d52308219fc3152d6e2af455b963b15710c565588c61155d0c2e2ac84af083e11841858315045a4dcc5598aa915820cfc2fc856514be2b14b0a93b9079a115c1e093170fe61fc481b824d200a54bc55d433f86aa2aa45608ac902d618c46009187085a56b43569244862b0c2c2ac8315095e107c4bc855d14390c569dc8a5f062a2854a4a8a1e862b4ee452f830b0c560c543948ac8862b18aca4a872915510c2e18a830b09a62ad4349861b0cce262218ac30b0ab212bc20f86470bf2159452f848d27720f344bc845707820c5419f8aaf02d63fd485e433f845a0cfc558816b122642f42dc838325da2ae219fc68d184e20fc41b9129100640dc98b824d155a54bc8024315943201fc50d85c70b5a154c4ac430b86162aac55086930c362a94318866312f90c2e5508559095e17e452f8aa72772115c1e088e5154908e634988bc846b08e411a41819ca6372c0c98e46818f060413d80730ad622b44198bd902e215ac37b854d0ab2136c45d80c6830315640c041afaaaa26cc0b28b28830301cc2b5827b0a9a06bc26d8181117650249f38af6855315ac039426b96fe3c3a0d7c6f7035e09aa13dc53900e5099614486e084a71824aa240738ab601ca0e0c1b10381086e9b0896c83830e1c132414d86ee527c3148237252e53643838077043658da005c8cd0016024e527926315c101ce0498253055e0064039856d044e0704379825717b24b9c190856d0ab220cc379854d018e0a040a6837d2b9e3fea063c0c713da261c4f089d3115e26c20e0d243038249b41908bca84a7024c0b841c181fa22fa0bbcaa905862f0206bcb9305862a4a049c0190ada22b4039c09300e60abc4f640a5a3220aa42f140938ab2024c0528073003215b436981c08127029400c856d09861b4c04980d70d8a145c62e840109722184ae793a1228201c490983a48127130c2b684b304a6024a06bc4c30d8a0a0428b87cd080221840bb40938d8a035c28b8c5d1a9e183c23a846d01264502129cd4f050102962ac80730032126415782530a9a27a431881af0d3649b435c8993014a1b72129c2af00e627ba0e0c54d13d20cfc4f740d788961f3406b8257021a0f8403840d795ee025c0b78107030102e61298af6814b16dc4a24073855e029450685590a9a00645028631038213d42b684991386296420b807313a61b4c5049597109a21243da90cd017101ce5028631093212cc2d3807313fe28242df864f102a3ffc06b41c193c21154afa84af13a502e6a2991151fd6353c2a384c107ea058487f822704ae39ea052c55907720abc00c856d0a9a02940e0830b0ada12cc039854d1e9e130c05280b9062a06545fe407380e639bc112827a838312644e28a0709062754369869714161b0434683930382262441f8645036d1b4e0b986cd94aa49b402c4483893212cc2d386970d361adc0b980731cde459c14143b9855e00642a685590906029418583b9035d1a5e4e28a07141625fc50040038006259a344c00318b51a1600191b28127000c0494437800610da33ec0030da503de00180f68cf7000c6014677800647ea21ac00308690c4e00183128cdf000ca084661800623ca31bc00329b5189e00189008c3b000c52b45fd800624e22f1c0030d2d)) (q (ReplayFast.packedGroup 6 0x10060868eeb032638240d5802100c60334078804d0801018e24981ab094612cc7cb8f851efa4fc49eb85071dd600a401080ff020a0cb40c98e6115ea3dbc4658e09008e134c27392bb019a502c6ce80f11f163e341f6856b00c610cc7ca44e788f6121c7c68f8b07da251a269c0d501ce033423d8f8c8967128c1908f848947065477593f11f2d124e6768149028e04ec0a08f8f1efa3a9c2d18e6088eb11d47c684838aea3e5a23ac07b029e3a9c0ae8f8f02aa056c09b80f31c1211d47c58933283610a403444759f1e39841fc88d500663df47538055066a3d7423a8acb05ee3e0482a826d18f511d61fc8f7d0ea21d5488c87df119608444648f990d8e095219ac101066a0be4a2b446d82621b14299851a88af09fc62a41ad89861a6c35b81ac803300642c44451871657b2225c5312c1d1106aaa8b2887ab192c3228318875b14d4042437980e6160a00bc563002d0a46148965686b315bc2b582ae85c314b436642d388d21ef4b1840ad914a02b215dc5010109092681b816b070e0d64448422b845e17b432c865d0b7a2efa10dc6932cad082e3178c24829b0b2c0a68a3f058620cc509414d859605345139495146505360a6805305960b0c509820b2cd61bd4140420b829a163c029414d8596257c10582cb144e0b2c0a68a2f22de21244af838910a21e8c4278761203618c41618a130362058c1d6835b16ea06941a085ef05c204a4a8f8847146d082e165838f029a28bc8b788510f46213c3b0884d100606c416582c314260e6492d889f05da058451b81a52b560eb40948a3b06824d620a6c2cb14660b2c4af82c31426192c15b959111a6213c5138761071e05940d881a7017e45b2056c6310c3208b443f82cb1026166c1d58653075e08241fd814700c5014e0568b4d0ab602b45a68053159a498c51889b704162d3c0a68b370c7656e41ba8b4905760f5458282cb045a4ae4a7d405385a6082c5a7805316960dac4db405385ee05340568b4d22c619dc518821b150a1eb41158a3104162d3c0a68b370c761bac5a1841900a62d1210dca3104162d3c59b863b0dd60e6492d94b5113e03441c78b4726ea2d0c2b490e70b1a10647b28dad049221320a6c0ad169a086c169814d1696119c33b84cd0b390536169821b015a2d340a684671599053616980ad169a2d141bc814d14610de61058b4f0d4e086c169889f26322d1a169cb0504160b4c5a7421b950a0aec5668441160a0de410d8b4a888326dc5a48a850586082c5a7838d0c7a02b45a681b129fa4c84b5d87a10d4a1a9c5a38b4b0c86458c9188a3086f3082c1bc8b4e85772d2454280ad169a498c51882bb04162d3c16b8f8118960dd41d0420b84162c140568b4d16861bb4a6b839b24e620cc5ec8a3116921f843168a85166e49f430c8b4704561064396858d0be1082e5a188e710662f6454281a9166d02b62208b4f04161bdc41980ac8417082c5a4440180e61622105c441169e10041058b4a8803100456692d5107a1fb422583452a6e2d1c44f9533150910062208b4f0802147c59b44018c6626dc1738615089611045a79657107e210c3f787a32a762a1432491bb073a0dcca4c8a3116960b2c4c294eb0b6e1002225c441169e1a3434a8b4b159a0d344344441888226da221c68d0d4e55b2220cb4522a220dc882909d168510b6039858088031e2c5a343e1871643e21eac38908ce2c12169d4951685086e1aa821b01590a9e1ea807284372a145a486990586086c5a7808524da219c56683412655086e16186b904361844394421b8d3218d41c2822f25721c441d5881506821b7c41040ad960a2a145a68b450c36086c5a580ad04162d3a10dc61b045e4f7c41b9037201e2d0a105c833150a17e459b88e7168606a45828b4903c3021406741a9883218fc0619277045e0e440b587490e7a1e4c3ca879701ca1df43de876109820a4cad29227035208041f687a683af1adc34d84c3091503d62c585c7216100d601a897b262a25d499b83871306595c41b897d017712f44484035a62a25d44be816b006a55fc4c44035817625f498a86f30d7a260c30a803505c2147205dc975262a25cc171897d1306185401ac975266e05ac56b400b84361a7c2ad870900160dd4382862926e614dc29d85390a5a075c61f857d0ae653340dc80bb00ee03549d080ed0fee23840f080550416137c1e5823f18de00d401490c92bde24a43ff871b05a603d489141d78c52307c62840bb84361a7c2ad870900160dd4382862926e614ec29c8c3f0ae653340dc80770fee078443b96731471002e296855b0d3e1c1431493730de214ec0b8800b09ca02ec948802103ad002e10d852d02e2156c34f87050c524dcc29d853900160a9c0de857d0ae653340dc87f710ee1004afe8b52854f0a9c2168a39010a28fa153ca4d010a294a005c21b0a5a156c34f87050c524dcc29c852300160a9c21683e1149910b60b883018aa23c2c0b388a8854f28cc51888d3144d002e10d852d02e2156c9b985390a460c0439786310016310c1534301843605c42ad93730a72148c3538401085a0a9e386816506020a9c58643018e1a5254180442d96422d4a200c0a70801002e592800b173d10066de8d7f037a05f42be8b811add0f865148a4f00fe0e54a46430196122c4cb1d8b0e85df059c45042a7a92a3c2c2a88b6a8437) (q (ReplayFast.packedGroup 6 0xd4600e87e886670074210402d803a00b2040c01d01010c7663692f485a7059c30a855310d620dc88290370efd0ace2578568855b20bc179836307750a16318842684e7184ca9042499fd62e447ed404b8d361b7200ec04b003908fe97184eb047e145a11cc3ad0d66498210fc6b32445077606181dc84330b5ca5f8000840b0ae44b541ff858600d20fac51900c907be31e965a83bb58441428633082a126c23441cf8c76030c16941c787ca4b9436e41bba30a153c26b418f95c2071c536899b03762bf42a9818f0e5d071e0dd899b038e20cc57f41c795fa060c57041bb8e2a1ca20cdc56f0551060e2a9860483031e4c42684a882a310640a0c16b04920e1c41b90132cae1e5432d8bec826b1ae437085890b060d3c1a888b50ad1046e419803480cf1a7c8c586f1237e095c2ad869f0016019a066c9eb292a282a033c6c500cd032e4d7949513d502b67998bab1df5020e1c5838714fd006e00d870480cf130c274406585ae000202ec7e7109a40ba026c4c30d8a122a023ca0f04ae060201cc631071202b4381401f8cd6302a00ec04d00ce019400f801d037205bc5ad40378202060cae9402b87f2052c39c400f890a479a002c40518ce16ac0154001806e00047c78145000a3982000c037001e3c6c0a38f7d00023a9c0a08e6119da168a01bc11b006e003c7c7403780023a9c676803704ae398201bc11b007200dc29180470afe03ec82f404780023a9c01c80371f2a00cc676857505123e341fc80cb1dd605f4a31810327aa1d2c3a6808309ea1cec6ce83210ffe009c1928f6f008e01749dd96bf03fe3e642e58f5c80bb3dbc676805d0472235413f82ad257650a433481ef05b23d740e38906819715d47c680011d4e00e450180cb0ac204d201cc0371f2a148c0008ea70072518c775811b16ee03342ba856101963e3409ad44311a9033601b84830afd032e0008ea716ee13d40a7810d006e3e542ba94390ac23e34a2188dd15b610a421981508073046c7be80391b3a1d543ef942d1f321d443b280011d4e053c07980cb019a103c415821903fa087c7b78f5d008e0be49e4929d1f120914224947a819b032c0008ea71efa00e46ce87550fbe1d440198ced1f1a0fe429384f50ffe033402a91191196236c196859506661282066cced09c9032e01c8d9d19da120c7c684e511a900e604180011d4e00e478d814f10d9020e3aa87df0ea21d0c29180371f2a00047538f8d0b120fe4219814f0a4e224c27a8930806f00dc7c78579023500de0008ea7009a148c01b8072800b00040658ea68003046c01b84831f1a33b400088d5165a0332000c48300023e540078f8f0afe00147c6813f1dd604a46768933010610cc066408387f2149c3ec873f15b6118495d95811b3a020c055c17f015500167c683f9027e3bac27a84f91f16066c6ce8b2d02fe021c21980ab0e8a1f2c09a84a5095a3e242308799000a0ecca488f98833713e47c58129285224ca09ad3cb033a3822007c5731f2d000601b8f9509063e340078e0900023e240cd8e6109be13547c7813527fe3674219806904e63e2a0cdc0371f2a120c7c6800f1c1204e408081f4801f120c7c68ced01da1394a218d9d08c24e1c5968e61027204040078f8b07da066c2198187094a557408e400fa886121c7cb400183763984080813909063e346768205001e13946ce800103373e5401bc56f1f2d003e2418f8d0376398409c8101040a066c1f98037008a235425294c90f8a1f0c0fe874f0f522b2c1e283c305ee073c0078f5d25e20772102c461288638247cb856f1f2a07d60e681dd9b3a11d482741cd830e4b24a1a41bb89063e340cd83c1008a055408395e30d463e5c2b7857305663e3c8ef93ff291e131409f922b1b3a382446a80691f1606ec230909307bd06ee1f98037094a53243e287c303fa1ea439f83c52ad2073412281db1eb9066e214843102a3506c6ce41358c4e578a08dc0391e35041623991e6807306ac01c892d0f4a484c7c040cd89ca3672031c4870a0a479a01ccf9700c63e3c01c84f50a223e2c0658e61006604141f7804909260334195410581ce037c06c8f8d1b3a4e0c70440cd807214340828ced019a3df446588db0b2a04c428940cd80721434676815105120c9418e86a31ede08147cc867d2801032e6768256811f040c87f403980723e34047847b291620cc2b4408f80c63e3c01c8f8d0196501c082813502a2398402a8e0901b2066c7c2832d1196023a065c3f507de3e247c583b72589023e7be8033092601ae88c875100d61cda01cc105026a05440318039004a032c704819303363bac0478f848197039c0a894071cc200cc03a84930356032c066848702360cb41d2411b9f1601247fb827f1f1e0fe47b788cb0e721db40f785af120d00e6082813500ea013401c8f85032a066c7758e09012e51ac8e581f5005900e60318f8f07f2039c082813502a23df4a038e61006601d403d804d09260cb47b788cb008e1ce439a91190eda1d043a880391c12064c775808f8356484c7fd40399cc2124c0dd8023011e025c6ce84091dd64ac401c811b048a3d7417b81d88377032c016827f037504160318f8f092606ac0108105021a2bd47758193032a38247c284d3080211ec2438f8d1f160fe4024832106623df40828e61022203fc0138ced0cf64eec0fe81dd11b5) (ReplayFast.packedGroup 6 0x126c41f8803049a271c41b9105230a0fda126c49b011a2754214852d0ac61af48fa89cd0986422caaf83cd05c209344e8442d86964b52046c49b07ee185cb0988491072023437f43f7893612644e983f713a2128c21689d489470dec1d684a180e61622216c49b13a600e49c9896087ef126c4e983f70859122e353961310961fb4afb844b8b8e272a216c49b2726263c4b082fd13950fde24d89d307ee27549318961083720cc12843f78936274c93183f1883625821ecc59313910d2e41b8fff2c250c3632795610945093eb10878b10f500e621686310e1a0e3c01c879b0a263ffc58590e7214e596c245830b07e20fdc4f04039871e10b4165830d007227841d58341049e195c3bc424f885a106c4ef84cd0b6e55b434585392be100e61c786312cb6133420d8039071e18c4b2d88491072213440187770c320b2c357828507f64b548a883af0756093c0d981b504220d2c3c487c70ba6446201cc849203621343f7877d0eee0c341c7842d099a16dc20d82cb048a2224504803909c226c425083d90d3a0e044ce89f7202a112a1ecc24527ce0f62250c2ed0d720cec22981e30732204401a430d861a0e3c26685b705960eac1a09160861b106c216830d099a16dc4c084a109ce20ec4e881e325a1112e36d8034885b1334216859f130213342db842d0b72112c52189f6889718c41c7842d21ce21343f795711006588442887a3109220e43bb84cd0b82170c26785b70836186416586f7227a2034b5d824f07561a2c0d981b5068253242258429005d10b61c784cf099a16dc20d82cb0c621404282850f09d2158428983af075606ac1a0842d0896126434594508a2718c43ce879b10723ffcb2e91f28a1f13342db841b099e290c28045058a1e133c28289a28a1f106c26685b7099e1404318889d148613a2282c41b099a16dc26783610a03274491c89fc89d3274c91c89fe899f133c01a84e79616420493e44cf899e13342db878b05960e3c585884910a220e43d18a4309c2112c34591f313ee16e44ff44e186820eaa267c4cd0b6e2afa266c38f0c320b2c2af88151ffe58aa245c3f1138e125c4ed445f9ffe499c01a441b8836091412885b70d8e2afa20dc6a70c320b2c1c784ce83530fc44f1811b134a0fc44f186bf10de46044e381a913ad1036161800124de4ba4a66807301fa16221fbd16304a2258a1f8c9a5292a275a1a3ca07033628340a883611365066e35b86f10336290a121c7cd035e324a09ac68d068a4544489883d07821e0c3f684eb2bee0464a8d40cf8af601ca033c5c71229004e20d841d0025011e3cf8047014606ac34f813524b63ff403394bf1296583428c40a38cee1674a2584cc80cf496c7fe8064808f3ff492d82d70002496c7fe8253008e0fdc0ff40479ffa496c3cf894b0d3e04d4a5f858f008e25ac1b5872f0016033a023c2530de20ae44c1804702ca06c403387590146313a09ac39b0485033e067813485eb131c17a848a8487090c1a343dba9ee53321ecd25b04a10c9e0b28be6863313b426684ea846b16ec2df8b2a839330c4ac841ad94fa06b45409393046906b601a81c914ee06b43469657106e441453c825f82ca154c9c0423584a228420e4c1c9150629e42b195ff006907260d68a7d0d4e07245408235109a212c89487ed0ab6130c34f95b714f508d65858a750ac208d4ad489aa846b29d453e81c91502130c0058631035a1a9c387884d1006569c1e686c509cd07260d68a7d0392367c2e38a7a839306b453e868d1506158c261852d2abe0f3412f865f135607242d38a74839329f40d6868d1506130c12f85630a5a557c1e686c70cbe26ac9768383264e28441ed83d90c821af484586f30c661d7c099832d14ce08d42d984e90b6e51dc0e4894510ae126c0368a7284bf06b41a282c914cd09461658064835b29fc0d6825f07420c640d68a8304a2097c5408a7521f6212441c8a7d263e00d2128c1ad1506094453b83a104be29e40518a7306322a04855910c86331ca453e862914220b5c99142518ac206b41d0825f1a2e06b4541825f0d36130c298825102e653741e6832707e226aa0d6c1ad0bf229d20d6c4610de629f41d6880110d210342618563035a557c8fa8318881b200443482250b6e29f41d6846114f229dc2068a730ab203bca488639135619042ea87e1063e117a206ca7914ee29f42708a810c2a20042db840d23091386434869b14fa0eb4359855b06f621f49c993eb0036162416b8a110642522c165921311a1123e02c908a808f123c2708119008d019e033856889d319042d996252545139e2b0851689af1b1433d44d58362058c1ad83870a79134e1c78824885b14d421644c584a60192259c8392cad0e561aa839502c605c477d44a98d2a18848f644a38b6e12863c5803489270fe41fe8fd48907180c2fd80f1096111ee1c1920e88eb0e7c01a4473858600020cdc4c30d3639bc2878316803b00740cd4135803a04d2154c01d05510de600e83788033007400c442d803a10b21acc01d06b108d600e8234854f007415340c7803a031a157c01d055d01ce00e807284f7007413d440b803a102a16dc01d05b5090e00e824288d300742974449803a22d2114c01d04510a0e00e8282884f00744224421803a4f8a204c01d1045100600e880e878b007429f43c3803a1fe21ddc01d0fe9))))) (q (q (q (ReplayFast.packedGroup 6 0x34440068da704ae023c77a8e6d0206015c7cf814b00d602747d8804907de4eec10682091f02098c7b1409d811e3bd4081800701e6015c7cf814b00d6053ca14821f00aa4eec0fe82110fa63eea006c0571f3e3ed40a5808f00d63bd4003814f001a3ec4288821f2872501c01480ff1cda4b147d980a908623ebc0ee80112775003602b8f9f1f6a052c1f780310092003488c8751011e3bd468892c704ae39b2006c08f1dea021c03580571f3e001c0a7820d042200447c08fbb001a10247d9408f800e2ddc08692891b4e34442ee85111f62015c7cf93f102863ed427a856f1f6e15d47d98433038e091a02bcd11051219cc190805700d604340b8809d06d101ae0038d1104ae15bc634405780ae384c003814f06423eb41928f75051a00d4a6682aa80af001c01dc14f260500361da8fae800f3ca4003808f001a3ec40038f2901b2088c7cf814700763ed410f80e7090e4f2c13e92bb280e3ebc7d98da700d6015c46c40e7801a3ec401d8fb5043e3ca400380d900aa501c035403b801a3ec49f88ef50806001c794819327ae03d4709400d9e52039c9f88ef500763e7c0c9819527ae384c7d68021001a0ea4000403b81ce4fc477a803b1e51039e00394071f6a0fbc7948049000e0364035808f94063bd401dc195007501ae736806b1f6900467cf8209002101ae79480331f3e05240358f9f04063dd419684fd1f5900460e28f62800f004407385070a223ec479480d904463e7c7368fb507de3ca40a484f5000d0046008808f15de3bd2047c0e71cda141c7da85111f620fbc27a8223011d00ee1908fac8023088c79480d909ea141c2888fb100923ed41f780e700e6369c73680331e523ed40a48fb721fe0cac00881fd0b120c847d7803b165d039e688825681b3039c06f80d91f66369c9c18e128447344412b860f15de01c210fc3f9036e4b147d940e59a22039c07280d91f663e04709940927ca18ac21f825b08e20a549d341c59f3e3444101820d04223dd47c081c51f750776024805527963ec20e3c46108c6510c70941c5ab7a0714175812320d906de1f783f51f620edc7d740a981524b1a090c4c3047d001e019852721fe1f643ee80070e9a44641a181208077101c07e803a8337245c16f411b8532516a07ac02927a102363468615216a193a00dc617011a006c31980f5023606140cd81b7141627bc346854f24a225fc41f849b140106de86b89eb1b3e171c4f2419b8c66185c5068a090d4e561442687ef0c9e16fc18689fe830b02340cd81b701ea046c0c28a0d011a10a40e381dd0d6e0b8484541dd8782278c4f78439210e46120e3c53901ea046c0c28a0d0d36477c16841b7830a046c00d8569068e27ba0cdc0cf003a3f920c2c185011a185c34d9613109a1fbc1fb95c0830b03d400d808d033627848b7959d109a27fc3f786b5036e19140c2419b8036023435c90d713ae435c8b7959d109a279c3f784770b6e18cc20a87bd08ca0f348f58185ac2200d20b9c69b0d6621a4400846900e646948fa9243251e15ec19095ef02e6071a08dc11b03ba006a07ad3eb0d3e156c0cd801b0c6603d40c28a0b0e0a27ac2f9862913ea25b42c5821f24e626ba10fc22d2b321e4c8074185807225b4314870481eb006c20a8633011a185c10f80f52c260614426884b006a200c3f787832216193c16682cf0b6e16fc2e6824f0446498c11c878b132d08e63538691068a0b8c62b889906be0bfa111d613109a1fbc01c830d12d103d620a86330c2e1c1431480f512e201fc21e811a81eb1bbc128822d01ea20cc4fc421f8036023410f87050c52088c4d9841b12b9088e38286290be610541ba82232be6094440b90cd047227e48cf928713ca4da44ec423985fa49cc4cf42238e0a18a42f9927312e1087e31986170072584c42687ef2c22442c3278035056e16dc2df821f12ba0a844b4421f8e1659220cdc7290ab6088c0cd85390afd066e10f819a8447087c2148539033622e407d84b910ba103c606419b833615a210fc62925d620cc0ff8000819f15dc06741e192ca00f601c89ee803710a40f089d3007a274434c824d13aa1acc153801b0e0a1c242f986290472468c4b082cb0de21a64144837b0d66128c1d692132ba2088c10f828301e22342153c1e113a600f44e8824d13aa10a4153827f05860004b1384a2854f00f44e881e113a609344ea837b0d6600d432482a6849b023430b86312c2621343f7824d061a2732126c08d0c2e584c42687ef2a42272a01ec03d13aa0fc401e81e113a62754931848b131d00f60f089d3011a09341ec839b292e258431288192132094401e889f03c654f44e643d9811a185c4d18833006a1decab0424d8c6218d408d89d483c309344e881e107b2275422586352a1a00d2225c24d13a2112c046824d13a2185c32788171072402224dc7ef06190f662258d9e849b0f6412689d5011a584c216884d131e1fbc351847707ef16dc89943d9849a275431883d9138d093612681e1075a47d434d84c30b22317a126c1e1011a10a4042824d0afe160c07d84b9081e2002126c27b0af63f920f0c9c9014227540f08563138d07868ca86931395023624c849b07ee1bdc04689d5049a158c4e48085138e153c8cb89d1003215bc0f089a302e24d02126c24d09360fdc24c86170dfe15349ef857f0a722742126c49b1392) (ReplayFast.packedGroup 6 0x43ec3be8849219a59440b0929724fa256a09fc999027e15342ad899d08b204bcb09899e827f04bc4cf8999027e262c0a1899d0072256c314823722c60ddc3858995031e19cc23d81ca82872664097899f0c6218540a38143077226420a1c993028e050c2a7898d029312bcad741478d2626520a1c999025e267c1a5959e827f264c0979495133d04ee1888006827300e49c9895a825f1c344cc813b027204bc22e8006827326645ec801b131a04ec8d7899d131e04e44c88801132616dc31c8151132e47dc4c5413b93322f6400d8559131904e688785f302721ca44ce41399332467c01a82c30902264c2b1898f0e1a18541158001131649bc0978535299a0de2097c99f031e1afc939839b106612543208997020a0b0ca4b820b133904764e1801b1409029e9109366803f1a7c04986f10d0a029c203801e81ef36140058c1a814f024c0938029098e31da049d5b9089a1a841ba812f012603dc5168b0d014e06c40308b2302e215446bc92911db103de07b949501ee04bc22686a10126047451c855102ce56e41ba9600823b03dc049812f2b720dd43508171023a0bbc4198bd9111e2a243a48b3a823b059c5b58551038103de04982f72b92024c09786a30e0a17ccadc83750d421134378822d16a601840b880a703620d6c3ca875b0312002c08c80f71836361441740f781ee02f40798588812704bcadc83750d42113417b813f02761c34318817102720b2c03f80451e161544514838f072a047404994a1030104ee226813b027e04bcadc83750d4205c409c8143060220cc129414382e206bc4508a52827704bcadc83750d421134165813a827f1a84226814d025e56e41ba813b82e204e600085d916c653340de412f8d421134082812f0272257c01c8833138904e6adc844d025e0dd409c81e1082e0bdc378892302760a040d484bd0a96572c8d489b2827707840d7816b007222a209cc44d10660412097c44d020a56e41ba8833067d047637883a105ca1ae41a688b124da03648e484e31136547c2ed410585ae000401a81ff040903d607a828b12a503fe09e833481eb313417940e78d1e420a072c15d08fd038e2a9823281bf03a413740d982b210da068c3ef092502be305848281571bd417a40a9898611b204ec2f1004e04342a040878ce219fc343867909860ad419c407989de36ac06840718cd62ce2035c3eb02f501a60b292ca809301246a484e4809301240de406388fa178c241847080c305940b18b2280935aac497404582c622a201bc0772d590036a7f86b90d11001e003800d00d63ca2006c007001a384c06e8068801b344427280071b4e038c0344007806e3ed400880071d5e344400680631f7213e47d88061008a01c40088e6d285222540244061806e3ed40038eaf09f23ec47dc84f507f20fd40304045801a018c27a8037000e3ee40438e131f6a3abc27c8fb1002239b409c8033008a344403c8f9f066a3d8c0ce8ef50ade31aca0d943f0aae10a4315825d00020f9c833820d23ce1cdc7d7957b0d020ecca48408780220aa446340799f720034008801d2d8231aa031c00d00c600dc7da80071d5e004473681390a4e04bc3eb4063806e3ed400883f907ea0ff40db8fb31f5e3eec99981eb088a31aa006c00d000e3abc00887571cd9003601b8fb5000e3abc0088e6d020204e402284f51f7213e47d8811d0ea200349f793c900c3037c7d9400d800e3abc0088e6d020204e408e87550fbe1d443d880371f6a13e47d88fb909ea018429586c7001a3ca40318f9f2af6080c12a8f7480c701840fe815b00c63eec10785cf1f0203e41ff85750ade3ebc7d980af1f6d018e0ad80071d5e004473681010272102c2028fb3053610847098da7039a15bc7db400d835600dc7da80071d5e13e47d88fb90e3206440cc84871dea3eb400691b4806f023c794806b000e3abc0088e6d008a1c640c881991dea3eb47dc81df0ad600047db8087006e023c79480071d5e064477a80791f663ee438c83ed07e63ec40318fae811f15cc7dc4087840208347ba831f1f3d01c6272807080f3001c38c94671f710046047801100d33ecc2ba8fb88023023c0038eaf00223bd403480ed033a384a006c3bd054a00340004011802201a69c3808e8023023c7dc80871f6e578c351801100f2035407c80ed01e600047098da7006210cc2b980071d5e01147da813f07f201a47d88a2507c60f7c230809d2991021e054808e8023023c008852d010e578c35191df015315bc7dc40879f723bd40088faf0a5a3ed41fa80071d5e04fc27a808f0a4e02a43ec8da70e7e021a008c4df1f72001c7578fb5027e13d404780450152369c01885751f660fe40718a230a4e00443ec939b0e7e000404382071dea201c7b14087810e15d42b78fb31f6e10cc07180aa8153001c7578d1109ca384c9ff85b4813b083c1008fbb0b563dd2047cfb9000e3abc794813b008a01ac1548fb70152369c174809d09be15c47d788e11f660fcc49f87690f86129425681910e321184166808f1de9027679480071d5e162406c94670139037e0828fae81b3001c38c40a99e52001c75793ff013b064477a408fa35a3e02035c0df01ca369a02bc52d06f101264ab8ef4801b08047ba40079f72001c2b98007001a01246d380e30aea3eca024c00d000e344427285751c2603747d9400d9f6a)) (q (ReplayFast.packedGroup 6 0x198421281130b91012695d8aef0b9100ce00580e906b200cc024810a806703a42b084f5006659d4055815502fe130c26b80788067002c1ac92bb00aa23c45ad85750ae603cc278905f028a3c147768e8b1bd20fe406e968d029603cc6348e490066040419580ff0a52083476f8ee3000209b414b414582fa5a3471e819d1b9903a6005856106b2144409d857503fa03a412b86f51a6e324c695817f02ca058c95d9103162903a6100813a805b01540748f051c923bb40198145005902ae0558e49030e35fa0bfcc9302fe3042100c00b029e141c2868bf1014507f609d814f1a92095c827892e83d72bbc09dc179027505ce26186b7026904e631d9363222d04d647a80d4825f002c09a40a5801604e2049c51529a1023e116900e80f740a4389403d807a257a031c0630149011e8568a64807f20dc01f401f8702002e0058093008d002e34f918b019e002c00f808f09d9007e00580cf0e0a18a4384809302e6007c2ba807b02ae5304629812f07490786114968f234103de2eb8fc2808f156c00593730b12156c9f5845d01ee011a0efc523094103deaf180f683bb16dc2df96490359076e56887128127156c04941d786e6001a0e6d1b50091072e2a9816523264e020e3d471094105262ac8148838b0e441e880c31c2d07065bb8540836f361401b85de833309dc7a7403f8dfa1bfc32d865d0bce00fc1ae4193a1ce2c2c5dc85a7170506162a98606817705ac05d883727be179c0c24191846a18e20c4c61b13e506162f2879683030e1c05d84bd2ac620dca78417ba4fe01ec8134023a832008c0ed41738016156c2bf858302aa007a0b3c50309ad056e2a985f482b3154c215414d8442220a0a1c4e516b505061c781411246050c1a68a0b03560d042339501141a25c434691f310861e8c1d882cb140d050e1c1892302820e3ca7f925b02b606ac1a0834f0286051c0a6944300ba281c00d89c52896283434a965710861e8c1d882b721421564773414d82b6192ca66905f01da42820a3c449084e281c00d89c4828708f482f80fb02b6533482f80f301da281c15883030c02192c1ea818513aa271422d801d2bdd05061c58034827b0aac1438034815b09d4056400987ea002209dc257078d02a605480d4800b056c002400d82b649b400641379ade0be46c840ef8d46486203ec07d1b6a15d46df407d81de36f40ae8db7027606740aa8d5f1ade518c3aa87df1b7e053c0ae813700fa0fe429384f50536217a09dc14f1ae903be00e8dbe81ab01e4051855b26e603da051c0791b0a00dc2108005299a028c637801d1f51028e051800101aa007400387ab17ad035663587ab074630f2051c0a317ba007449780ab82fe05f46b740a39c9235fc0c3892f003a2f7203ccd85024e00a402c95e3037203ec07680d5006e108400294cd00f2015400084f11d163bb46bf813d041a00c4787801d0ae63c2c782843307f2016c51194c9285e3c0203cc079033a028c00e8e3081470164085817f1abd01e602c80791d8a05fc6ba4079803a3b22016c20d1445005e0a08f7e801b1ae4b0d80059b0a00dc2108005002e2f7400b800d0622342a00bc03706a6005c016813b001900b634d801d0ae60c6200bc03706a61ae43c2869b0ae6007400281b901f603b46c284210bee4bd4077800d08465a4c16d802d002e560a002c03706a606e407d8d850842578c00381712192001400e8051003a1ae4051869b01560e0404f89790795001601b8353000e14e40dc80fb000a05c41b287cd0d7212ac2bf4005806e0d4c0dc80fb2bc6001ca668d85084203b4028857902e20d8c86483650f9a1ae406a859d0d36075c03c878507022ddc0a380050285051e06a925707be050eaf78dbf1fca39ec7f582491f9e051447b41419b2a061c72b413f93ba2e742a98bac811f0cf4275405189d65b4c047805109d614b429c857305aa23140b88b7706c6057a047c08f09d50146275857300a205c4b6988c480a313ac0ae81b901e631ac1b984eb0ae63fbc27585731cf613740be943f1e1d006629c8018804f008401386c500a100b629c855903a6131c34d8c2d005a0c5c2b484af09d60f240a18141027d050e2ac84af2896527c8968141883e25e40598400827f512c09ac37f000d00f64b5813f12e215649b9896f007a25842fc8565047625b41e088e500fd00f609a813f12e211840a086bb0079050620887b8807b00f409f897108324dcc4b7814112ba202c082413588c204fc4b8855909861af42b1852d10fa01fc0b9896f12da171c09a82c900b904fe9b9896f00fe1a4c4b5814d2c2504be1b18046807b00f49b989ec807b27a401e89eb12ca04bc165806713c904be4f4812f13de18d4319803521ba272201ec9e912ca00f49b98007020a45341bf412f93d200e44b2405d80ba04bc4cc405d80ba04e61be8006825f04bc09c899e80bb051c02e818f027e512c4ce413f85da2664097899f00ba063c37a81d7132256444248839028501764cc813f131e04bc4cf86a700ba26743469585029b12cc424405d80ba163c4c8405d932604bc4cf86a7027e263cac28849219a017401a84192a864d9a0a3c13f131a006c4cc41438436265202ec13f131e04bc4cf838d00ba267487d8849107245444ca405d825e267c09f898f00ba15347fe84e712b50176097899f071a04fc4c7899300ba) (ReplayFast.packedGroup 6 0x1245d98565163a0124a868bb280934064144400f906601240a287e10ca2187c02780d1173a2a945dc83d1018651fc97380f9251e15d4099800e81f303e41f281c681f3389c79e8809236a09a2027c049028a187c5c14049828a1f84328861f009e1afc390801d025203e41168049139d03e606180f9040a27ec2a98108825308a401a80498aa605940e68aeb1e162ddc02440f9818603e409f89dd0213073471640f981861ac41e88ae90912078c094843a809f187c3f0814501f22e345478b17072205ac0848efb017e05b40be8fc326620a1c027817b0b9105f62db8801171103e630f86510fc2051407c841902fa06b454c959b0fd61cac857884124f105f630f86510fc20514061810913562c6c31c85b7032220043974109872205ac70f91b51df503e611682350452081410d84190212463cacd400f8be62c8c5528b8301f20e44061800f07ce386c70c8e15085e2d4a07ccb23173a2a945c181c51771013e07c86510de61afc973857324de51a4027866f06a228820bdc17b02e21944a0392e7003a05ec15b861f24de4f4c16480ff07a6273c01a89e90e9226b20bdc24124de1afc3f0865105da49c493f8540828b1944042861f0066051405685c902e2194450186bf0fc205ec2cb404f8d4619cca3492e9009e446c19b41458ca2021409986bf0c3e00cc379817111e20ad435180a482671afc3f0865104820bb40e0927081a30074973403380664a3c039408b920a022c0688fde824f3d2cb0b8fbe8247283c1b18940817302e4113411f85c646d41b84049809202b208bc01f000d03ae1cc803481cb0934505868d0c42105c2a79251232a17d441f883713c626cc3da91050dea03942b0801d2306151c29684c102c23fa4aee90ff1cf2095c085925b006503961268a0b0d1a494442187a30c42153c2fa89b3232a278c072816124b600d407580dd1fdd03ae1c581ab01d60adc1d740eb9416000415c897129de0174a7f83451f510396126854f14161a349288837220a437a06dc2ed014901565868055162605f45838095134102a6175811680ab1afc0be8b0d00aa2c3c346918116062c1c0c289a080ab2c340be83ad0bf22c1c359869b2c3220041128055234a0074b0189a080ab06b416180012c4e51a41e184a080a327bc016c051005a01cc02a80510006160a02ac051005a01cc10880550aaa2d6425082b30b050156028802d00e606c47a5402d8a722f1c29181b100a2001c0168cb114a601549098edd08820dcc57283451e460c8c1908435044e0b841e3405584223ccc1c3838b16522aac1b9889f15ca2ef45e186a901d501460288ba100aa2f1c35582110d1a06ac4908925054a2f0cb2b883f107a210c40187ed0f46114455580a90f162ef431785bf2a7a082c147953709ee02341a486ca8153361401b85e080ab1ae429c800d801a5862028c0510d46130c001828109a21f340d78c8c80a3000c054402d836208441228007025e32c400f802d178e1a341f08aab24b60e6402880550b9202de577866080ab139404b8425024605ba028c01d1e9d00b61228bc30596000429c81e109410086014802102662152012cf0f1d920674718401998d20f1c0558b63252203cca04800104da02dc02a802500a200647858e791c5a3d9c06d8207024e56fc73c8fe9023e0fa490e401981560f1c07980b700420144634929104e22d8c0009409003203942b985750ffe19b438d863720be05140078e8b005a5814782412785ee0be40028fa681cb02ac1e380f3016e009402895bf01560f1c07980b7004a305c2bf40198032000c296812080330064a0394092d1a2d6a00cc52d000600642c180fb01ca02dc01081270d46477c2038037010105fe055825702fe3522055c0ab125d0196154806485d314e43fe81d285c708f490040438086305200cc0030afd002e0058018827f002c09f411d80160472170c00b06b10abe00582ae82ef002c0bb40d78016035a16fc00b0b8901be005806e85b7002c52c42d7801630ea168c00b180d0b1e00582c6859f002c4a142cd8016296a158c00b2aad00be005802e8557002c1b642a9801645ea153c00b174d0a9600590da8543002c44342998016252214bc00b06fd0a560058a6e851b002c58c428b80162822144c00b17610a0e0058b3484f3002c4f64277801625ba13ac00b13c109be00589b084c7002c4ff425d8016274a12dc00b138509560058a0484a7002c444425180162f12127c00b15f109360058a0c8493002c562424780162faa11fc00b152508ee0058ac88473002c5f1423580162eb2119c00b179d08b60058b928453002c560422380162e6a110c00b16e1087e0058be88437002c598421180162f22104c00b178108160058bda8407002c4a6420180162c020fec00b15c506560058b68830f002c569417d80162c420a5c00b14c5044e0058aec8203002c4fb40ff80160df2077c4b7096a1002045c3fb07fa022a074cfab1de2065479340dd8a5a01ca051c6bd0ac6443c8cf848123ea17cc301852d098659f4164800b06fa3614a70812f099209e4079939680f31bec41b8fff2b2220fc3f7877924ce426c1c18a9b188a2e92019d191251e1622001c00b0ac20d6401980490ae6001c0058171009201e4001814f014501e6909807901de00142618c0909d901e63e682812bc5012600392130092))) (q (q (ReplayFast.packedGroup 6 0x21040d8855302ca44143ad825f02b2062c0c68baf172a046426180030a5a0524023812101ba001c1b980ca80df0154009861b17a1015602580130306004c4f9869300aa004409c913d0df6273c4fd8837092e117a02fc01322a22f42025c05f00de212402b804b1785017e0098b9d00be20dc7ff808f164603e404d405f80be004a047d0371ffe004c047809ba21a2f0a047c3550026003c1cf8aa52afa006a037c0131072017e8a88bb680970e3c0c9401380261b1402f82e500961bd428e404b843608240259495043d017e009805700be093c397821f06d6095202fc0130a6a49b412a800302e60de2009c05f0412004c07c821e802709540d88235011e004c0b0838f00de15342a88195083e029c11481ef109a212c424884f10a2200c3f690cd0ec21e8c0d281a7017e026c321849f188e052a04dc08f095e004c1eb93ff05d20814119801302c208d439782d70136039a053c89f073202840e882d701ed01be1c7801302c208d43e487330452227c037408f8026058411a822d011e087c6098208811f03e402fc1710027004c10f804b8d7e03e4007821b073e4604114822d04aa010e0d88790802708240c88185046a1abc0be804b00260f347fb81a30452078c1cb805f0fc5004e0be8191046a010c42490cd26ce105c009805f882e065420985ef030a190c11a80ff02fa56b4386805f074205b424f82a880bf496c0fc821b18f2023c2b3814a808703fc92582348027067411a84bd0d5e13ec27f812b025a167c07f817d2b5a06142308299040606542578f0300be1f143e0876b0086004c9b3872b109e0e5c853822903e217ac92d81c3106a086a009c299040617bc00981e5038608a441a813480870fe43578043255a030405387630bd24622025c209033a08d425e80ff0d5e0814873884d100602ec27d88270a4616dc16b86b90095030602192ad034d02ee0c2820902fa08d407f820521ce21248669367082e0654257841d082617bc4278761017612fc426880300de1ccc2a6819108c21abc14c8203031208a4060883b207e1efc0a582bd058216dc4bc963d094e02cc1e48ee105ae100419786e2831308d492d81890435030611a83cf01fe439c4278761053208a40f381e9035241fc06081b5034d06a607f81a5036209520d1c6432545067607f82350d5e1f3c3e890cd10960e5c85382290bd2496c9b3816b0435064607f82350322086c0b595ad230d0646176925b03220dc20c2c18504590646114823708ae052a07fc70d071203fa0c4d52504a9061611a863b0d5e0e3c8538849219a061410d81892b3608220c4c4190411061631d82350d5e0e3c853884f0ec2496c11482550b3208220c0c01d084905f60b2825482f7043408a867503aa3024992404f8d4e1abc027416d8452479411a4151876e4be20a2c5b10cca15a2072c6c50b0a0394250413f89ea58fc2d240ff81fe04d692d821a80c305940b1806105be11040348393135504ce34a943b269e1ab444f89fc815b17249f880ac82533f0471881a31d91043e414943d021d0426007839b002103fe10f838d045100fe844803e81971b1409a40a18dea40542b3801e80ff496c0084045812e43ca013c6c511d2132c08680270a86057a01ec0ff019601fc4b8804500fe00f405081bb148903fe4b2807f819603fc022810900a2292425e81650a8a1cac420920300fd04261c7927b04621cac84e8a4c81ff154c016804514824434424883922a201fa022c4c3022e1a8c362828109a203343e6801b008a31fa066c0cd052d0396283815e819b150c00f40cb801e0e6c09740bb836604ac0d240a3ad1a0b1a033c6150c260402008c0a30036004405d825d04f2019c00784bd2cce11d205dcbd90147006c1268011292a09e202ac6150311006e00d804d8f760292015c3ad0055006e05180bb000e03fc02a82e50d46006c0b881af1926013200dc0550022028c00d89d50d1a06a40c089ee8037006c09780cb1066014406680e51389033612185668197028c05dc0110712110c386833e8147004406680559066006e00d805500cf06a402bc0a30ac6015a02ac01b17b2004401a8385000e03fc16484bb00aa186c4fa80bb13c9015602a89d1045627aa02ac3850d1a02ec14889e88037004401a801b141627e430d81af2a55006e01a80cb00220e1461a88490022525441c915113c90046008801b005749b4052401b8a7200460528109134609bc4d689af0d1a595c00881a9107e269c20c883d0d561fb489486330dd2219443182f713524d2c2e3922917f6529c4468067011a06fc24e87670055004613789ad135e1a340849657106e3ffc00d8055134607b429695470ab2130c4d992190b521af42b1848f060a0042084cbd9136626bc353826f2416212441c9151135103464b282770a9e00f2041c2c303ea092400380d1035a020c1698aa681a3092430a8373031e1a5496a88371ffe03e456380d1161644f40278a910b4e2ae207cc39b001d034656381c9049101e612281f4809f277c03c8b7901a2013c5d940d1801e0e6c58e872f00f22de41448151173d01e6397807917b22eca03cc289012a2e7a027c28917762e7a024c049073201240278bb30c960a240688a470c460a24397863100f21a4c5d140d18512161c8ff8053031e18842aa923b106e44141938b9e809f0e740074049963a) (ReplayFast.packedGroup 6 0xbc1b84049808a139429d8537009203c42c24049905e0044a77829d01a21b641738081122e247415c80ea808b089c03986a301260cc413540298ffe044416486a300522ddc0a7886d0076361402286f529de1d7c16e82ab07c6180c30684910ad2011e04d8f0e808b053c0dc80f316ee501c00880450ade05fa022c0f317b900be301860d005e480201fc6030c1a0b8c11e802f815e1232016c0450a16140c074894f019a059c00a80a4804f02a40cb4015802a009c01680150732012401783bd000207fc009402f81f2012400a8399006a075c02e8383005e011c009402f81f2012400a8399006a075c1c1802d00ba00bc0618de924ce212441c803f051645444fa403f868a3164706832116a100be02e89d513a2097401786a7007d01260168015073203e40eb86f5011e012402580d5029e0092025c6f503ae03e400a8399005a01240478a0f00b222ea024c4e5251e034c8a0403fa4ca212441c863d00ba012c8f691510952179c2f289f524ca21443d1884b0fda401c1a295f707560ff44e5820f24ca21343de877d0c7a030c0e7846b0526037c2d085d0805f10b412e402d802a0e6407c81d7046e1bd40298561003a004c017862b0b0e419c242862b095e540c05980b117ca0e0c024802d01060004a7080b50942137c463402d97ca0f0431584af2a0601b4016803f000e099c038406d86d60d5c2218112809312bc1c1805d006a0c2c023926710961fb402490070a461284a70968d036e4e5c000808b124e096416282bf02d10126216828a805f0e0c0368099005e012402e803505b60c2c0ff80470c6a0a1418a849903bd0126024802d0aa615441104049888601242a884d3030d02667a581b100ba00d40239267109220e4364827504f2214c12d406da9c200040ff80d502aa01d400c92c306c631aa029c013002a0e64029803500da5384239406d802a009c1bc806d002a1bd4113833101ba1364049406d86f2148c00a839900a600d431a80f90706075c02e80470b0a12bc7f78315005d014e00a839903ae014c25780cf00da0de405c81eb187d01b646080270031014e00a839903ae014c06a94e1263621da029c01506f2161426d88bb009f484c00340479416521c126402786c6001a00ac047004e09fc176823706e2013c00a86c50b4e158404e83dd02dd0056027801505da08dc1b886f500a60b84036808d8b9213949158107084901b6013827f002a0bb411b837103ae0164086927f15de48ac93780f480a7013c00a82ed046e0dc402993e7055e160a029c199009f009c13f801503ae53fc01b80d5029e01b2023c1d7046e0bb41b88027008e03e400a805304fe013ca7f803716ee01b612081fa809f014c0d8863d009e4c843ea82b70682023c1d3405385da09fc08f805300061522023c2ed004e00540eb804700a606c41c58f3280a71b14a7f80d502620ce2023c02701f2014c111838b008d014e013801501f2075c1c5804717322df456c90450f3a433412f8050808f0bb413f811f0186387a013c027002a075c0238053052a0dac1244053802a009c0c1804703ae0e3c55392a714d1011e00a80470306075c025889f03e614840094047913e0054176823706e2058407c804700060a9c04781b1071e482c03d884f056e1d8487a9256809307f42698250808f0e3c7e04027802a0bb411b837102c203e40eb802d00a6011c0138201048e0d140d88f4f29fe3ea2013c01501f200b411b81d70096154c37e8837220a0bb41b881612ca2227c0138b99171e2b649bf8b8a804f005407c802d03ae012c2a986fd106e441412f883d0fda227c0138add00922ea41a295370025009e32586f50ace08dc0eb804b002a03e401685530dfa21043ad953f023220fc3f787b5113e0bb41b880270932004c036808d04e62f52036c49916ce10e41e080cf0131011e538823b158e011c2a986fd106e4414b28825f152a2a7cad48abd26fe2ad2029c237002a000c07c808f005a0bb41b8816103ae1bd4009803f113e159c02982010472091c11083450d2254dc402832680a7012c30a84470396014a01fc23b158e2a7c023803e804318c430a8132802b030405f801d01f20bb411b83712042075c37a80152bc653fc2b985751b0a00dc036862b298a05bc010817b014215a2036d0c9243900562e480ad021a128404f80150ad2280c23c861d074900562e4810d02de02b42508059003a432436281310a1a0c4c60b842700da085400a406d827a084c03640c1817e0074176823706e203e40eb8097284a03042b4944301c9030605f82ed046e0dc4915810d020e025ca1286f5003a43240eb82d90c5603042b98d85243903062c4815f2b7e0b5205fc2ed046e0dc40eb80bf29fe030401d81d502362f5a060c0bf03ae53fc09490e917ad02fe2a482ed046e0dc404b816f021a0662038c0010586004a00ac66b002a01c205dc821006902a617d8be0811b18bc2df808c814f222c009409b9f820684718408f800615a2037c03904ed017e13f840c80ab0b2ca67800080971a3434a818e808f1a443468294807f18540e540218d8a008200dc4c70151004e00980470036012c0b280130aa6011c02a803f0026186c59540558096004c2a98055008e17d437f8837220a097c02b8b1a80ab011c02a804b00262ccc503806f02b5011e02a804b002603e402f8a07106e)) (q (ReplayFast.packedGroup 6 0x10a00cc0051b0a00dc2f08005002a00c401980a500523614006801b00321e2c0a283a1053623c200cc005002a00c42ba800d00c23c4402c82cf00325382006c005002a05c2002c02b000a15cc35c800c800b00ac012800900620d8c5bb8373000a114a015c02b0a720de2015c04d05da0dcc01582b1007e002a015c04d003a1bd41b18042804b00941b9803280430314009401182ce4f9a007c013005e004407c802104ea0934037804f0d5e0e3c11b802b1f820bb435c8371001e13cc7de80350b6e1934187807b089e06ac05684a0806b00bc00880f9004209340378237005609d4b0982ed06e2013c35c884d0fde200c318813f04c6227c03380ba8057004407c8021049a584c42687ef073200d40158067104100ae0108067020200bc00880f900420934b09884d0fde09d4015805d073200d4ab0804f0d721bd4161800124de1494a708039071e1abc31886eb0542094c2c5800704c25af403d81db026e24ac0d9808911da1e02015c01101f200841269613109a1fbc0278067008a00d461b882080430044003802106c600ac1b9807f020900ae008800700420d8c016925b006a14e402f402180220bb400880f90092011c010805d005a0ac496a8539107e017c40180350d72227c3c28a010b6e18bc09f4021805e00448ff8105007600ac11e82cb06e200042ec927f00421722023c02f002203e402489e2805f00441b08011002a04140238011009600bc80a40478022005407c89711416012c10c82cb0416011a025c109049a012c027c06f002a0042025c3610021011e44f8a00808b0e640084021a456041c0ba400f80260114010857128921f3400e800f04ae074a007c00f0aea0114a3385c924262432022c02101de01040b880f928ce003c02382b7009e012cae8815708f211bc022404f980a085c10e92130279012e2248147023a01260178006808f00842b8803da4da045a010c041001e05c400a80210092004a010d4670aea00740278126801f519c2ba801d001e05c40108015007a049a010c171001e519c2b88575003a000407e92e90732049a007c001001e05c407e857100420e6497440218f9a519c2b885750b921ae434d8264801f1f34007825702e20054a3385750b920004909836729820534016400f808e003c0208171002a1264009800101fa012c02e801501a20084505824d08aa27e2010c01505a20a14353828b004201e2025c2e50335011e0b8801506ce000407e819b00590106027803f8f9a519c2ba803f04ae172201fc571012215d40c0403d859a001a016c03f014900660098019007a06c402a812f07323ccc1c780510aa63d2c063801d00e615240168198803306c413f80150082023c009801900d20b7c0b181af03ba367a00cc013002a05c400e8edd192615d42b3801902aa06e4a6687f7112d010600a80308067000c018c171001100be0088039085a01741b9803c8057015401e401b803600ac419801301f200440b181b117b249d4a708001008205da015c01301f200440d88bd90036003c1468833035a0b0c0618001077a53846fb401b802603e4052800f10660b9416486bf17b200440d8802b025e001c30a83830de600bc0b893df001220fc4218563003a0aec40187a30062010c01995ed29021a0c54b85750052042c1a095ab00361554051833b15462a1c4bc81f7066500ae00980f90055010607c804102d6029407c86f30d4605c40048057010a004400e80430aea3c0c0238de908c63c048f38a2509d6524409294cd112d011e37984e501da02ac09281b8808704ec0a181bc808303e4419823f01ae541c008402f81f200bc592801102e200242b28b85008620cc553402f805e03e4018c01102e2580c00e8008805f20cc12480f9050608bc16184d5051500961b080a4801300bc004814f1a9e095c6c2803708422f74017804b0012053ca668025000200c419085230662496c01a82b90076586400a403b807a09da018c011005e00246a782571b0a053c01b842117b900960048d4f04ae009402384e517b900967e0802f001e00240a794cd1e1e06840a0803b1c0e0e8c705400980123c3c764819f1f810026012802f1a9e1394b558bdd005e00dc9d780411e1e00bc6a784e501da06e403e8031009659ecb558ad5006e4ebc291857f1f5200047648fef00c60834070800900b63f3c0a88fda80833c3c0178d4f09ca03b40dc807d009659ecb558041019e000473d81031f5208340708fe527de39ea025c04b005e00dc6c28d4f1fd615f41e28535077603b402986d10dae0ad4012405390ee004a025cfeb005e05740dc80ed1e1e353c04d802500a6012c00a801f1f71016678180a7000100be6a78379005e0c24507804b014a14e401f404b82a6012a029c153014a012e3518167066219ba01fc015022d00be0178257044d00be017803f014a1a8c02580732431012e296802e807f089c017804b0a6a005401f404b8096033c2c1403f82ce0bb4284801f007e0dba025d365005f089c025802f014a1394029930101d20a7c194832100ba0dbc2fd8603054608dc258807703b2229a029c0a5003e005413d8584809700bc052827d007e42e406d836f00c617cc8af80a5003e01160678015093e14e4275833d03a500be022802f0b05012616580d0805f0114272882f00220b9c35180490126496c3618331077e) (q (ReplayFast.packedGroup 4 0x3341a680868013000c0048005000e50fc0b880f9202a0f6c00b8015002500260038001000a15e401e4007800209ec00180010d720014003809727ca05bc08a8107019a0bca003c0010d72000c0b887cd000e002406c801100821282004c001000605c417482ac800f02dc001c001000a0024001801d000e15d42b8800d24da496c00f948b00160f4a00ac005055252fc04a8608801b001414b830707a64f94005d4070635001e003800b0001001e004801d000200142b9926d003e029406a82ed00ea0554035836f063a02f2000c0050002002400e800d0aea001c00a81552d1a06e4a668021049604bc53080f9003100560008009001a00dc00e8005015603cc82f802312a90036000800c8023048c0134007800a045a000c013000e05c407c87cd000a00640168399113e004401b9609036e0004067887680230de40088198800305c407c80190732001401b943f2c12000400a80fb1182417c61e83a318dd00560b880f9000e006444f81b7006e0014b048876800f05c407c8019073205c407c8013003208f4016808f003a010400a8006803300140fa80650432038c2624015806e0014b048497181e03240db96ab021d001e00e80410f9a1284008808c800b001c0028012801b002400e801a800b001400a8031003a003400c801b82f2) (ReplayFast.packedGroup 1 0xf000a000400187cd02e2001c00485dd2bc641dc1b18bf68013000c002800700021ae4004801f059a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31481 : (runProg 6 (evenMask 217) (s31481,get4 s31481 0) p31481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  intro h15 h30 h32 h47 h64 h78 h79 h91 h96 h106 h109 h112 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z4897 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5994,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4037 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,Z5233,Z1130,Z1130⟩,⟨Z2016,Z6266,Z2016,Z2016⟩,⟨(R u121 Z2941 121),Z7176,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4520,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1313 u30 30),Z5417,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2216,(R Z6538 u30 30),Z2216,Z2216⟩,⟨(R Z3183 u30 30),(R (R Z7382 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z663,(R Z4779 u78 78),Z663,Z663⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5727 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2502 112),Z6781,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3546,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5082 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z6058,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),Z7010,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z4178,Z225,Z225⟩,⟨Z1167,(R (R Z5286 u109 109) u114 114),Z1167,Z1167⟩,⟨Z2046,Z6322,Z2046,Z2046⟩,⟨(R u121 Z2979 121),(R Z7224 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4645 u109 109),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1373 91),(R Z5561 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2241,Z6630,Z2241,Z2241⟩,⟨(R Z3260 u128 128),Z7442,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4814 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5795 u109 109),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2623,(R (R Z6838 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3617,(R Z7702 u47 47),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u117 Z1067 117),(R Z5157 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z6126,Z1957,Z1957⟩,⟨(R u117 Z2843 117),Z7056,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4243,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u32 Z1190 32),(R Z5308 u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2102 57),Z6382,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3039 121),(R (R Z7286 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4697,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z5662,Z1394,Z1394⟩,⟨(R u112 Z2287 112),(R Z6690 u47 47),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3375,(R Z7476 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),(R Z4846 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5833 u109 109) u120 120),Z1712,Z1712⟩,⟨Z2672,(R (R Z6883 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3689,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3984 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1113,(R Z5187 u120 120),Z1113,Z1113⟩,⟨Z1977,(R Z6194 u30 30),Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4410,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R Z5394 u109 109),Z1235,Z1235⟩,⟨(R u106 Z2178 106),Z6470,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3101 u128 128),Z7326,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z599,(R Z4757 u78 78),Z599,Z599⟩,⟨Z1474,(R Z5698 u120 120),Z1474,Z1474⟩,⟨(R u112 Z2432 112),Z6734,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R (R Z7528 u30 30) u47 47),Z3465,Z3465⟩⟩,⟨⟨(R Z916 u114 114),(R Z4874 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1814,Z5867,Z1814,Z1814⟩,⟨(R (R Z2718 u114 114) u120 120),Z6920,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3733,(R (R Z7836 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z4901 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6014,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4043 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1135,(R Z5254 u120 120),Z1135,Z1135⟩,⟨Z2022,Z6278,Z2022,Z2022⟩,⟨(R u121 Z2945 121),Z7186,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R Z5526 u114 114),Z1326,Z1326⟩,⟨Z2224,(R (R Z6558 u30 30) u47 47),Z2224,Z2224⟩,⟨(R Z3207 u128 128),Z7393,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4783 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u32 Z1557 32),(R (R Z5739 u114 114) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z6790 u47 47),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3585,(R (R Z7666 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5107 u109 109),Z1023,Z1023⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z249,Z4190,Z249,Z249⟩,⟨Z1175,(R Z5290 u109 109),Z1175,Z1175⟩,⟨(R Z2054 u48 48),(R Z6338 u47 47),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3001 57),(R Z7245 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z493,(R Z4676 u114 114),Z493,Z493⟩,⟨(R u91 Z1379 91),(R Z5565 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2266 u42 42),(R (R Z6650 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3331,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4820 u78 78) u114 114),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u32 Z1623 32),Z5810,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2646,Z6850,Z2646,Z2646⟩,⟨Z3635,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,Z5164,Z1082,Z1082⟩,⟨Z1963,Z6145,Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z317,Z4278,Z317,Z317⟩,⟨(R u32 Z1196 32),Z5312,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2123 121),Z6402,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3072,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),(R Z4713 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1413 32),(R Z5676 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2320,(R (R Z6700 u64 64) u128 128),Z2320,Z2320⟩,⟨Z3384,Z7484,Z3384,Z3384⟩⟩,⟨⟨Z859,(R (R Z4851 u78 78) u109 109),Z859,Z859⟩,⟨(R u106 Z1749 106),(R Z5837 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2679,Z6897,Z2679,Z2679⟩,⟨Z3694,(R (R Z7807 u64 64) u128 128),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4005 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1117,(R Z5200 u109 109),Z1117,Z1117⟩,⟨(R Z2001 u47 47),Z6218,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2929 57),(R Z7133 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4478,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R Z5404 u114 114) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2183 106),Z6486,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7340 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4763 u78 78),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1495,(R Z5703 u120 120),Z1495,Z1495⟩,⟨(R (R Z2453 u79 79) u109 109),Z6742,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3498,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z930,(R (R (R Z4879 u78 78) u109 109) u120 120),Z930,Z930⟩,⟨Z1818,(R Z5871 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3739,(R (R Z7845 u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z5059,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R (R Z6028 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z6999 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),(R Z4158 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,Z5265,Z1153,Z1153⟩,⟨Z2026,(R (R Z6290 u64 64) u128 128),Z2026,Z2026⟩,⟨(R u57 Z2950 57),Z7194,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4610,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z5530,Z1336,Z1336⟩,⟨Z2233,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3233 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4790 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1567 15),(R Z5747 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6805 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,(R Z7682 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,Z5129,Z1044,Z1044⟩,⟨Z1937,(R (R Z6098 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z264,Z4218,Z264,Z264⟩,⟨Z1179,(R Z5300 u114 114),Z1179,Z1179⟩,⟨(R u112 Z2061 112),(R (R Z6348 u64 64) u128 128),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3013 57),Z7261,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4682 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1386 91),(R Z5582 u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2271 106),(R Z6662 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3351,Z7459,Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4824 u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5814,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2660,(R (R Z6862 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3647,(R (R (R Z7753 u30 30) u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),(R Z5170 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1969,(R Z6158 u47 47),Z1969,Z1969⟩,⟨(R Z2881 u64 64),Z7077,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),Z4302,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1205,Z5360,Z1205,Z1205⟩,⟨(R u106 Z2167 106),Z6422,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3086,Z7298,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z580 68),Z4722,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1430 91),(R Z5682 u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2357,(R (R Z6710 u64 64) u128 128),Z2357,Z2357⟩,⟨Z3417,(R (R Z7488 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z882,(R Z4856 u78 78),Z882,Z882⟩,⟨Z1782,(R (R Z5859 u114 114) u120 120),Z1782,Z1782⟩,⟨Z2689,Z6902,Z2689,Z2689⟩,⟨Z3719,(R (R Z7817 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4017 u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1122,Z5207,Z1122,Z1122⟩,⟨Z2007,(R (R Z6230 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u121 Z2933 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4494,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5408 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2187 106),Z6509,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7359 u30 30) u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4767 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1499,Z5707,Z1499,Z1499⟩,⟨(R u112 Z2485 112),Z6749,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3527,Z7586,Z3527,Z3527⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4889 u78 78) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1828 4),Z5962,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z6940,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3763,(R (R Z7851 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z5069 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6042,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),Z7003,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4170,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R Z5281 u120 120),Z1161,Z1161⟩,⟨Z2030,Z6302,Z2030,Z2030⟩,⟨(R u121 Z2973 121),Z7200,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z440,(R (R Z4634 u109 109) u120 120),Z440,Z440⟩,⟨Z1340,Z5540,Z1340,Z1340⟩,⟨Z2237,Z6594,Z2237,Z2237⟩,⟨Z3256,(R Z7431 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4795 u78 78) u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u91 Z1590 91),Z5751,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,Z6825,Z2582,Z2582⟩,⟨Z3613,(R (R Z7687 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5134 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,Z6110,Z1945,Z1945⟩,⟨(R u53 Z2818 53),Z7042,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z277,(R Z4230 u114 114),Z277,Z277⟩,⟨(R u32 Z1184 32),Z5304,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2079 u120 120),(R Z6362 u30 30),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7269 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4690 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1390 91),(R Z5655 u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6674,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3357,(R Z7465 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4841 u78 78) u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1692 65),(R (R Z5828 u109 109) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z6878 u47 47),Z2667,Z2667⟩,⟨Z3682,(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3954,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1104,(R Z5180 u114 114),Z1104,Z1104⟩,⟨Z1973,Z6174,Z1973,Z1973⟩,⟨(R u57 Z2916 57),Z7110,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4310,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1231 u120 120),Z5372,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2174 106),Z6442,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3093,Z7303,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z587 68),(R Z4751 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1470 u30 30),(R Z5686 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6725,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3451,Z7506,Z3451,Z3451⟩⟩,⟨⟨Z911,(R (R Z4870 u78 78) u114 114),Z911,Z911⟩,⟨Z1799,(R Z5863 u120 120),Z1799,Z1799⟩,⟨(R (R Z2714 u114 114) u120 120),Z6913,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3726,Z7825,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4027 u78 78) u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,(R Z5227 u109 109),Z1126,Z1126⟩,⟨Z2011,Z6244,Z2011,Z2011⟩,⟨(R u121 Z2937 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4505,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z5413 u120 120),Z1302,Z1302⟩,⟨Z2198,(R Z6522 u47 47),Z2198,Z2198⟩,⟨(R Z3179 u64 64),Z7368,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z656,(R Z4773 u78 78),Z656,Z656⟩,⟨Z1544,Z5722,Z1544,Z1544⟩,⟨(R u112 Z2493 112),Z6775,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3534,(R Z7640 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4893 u78 78) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),Z5978,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6947,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),(R (R Z4898 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6002,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6973,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,(R Z4038 u78 78),Z175,Z175⟩,⟨Z1131,Z5234,Z1131,Z1131⟩,⟨Z2018,Z6270,Z2018,Z2018⟩,⟨(R u121 Z2942 121),Z7179,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4530 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,Z5521,Z1317,Z1317⟩,⟨Z2219,(R Z6546 u30 30),Z2219,Z2219⟩,⟨Z3204,(R (R Z7387 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z665,(R (R Z4780 u78 78) u120 120),Z665,Z665⟩,⟨Z1553,(R (R Z5728 u109 109) u120 120),Z1553,Z1553⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z6783 u30 30),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3566,(R Z7657 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z5084 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z6074,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z7013 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4182,Z228,Z228⟩,⟨Z1169,(R Z5287 u109 109),Z1169,Z1169⟩,⟨(R Z2051 u48 48),Z6326,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7229,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4646 u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1374 91),(R (R Z5562 u109 109) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2242,Z6634,Z2242,Z2242⟩,⟨(R Z3261 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4815 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1611 32),(R Z5804 u114 114),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2634,(R Z6839 u30 30),Z2634,Z2634⟩,⟨Z3619,(R (R Z7704 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5159 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R Z6130 u30 30),Z1959,Z1959⟩,⟨(R u117 Z2844 117),(R Z7058 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4246,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1191 32),(R Z5309 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6390 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7287 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4699,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R Z5672 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2316 u47 47),(R Z6692 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3376,(R (R Z7478 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),(R Z4847 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1734 u42 42),(R (R Z5834 u109 109) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2673,Z6885,Z2673,Z2673⟩,⟨Z3690,(R (R Z7796 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3993 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,(R Z5188 u120 120),Z1114,Z1114⟩,⟨Z1984,Z6206,Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4418,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R Z5395 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2179 106),Z6471,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3102,(R (R Z7331 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z602 15),(R Z4759 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1476,Z5699,Z1476,Z1476⟩,⟨(R u112 Z2433 112),Z6736,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z4875 u78 78),Z917,Z917⟩,⟨Z1815,Z5868,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6923,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3735,(R (R Z7839 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4902 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z6018 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),(R Z6989 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4046 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1137,Z5256,Z1137,Z1137⟩,⟨Z2023,(R Z6282 u47 47),Z2023,Z2023⟩,⟨Z2946,(R (R Z7187 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),(R Z4598 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨Z2225,(R (R Z6560 u30 30) u47 47),Z2225,Z2225⟩,⟨Z3209,(R (R Z7394 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z675 u30 30),(R Z4785 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5742 u114 114),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6792 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3586,(R (R Z7672 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z5109 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1928,Z6086,Z1928,Z1928⟩,⟨(R u117 Z2789 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z250,Z4198,Z250,Z250⟩,⟨Z1176,(R Z5291 u109 109),Z1176,Z1176⟩,⟨(R Z2055 u48 48),(R Z6340 u47 47),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3002 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4678 u114 114) u120 120),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1381 91),(R (R Z5573 u114 114) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z6652 u64 64) u128 128),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3337,Z7455,Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z4821 u78 78),Z758,Z758⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5811 u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2649,Z6852,Z2649,Z2649⟩,⟨Z3641,(R (R Z7738 u30 30) u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R (R Z5166 u109 109) u114 114),Z1088,Z1088⟩,⟨Z1965,Z6146,Z1965,Z1965⟩,⟨(R u117 Z2848 117),Z7070,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4290 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1197 32),Z5337,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2125 121),Z6406,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3073 u64 64),(R (R Z7292 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4714 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1418 u27 27),Z5677,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2321 u47 47),(R Z6702 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3412,(R (R Z7485 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z864,(R (R Z4853 u78 78) u114 114),Z864,Z864⟩,⟨(R Z1761 u114 114),(R Z5855 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2681,(R Z6898 u47 47),Z2681,Z2681⟩,⟨Z3696,(R (R Z7811 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4006 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,(R Z5204 u120 120),Z1118,Z1118⟩,⟨(R Z2003 u47 47),(R Z6222 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2930 121),(R (R Z7134 u30 30) u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4482 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5405 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2184 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7342 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4764 u78 78) u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1496,(R Z5704 u120 120),Z1496,Z1496⟩,⟨(R u112 Z2481 112),Z6744,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3501,Z7567,Z3501,Z3501⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4880 u78 78) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z5872,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z6934,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3741,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5061,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4166 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,Z5266,Z1155,Z1155⟩,⟨Z2027,(R (R Z6292 u64 64) u128 128),Z2027,Z2027⟩,⟨(R u57 Z2951 57),Z7197,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4614,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5531,Z1337,Z1337⟩,⟨Z2234,Z6577,Z2234,Z2234⟩,⟨(R (R Z3234 u47 47) u64 64),Z7399,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4791 u78 78) u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1568,(R Z5748 u120 120),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6812,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,Z7683,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5130 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1939,(R (R Z6100 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u53 Z2809 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z270,(R Z4221 u109 109),Z270,Z270⟩,⟨Z1180,(R Z5301 u114 114),Z1180,Z1180⟩,⟨(R u112 Z2065 112),Z6350,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z3026 121),(R Z7262 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4683 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1387 91),(R Z5583 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2272 106),Z6666,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3352,(R (R Z7460 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4825 u78 78),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1659,Z5815,Z1659,Z1659⟩,⟨Z2661,(R (R Z6868 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3671,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3907,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1100 u30 30),(R Z5171 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1970,Z6162,Z1970,Z1970⟩,⟨(R Z2883 u64 64),(R Z7079 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),Z4303,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1209,Z5361,Z1209,Z1209⟩,⟨(R u106 Z2169 106),Z6425,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3087,Z7299,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z581 68),Z4726,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1446 u96 96),(R (R Z5683 u109 109) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2358,Z6713,Z2358,Z2358⟩,⟨Z3418,Z7495,Z3418,Z3418⟩⟩,⟨⟨Z885,(R Z4857 u78 78),Z885,Z885⟩,⟨Z1787,(R Z5860 u114 114),Z1787,Z1787⟩,⟨Z2690,Z6905,Z2690,Z2690⟩,⟨Z3721,Z7818,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4018 u78 78) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,Z5223,Z1123,Z1123⟩,⟨Z2008,Z6234,Z2008,Z2008⟩,⟨(R u121 Z2934 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4498 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2188 106),Z6510,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7360 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4768 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1531,(R Z5717 u109 109),Z1531,Z1531⟩,⟨(R u112 Z2487 112),(R Z6761 u47 47),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R (R Z7587 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u91 Z948 91),(R (R (R Z4890 u78 78) u114 114) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1831 4),Z5966,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z6942,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3775,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5070,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z6046,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2758 53),Z7005,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4171,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,Z5282,Z1162,Z1162⟩,⟨Z2033,Z6306,Z2033,Z2033⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7201 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z461,(R Z4638 u109 109),Z461,Z461⟩,⟨(R u91 Z1368 91),(R Z5555 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2238,Z6606,Z2238,Z2238⟩,⟨Z3257,(R (R Z7433 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z713 15),(R Z4796 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u91 Z1592 91),Z5752,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,Z6827,Z2584,Z2584⟩,⟨Z3614,(R Z7688 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),Z5135,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,Z6114,Z1948,Z1948⟩,⟨(R u53 Z2820 53),Z7048,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4234,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1186,Z5305,Z1186,Z1186⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R u121 Z3036 121),(R Z7275 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4691 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1391 91),(R Z5659 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6678 u47 47),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3359,(R (R Z7467 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z811,(R (R Z4843 u78 78) u114 114),Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5829 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6879,Z2668,Z2668⟩,⟨Z3683,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3955,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,(R Z5181 u114 114),Z1105,Z1105⟩,⟨Z1974,Z6178,Z1974,Z1974⟩,⟨(R u57 Z2917 57),Z7112,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4390 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5387,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2175 106),Z6450,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3098,(R Z7304 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z589 68),(R Z4752 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1471 u30 30),(R Z5693 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6727,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3456,Z7510,Z3456,Z3456⟩⟩,⟨⟨(R Z913 u114 114),(R Z4871 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1805,(R Z5864 u120 120),Z1805,Z1805⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6914 u47 47),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3727,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4031 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R Z5229 u114 114),Z1127,Z1127⟩,⟨Z2012,Z6250,Z2012,Z2012⟩,⟨(R u121 Z2938 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4506,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1308,(R Z5414 u120 120),Z1308,Z1308⟩,⟨(R Z2210 u47 47),Z6526,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7369 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z657,(R Z4775 u78 78),Z657,Z657⟩,⟨(R (R Z1547 u78 78) u96 96),Z5723,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2495 112),(R Z6776 u47 47),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3536,Z7641,Z3536,Z3536⟩⟩,⟨⟨Z966,(R (R Z4894 u78 78) u120 120),Z966,Z966⟩,⟨(R u4 Z1837 4),Z5982,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),Z6953,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3791,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R (R Z4899 u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z6006,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6976,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4039 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,Z5249,Z1132,Z1132⟩,⟨Z2020,Z6272,Z2020,Z2020⟩,⟨(R u121 Z2943 121),Z7180,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4538 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,Z5523,Z1320,Z1320⟩,⟨Z2220,(R Z6550 u30 30),Z2220,Z2220⟩,⟨(R Z3205 u128 128),(R (R Z7391 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z667,(R Z4781 u78 78),Z667,Z667⟩,⟨(R u32 Z1555 32),(R Z5729 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6784,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3568,(R (R Z7659 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z5085,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z6077,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z237,Z4186,Z237,Z237⟩,⟨Z1172,(R (R Z5288 u109 109) u120 120),Z1172,Z1172⟩,⟨(R Z2052 u48 48),Z6330,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2999,(R Z7235 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z482 106),(R Z4647 u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1375 91),(R Z5563 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2252,(R Z6642 u47 47),Z2252,Z2252⟩,⟨Z3263,(R Z7449 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4817 u78 78),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u32 Z1612 32),Z5808,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2635,(R Z6844 u30 30),Z2635,Z2635⟩,⟨Z3620,(R Z7720 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z5161 u120 120),Z1076,Z1076⟩,⟨Z1961,Z6134,Z1961,Z1961⟩,⟨(R u117 Z2845 117),Z7064,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,Z4250,Z304,Z304⟩,⟨Z1192,Z5310,Z1192,Z1192⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6394,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7289 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4706,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),(R Z5674 u114 114),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2318 u47 47),Z6694,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3380,(R (R Z7482 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R Z4848 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),(R Z5835 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2675,Z6886,Z2675,Z2675⟩,⟨Z3691,(R Z7800 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3995 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,(R Z5189 u120 120),Z1115,Z1115⟩,⟨(R Z1998 u47 47),Z6210,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2927 57),(R Z7128 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4470,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5396 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2180 106),Z6478,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3103 u128 128),Z7334,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4760 u78 78) u109 109),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1479,Z5700,Z1479,Z1479⟩,⟨(R u112 Z2435 112),(R Z6738 u30 30),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3493,(R Z7536 u47 47),Z3493,Z3493⟩⟩,⟨⟨Z918,(R (R (R Z4877 u78 78) u109 109) u114 114),Z918,Z918⟩,⟨Z1816,(R Z5869 u120 120),Z1816,Z1816⟩,⟨(R u53 Z2724 53),Z6924,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3737,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4903 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z6022,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4122,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R Z5260 u109 109),Z1146,Z1146⟩,⟨Z2024,(R Z6284 u47 47),Z2024,Z2024⟩,⟨(R u57 Z2947 57),Z7190,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4602,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R Z5528 u120 120),Z1331,Z1331⟩,⟨Z2228,(R Z6562 u30 30),Z2228,Z2228⟩,⟨Z3211,(R Z7395 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R Z676 u30 30),(R Z4787 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u32 Z1562 32),(R Z5743 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6800,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3587,(R (R Z7677 u64 64) u128 128),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5111 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,(R Z6090 u47 47),Z1933,Z1933⟩,⟨Z2806,(R (R Z7033 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z251,Z4206,Z251,Z251⟩,⟨Z1177,(R Z5298 u114 114),Z1177,Z1177⟩,⟨(R Z2056 u48 48),Z6342,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3010 57),(R (R Z7254 u30 30) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4679 u114 114) u120 120),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1384 91),Z5579,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6654,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3339,Z7457,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4822 u78 78) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5812 u120 120),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2658,(R Z6853 u47 47),Z2658,Z2658⟩,⟨Z3642,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1095,(R (R Z5168 u109 109) u120 120),Z1095,Z1095⟩,⟨Z1966,Z6150,Z1966,Z1966⟩,⟨Z2878,(R Z7072 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R Z329 u79 79),(R Z4291 u114 114),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1200 32),Z5354,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2164 106),(R Z6410 u30 30),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3074 u64 64),Z7295,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4715 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1424 91),Z5678,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2348,Z2348⟩,⟨Z3413,(R Z7486 u47 47),Z3413,Z3413⟩⟩,⟨⟨Z877,(R Z4854 u78 78),Z877,Z877⟩,⟨Z1765,(R Z5856 u114 114),Z1765,Z1765⟩,⟨Z2683,(R (R Z6900 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3716,(R (R Z7814 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4008 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,Z5205,Z1119,Z1119⟩,⟨Z2004,(R Z6224 u47 47),Z2004,Z2004⟩,⟨(R u121 Z2931 121),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4489 u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5406 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2185 106),(R (R Z6492 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7352 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4765 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1497,Z5705,Z1497,Z1497⟩,⟨(R u112 Z2482 112),(R Z6745 u47 47),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3505,Z7576,Z3505,Z3505⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4881 u78 78) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),Z5954,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6937,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3743,(R (R Z7848 u64 64) u128 128),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z5065 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z6034,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z7001,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4167 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,Z5267,Z1158,Z1158⟩,⟨Z2028,Z6294,Z2028,Z2028⟩,⟨(R u57 Z2953 57),Z7198,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4618,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5534 u109 109),Z1338,Z1338⟩,⟨Z2235,Z6582,Z2235,Z2235⟩,⟨(R (R Z3235 u47 47) u64 64),Z7400,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4793 u78 78) u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1569 15),(R Z5749 u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2576,(R Z6819 u30 30),Z2576,Z2576⟩,⟨Z3595,(R (R Z7684 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5132 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,Z6102,Z1942,Z1942⟩,⟨(R u53 Z2810 53),Z7037,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4222 u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1181,(R Z5302 u114 114),Z1181,Z1181⟩,⟨(R u112 Z2067 112),Z6354,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z3027 121),Z7263,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4686 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1388 91),Z5584,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2274 112),(R (R Z6670 u64 64) u128 128),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3353,Z7462,Z3353,Z3353⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4838 u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u1 Z1663 1),Z5816,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R Z6873 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3675,(R (R (R Z7762 u30 30) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3950 u114 114),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1102 u30 30),(R Z5178 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1971,(R (R Z6166 u64 64) u128 128),Z1971,Z1971⟩,⟨(R Z2885 u64 64),(R (R Z7081 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z334,Z4304,Z334,Z334⟩,⟨(R Z1229 u96 96),Z5368,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2171 106),Z6426,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3088,Z7301,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z583 68),Z4727,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,(R Z5684 u109 109),Z1447,Z1447⟩,⟨Z2368,Z6716,Z2368,Z2368⟩,⟨Z3420,Z7501,Z3420,Z3420⟩⟩,⟨⟨Z888,(R Z4858 u78 78),Z888,Z888⟩,⟨Z1788,(R Z5861 u114 114),Z1788,Z1788⟩,⟨Z2700,Z6908,Z2700,Z2700⟩,⟨Z3722,Z7821,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4019 u78 78) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,Z5224,Z1124,Z1124⟩,⟨Z2009,Z6238,Z2009,Z2009⟩,⟨(R u121 Z2935 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4499 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z5411,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z653,(R Z4770 u78 78),Z653,Z653⟩,⟨Z1533,(R Z5719 u114 114),Z1533,Z1533⟩,⟨(R u112 Z2489 112),(R (R Z6763 u64 64) u128 128),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3530,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4891 u78 78) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1833 4),Z5970,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z6943 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5071,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),Z6050,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2759 53),(R Z7006 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4174 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,Z5283,Z1163,Z1163⟩,⟨Z2040,(R Z6310 u30 30),Z2040,Z2040⟩,⟨(R u121 Z2976 121),(R Z7212 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4642 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1370 91),Z5556,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,Z6622,Z2239,Z2239⟩,⟨(R Z3258 u128 128),Z7436,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4797 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1594,(R (R Z5792 u109 109) u120 120),Z1594,Z1594⟩,⟨Z2585,(R (R Z6828 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3615,(R (R Z7694 u30 30) u47 47),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),Z5136,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,Z6118,Z1949,Z1949⟩,⟨(R u53 Z2821 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4238 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1187 32),Z5306,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2095 57),Z6377,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3037 121),(R Z7280 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4692 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1392 91),Z5660,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2282 106),Z6682,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3372,(R (R Z7473 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),(R Z4844 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5831 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R (R Z6880 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3684,(R (R Z7786 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3971,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,(R Z5182 u114 114),Z1108,Z1108⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨(R u57 Z2918 57),Z7114,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4398 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5389,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2176 106),Z6466,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3099 u128 128),(R (R Z7306 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4754 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1472 u30 30),(R (R Z5694 u114 114) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2388 112),(R Z6728 u47 47),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3458,(R (R Z7511 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4872 u78 78) u120 120),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1808,(R Z5865 u120 120),Z1808,Z1808⟩,⟨(R Z2716 u114 114),(R (R Z6916 u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3729,(R (R Z7832 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4034 u78 78) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R Z5231 u120 120),Z1128,Z1128⟩,⟨Z2013,(R Z6254 u30 30),Z2013,Z2013⟩,⟨(R u121 Z2939 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4507,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1310 u30 30),Z5415,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2212 u47 47),(R (R Z6530 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7376 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z659,(R (R Z4776 u78 78) u109 109),Z659,Z659⟩,⟨(R (R Z1549 u78 78) u96 96),Z5724,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),Z6777,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3540,(R (R Z7642 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z970,(R Z4895 u78 78),Z970,Z970⟩,⟨(R u4 Z1838 4),Z5986,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R Z4900 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z6010,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),(R Z6979 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4041 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R Z5250 u109 109),Z1134,Z1134⟩,⟨Z2021,Z6274,Z2021,Z2021⟩,⟨(R u121 Z2944 121),(R Z7185 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4546,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z5524 u109 109),Z1325,Z1325⟩,⟨Z2222,(R Z6554 u30 30),Z2222,Z2222⟩,⟨(R Z3206 u128 128),(R Z7392 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z670,(R Z4782 u78 78),Z670,Z670⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5730 u109 109),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R u112 Z2505 112) u128 128),Z6787,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3570,Z7661,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5103,Z1018,Z1018⟩,⟨(R u117 Z1913 117),Z6078,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z248,Z4187,Z248,Z248⟩,⟨Z1174,(R Z5289 u109 109),Z1174,Z1174⟩,⟨Z2053,Z6334,Z2053,Z2053⟩,⟨(R u57 Z3000 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4674 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),(R Z5564 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6646,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3317,(R (R Z7450 u30 30) u47 47),Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4818 u78 78) u109 109),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u32 Z1614 32),Z5809,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2639,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2639,Z2639⟩,⟨Z3633,(R (R Z7729 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1077,Z5162,Z1077,Z1077⟩,⟨Z1962,Z6142,Z1962,Z1962⟩,⟨(R u117 Z2846 117),(R Z7065 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z310,Z4270,Z310,Z310⟩,⟨(R u32 Z1193 32),Z5311,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3052,(R Z7290 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),Z4708,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1412 32),Z5675,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2319 u47 47),(R (R Z6698 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3382,(R Z7483 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z4850 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1743 106),(R Z5836 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2677,Z6895,Z2677,Z2677⟩,⟨Z3692,(R Z7805 u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4002 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,Z5194,Z1116,Z1116⟩,⟨Z2000,Z6214,Z2000,Z2000⟩,⟨(R u57 Z2928 57),(R Z7132 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4477,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R Z5403 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2182 106),(R Z6482 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3104 u128 128),Z7339,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z609,(R (R Z4762 u78 78) u114 114),Z609,Z609⟩,⟨Z1485,Z5701,Z1485,Z1485⟩,⟨Z2444,Z6739,Z2444,Z2444⟩,⟨Z3495,(R (R Z7563 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z924,(R (R Z4878 u78 78) u109 109),Z924,Z924⟩,⟨Z1817,(R Z5870 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R Z6929 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3738,(R (R Z7842 u64 64) u128 128),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5057,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R (R Z6998 u30 30) u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4154,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R Z5264 u120 120),Z1151,Z1151⟩,⟨Z2025,Z6286,Z2025,Z2025⟩,⟨(R u57 Z2948 57),Z7193,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4606 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1335,Z5529,Z1335,Z1335⟩,⟨Z2230,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4788 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5746,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6804,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3589,(R (R Z7681 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u53 Z1038 53),Z5127,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,Z6094,Z1935,Z1935⟩,⟨(R u53 Z2807 53),(R Z7034 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z254,Z4210,Z254,Z254⟩,⟨Z1178,(R (R Z5299 u114 114) u120 120),Z1178,Z1178⟩,⟨(R u112 Z2058 112),(R (R Z6346 u64 64) u128 128),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3011 57),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4681 u114 114),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1385 91),(R Z5581 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2270 106),Z6658,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3341,(R Z7458 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z760 15),(R Z4823 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5813 u120 120),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2659,(R (R Z6855 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3645,(R (R (R Z7747 u30 30) u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5169 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1968,Z6154,Z1968,Z1968⟩,⟨(R Z2880 u64 64),Z7073,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z330,(R Z4298 u120 120),Z330,Z330⟩,⟨(R u32 Z1202 32),(R Z5359 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2166 106),Z6414,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3075 u64 64),(R Z7297 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4718 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1429 91),Z5679,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2356,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2356,Z2356⟩,⟨Z3415,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z879,(R (R Z4855 u78 78) u120 120),Z879,Z879⟩,⟨Z1773,(R (R Z5858 u114 114) u120 120),Z1773,Z1773⟩,⟨Z2684,Z6901,Z2684,Z2684⟩,⟨Z3718,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4013 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1121,Z5206,Z1121,Z1121⟩,⟨Z2005,Z6226,Z2005,Z2005⟩,⟨(R u121 Z2932 121),Z7141,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4490 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5407 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2186 106),Z6506,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7358 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4766 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1498,Z5706,Z1498,Z1498⟩,⟨(R u112 Z2484 112),(R (R Z6747 u64 64) u128 128),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,(R (R Z7577 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4882 u78 78) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),Z5958,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6938,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3756,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z5067 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z6038,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z7002,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4168 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R Z5277 u109 109),Z1160,Z1160⟩,⟨Z2029,Z6298,Z2029,Z2029⟩,⟨(R u57 Z2955 57),(R Z7199 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R (R Z4626 u109 109) u114 114),Z436,Z436⟩,⟨Z1339,(R Z5538 u120 120),Z1339,Z1339⟩,⟨Z2236,(R Z6592 u47 47),Z2236,Z2236⟩,⟨(R Z3237 u47 47),Z7430,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4794 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1573 15),Z5750,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2581,Z6823,Z2581,Z2581⟩,⟨Z3596,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),Z5133,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1943,Z6106,Z1943,Z1943⟩,⟨(R u53 Z2817 53),Z7038,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4223 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,(R Z5303 u120 120),Z1182,Z1182⟩,⟨(R u112 Z2071 112),Z6358,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3028 121),(R (R Z7264 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z546,(R Z4689 u114 114),Z546,Z546⟩,⟨(R u91 Z1389 91),Z5654,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z6672 u64 64) u128 128),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3355,Z7463,Z3355,Z3355⟩⟩,⟨⟨(R u32 Z770 32),(R Z4840 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1689 65),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R (R Z6877 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3680,(R (R (R Z7765 u30 30) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3951 u114 114),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1103,(R (R Z5179 u114 114) u120 120),Z1103,Z1103⟩,⟨Z1972,Z6170,Z1972,Z1972⟩,⟨(R u57 Z2914 57),(R Z7108 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4306,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5370,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2173 106),Z6430,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3092,Z7302,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z586 68),Z4730,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1469 u30 30),(R Z5685 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6722,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3422,(R Z7502 u30 30),Z3422,Z3422⟩⟩,⟨⟨Z895,(R (R Z4868 u78 78) u109 109),Z895,Z895⟩,⟨Z1790,(R Z5862 u114 114),Z1790,Z1790⟩,⟨(R (R Z2713 u114 114) u120 120),Z6909,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3725,(R (R Z7822 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4026 u78 78) u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,Z5226,Z1125,Z1125⟩,⟨Z2010,Z6242,Z2010,Z2010⟩,⟨(R u121 Z2936 121),(R Z7167 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4502,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R Z5412 u120 120),Z1288,Z1288⟩,⟨Z2191,Z6518,Z2191,Z2191⟩,⟨Z3158,(R Z7367 u47 47),Z3158,Z3158⟩⟩,⟨⟨Z654,(R Z4772 u78 78),Z654,Z654⟩,⟨Z1535,Z5720,Z1535,Z1535⟩,⟨(R u112 Z2491 112),(R Z6769 u30 30),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3531,(R (R Z7604 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4892 u78 78) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),Z5974,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5072,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z6054,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4175 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,Z5284,Z1165,Z1165⟩,⟨Z2042,Z6314,Z2042,Z2042⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7220,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4643 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1372 91),Z5557,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2240,(R (R Z6626 u64 64) u128 128),Z2240,Z2240⟩,⟨(R Z3259 u128 128),(R Z7441 u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4798 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u91 Z1597 91),(R Z5793 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,Z6833,Z2613,Z2613⟩,⟨Z3616,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),Z5137,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6122,Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z7053,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,Z4242,Z281,Z281⟩,⟨Z1189,(R Z5307 u120 120),Z1189,Z1189⟩,⟨(R u57 Z2100 57),Z6378,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7282 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4694 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1393 91),Z5661,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2285 112),(R (R Z6686 u64 64) u128 128),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4845 u78 78) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R (R Z5832 u109 109) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2671,Z2671⟩,⟨Z3686,(R (R Z7793 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3982 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1110,Z5186,Z1110,Z1110⟩,⟨Z1976,Z6190,Z1976,Z1976⟩,⟨(R u57 Z2920 57),Z7116,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4406 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5393 u109 109) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2177 106),Z6469,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3100 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4756 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,(R Z5695 u114 114),Z1473,Z1473⟩,⟨(R u106 Z2391 106),(R (R Z6730 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3462,Z7520,Z3462,Z3462⟩⟩,⟨⟨(R Z915 u114 114),(R Z4873 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1813,Z5866,Z1813,Z1813⟩,⟨(R Z2717 u120 120),Z6917,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3732,Z7835,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4035 u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,Z5232,Z1129,Z1129⟩,⟨Z2014,(R Z6256 u30 30),Z2014,Z2014⟩,⟨(R u121 Z2940 121),Z7173,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,Z4510,Z387,Z387⟩,⟨(R Z1311 u30 30),Z5416,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2215 u47 47),(R Z6534 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7380 u47 47),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z661,(R (R Z4778 u78 78) u114 114),Z661,Z661⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5726 u109 109) u114 114),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z6778 u64 64) u128 128),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3543,(R Z7648 u30 30),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z973 4),(R Z4896 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z5990 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6965,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31481 ok31481)
