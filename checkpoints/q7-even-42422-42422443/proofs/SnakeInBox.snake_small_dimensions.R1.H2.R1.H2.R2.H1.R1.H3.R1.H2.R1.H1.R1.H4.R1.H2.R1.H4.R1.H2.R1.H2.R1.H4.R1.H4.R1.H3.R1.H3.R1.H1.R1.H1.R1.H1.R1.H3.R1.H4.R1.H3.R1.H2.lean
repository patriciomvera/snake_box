import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s34261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 11543167020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1022408385884373028) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7969741119849947774998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 9371972909123995729972) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1130531062436134972) (lf 14698504387) (lf 14698504387)) (node (lf 16040714415) (lf 6494001599448057430048) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (node (lf 11879702673) (lf 126459138850916) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 7010483400919983849484) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 6936768496512700645414) (lf 8523800631) (lf 8523800631))) (node (node (lf 51131384569869) (lf 15301640220) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559979) (lf 1022425976594284558) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605901) (lf 6936696425724523053070) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153061709118619838) (lf 8117459208518689669180) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1335435) (lf 3440955) (lf 1335435) (lf 1335435)) (node (lf 56628003266595) (lf 9298077842039919706156) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217785703672605851654) (lf 1130507971215212582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 7969849206241004863510) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460059301) (lf 981897974504865846) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 1022435875957178438) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 6936804522011184791584) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 1117010364392734806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538930286629) (lf 9298122896727891165262) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401623) (lf 6936768482219049484300) (lf 5973401623) (lf 5973401623)) (node (lf 141303956300009) (lf 7969930279830390702118) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2080595991) (lf 1144031961552699420) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860085) (lf 1022425977131155478) (lf 68723570860085) (lf 68723570860085)) (node (lf 1040471) (lf 7010555459613533536270) (lf 1040471) (lf 1040471)) (node (lf 3211529) (lf 1153035866970128452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 125356003328046) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1022431476434206768) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 8117306067439661121562) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842271574514024582) (lf 229381) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 7896134307331279798330) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 1044959922884509788) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023635) (lf 8117423164328507850784) (lf 2023635) (lf 2023635))) (node (node (lf 1777817) (lf 1116979577059786780) (lf 1777817) (lf 1777817)) (node (lf 31339772698647) (lf 9372063002007264231514) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270018969750) (lf 1153025967607234572) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445854497302812360888) (lf 7969930285327948841008) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014031999119) (lf 6862999530218191224862) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198964) (lf 1130506870898262042) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241853521) (lf 7674701296663068655630) (lf 6241853521) (lf 6241853521)) (lf 3162391))) (node (node (node (lf 1646761) (lf 3539291) (lf 1646761) (lf 1646761)) (node (lf 12416589993) (lf 112162266251316) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1044959920468590648) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 1153025968546758682) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 963865986829303854) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 125358150811726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 7969669056758351577100) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980582645) (lf 6789149506826970382372) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073868947) (lf 442396) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280857) (lf 1022424876948422668) (lf 136901614280857) (lf 136901614280857)) (node (lf 6107521051) (lf 6936651389728249266190) (lf 6107521051) (lf 6107521051)) (node (lf 14020088513050675347516) (lf 8117504242315940200504) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88521290481808) (lf 138549069316126) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 1022418281220735008) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678058756990325784612) (lf 7010456384819777716246) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 7527109346167288709164) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 1022421580024102948) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8781695141208057757862) (lf 7674674279463350894614) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 1135009369000722486) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140421) (lf 1130517868430622782) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248936113) (lf 8117315077937450762272) (lf 17248936113) (lf 17248936113))) (node (node (lf 1482905) (lf 16644104312) (lf 1482905) (lf 1482905)) (node (lf 1466419) (lf 138553901154406) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 8560009903114404757516) (lf 14832836805) (lf 14832836805)) (node (lf 17114800375) (lf 7674674288259443916838) (lf 17114800375) (lf 17114800375))) (node (node (lf 18144022454295) (lf 17046683676) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911276715) (lf 1022438071222370318) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 7674566188674247294990) (lf 6241755165) (lf 6241755165)) (node (lf 17249067261) (lf 8117540273311982485564) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597603) (lf 3244349) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 98967723868206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 1130517866820010022) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241449) (lf 7969885235038023893014) (lf 15638241449) (lf 15638241449))) (node (node (lf 81605370723245044590043142) (lf 3441021) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318390243469) (lf 1035947767908483126) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 140754334302278) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 7969822190140798730272) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1117018059967332359) (lf 2214797335) (lf 2214797335)) (node (lf 101716973740197) (lf 9371927887421373104206) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 1153018271025725452) (lf 5839052823) (lf 5839052823)) (node (lf 136905775456441) (lf 8117396151526836600880) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2080563215) (lf 1135032458745249820) (lf 2080563215) (lf 2080563215)) (node (lf 33538661785629) (lf 1022438071759241238) (lf 33538661785629) (lf 33538661785629)) (node (lf 1040415) (lf 6936804512115580141582) (lf 1040415) (lf 1040415)) (node (lf 3326217) (lf 8117504250012521594950) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3440973) (lf 335889) (lf 335889)) (node (lf 3825541157) (lf 139649654702126) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1044959919931719728) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 7969786158045244817434) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 125353386082332) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510375) (lf 9150566947541339553850) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 140753059471464) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056371) (lf 7674737335355692335136) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 918828887084204060) (lf 1269787) (lf 1269787)) (node (lf 93696104703966975552176150) (lf 1022399588180606988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901705) (lf 8117504218126684389388) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 1153040263674527792) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 855771900802187406) (lf 9371756724247253647390) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576148527) (lf 1022431474957811738) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585317652275527712) (lf 8117459183229922230286) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3293463))) (node (node (node (lf 1812045835) (lf 3391845) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 140754334187576) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 8117540254620284813338) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 113258757996598) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 139651802185806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 6493947545257412608012) (lf 14027432081) (lf 14027432081)) (node (lf 16980549861) (lf 8560081973902582349860) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952621714) (lf 126450682740764) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1116994424494424216) (lf 1022438071088152588) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 121510733439131) (lf 7969669057857863204878) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 8560280143281303289912) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87650737709102135901454371) (lf 9371873817837565493278) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015844126878) (lf 1130507970812559392) (lf 105015844126878) (lf 105015844126878)) (node (lf 1099005867797004452) (lf 6789122477532624715798) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 119858310889516) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369543875) (lf 1022438072698765348) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498697) (lf 7010609507207108591638) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552868493) (lf 3539315) (lf 112711552868493) (lf 112711552868493)) (node (lf 90671650296583557193433100) (lf 14362001462) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344237589254090412032012) (lf 140752723623998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638077617) (lf 6936768493214165762080) (lf 15638077617) (lf 15638077617))) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 139654889193596) (lf 3959873587) (lf 3959873587)) (node (lf 1777861) (lf 8117306059743079727116) (lf 1777861) (lf 1777861)) (node (lf 17114783959) (lf 7010609516003201613862) (lf 17114783959) (lf 17114783959))) (node (node (lf 18144022421519) (lf 1117004865827602460) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029098) (lf 140754333843470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 1153009475066789902) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 7969930293024530235454) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 1035923578652377134) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 1044959919260631078) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 6493974574551758274586) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 792728653582860428) (lf 113262180548666) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 1130524466708447312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111830139851395718072385586) (lf 7674692299359418548256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972959257) (lf 1144050653250650117) (lf 5972959257) (lf 5972959257)) (node (lf 12148170917) (lf 9298140915524447191126) (lf 12148170917) (lf 12148170917)) (node (lf 119311441649815) (lf 8117396131735627300876) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 7674692308155511570480) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88521357615247) (lf 1144050653250650140) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658900734477227950124) (lf 140754333909014) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8523571231) (lf 7010609502809062080526) (lf 8523571231) (lf 8523571231)) (node (lf 3260685) (lf 8117540284307098763344) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3244369) (lf 1253511) (lf 1253511)) (node (lf 7046897705) (lf 9150512897748741242926) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1022421581366280248) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 1153022670011826202) (lf 2056363) (lf 2056363))) (node (node (lf 5435957261) (lf 10604306462) (lf 5435957261) (lf 5435957261)) (node (lf 97318524477583) (lf 117661435084876) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 6493893502061884063756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9224480056518695862450) (lf 8560226086891635212320) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738740763) (lf 11677319196) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813337) (lf 1130491476795719692) (lf 31339772813337) (lf 31339772813337)) (node (lf 136903762043033) (lf 8560262104693537964044) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007707) (lf 7674692312553558081592) (lf 1007707) (lf 1007707))) (node (node (lf 2214846493) (lf 9150422816960100646942) (lf 2214846493) (lf 2214846493)) (node (lf 69823216705583) (lf 1130524463084568602) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 1153035863346249742) (lf 1876195) (lf 1876195)) (lf 3490077))) (node (node (node (lf 11476770955) (lf 3359079) (lf 11476770955) (lf 11476770955)) (node (lf 3959808043) (lf 139650057355316) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 1130512370738184252) (lf 6107553867) (lf 6107553867)) (node (lf 2089199) (lf 1153049058291286042) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 12482723845) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 136353804124246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761491) (lf 7674539165976971395084) (lf 1761491) (lf 1761491)) (node (lf 16443547829) (lf 7010609514903689986084) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 918836583665713180) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638710399003) (lf 1022399588314824718) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020867820241050) (lf 5903651735997144842254) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345000124) (lf 7674701321951836094524) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11476983971) (lf 8412697169198452523038) (lf 11476983971) (lf 11476983971)) (node (lf 139650795946142) (lf 1130517866417356832) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731273252903) (lf 7305631311597431685142) (lf 57731273252903) (lf 57731273252903)) (lf 3408175)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 1026919682362613922) (lf 138550008840236) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1026932878649893058) (lf 1022418281623388198) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13282196222757233557544) (lf 8117414151631694954518) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 112161729912970) (lf 3424633) (lf 112161729912970) (lf 112161729912970)) (node (lf 90673421238059478307602444) (lf 16643981366) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301387) (lf 1022438074846249028) (lf 121510062301387) (lf 121510062301387)) (node (lf 130857454665904) (lf 7969786161343779700768) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 118208171548823) (lf 1117005966346223694) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 9371927886321861476428) (lf 12550824099) (lf 12550824099)) (node (lf 2007237) (lf 7010510422517748121612) (lf 2007237) (lf 2007237)) (node (lf 66527500640313) (lf 1153024869840420902) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214846479) (lf 1117005965339246620) (lf 2214846479) (lf 2214846479)) (node (lf 9224227823600260169882) (lf 1022408384944848918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 745551) (lf 7674593210272011567118) (lf 745551) (lf 745551)) (node (lf 3514795) (lf 8117459212916736180292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3227973) (lf 319495) (lf 319495)) (node (lf 1035923583082487942) (lf 112161863598126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489772093574) (lf 1022420481317765168) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 7674566195271317061658) (lf 909411) (lf 909411))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1022438076188426328) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007251) (lf 1153024869437767712) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 963857187447488540) (lf 12416393367) (lf 12416393367)) (node (lf 12685058213) (lf 8486529214475047567450) (lf 12685058213) (lf 12685058213)) (node (lf 1108004270019068102) (lf 7969840193544191967244) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141303956185273) (lf 7674701315354766327856) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282383) (lf 6641611579735509680158) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021037) (lf 1022408385213284378) (lf 139100906021037) (lf 139100906021037)) (node (lf 761889) (lf 8117414147233648443406) (lf 761889) (lf 761889)) (node (lf 3244303) (lf 1153042465382170712) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384593) (lf 3359067) (lf 1384593) (lf 1384593)) (node (lf 15637749927) (lf 9298194936729743179822) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1130517868027969592) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 8117414153830718210074) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 1116987273641295879) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904783) (lf 138552156323916) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 7969633027961332547596) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 1153040262600785952) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194820755) (lf 12080021532) (lf 120407194820755) (lf 120407194820755)) (node (lf 94300641405253634983526424) (lf 1022418279878557708) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1794139) (lf 5682272792713718054926) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 7674701319752812838968) (lf 2056411) (lf 2056411))) (node (node (lf 88521290481808) (lf 119857371365406) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216672799) (lf 1022407286104293408) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 5903651740395191353366) (lf 1876069) (lf 1876069)) (lf 3522851))) (node (node (node (lf 13624270987) (lf 3539303) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 9298140896832749518900) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130522266342981692) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 7010501426313609642016) (lf 16040911055) (lf 16040911055))) (node (node (lf 1728659) (lf 1116994970222804999) (lf 1728659) (lf 1728659)) (node (lf 97318524526761) (lf 126458467762266) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 6051252709085342334988) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 7969876235535350530084) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384569883) (lf 13690830876) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550600218) (lf 1022408384407977998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 1153006176531857422) (lf 1810525) (lf 1810525)) (node (lf 141304358953151) (lf 8117450201319434911804) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351717) (lf 8486529181489698734110) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 1130524463487221792) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 1153009475603660822) (lf 131407277777063) (lf 131407277777063)) (lf 3211569))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 918828887084285996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 1022413883442593828) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1153012774138593302) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758539) (lf 12482723894) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 140752723607612) (lf 14698504331) (lf 14698504331)) (node (lf 17248936169) (lf 6789149504627947126816) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161240211) (lf 15435874309) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 138553766936676) (lf 11879686313) (lf 11879686313)) (node (lf 1777875) (lf 7674566187574735667212) (lf 1777875) (lf 1777875)) (node (lf 7986798679) (lf 8560081975002093977638) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164998020239958042) (lf 15435874332) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 105016045559963) (lf 1022431474152505358) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398229021) (lf 7010483402019495477262) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153061709118554302) (lf 7969930291925018607676) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597579) (lf 3473723) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 8043744281021662281772) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 1022424878693253158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 8117423158830949711894) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 1117005965339246646) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 1022438074980466758) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 7010591498306157215776) (lf 958547) (lf 958547))) (node (node (lf 963857191877664902) (lf 1144031962157006934) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93091568025198314593337380) (lf 9371909873022863589454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 7674638245168773726220) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299993) (lf 8117504232420335550502) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2080595983) (lf 1026940568519524380) (lf 2080595983) (lf 2080595983)) (node (lf 33539064438813) (lf 1022431474689376278) (lf 33539064438813) (lf 33539064438813)) (node (lf 712735) (lf 7674638246268285353998) (lf 712735) (lf 712735)) (node (lf 3227913) (lf 8560262135479863541828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3260743) (lf 1630343) (lf 1630343)) (node (lf 3825541159) (lf 126455514972206) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1022435874480783408) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 7010510430214329516058) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 229383) (lf 1187857) (lf 1187857)) (node (lf 34637770711055) (lf 8043708259921224646714) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 1130531064583618652) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 1153025968949411872) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 1134993975837704220) (lf 12416458905) (lf 12416458905)) (node (lf 34638307581975) (lf 9372081016405773746266) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 8117450174931155845132) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445854497302812229816) (lf 8117504237917893689392) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7010483411371519295630) (lf 98966650126366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138551150198956) (lf 1022421579353014298) (lf 138551150198956) (lf 138551150198956)) (node (lf 6241853473) (lf 7969849201842958352398) (lf 6241853473) (lf 6241853473)) (lf 3211543))) (node (node (node (lf 900812294652559494) (lf 3318163) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 15637815465) (lf 113261777895476) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 140749837197368) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 8117450182627737239578) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 126457662455886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 8117243009348296425484) (lf 14027448521) (lf 14027448521)) (node (lf 16712114405) (lf 6789194542823244169252) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073868939) (lf 112155286749212) (lf 120409073868939) (lf 120409073868939)) (node (lf 101716906541208) (lf 1022425976460066828) (lf 101716906541208) (lf 101716906541208)) (node (lf 50033349713947) (lf 7010438366023221690382) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675216444) (lf 1153035866164822072) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10805772432) (lf 139648580960286) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 1022420480244023328) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644005) (lf 8117261029244364079126) (lf 134705812644005) (lf 134705812644005)) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3408183) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 1022425978070679588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 7969822184643240591382) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136398098436) (lf 3359091) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 1144016568389681206) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1022438074443595838) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 8560036935707285307424) (lf 16040730801) (lf 16040730801))) (node (node (lf 12080840850) (lf 16912539772) (lf 12080840850) (lf 12080840850)) (node (lf 3691421747) (lf 139653412798566) (lf 3691421747) (lf 3691421747)) (node (lf 16443482329) (lf 1153009474932572172) (lf 16443482329) (lf 16443482329)) (node (lf 16712130791) (lf 8117396146029278461990) (lf 16712130791) (lf 16712130791))) (node (node (lf 18144022454287) (lf 981896874993221660) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911276699) (lf 1130524462279262222) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369885) (lf 7969714093854136991758) (lf 8389369885) (lf 8389369885)) (node (lf 17249067257) (lf 1153040264479834172) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 873787397950750854) (lf 3277117) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 88859811120685952419553286) (lf 8412526041208705155118) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393151171) (lf 1022435873809694758) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835899593) (lf 8117504223624242528278) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938927759) (lf 3473789) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511117) (lf 1144034160575987766) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769924) (lf 1022435876628267088) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811091) (lf 8117396142730743578656) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 1117019159478976519) (lf 3825410071) (lf 3825410071)) (node (lf 12416622771) (lf 9372062995410194464846) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748167) (lf 6936804511016068513804) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 8560118009296671146032) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228112407) (lf 1144039658134208540) (lf 4228112407) (lf 4228112407)) (node (lf 68723570810925) (lf 1130524462816133142) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107619407) (lf 7010591488410552565774) (lf 6107619407) (lf 6107619407)) (node (lf 3178765) (lf 1153035867104346182) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598033) (lf 3457357) (lf 598033) (lf 598033)) (node (lf 7046766629) (lf 9150503890549486485550) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 140752723509296) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 8117360110635189665818) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 126452897726492) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155307) (lf 9298140900131284402234) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 140754334580840) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859795) (lf 8117459193125526880288) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 1035922479140667420) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730988573316399126) (lf 1022401787203895308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900403601495359512) (lf 8560226075896518934540) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056315) (lf 1153042462697816112) (lf 2056315) (lf 2056315))) (node (node (lf 855771900802154638) (lf 10603642910) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148511) (lf 1130517866014703642) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859683) (lf 1153030365788028942) (lf 1859683) (lf 1859683)) (lf 3326231))) (node (node (node (lf 1812062219) (lf 3424613) (lf 1812062219) (lf 1812062219)) (node (lf 3154485291) (lf 126455917625396) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1022421581634715708) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 1153040262198132762) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 119855827861558) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 6789095450437302304780) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2072821) (lf 1153018272636338212) (lf 2072821) (lf 2072821))) (node (node (lf 981886983952621706) (lf 138546787041308) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 136351858360472) (lf 1130524462145044492) (lf 136351858360472) (lf 136351858360472)) (node (lf 121510733373595) (lf 8117243010447808053262) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224522429) (lf 1153042463234687032) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11208532131) (lf 8043744273325080887326) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 1022424878290599968) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003056068993060733092) (lf 6936696430122569564182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3178809) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 125355869110316) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758963909) (lf 1044959919126413348) (lf 13758963909) (lf 13758963909)) (node (lf 57731273498665) (lf 7305757412386998288406) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 94567664820362) (lf 3252619) (lf 94567664820362) (lf 94567664820362)) (node (lf 90673421238059478307651620) (lf 14630469686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 1022425980218163268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248690353) (lf 7010555469509138186272) (lf 17248690353) (lf 17248690353))) (node (node (lf 84023517438318590189256710) (lf 1117004865827602437) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 8043744298613848326220) (lf 12550840499) (lf 12550840499)) (node (lf 2007257) (lf 1153011673955860492) (lf 2007257) (lf 2007257)) (node (lf 16577781975) (lf 7674692302657953431590) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636831121431) (lf 1144026463994478620) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150620029082) (lf 1022401787874983958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 1153011674090078222) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 8117540274411494113342) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 783718705347707014) (lf 102266258800686) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7896134315035445444742) (lf 140752723427366) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 6789122479731647971354) (lf 909421) (lf 909421))) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (node (lf 846773498580123788) (lf 117660227125306) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 1044959922079203408) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023669) (lf 7969840204539308245024) (lf 2023669) (lf 2023669))) (node (node (lf 5973155865) (lf 1144050653250650119) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 9371927891819419615318) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1153022669072302092) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238713) (lf 7969840213335401267248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014166282395) (lf 1144052852273938460) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658900734476825231388) (lf 1022405086678351898) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 8523538463) (lf 7231970431693979353102) (lf 8523538463) (lf 8523538463)) (node (lf 3326221) (lf 8560262142076933308496) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384583) (lf 3277145) (lf 1384583) (lf 1384583)) (node (lf 11342766245) (lf 9371873826633658515502) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1022424879901212728) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 7010609509406131847194) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 927828393717252126) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155279) (lf 119860458373196) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656526) (lf 6936615359831718608908) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007157) (lf 1153035864554209312) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707979) (lf 1035923578652311580) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279136309) (lf 1022407284762116108) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 1153040261258608652) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 7969840217733447778360) (lf 1007675) (lf 1007675))) (node (node (lf 2214830105) (lf 112160789856286) (lf 2214830105) (lf 2214830105)) (node (lf 69823216705567) (lf 1044959918455324698) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 1153040261392826382) (lf 1892579) (lf 1892579)) (lf 3178785))) (node (node (node (lf 13624254603) (lf 3408231) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 8043744285419708792884) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 1022431477239513148) (lf 13893214411) (lf 13893214411)) (node (lf 1958095) (lf 6493992592248802672672) (lf 1958095) (lf 1958095))) (node (node (lf 1237139) (lf 12482723847) (lf 1237139) (lf 1237139)) (node (lf 11215841098488869093392) (lf 138552827412566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 7969687071156861091852) (lf 1794259) (lf 1794259)) (node (lf 2007221) (lf 7969840206738331500580) (lf 2007221) (lf 2007221))) (node (node (lf 51129505521691) (lf 927843783054671900) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064487963) (lf 1022401787338113038) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126020867820175514) (lf 7010456380421731205134) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1139548161054572732) (lf 7969849227131725791292) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12013854883) (lf 9150566932148176764958) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1022435873407041568) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 7969714098252183502870) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049378) (lf 139649520484396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 1022420480646676518) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 1153024868766679062) (lf 15638257893) (lf 15638257893))) (node (node (lf 112161729937549) (lf 3449251) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318390292645) (lf 16912449590) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 140752723673156) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753461969072) (lf 8117360113933724549152) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 118208171532435) (lf 1144027564110495822) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854691524) (lf 7969741114352389636108) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13872496543863466164312) (lf 7674701309857208188966) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128799) (lf 1144027563506122780) (lf 4228128799) (lf 4228128799)) (node (lf 1548349) (lf 1022413882503069718) (lf 1548349) (lf 1548349)) (node (lf 1040475) (lf 7969741115451901263886) (lf 1040475) (lf 1040475)) (node (lf 3547567) (lf 1153030369411907652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3293509) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 113261375242286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 1022421580829409328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 7969714100451206758426) (lf 909355) (lf 909355))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994343) (lf 136351925076026) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465167) (lf 1044959922616074328) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 7231979448788838760480) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 981871586225405980) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 9150612001129799385178) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972895731106496662) (lf 8117414146134136815628) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956054201) (lf 7969849220534656024624) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 87421577519247) (lf 95668115193886) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971885) (lf 1022413882771505178) (lf 139100905971885) (lf 139100905971885)) (node (lf 729169) (lf 1153024868229808142) (lf 729169) (lf 729169)) (lf 3260687))) (node (node (node (lf 1646737) (lf 3440987) (lf 1646737) (lf 1646737)) (node (lf 11879653541) (lf 837768490630168628) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1022435875017654328) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 1153024869035114522) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 1144008872412823596) (lf 10805715087) (lf 10805715087)) (node (lf 105015105872015) (lf 139651667968076) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 1152999579327774732) (lf 5436465229) (lf 5436465229)) (node (lf 8389566565) (lf 8560280130087163756576) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776331) (lf 918833285130780700) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289750265880) (lf 1022420478901846028) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6241869851) (lf 5903633721598635327502) (lf 6241869851) (lf 6241869851)) (node (lf 2056379) (lf 7969849224932702535736) (lf 2056379) (lf 2056379))) (node (node (lf 88521290481808) (lf 125354929586206) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216607263) (lf 1022408385615937568) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 6125012669280108625942) (lf 57731139018789) (lf 57731139018789)) (lf 3178789))) (node (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 11745452195) (lf 9371927873127721943092) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 1022438074309378108) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 7231862355198526914592) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 136354072559706) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134467) (lf 6493974566855176880140) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 8117504231320823922724) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477261) (lf 13825064988) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178115550791936065562) (lf 1022413881966198798) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869901) (lf 6125039686479826386958) (lf 6241869901) (lf 6241869901)) (node (lf 141304358887615) (lf 8560172059089269456956) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894275619) (lf 9298185920734395400222) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 1044959918857977888) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 6493992586751244533782) (lf 135805324288199) (lf 135805324288199)) (lf 3244337))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608580) (lf 981879282806997036) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 1022418281489170468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 6936804516513626652694) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 3539307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 963872580610506806) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 140754334220348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040927441) (lf 7010510433512864399392) (lf 16040927441) (lf 16040927441))) (node (node (lf 12147957907) (lf 15436144742) (lf 12147957907) (lf 12147957907)) (node (lf 11879686289) (lf 139653278580836) (lf 11879686289) (lf 11879686289)) (node (lf 1810643) (lf 7969714092754625363980) (lf 1810643) (lf 1810643)) (node (lf 7986798647) (lf 1153018272770555942) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736280076) (lf 16643981340) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 1130517865209397262) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 7231844330904412749838) (lf 68725718605853) (lf 68725718605853)) (node (lf 1148555360443678910) (lf 8117504244514963456060) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 9371909854331165917228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118210990497987) (lf 1022425978204897318) (lf 118210990497987) (lf 118210990497987)) (node (lf 136904835915945) (lf 1153025968278323222) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81605370651179753903570950) (lf 3391869) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460059277) (lf 1144027563506122806) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 1044959921408114758) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 7231952427191074488352) (lf 958515) (lf 958515))) (node (node (lf 963857191810515078) (lf 1117012562409111557) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11363716799950966136882) (lf 9150566958536455831630) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839151127) (lf 7969786150348663422988) (lf 5839151127) (lf 5839151127)) (node (lf 141303956299961) (lf 1153035864956862502) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 4228112411) (lf 1135026961187029020) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 1130517865746268182) (lf 68723570860077) (lf 68723570860077)) (node (lf 1040463) (lf 7969786151448175050766) (lf 1040463) (lf 1040463)) (node (lf 3260681) (lf 1153040265016705092) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139271) (lf 3293511) (lf 139271) (lf 139271)) (node (lf 7046766631) (lf 136351119769646) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1022438073504071728) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 7969741122048971030554) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 1105948) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 9371873833230728282170) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 140752723869788) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056419) (lf 8117450185926272122912) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 94561624227868) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 124805710831654) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1153029266142167052) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 1153035865627951152) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 720663361889681550) (lf 7896017198347805163550) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 138551150149804) (lf 1022424877887946778) (lf 138551150149804) (lf 138551150149804)) (node (lf 6241787937) (lf 1153025967741452302) (lf 6241787937) (lf 6241787937)) (lf 3227927))) (node (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 15637881001) (lf 117659824472116) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 140752723574840) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 8117459189826991996954) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 1144013269854748677) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 136353267253326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448465) (lf 1153003977374351372) (lf 14027448465) (lf 14027448465)) (node (lf 2040053) (lf 7969786163542802956324) (lf 2040053) (lf 2040053))) (node (node (lf 837756402512576650) (lf 113254932594716) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136351858458792) (lf 1022431474018287628) (lf 136351858458792) (lf 136351858458792)) (node (lf 104576584816600607743361050) (lf 7231799294908138962958) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050138345532) (lf 8117540271112959230008) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1335331) (lf 7896134291938117009438) (lf 1335331) (lf 1335331)) (node (lf 140200551866527) (lf 1130506871300915232) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 1153006177068728342) (lf 128108474179749) (lf 128108474179749)) (lf 3211559)))) (node (node (node (node (lf 286731) (lf 3424567) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 113261241024556) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512800755716) (lf 1022431475628900388) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1908841) (lf 8117396137233185439766) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3391859) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538393350157) (lf 13690830902) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140365) (lf 1130524465500487742) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248886993) (lf 1153012774809681952) (lf 17248886993) (lf 17248886993))) (node (node (lf 1237015) (lf 17046683653) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (node (lf 1810649) (lf 7231862344203410636812) (lf 1810649) (lf 1810649)) (node (lf 16712130775) (lf 8560118003799113007142) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636831121435) (lf 1026932871938015260) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911211163) (lf 1044959917650018318) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718491165) (lf 8117288046444081840142) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050873) (lf 1153042463503122492) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 106501) (lf 3244351) (lf 106501) (lf 106501)) (node (lf 96218610196643) (lf 11677384750) (lf 96218610196643) (lf 96218610196643)) (node (lf 127007486173379) (lf 1022438072832983078) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016073) (lf 1153035863883120662) (lf 16712016073) (lf 16712016073))) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460010125) (lf 1117019159478976566) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 1130522267685158992) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 1153022670414479392) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 1135033558995271782) (lf 5972893719) (lf 5972893719)) (node (lf 103915996995749) (lf 8412697199984778100822) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 7674674273965792755724) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283625) (lf 1153022671488221232) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4228112399) (lf 1117019159478976540) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810909) (lf 1044959918186889238) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523571287) (lf 8117396132835138928654) (lf 8523571287) (lf 8523571287)) (node (lf 3195149) (lf 1153040265150922822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 8043708253324154880046) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 140754334122032) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 6936804518712649908250) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 136347495137285) (lf 2214731789) (lf 2214731789)) (node (lf 97318524510351) (lf 9371927876426256826426) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 5903597691702104670220) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859763) (lf 7969930276531855818784) (lf 1859763) (lf 1859763))) (node (node (lf 50029859676187) (lf 1116987273641295900) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 1130488178260787212) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1153035863212032012) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 7010609525898806263864) (lf 1024123) (lf 1024123))) (node (node (lf 855771350710796430) (lf 1026907583170396190) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705591) (lf 1022435873004388378) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 7969930266636251168782) (lf 827491) (lf 827491)) (lf 3244315))) (node (node (node (lf 9597722763) (lf 3457381) (lf 9597722763) (lf 9597722763)) (node (lf 3959791659) (lf 136351522422836) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 1022424880169648188) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 8560280126788628873242) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674638256168252850316) (lf 136347495350279) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941189365801) (lf 125358687682646) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 6936669403027247153164) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 8117396144929766834212) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983751221386) (lf 139646432886812) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 1044959917515800588) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 120410684874907) (lf 8559964868217642598414) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 7231979464182001549372) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11476967587) (lf 9150548917749667250206) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044446) (lf 1022425977802244128) (lf 139650796044446) (lf 139650796044446)) (node (lf 1099004218327990436) (lf 7010483406417541988374) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502202319010) (lf 126455380754476) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15369576645) (lf 140752723410980) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755017) (lf 7674692293861860409366) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112159850864778) (lf 3375481) (lf 112159850864778) (lf 112159850864778)) (node (lf 90673421238059478307651596) (lf 15301640246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 1022431477776384068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140753462165712) (lf 7231916398394055458848) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 84023517546404981246148614) (lf 963883579015348302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 8412697194487219961932) (lf 12148170915) (lf 12148170915)) (node (lf 1810629) (lf 6789149493632830849036) (lf 1810629) (lf 1810629)) (node (lf 1144050661371723990) (lf 7969840207837843128358) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 2214846487) (lf 981897974504865820) (lf 2214846487) (lf 2214846487)) (node (lf 9224227824150619963546) (lf 1022405086409916438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944780) (lf 6789149494732342476814) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326211) (lf 1153040264614051902) (lf 3326211) (lf 3326211)))) (node (node (node (lf 122887) (lf 3178821) (lf 122887) (lf 122887)) (node (lf 8486285992611741450374) (lf 8043618181331607306286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 140754334040102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 6936696432321592819738) (lf 893027) (lf 893027))) (node (node (lf 113811198697611) (lf 3408255) (lf 113811198697611) (lf 113811198697611)) (node (lf 846771849111306380) (lf 119859250413626) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 140752723771472) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 8117414157129253093408) (lf 2056437) (lf 2056437))) (node (node (lf 1253527) (lf 774706000279355420) (lf 1253527) (lf 1253527)) (node (lf 12685090997) (lf 8486529212276024311894) (lf 12685090997) (lf 12685090997)) (node (lf 118211661586583) (lf 7010609501709550452748) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641107641) (lf 8117414165925346115632) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88521357582479) (lf 6420241643651337650206) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665325) (lf 1130491477735243802) (lf 103916399665325) (lf 103916399665325)) (node (lf 761945) (lf 7674692289463813898254) (lf 761945) (lf 761945)) (node (lf 3162383) (lf 1153040265822011472) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646727) (lf 3293529) (lf 1646727) (lf 1646727)) (node (lf 11879653543) (lf 8412697177994545545262) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1022425979412856888) (lf 14027399367) (lf 14027399367)) (node (lf 1126030763894587562) (lf 7674692296060883664922) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 5436088337) (lf 11543830572) (lf 5436088337) (lf 5436088337)) (node (lf 131404458762415) (lf 126457528238156) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074416623758) (lf 7010402336126691033100) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389599349) (lf 8117540257918819696672) (lf 8389599349) (lf 8389599349))) (node (node (lf 85231410240267290920763402) (lf 1116988373152940060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279136281) (lf 1022408384273760268) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 1153042460281896972) (lf 16711884953) (lf 16711884953)) (node (lf 2072827) (lf 8117414170323392626744) (lf 2072827) (lf 2072827))) (node (node (lf 2214830097) (lf 113260301500446) (lf 2214830097) (lf 2214830097)) (node (lf 34638307647519) (lf 140752723329050) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859779) (lf 1153042460416114702) (lf 1859779) (lf 1859779)) (lf 3211553))) (node (node (node (lf 10403045515) (lf 3424615) (lf 10403045515) (lf 10403045515)) (node (lf 11611234467) (lf 9371909858729212428340) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 1130517868296405052) (lf 13758980291) (lf 13758980291)) (node (lf 1958063) (lf 6789140497428692369440) (lf 1958063) (lf 1958063))) (node (node (lf 1269907) (lf 12483354682) (lf 1269907) (lf 1269907)) (node (lf 1369121227842846736) (lf 139652339056726) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728707) (lf 8117261023746805940236) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 1153024869706203172) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 981886979388424220) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 1022405085873045518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224362949183415074970) (lf 7969687072256372719630) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 8117423179721670639676) (lf 2089087) (lf 2089087))) (node (node (lf 12013887651) (lf 9298140884738121613342) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1130522264463933472) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 8117288050842128351254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522863)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 1026919682631073957) (lf 8043699245025388494892) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 56630687948871) (lf 1130506871703568422) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 7231979443291280621590) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 103915728511147) (lf 17046683702) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849541) (lf 140754334285892) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753059315888) (lf 8560081971703559094304) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 711652314142883974) (lf 1026938371845161046) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 8043744299713359953998) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 8117315066942334484492) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 7969849215037097885734) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 17044242358287) (lf 981902372551442460) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504365) (lf 1022418280549646358) (lf 33539064504365) (lf 33539064504365)) (node (lf 745503) (lf 1153012773601722382) (lf 745503) (lf 745503)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3342661) (lf 1171591) (lf 1171591)) (node (lf 1384489) (lf 117659421818926) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1022424879364341808) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 8117288053041151606810) (lf 811083) (lf 811083))) (node (node (lf 7600842263877932630150) (lf 9060139036) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189316623) (lf 138550948364346) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 140752723837016) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056439) (lf 7674701306558673305632) (lf 2056439) (lf 2056439))) (node (node (lf 1319065) (lf 1026907583170199580) (lf 1319065) (lf 1319065)) (node (lf 34638441930791) (lf 9298185953719744233562) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270019068054) (lf 1153024868095590412) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136904835801273) (lf 1153025970023153712) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 105014032031895) (lf 8412499010814847860766) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916332548268) (lf 1022418280818081818) (lf 103916332548268) (lf 103916332548268)) (node (lf 729121) (lf 7231979438893234110478) (lf 729121) (lf 729121)) (lf 3293455))) (node (node (node (lf 1384601) (lf 3473755) (lf 1384601) (lf 1384601)) (node (lf 12416524453) (lf 12080037940) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1022438074040942648) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 7969849208440028119066) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 95666571755566) (lf 11879456911) (lf 11879456911)) (node (lf 131404458745999) (lf 117661569302606) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396576851988690042896) (lf 6124994649384040972300) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566517) (lf 1153042461624074272) (lf 8389566517) (lf 8389566517))) (node (node (lf 120407194820747) (lf 1026919677798285340) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511308765289616048152) (lf 1130506869958737932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107586635) (lf 6124994650483552600078) (lf 6107586635) (lf 6107586635)) (node (lf 2072701) (lf 1153025970560024632) (lf 2072701) (lf 2072701))) (node (node (lf 10805821592) (lf 126454441230366) (lf 10805821592) (lf 10805821592)) (node (lf 11732696719070832476190) (lf 1022413883174158368) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 107598678076773038304280644) (lf 6789095455934860443670) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195173))) (node (node (node (lf 13624369291) (lf 3309929) (lf 13624369291) (lf 13624369291)) (node (lf 12550791339) (lf 8486529193584326639668) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 1130524465366270012) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 8117306070738196004896) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 13825531982) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 138553095848026) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 6789122472035066576908) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 8560280132286187012132) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521677) (lf 14362001436) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124557991190806554) (lf 1022418280012775438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369947) (lf 6493974567954688507918) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118619886) (lf 1153029269363392572) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 55528894341157) (lf 95669054717996) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 140752723378208) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 6936723451720333836310) (lf 135805324288167) (lf 135805324288167)) (lf 3309873))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 90119) (lf 90119)) (node (lf 99517145063587) (lf 102266124582956) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 1022420480512458788) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7010591492808599076886) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 981886979388424246) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1022431477373730878) (lf 1679437) (lf 1679437)) (node (lf 17248936145) (lf 7969741125347505913888) (lf 17248936145) (lf 17248936145))) (node (node (lf 1482899) (lf 16643981319) (lf 1482899) (lf 1482899)) (node (lf 797232803100295312) (lf 136354877866086) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728709) (lf 8117288045344570212364) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 6936804525309719674918) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 16912449564) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 1022435872199081998) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369933) (lf 7305631307199385174030) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002361) (lf 1153035866433257532) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 9371927868729675431980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 1022431475763118118) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016101) (lf 7674737329858134196246) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511141) (lf 1026940568519524406) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 140752723689542) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 7674674284960909033504) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1035953267681312868) (lf 1253401) (lf 1253401)) (node (lf 103916265447603) (lf 9298140911126400680014) (lf 103916265447603) (lf 103916265447603)) (node (lf 47834326425623) (lf 8117360102938608271372) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 1153042462026727462) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636696838159) (lf 1144034160575987740) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860061) (lf 1022435872735952918) (lf 68723570860061) (lf 68723570860061)) (node (lf 647199) (lf 1153018271159943182) (lf 647199) (lf 647199)) (node (lf 3293449) (lf 1153042464039993412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3342663) (lf 204817) (lf 204817)) (node (lf 3288670245) (lf 138550143057966) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1130524464560963632) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 8117315074638915878938) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 117656804573212) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 9371909862027747311674) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 140754334482524) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 1153029267484344352) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 11543085084) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 1022395190134030348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 8117459182130410602508) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 8117540266714912718896) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 855771900802187414) (lf 8043591150937750011934) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1564735) (lf 1022425977399590938) (lf 1564735) (lf 1564735)) (node (lf 5973352481) (lf 1153029266276384782) (lf 5973352481) (lf 5973352481)) (lf 3277079))) (node (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 119858847760436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 140749837393976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927727) (lf 8117504225823265783834) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 1105974) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 138552290541646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 5903651734897633214476) (lf 14027432137) (lf 14027432137)) (node (lf 16712114357) (lf 8117360116132747804708) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590588432522) (lf 119852807667740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136351858458776) (lf 1022435872064864268) (lf 136351858458776) (lf 136351858458776)) (node (lf 121510733439179) (lf 7305586271203111387150) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 1153040264211398712) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 8043708244528061857822) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 1022421579755667488) (lf 140200551768223) (lf 140200551768223)) (node (lf 1099005867797004484) (lf 6125039690877872898070) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3227943)))) (node (node (node (node (lf 548875) (lf 3473719) (lf 548875) (lf 548875)) (node (lf 99517413531813) (lf 117659287601196) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931139) (lf 1022435873675477028) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 1153022669743390742) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835723) (lf 3424627) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538124849165) (lf 13825065014) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 1044959920871243838) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248886961) (lf 6789194540624220913696) (lf 17248886961) (lf 17248886961))) (node (node (lf 47832447049751) (lf 17046683655) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (node (lf 16443449541) (lf 7969732107153134878732) (lf 16443449541) (lf 16443449541)) (node (lf 17114783975) (lf 1153022670817132582) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846491) (lf 1035940071326973980) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 140752723230734) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 8560009904213916385294) (lf 14832853197) (lf 14832853197)) (node (lf 141304291885304) (lf 7674737351848366751806) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 303109) (lf 3309887) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 981880382318624814) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023044291) (lf 1130524463889874982) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016041) (lf 1153042460952985622) (lf 16712016041) (lf 16712016041))) (node (node (lf 113811198713999) (lf 3539325) (lf 113811198713999) (lf 113811198713999)) (node (lf 846773498580123812) (lf 112162668904506) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 1022438075651555408) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 679987) (lf 7010609512704666730528) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 1144040758250029158) (lf 3825475609) (lf 3825475609)) (node (lf 12685058227) (lf 9150566962934502342742) (lf 12685058227) (lf 12685058227)) (node (lf 135804250415303) (lf 7969822179145682452492) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283577) (lf 7010609521500759752752) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521357615255) (lf 1135033558256893980) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570745373) (lf 140752723296278) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523571279) (lf 1153022669206519822) (lf 8523571279) (lf 8523571279)) (node (lf 3244301) (lf 1153042464174211142) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3211601) (lf 1187975) (lf 1187975)) (node (lf 7046832169) (lf 8486430111093989425198) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1022420481854636088) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 8117396139432208695322) (lf 2056395) (lf 2056395))) (node (node (lf 3288473613) (lf 136348502523932) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155303) (lf 9150611983537613340730) (lf 105015240155303) (lf 105015240155303)) (node (lf 936862535504150670) (lf 6124958620587021942796) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1728691) (lf 8117504229121800667168) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 1135001672419213340) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 1022405085738827788) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885015) (lf 8117540246923703418892) (lf 16711885015) (lf 16711885015)) (node (lf 1040507) (lf 7231970454783723536440) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 102265185058846) (lf 1318945) (lf 1318945)) (node (lf 34638576082975) (lf 1022438072027676698) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 8117504219226196017166) (lf 843875) (lf 843875)) (lf 3277083))) (node (node (node (lf 10403029131) (lf 3506533) (lf 10403029131) (lf 10403029131)) (node (lf 3154468899) (lf 138550545711156) (lf 3154468899) (lf 3154468899)) (node (lf 5167996939) (lf 1022425979681292348) (lf 5167996939) (lf 5167996939)) (node (lf 1958119) (lf 1153042461221421082) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 139647037456438) (lf 1204243) (lf 1204243)) (node (lf 26941189365777) (lf 126458199326806) (lf 26941189365777) (lf 26941189365777)) (node (lf 6107619411) (lf 7010456379322219577356) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 8560118002699601379364) (lf 2007269) (lf 2007269))) (node (node (lf 18143888236557) (lf 12482723868) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 140752723214348) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 1153003977508569102) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153060609606975676) (lf 7305766440476973973564) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013838499) (lf 9371909846634584522782) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196232862) (lf 1022431475360464928) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 7231844335302459260950) (lf 1892455) (lf 1892455)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3227961) (lf 1138823) (lf 1138823)) (node (lf 1026915284316102818) (lf 136350985551916) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15369609413) (lf 1022413883576811558) (lf 15369609413) (lf 15369609413)) (node (lf 13282196222757367775272) (lf 7969840199041750106134) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 918828891648401546) (lf 3408249) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90673421238057828838834188) (lf 15435874358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 1022435875822960708) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753462165680) (lf 7674638256163890004000) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 84023517546408279848181766) (lf 1117005965339246599) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 9298140910026889052236) (lf 12148170899) (lf 12148170899)) (node (lf 2007261) (lf 6936723446222775697420) (lf 2007261) (lf 2007261)) (node (lf 2039929) (lf 8117414160427787976742) (lf 2039929) (lf 2039929))) (node (node (lf 34636831121423) (lf 1035941170838618140) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224218816401005428890) (lf 1022407285433204758) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 745559) (lf 6936723447322287325198) (lf 745559) (lf 745559)) (node (lf 3416479) (lf 1153042463637340222) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 9371783754641110941742) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 1022418282294476848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 7010483408616565243930) (lf 892971) (lf 892971))) (node (node (lf 113811198828687) (lf 3441023) (lf 113811198828687) (lf 113811198828687)) (node (lf 846773498580074636) (lf 125356808634426) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 140754334384208) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 8560136014899087638560) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 10603446300) (lf 10805780631) (lf 10805780631)) (node (lf 12416622757) (lf 9372081014206750490710) (lf 12416622757) (lf 12416622757)) (node (lf 135804116066455) (lf 7674692288364302270476) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185305) (lf 1153024870511509552) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 105014166282391) (lf 94568603549726) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021045) (lf 1022407285701640218) (lf 139100906021045) (lf 139100906021045)) (node (lf 761937) (lf 7969840194643703595022) (lf 761937) (lf 761937)) (node (lf 3211535) (lf 1153042464845299792) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253521) (lf 3342681) (lf 1253521) (lf 1253521)) (node (lf 12416524455) (lf 9371927869829187059758) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1022431476971077688) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 7969840201240773361690) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 1116987273641295877) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221903) (lf 136353133035596) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 7674485122781442850828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131109) (lf 8560262115688654241824) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008776339) (lf 98959670804508) (lf 102815008776339) (lf 102815008776339)) (node (lf 11511025036863824265240) (lf 1022413881831981068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117012018962432152) (lf 1153049057351761932) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089211) (lf 1153024871048380472) (lf 2089211) (lf 2089211))) (node (node (lf 10625473221738958618640) (lf 117658348077086) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216672815) (lf 140754333941786) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 1153049057485979662) (lf 1859747) (lf 1859747)) (lf 3277089))) (node (node (node (lf 11476787339) (lf 3457383) (lf 11476787339) (lf 11476787339)) (node (lf 12550774955) (lf 9150566944242804670516) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 1022435875286089788) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 6936714450018637217824) (lf 17114718439) (lf 17114718439))) (node (node (lf 1466515) (lf 927843786880041018) (lf 1466515) (lf 1466515)) (node (lf 1369121227708629008) (lf 125358956118106) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728659) (lf 1153006176397639692) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 7674728330355460833316) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237069837) (lf 1026922976333217820) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 1022407284896333838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020317460381850) (lf 8117261024846317568014) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 8560145037491505184828) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 9371927861033094037534) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570601027) (lf 1022438072430329888) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563297027211302) (lf 8560009908611962896406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178801)))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1022421580158320678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 7674701301061115166742) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863553039) (lf 3187075) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318390292621) (lf 963883575726948406) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1022431477910601798) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 1153018272367902752) (lf 974965) (lf 974965))) (node (node (lf 7895918115861830975622) (lf 1035945571099918422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 9150548944137946316878) (lf 1482805) (lf 1482805)) (node (lf 5973401671) (lf 1153012773467504652) (lf 5973401671) (lf 5973401671)) (node (lf 13872496543863466033208) (lf 1153025969352065062) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696870935) (lf 1117010363385823260) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504349) (lf 1022420479572934678) (lf 33539064504349) (lf 33539064504349)) (node (lf 712783) (lf 6936768483318561112078) (lf 712783) (lf 712783)) (node (lf 3178761) (lf 8560226106682844512324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 119858445107246) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022425978875985968) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 1153009475872096282) (lf 811051) (lf 811051))) (node (node (lf 7600842271574581174406) (lf 102263641554972) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026184060967) (lf 139650460008506) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181903) (lf 140754334449752) (lf 5302181903) (lf 5302181903)) (node (lf 2023651) (lf 7969849211738563002400) (lf 2023651) (lf 2023651))) (node (node (lf 1515673) (lf 1035914782559158300) (lf 1515673) (lf 1515673)) (node (lf 34638441930775) (lf 9298194960918998990938) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 8117423153333391573004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812360920) (lf 8117450194722365145136) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014032031887) (lf 9297942726354516951070) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135011022429913260) (lf 1022420479841370138) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 663585) (lf 7305766415188206534670) (lf 663585) (lf 663585)) (lf 3326223))) (node (node (node (lf 1646745) (lf 3490139) (lf 1646745) (lf 1646745)) (node (lf 15637749925) (lf 102266661453876) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 1130524465097834552) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 8117423161029972967450) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 11678048302) (lf 14026940559) (lf 14026940559)) (node (lf 7010555477762724118670) (lf 119860592590926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448525) (lf 7010438364923710062604) (lf 14027448525) (lf 14027448525)) (node (lf 7852564533) (lf 1153049058693939232) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073901723) (lf 102258474139676) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280873) (lf 1022421578413490188) (lf 136901614280873) (lf 136901614280873)) (node (lf 6107586587) (lf 6789077437138304417806) (lf 6107586587) (lf 6107586587)) (node (lf 14020088513050675347548) (lf 7969930289725995352120) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805821584) (lf 136350046027806) (lf 10805821584) (lf 10805821584)) (node (lf 96114251522628260181950494) (lf 1130500274231050272) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 107598678076773038304280612) (lf 6936669408524805292054) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227941))) (node (node (node (lf 7453250302387237781643) (lf 3359083) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 9150611980239078457396) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 1044959920737026108) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 1153011675298037792) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 11879702697) (lf 139652607492186) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 6936696424625011425292) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 6789194543922755797030) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384602653) (lf 14630469660) (lf 51131384602653) (lf 51131384602653)) (node (lf 105016045559987) (lf 1022420479036063758) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241869853) (lf 6789122473134578204686) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099734106302) (lf 7969885255928744820796) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 140754333990944) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7674593214670058078230) (lf 128108608413863) (lf 128108608413863)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p34261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226c447c88f0d61200619188a710011ed644f87b491ab21dc411484f909e1eb645087ac91070374031474b828a15760738062877f0efc87386c50d7a191435a86970d2a1d04596826101d6157403190250086181c3a5892c8abb1b6c32b80eb0d6a1af43a08b2d0b9a15723a5cccb186a17c4654455d8c8a1b1435e90250c0e098403187590eae1d2c3ad891111ea240448286630dfe238c17e88d504da0e9447383111162208c41088891136220c44786410aba1ac2471c75712221d6c47a88df07a20fac473822318410efe87386c50d7a19143ad86b5077e29a486e86270d2e1a543a085e904c203ac03190250086181c48588f5120a30741d283a111aa084c4714c1d990230742f88c70a1cf1af432286b50c5a1a54872c4610e7d43761df8c8521ba1d6c55b50dd96060e9c4c04a69877e1af43ad86b5165a321487386271606189c5344b2d8d7a1ad439f81470e8129a653483a1156d0efe35a86bd21ba1d0c1df8b2d21c943a62df8cb6965b1d642a785a10b362cb2873c5550e8543961df87571609438e3ee87a09017207c40550e18286437e07481e2a1bb1d6c86dc335078121463d1889310a1436618280628fbf00f417446e78f72224c3ef43bf8d8a19143ad86b50c4e1b9c34b85e9054e0efa86bc0df00c543560a3806282d7153c29e416982d6007c0b446e78d8a1af437386270e820ccc2f450d385fa434633a82e4a19f13e42008432a19b091c0ff50cb8eb219f423e87850d8215ba864c40107f6146a829c7590b22414a863c0e703c13eee2798fbaa18b051c130905981d6018a357c753029e160c35748279066209a407c80f10ef222443b50578c82416441148b18ea60f3482b477791622074354c74f0eee1aa41ba50c39fee228a860d0670ca910762e7841ca17f192c3658574a17b1aec18c90bb8a3642e6207802aa16f162433080831fe542d626f84d0a167117c0314fc388ee13cc2c785749f7f1d6c7df83971f860c6418d90768faf1f5c3d2c7a500993efe3ad865305020a0c7df48179126205a858c46500c5215642a881b90c6206a857c75b07c61e0a3cec79d0fd942b64418640a15719c43be50a988fa422a853c7110ef941ce3ad86cf06320c6c8398576914b13fc01547978f2e2292852c79d11461d82851c27d0ca94286239909f816e134a84ec4f10a79426e3ad827d07c619fc1c886c30f0921664598858a1331d6c1418163072d425e338878290cb19cc81347998f322192824c04d20920d7284ac0fb0249424e27a84f7005542463ad83e50f09423e13183068a831d6c0af8fd08a771504360853aa11b19ac3a7870107ae1dda845c6730ca9422623f847b0055421e3a7875f0fea42163a786ff0cc61dda2fbc5cf0bed420e2e9867908621c4c305508188e6409a83fc7890efd41f612c82530bd1418e325825904a6418a440c5d30bae08d243fc79d10fe19023f8c641058a220445387f0a0f71d9c83cc641114622cc43f485f8f32217a83bc48320e541d603e816120e71204015507188f211d4015506f804e059a836c6d120d701f42018103005541a61dc82ae90eb21d445b50678baa175c015484b9112212a832c74f0eed418e37785e8a0c3174437485e8a0bf02dc13e83e105c941762e890268feb4144458479b8f361fd243ac89b10e9416e13882c486cf0d9c320441d883a17da82cc8891105415e1888374a0ab09c4188837ca0a71bac3b650519166228a3f9c8890fe5413e119867b046d413602082330cf64012825d03902150d6e1ad804d209320643d2c8870f49411e1fd8434a08b094c0f58218a087039c0f15041808209541678232a07f0aac049503d89f215c281dc0cd03ad40e607c80f70da140de18983909daf40dc76b844f1d9940de228844d1da140d609f80628c03174c3008654a06707ac10b503180860ffc2398432a05f17442ea8418a05b095412982aea05707c4142502988a6115425550278eb609dc32a501580824052812c04104ae018a811c0f5021540861268356a03f03d480ec13f0215406e3ac8093012a4066139901788ee1952804d00905e1405611b8029086d404e021845900c540463ad83eca01f174c3ab870f0da1403607a83370215402e1578092a0131fe43eec8a10fb94016129900494d30d843138a68a00f050c0f05005808207ac11b400f859e001e0208255047100060078007000220fe026841f0f3e227c41f46af86f61abc2b2500384ee0ad4157839700de400607180949fff118c0314ffd9ffa1d9c451879d103a222c1ba863f0d613ff631a86370d620dd4447889b10413f863ac8fe09ff71a0426b4ff982b205740154ff7916620727fac74f06221c041be8fdb0eed3fce26d846b0925077e0ef85769fe310ac0154fd98cc23f627f7c21305613fb60e382d303893fae2e885e6852707e417582929fd30bac14a4fe78eb211dc2ba4fe588ba1cfa7f1c75909f23f8623e856e9fa71d647e94fdf84263f762e884170bd93f6e45a881f914e207a7ecc083052d3f5e18683749fab0d4c38f4fd388fa3f4627c85769f9f1d3c335826b0eee190445a8367914e22021b2c36700ba0d927e6c6d50cba1d827e5c31106f53f2618c82369f8f22cc4584fc58dd61dca7e1c5750d9e0e5a7e0c08303093efe2ba81df89fe140401541dd83ba015c0ef4fbd87fe10ea7ddc5910add) (ReplayFast.packedGroup 6 0x4e41b148718eae41fa434c3c920a90de63a983788bbb17342ee45f38b9e17ca100c02f0401080e017820283ff00bc0ff440980621022205c031081502260168088810b00b40424087805a021a045c02d0115045601b8114822700dc0894117806e045a088c0370221028e01a80a2814f00d405340a5806a0292054c0350151089e01c8226845300e4114422580720892206c031081908160178204845700e411548678ea63f2a210c03b0841108e01d8422883f00ec20f45f58b9e17d2431c8a710d11e9e45987a6908722cc4384809916620223c9c8870f251fa644387e88f63221c3d847bb910e1eea41cc887108520ce44988388fcf224c3f347c591261f120f4c83303d120464198810909b219c42647d190ce1f4242bc889215920f644d88989007226c4014831906220f2423c83110ad20de4188846905f218c43e47fd90c620ba3f5c8630ff91f8e43187ea8fc3218c3f0479191421e423ecc8a1106d1ea644f87e28d63224435847a791161ac2320c8850c8107a63ec81e8809b1ea402647a18f4e01323cfc7a100991e563cf804c802b1e5400a47938f2600523c8c79100290dd63a9837486fb1d4c1be43778ea60dda1bdc75306f51d7e3a6875e8ecf1d343b347658e9a1d927e6c74d1f9915963a885648bbf17342ef45e18b9a1782896c043225944be021912e984300fc610477f8eae1dfa871c5d321c5445626f9114877f1d541df50cf8086433a869c27321a5425e3ab9096a1571d5c85550af8cfe42ba853c757214d4136129904ca09f0104827503f81c640fa7e2c7551f8941f62e8907ca08f010c823506984ee41a282fc68120bd425601f90949fa31d647e8503d8eb240f281bc75b206d40ce1299032a01b04fc8064233808208ca11ac041046908de02082368477010411d4437808610da21dc043087510d602184348867010c2194439808610e27dec0431f791e063ab87808f071d5c3c1477d8eae1df23c2c7570f0908e602082389f9301047e445738eb215ca2b8c7590ae10e663ad83988aef1d642bb456f8eb215ba2bac7590ae93eee3ac8fba8ee31d543b841f78bae07da202c5d5080902f601e80bc818300f4060460b8ba6182a08fc03f023d048601f8120824b00fc0924123807e048a05fc03d017d02e601e80b8817700f405d411d807e04722f4c5d10bd117ae2e885ea8c13174c30446078ba6181a302c5d30c090e463ad839087271d6c1c943958eb60e521cbc75b072d17b62e885ec8ee71d543b9476f8eaa1dba3b6c7550ed944a601e912895971d345654fc38eb23f0a85fc759217d220602088809a270a341448d12a28302e403b913f80f2195289ec4370baa1004368513b8c9a0a0c14086d1227313ec27e802aa26f1934325807f20cd44d6013801f090944a606f84c3225144ce13980df01ca44c61719005056144be260912d87fe10d2895c6b70d7e1cfa894c0790175449e01e804105c52b2e3a887531595449637186270e7d448e021853aa243175c32682190561447e18291089fcb371415e8f1e8bcf1b8c7f285e6a23b1c343728b2d8a9e1d0a52cc66b0cc629623a4c02308fe2cb23a3c7470d661d2288dc14503c5446609d81390e85445e39f8741028e0d8a88ac673222711cc26951118dca13cc368510f802e00640b3510d93c207444c3510b8ce6137c34d51098ce6139434d51078ce618b42718694a14b1d34852481d8b9e199c38282230be91dde3a687768f3b1e7440e51058db6195c3b0c74d0ec1440e2e991028eff1c243bf47ef91121fba3b1c74d0ec53f5e1388fd6a207187438590e2a2030a7432a50ffa1fa087c17582c4a1fb1874828c66f0d2d1dde3b090510eed3db67bb85db1ed94296852881c8a5714ac36850fb863a1b4287cc75304e20f241ba486d864621b44448804a1ef192434d50f58fe6208a447c89b09da223a879c1fd180d43c611f8c30a1bb437402650ef859a0b4c1cc50e9809a437404550e785fa0f123bfc6710efd438e3378606a04b174437186270bcd32de2a7853898d322244364c358eae1d6c16983ee9763273c1ec8a8291c3198c2f948dd8eae1d6c16983ea8f47224c3d1804c90a3214402643bf8d6a1af487383bf0c5e191446e869b11c223ac8748bfe91df013487181fe90d721ac44d88a891d71d2c2ae87428f83227c3e0455d82861572470c6450c9e00f402184d111c21cf44758bb111dd2236453888d0d612ec665b8ca909722e42477c6c7007e010c35e853f122a32fc2918ca891d700fc5d848e18c9e00f4322804309a200fc3ac875711c22ec4475834118d123ae0208c3491c323ac47485af11dd23761df862f21ce1a4446e902511c21af435a90350e8543b68768a07074227fa876c3a50756297a875c9fd074a28ca626c04d0f46224c3fd82f491c332fc62686c70d7a1944322803f007a01040218bb1172230d41718ca90a7e0af429188e0a04b439c1df88dd01d213a43ac8bff204a165466350dd8f5a1e82812c5c3197d237646e84e50a9e332a3dec7fd10c61ef246ec73d0d2218bc2aa80630c8a00f4328804105c600fc6348c4d17622e4461a8341057a2372665c757199640462cb85990b362c8a665c7590eae2c7658e8c819666167c5944b1d8b42169458e4c718eae4042610c13b023930762dc8cc6965b10dc26b4a69916e203644d880c91c7)) (q (ReplayFast.packedGroup 6 0x1f863f0883a8037099400d528b8be2089a1b4c13904ae0da2944c7c10f5204441128187057202e2858c02d01a21e523e5c653095d006e00d814721611a16342865489ab20dc3e544cf899e1352943c6770f094a163d087eb05e54a0e02e8556a503015c2ab527f82220044112527d8286078a93dc4590871453623b914ca4e30514938927980b6078a93bc67f07ce1e0a93ac647095d49ce2dd8f44a4e305142ab526f80be078a936c0fb184149ae070911aa4d311143d152678ca60aba932c6ed0ee5498e24d8654a4c3155c372870b0da1497e26280bca4bb0404368525b8da207be0f78218a4b30cc4085525784a608ca92ac531024117ee2fd8630a4a701bc04a525180f6059a927c34103ce08a23dbc067014a021c3d687b6a49b2b6c925c5871621492656b85871619491e02b84ea814f019c053524580da036405d46a98ea6490c42b882311721aa2921c6a70d5a49068328fdb9fb60dd291fc47d0aed3fc689c922d0a72046c7f8523d84b60862904d089241148ee0c8812923be03c43dc87c50225004e3d2804d0f8e20dc08a8013083d48e65378a19073a2af2917c3eb016e0fb2910c4f90a790ca633984df06521a6439c922ea42f20f438e4f839f0616fc75948dd8c664192194c67309be11cc26984cd06521a3c13080dd243248e446e865504ea488482087790c0e485a46ec67309be237291cc67309be11cc269832904c2486481382d30f160faa91bc0c9018e3a5a91ac13f066a0db2919c27b07d5477e03580a4a2a703540658d7c865311cc26f86730ba61744194873904ca18c422c84cc86531afc36285d30bae1adc26f84730ce61a648a99115007a037416980b303821334916832923bd489633984d2a2a711cc8a984d30d7e174c23980dd05a6489405c8ff500da12b2889cca1185617c465d4c3581ba0b4c61a88a091bb2374889522980be01841b5513d80b248a2194c4df0ce61e2c3bc83650652485c34c43299fea010c13284590c621bc489e83290bd948c62f98667148d48be132922aa45b44e429e48878dfe421443a8886a45704fc1b5522980ae0daa90bc26108e61d5c3bc84d305a648649128ff5095a0a7c03686550172485c913c05f06d53fd62298ff4a44b0984021842700c604e484e5223907a22da910c65505960fac8138306a43f079c0ff521d8552085a90dc3a312b1486616980dd060d48561d68946a3bf010c23983eb07e21d6c90a92170caa0e241c0838d23be44f290bc5d50d9610dc26981c10a794856130804300b6017c229830706c612b48138277076a0c4c047906701ea0e5a909c31323430e5c8d08392a4230ebc907c65f0ec9483613b8394a4171aec1cb52098cf21952903c06f02cd481606c809aa4071bb41db876ea4031b543b151ff84fa0e6224ac46d0929214e3d288530a9547f6370873ea3f70ee43b7484f909e02228fcc65d0ec947de07d811ea3eb1bcc36851f38cf21c4c2188604a3e307f436f85dea3df0e8444451ed8dda1dba8f5c6e10e8547a613982b2a3cf09cc17251e584e619528f1c67f07c61e128f0d0890ca9205e3fd881706b9457e378915ea3bf44ec1cb51b38f021e0c36191b2a3bb1c4c36851918cf246428edc6f11fd5472636e865f23914766306881ca3af01b401551d58cbe1d7a8bcc6dd22f1474e09a811ca3a3084c2f451cf84460b128e6c8751039472e3898606901f203c1a251c987561d9a8e3c5cf0e0a238a8e2c3130725470e14183949fbf1bbc7ef51c1875a1b743b147d78fae075a8dfc6d5228d46f632982b2a3770c441bb51b98276048a8dbc0e1095946d612b8238a36719241c850c182c605841c690c0a0db1dec3bc906d204d46c60a1836aa35f052c1bb51ad870605a28d5c7110f0946a609b811ca34f084c2f64fcb89e63f0c2c781631f95469613b8390a3470c4c36851a184fa0fc2428c85109b9467e32b86db0ebd467603b80c0a33709dc81b51998502465e1419092a32b01c4049519384120aba8c8c4310999463e38786770ef946360ee8ec2a31715ec0a68fc0a31313cc28d51878fea1d828c2c3fb0865460e3b090c306ed4606278851aa2ff0964119517d827e0d8a8bdd0390656042a8bcc3ad0ecd45de2048831009945d638d862b908622522f3c62b0bcd45ce13e82e8a2e30d3419d516f80ea02e28b6c797112d41ee235907aa2d7009c21a51698dae183c38e516784c20d8a8b2c2e505ce09ec11b516384fa0e428b0c0750181457e109833aa2bb04548adc7c10f2945663748feaa2af01d405d515581f605928a9c4730999454633f914f8e121df28a6c58f229713cc2b751498cfe429a7e0c1d11f81451e2c391458cba1d7a8a1c6ef082e3faa1bcd0c306f1450606f80bea26719f485351218b261db2888c0e903b541ee3a68271074e41ea877cd91032635ba1adc24d06b543a63708740a19b03ec08e50bd8f421fac17b50ad8cba161c843507f89f215ba82ac5470e35400e33e877c9ffb037405f44cf8c8e133a7fac3fb086d0d9e1b388729faf183c38d4fcb863642f2470c02d21d122ce3ad9002914f1d347fe48a1807a450244fc2fb2265226e2e891208e93005c3a446af88da1aba44cc13d2095077e3ac81de8bcf17442f34893879a3fd2448c7592221222e3ad90ee91131d4c7eb48878b9e23822aec2610ab9221601790cc90fb) (ReplayFast.packedGroup 6 0x40be326902f0b2612949869338a46b4cec38c8717268240bc2c9923526714d0638b86cb0d6e146c3b59342a67f088438b85c1264a0eec2e885d7267e08649a08693268748d487253418c861b2c32686b70d2e0ac43b5851b094a40ba99fc221266e2fcc38b85c1264a190c18186970ed616e465c532587764c9432685d10ba61a34998863104c6448402e82b1267b025400f810aa6774cec3b58cc8a67733042e18bfaa6732f842e18c5ca66f0eec2e0932517214c6e35f86cb0a7917061dd931b0b8143966648cbd0e3231922e0c2210e2e170487286430ba2174c34a869b06064c562328630a1cb1dac98a90e4a66b260c3078980811b018c0469066a65f02b426953158b7e445e2dc8caea1cb2fdc6ebc5b717dd1706991876b14d22fdc2e08bf294d329a42e385c5197129a665785c3195508861dd93150ed6375c5348221222e439498a83bb0d6e1dac6eb86bf14d2445c99793338a1a1d0a998c5d10bae097c10c532fa64e4cb600c805102154c9e1329034a22f375c98a876b0d7e190c35b8741263a375c98a876b07761afc35b911694d34c543b583bb14d24c9c5fe532b860a1a6a994d121205d4c9e98a876b07764c9465ac5bf19694c9602c80e501d6226a872d0e508ca4c8a417c82f0f41375e6eb8984a64732f465a85c717f94c86251931f88b610626ebd3150ed6375a98ec30304ca1a5a6ebc6bf0c86375c98e877d161d4c7632586cb0b3615dc57d531b94d22e426ebc9091bae2c3c98e931b03b94c764848bfd03a2277c98dd2552633166c57d531587721adc3b6878d0f124c544c2531786822e5298ac39b1532192c36585d3160e2c3c55d83cd210a22d440f91bb0292053c2ba8afa8b8317045f74831809a20c42065313894a146a629cc050bb6314a987d30f17ee2da40b792f9179d4c3e9878b4f02e64be45a5530f82fa05dc97c8bb2a61b098498642218d7e1adc110911b0e854c3612e82b0a60f039427550e58d7e1adc23190e4a4ab05740ac9066a3a3097410c50158a1a1db2187c2fd07d509be0df84d6844329a493e41fb85fa1a5a0f4c26f044207ec18781e89baf1afc321877c9ba709941b14dc781ea364e0379066972304f40f14a6980b2039c070889a926701640f149078f1242aa476c6e90ee5180e37891d086d300dc6b788ed007236745c78b910076372c483860306d203f409a810a925307cc18e43698076372c01c8d9d120e17fc6eb88ed0dca1bbc1b490451b5e364c49485131ba5245e7f59044920f00e46ce803b1b962e445c78907046e00940f989170a6a405409049178076372c01c8d9d120e08dc01289171ba640146c988ed0dca1bbc1b48daf1252375c495c4590c6124a637786e5125214646e3491782764952483c05d11da23e6079810a91db00e46ce803b1b9604345c88b8f0de64c5498785310a6a374c18481f30626241c11b823b04b2095c8a48dd71b5e1c6447688f9126624ac38083cd069629a484249078076372c98780391b3a14c46e993150bfe10c48c78dd7120e095c6d78719122e169449949078076372c01c8d9d0bfe375c98786f30a62374c98a930d1b224c1c483530f82124c3c37980391b3a00ec6e58b91171e4c4a98ac03b1b962e445c780f3026a0484379853506564472987c06100be016c379930e92531c642ed8928a627048401380fd0c0610da983c0391b3a04dc01d8dcb17222e3c29a81f3046e4c1c1b5531188fa134a987c0391b3a00ec6e58b91171e4c3c11b802503e614d4090530f8072367401d8dcb007e2e445c7860301fa048421480628a6b14d429b86d0920f36bc38c8906a61b16f46e9501580be017480a530b84ae08da984c0f3026a0482983c5ff0c061cfa982c1eb042944863759120a607038c0494f0185863c02980c31905020e4297fc13d02154bf6305917f0c094bee2f6825f1fd53f2e7e183131f964be60a09022a5ef038c07584aca5eb1c9439786d0a36f03a48db52f389d2038425752f18d161952977c03f007a0732975c15f20e64baa452c653050222942b752eda5d20e5a975c15f25d20e62839c6cf20e54ba632982810506077a973c0e722354b963c490a6843b097410e52e38dc247ea970c66f0c3a1a5296fc5d30e2647d627891f4a5bb0a0410b52db8cfa424296cc6fb0afa151c96bc75f25ab45b438d4c21886247cc96685430c16308412c92d3804a08ca421c84311454b4602b811ca0e715dc2419072a59f13e429c52cd88621c4c29c52cb8a82057c3298398a593164c7e252c78b223f122eec4070bb94b1641388bb20c93f763778fdca587057c91f52c18f121dba95fc25b060d1fe632c91708c571eb43fc45f38e3618ac2f952bda0ca18ec1ba50a78ce2429a911d22320c91e9e18587a6a57740743a152b9882e409295bc26506d5465e367883b232e0e5a95ac40f080945c645c88b718d220f42ef871d03f245c2959c6c306754ac620b83390bd94abe10982aea55b218c44b52ab828a4442954cfc720c94a9e15b82b3041209e401552a58d821d12951c3a712a14a8636e83a10ec14a7e0af8fc2a53b11f48a5529b8c5e018a398c7310e4e1b4294cc12101fb03fc07e86d0a52f01b406c8093012a491405c929588e61a048f247bf906e1efa949c27b046219ec170529181b606c40ec528f8c8e12b2946c4a10ca920ee18c8281072d))) (q (q (ReplayFast.packedGroup 6 0x86402c805d26d90d662f086cd0c9a08841ac83970baa174435b877306e64c341fb8a4b26be0aa42e5936b14fe143463f8bbf180e31b463b85db0e322b3c0a785911675172e9af835907ee31bc18185ca8bc30d641fb8a4b26be1adc110876f0ee6193415a82b304b62d842e5850d0bc12d8653f83b3977e05bc5ad4359844219341ac83b3056a096c15943b384420d6402c86b726ba1dca1acc6b704421dcc52581cf06b2013c9ae86b704421dbc3b9864d05661434349934686b317542e886b704421dcc1b9930d07ee292c9af864d0ede175c1438bc506b2037407182b504320c7c07a90670a1a01941d987b1025e20ac63f8c7708a24dd21acc2210d6e1dcc1b9806326ba049c110935f178a17542e886b70ee60dcc98683f7149619343b785d30bae0a1c15a8219063e03d409a814120ce019403a83b30f6220ac63f8c6d16b631dc5bf8b9f08a2094401880cd0e3200d40c887950f4a1ed440c80a306b20ae41a08235183520ae0bd8b6d16c22d9c5a3845104a24dba3d8cc4f02f62d621b9c3f714964d7c35b82210ede1dcc32685d10bae0a1c02a8061087a0dcc5e293731b8e0ad410c831f01ea419c286806507670ecc349936487671d741d9882b0f624cd45b680cd0109178662d86930bc14dce9b98c7f189e371c9bac12f04a219342e885d7056a2d6c10c80f5005a033418f90670a1a01d463b8b7f0e3200d482453738c9a17442eb817b1b8e0ad45b68b59043203d4128812f063e419c28a850d00ea2d845b38b4726df00c438c8035018e41225e2c64d1b8e0aca1b9c43d00c2016c1fb8a4b26be1adc11087730c9a17442eb828706e64dac097936f05660abc28a8219063e4dcc0b88bd317762f1412880d30062164c04a806d16e6143401a937117994dce097843d00aa31fc61c8c6d04a2034c018937320ce03cc5cf803721794dce128843d00da2dfc286803518ee4dc63d2871910320d729b7c22114960dcc02f805b07ee4d7c35b87730d9a29fc5df816f16b60aa419d936d8216007c964809494ff4dac36685d10d6e05ec0b88b4b17a60aa428a833b176e2f1428683210bb62f3438c8a7ea6d7313c0b88bbc86e701841fb935f06e631bc2e5c22107ee292c9af82870eba4cd42e885d718fe2f4c2e5821918260c844ac45cb98fe1b342e885d70d6e0c7c19d83b3243a20ac5b687b1019a01a404243738c9a088421e806107ee1adc3b785d10bae0a1c15781f904321d743c48373266a31fa1b9c6cd0c9a0e5c2e585d10ba61adc99a837317a531be99a8c6087ef292c9af86b704421dbc3b9864d0ba2174c143875d0c1a1a343c4868f05660abc28a81f92662097c3188055087a119422c8dc707ee316c2f0c5c718ad0fde366864d072e172c2e885d30d6e31bc9b2837317760934461936c86e70c7c1d98985130225bc4c1898910521be436b875306e20dcc8428833117222dc8b88c6911c619642f083f7081131be637803b26d6093461c8171177531be6378171178d4dae097936d02e230e49b58c6ca6db04bc5dd8bc526d700c491a523d8ba2175c91e4a4b8d6e08843b9850d149549e602f9278a6d3164c3b9530d8b261062525c2210d6e1dcc28a935f0d6e08843b787730c9a1b342e885d3050e4b242c8930d17c22fcc5f581330062112452582b3055e2f749ac824d1b8e0e5c5d9936917f6097c318868d08b22fbc5f680d7007642f29b4c719266a2bec0a78aba94971a3c181869305fa292a986d367027a410c1594ed781ce2e4258dc3e70f09292e2eb85d3046a192c2e88be117e62fac5fd8bef1dae2f6c099803104a21c6401c930d243a08645a784ad063e034424587a51636292c40c822306b14c365f18be10d9a174435b8bd906760c849865367827a03840f1536598e6171c63b535fa6be489e2e985d104ca489c3185363894e02529afc6b704421dbc321935f26aa1a629b0c24b048a3002477c1e711dd4d7e326935ea66b17442e9933513094d7e3499357055d4d762c99252a6b7033406a8b64931f263c307898ca6b3005c0278094a6af0cdc4b15355827e4d4e130836aa6a332cc2e38cbaa69f00e401a8b78a69b01b405e534ba05a08da9a4d349189209046185349849e091460b5347a68e2fcc2dd8beea68f16fc2de8caaa68b215c411837aa68701b45ba5341857a2e3299fc12923a22e9a99dc55b1751060e1bb81830fa2209299bd02300a2371a986c5db14fd474609a88f8a1cb1ed4051502f8fa61f04088501586a62582428c4b710a1258e2e885d723a1170636586b70a35088635b85c1205e0884346901484431704817933704421c5c1dd86b7261a1db48728bfb06ca2fdc32586cb0ba205044b182ad17b24cec2bf851120462fac2ba85db15ed4cee5ec85d10a22260499cc5db17d5258e5a7930f17c209445fb84610c9a17442ea82870d262f7415880cf208a2f6c01c933908322fac225848f11c20d544b153398c96144425850e58d6e4c343b685c1205e11841dd82210e2e050408590230aae03cc34990e4a64b04a408950e58a3a1afc36585d30baa150c21a84c5096a16e4872530d8a1a40ba1b6c14706d948ee01d8037174148d606990bca1cb31145e78ba91712034c91d502f8b820884817806108c6116c9a0502fa66e170411087170c861b2c35b9325267e4cec38c9235205e146c3b5931d21c9) (ReplayFast.packedGroup 6 0x5196974907307314bee2f692fb0429518e17e905ea13f1a0484f546184fa0f841cc485d88e644549c084ae8c8311b43208857104e2174357545f9a7a396ca2ec06f01314ace35992b2a32709d48c9545b8c1a0d3438e545984fa40daa2bc0ad099d4bb60af92eca8ab04d409154538cea0bf434b82af0c1a07e4a26545188ee4302a27c63b20c9513632b86db0bbd512e23b8572a8931b3c18b90770aed511e2b885730a025116241802aa88713fc240856ea88311dc813543fa4560ceaa1ec02b008650a2200c029080250a2a1dc20903ed50e613b82aea86f50bc41d534584e2199c3a99344901f088c40794358c1e2072a19c67504e60bf41709045055d508e451863b284543fe87f9102a8631164219486588fa2192a17c021004a059a950c02104ea2ec28c3d18720c947be95090c323dd4e461a986fd0e394a6e316929aa4c3174c93052098ba64822001c037000543063ad90c08027110c009536584924d929b0c43f2721229614188a4800b00ec002513b8eb644ea7e0c5891f814b1638092c49067114441952b182524d828e9c0f323a51bc637892b0a48718e4921542b862250aaa14c67728511f8609d87e092ef032c4bb4359819e0d629c3c44b270d17e612c85f88113032c044533f82624cfa0f4c5cd03d11ede06287b6a51704f4888521b848a4a2a1cec39d243548561d59214a2d31be48b453c782764f1a22fc25f08bd507e22c941ea4cb0edc93253c3828a4e629d0c0d927414e8e09a93a2a46f09649e1521f847e487a053c0c5014d487612d921ca2a7032c91b50e581ae454a438c67110e121a63a988688fef032417a90e50fed4e06036938086d300d41b4534d81b24d32943c70f250d469e37891a6a30b114c8c2512f88aa44ba826c1eb2099411e2299046a85b1a0405b82e8a58b0f3496288b0a85709b41e68374a8531c3c97e5407862e501aa13c2fd23d1509641388af0ec54fee38493faa8473fdc1ba51ed877647b231bc6330c6e4902a10c47720fd435613090d4a78f14cc09047e18a5a048228cc0e50135103622585db012a024c2438287081a1f84a10445f88be4f1a08ac5070a321b42009c03b0a46000e009800500061f1c08a51db842a476c10b5421848a176c0f38200a27f1b8c2f44fff81ba02f47ff913ea83f17fc21a541d84b217f43908630a83719cc34c483384a204cc3d14009806220cc3d180090811506607193e6a82f03748b754158c92194c26b541381ca129c92954118e1a150aa07c0e92235503606f80bc98df098c637540b80fa01ec32a54098dde17a29e5c0e52795501e18a802aa80b03ac275525783d6495aa01c0df09d5500633984730ca94ffe0ef93fd82c200aa405c3110696202c1ba53fb8f1642aa8d1c75b23454fe618a831721110b5e239911505ae4fde06e88a0a7eb17542e986cb0d7e14e49f9c45508694fc609e81d8a503146c379902285cf016c94042df85ce192416f53efa0ce1b941fd86d127db0c6401553eb873e0dda9f4c0e127cf01bc04953e584e2224a9f1c66f0d314f8696f810aa7bf156c4ce538d88664e3421b525d820649729edc06727b54f760628d209267017449953db818a021a9ecc2a30ca94f5e0f38224a7ab498c04a53d38062111c3d253d1803205042308062a79f115c031497780d625da39ac72b0e6a40e29e6c455098a10ca9e5c4a501294d8e0729362a7931ee405245f98bf219d411a53c78bca18c29e2c5fd046d4f0e2ff8236a783051c1b553bf88b210da9dec4650aad4eee7f58218a05f40bc0eb53b981c202522f1c6f30bc54ede25284eaa76b01a404353b38e224de29d8c26500c5078606d81e0a75f206c3e453ad84ae0d8a8fbc1af23ed4eae06280a4a753189c34b477f8f161dfa9d3c0fb02414e9603680d901294e8e07981c1023d4e8692283e126994e7e12f9012a73b13cc2b8539b8cfa1e0a9ccc4610aad49a601d9268a72f00640315395802e018a1fec3fd08314e4e08586e520714e4601d83f522ed4e3e1328630a71b19e4303538b866a40729c4c10309e605b2982c335203d01c603880730ca9215642a835c9353094c9824977897202924aec97712ba0e844d4538787ea17c42105385837e45ba044c067091602229c1c6eb0ee14e0606c8092a6ff13c42a1484f81c2018a26ec4470196122c033884f09b94df626184c70ca94dee21f83f5083e10243ec8840a6f319f43c2537787ce08ca9bac3bb24c909be33e826f0f054dce26484cb0ca90b5e16682d70ca94dbe072849b00e6025a1acc28b01110a66121835885230a4431b82988bc7178c822536d80724dae3d0936590360d5a9b0c249067e0d5a9afc4390876016c99ac0230179080e11f81e7040543c6132825d0bd1001641c87a5000a107a800c4b109d53ffe03b82cd017931be0758ffe87670ecc0bd817116952ec6157900105692d8632685d10bae0dcc04a805901c608641574b3b8a462eb2431c86310e521f6130887c959f16f465d4a7f80ea419a525d3591b250dce32683728bc3178455f8a9d0796278a2f0cbb1079a0f4c4e545cb87a6270a110c0c71705023635b82210ede1e340464373856a48f41594359867a0d5a0ffd36121e2304a008c01103fd02361b985e106b202321fbc06d017102363268221055e0fdc107822125920424083935901190fde11085d10bae)) (q (ReplayFast.packedGroup 6 0x2bcc52c80b71ff6010c92a94fcaadb16941cd86b10d522b9a52cca5925fa0c5496f554f8d52553aab5c39b0d621aa457e5569829e2bf2ab3c2730cea0bf417055658a7a3f9e389904695c719d417146b18dfa1b5445846a995c61aa435883bb24864772354cae307361ac41dd86fd06220f3431b8a0d128e19a483288b5103e46ec0a4814f142216442798fe7207a168435446b195c61ac436c86fd2aca559aab1c0b705c555862c8939c95c71ac436986fd15c5490e2c8929c95c70e6c13692c50cd2198c143831124821d541b783bd0b4216a42cd95630b2213cc7f08ae28d630e6c1e683110dfa490c40186b106a60c92358d5610d62559c1dd91dd8b362842358c39b2ac21bf41e683110d6213b42c89565077616845078fe1141a19a483291dd116955961cd831124821d5451489ff011a09cca5385a514c555861cd826d258a198c33495612aca559e2cd8a66aacb0e6c18886fd24821d542d085a90b36558e51f8af915be27644808aeb25be10c405b93f91ff5558637e859104da0e6c1e683110d6213b42b7847d258a19a414386eb0eaa0dbc1de85a115c551f60a7858328f9553e1b783c2a3bb207caa7903c8c7b053c31e4ae3941a23f456e826d258a15bc331864b090612048ee8ae28d53283c56e86a915a1557e218854291630c441e686370ec222c48c34e4d9a563a840b78e4caabb09cc171555b8c8e1a5aaacd3a505c5555e389867b0c0d555614d8654aaa705d4685544fa89e0df2aa4c66f0c11187e43b881c8853187c389866f085218128eed40723b94f9633593e4885f13e43ac87132a9210bc29c555184ee0c1aaa7c1492375461e31b91869163228c31d8ff7116155361388766aa971a04a6b55498ba64772aa3c66f0e26186c302551d8ce60b5aa40c75b072e1b34a0052a988fa5204801476786ea430c3b348dd8cde547231ac8dd0c6a18e4954875ea94719dc38794a2aa8b200c1915543a8e2182aaa0c261206954fe2158404aa7b0c6c0b08392aa030f5ca80442f862a51242178ff8a3bb13e48ee553b874650aaa9cc26d258954de1118821101a0d12a9ac0592a6702ac8b2552d89f254b47e948d590d2235440e553188c613aaa97d00505c14abe13992aeaa5b1c4c21892cd24da150aa95c63b06f954a612c8238a597057c83992ca91bb1d3444688e3116a22a446e55278e22542aa92d40b02d9548e03793b8a4830f44335827124815486a058164aa3f06646d8551d8c361a5aa5cc4712971546e32482b291bb23743af5445a88651142b7437986f21d8aa8cc27106f522261d08888a037219413b8759214619d417e904d090650e415993a120360b8c072900529da4112a8bc273294d413617e904caa2b34c404c945d00e615d2a89c51928ee1a6aa88c15f2079543e38886d0aa1b1e243b646a984da1aa2196c32d0da1542e3388784a90b057ca428540a98f13e43ac853d037a531c7e846a98cd211ac35452fd88621c4c33c92fcaa1341a434785e88fe3173c33382230fe1541e21891f30d1a133aa82c2230bed540e13b94008e9f19cc26f86988d631d3c35855018cd64192a64c4df2992527a954d2a9114553fe3ac86752031490e41094fe8d63490c35888e3104e53fe45b92bca48718fc92154258396071c03a80bc9113509444450a38cea428aa7ec67523c953ee29e853b09f610d2a7cd34d038953de12a830685af0b5c88554f58eae19fc80c54f38ade1b043c254f187ca1e0aa41c3e502be520aa77c3870ca9217626f885ca9db186c34c54eb8e224242a4fc4df293d428633884df214153a626f94e788e612b2a72d15b0225538e1f39378a3cf502c8f354e1a27a49f2a6fd47125f9537694682b2a9b70ee48d254d987c6458a3d3c6fd0f4d535e04691e48f271e4c08954d58e222c6aa69c6e90bd92c6e33f8b1aa9a3013c0154eb78e323ada149c699052617a2a67c67507e1533630d8602a9971b1c3659400a9934e0426854c7a892531632586d0a8930c54a2454c3a80e1b421cac399072a0c4c1e252a58d724a92a60c27d07c20e52a5fc31328c152f63858604a9771aec3618744a0f71974336907aa97319b442b54b78082010c30554b58ca60ac23f4c2250fd21f1aa59c061046952c60f58234a95f11f42b950fb804e00a487d54ad88fa427aa55c4830902501c015820906751e4e3c987c6a95313e436854a78d0211f432a546b80de05b28f3d25d02d918f62b2863d11c54136139946b23ce4134157543b862a50eaa52c6770e1e181a6fbcd8f035237daa1dc2752875528e10f8606a943008c01381649b4306646d0549f88e612baa4ec71321c5526e04186610529526602e8057060d525e0718096a92b09841834def84120ad26c2cd85035237baa49cdf30352362aa48cd81035237aaa47cd8d035237d2a46c195033235826afcd5f1bd206a46bf4d5f832a06646af548b9c6606846f4548984ee0c4c1da8396a3370ed48cd5487a5d241cc1cb54858ca60e5aa41c3990c92194c3c294818d8215da24fc49f0ca947fe1f191fea8ff393c755816f1a6151f62368564a8f701c404a5479976201bc15a547781c6026a837c02320dd51d61f09458a8e718340fc85e8a8e3010c217802aa8df191c2bb546d81ca4f9aa35c2b3274a0b7a8f3c2b3274a479aa34c03f007a072aa33c319285e0e6283ed07d0469) (q (ReplayFast.packedGroup 6 0x4f9457f848112222c143078b0b28560ddc72783c71ff208c4ab3542b829255829f2d4fd0cea0dbc2ac814f27ca393c1e3940b21a605b405b913491c719d494a901910df2ba4426c59915fd17f6046839d0dd61d54488898906221d4c37e839b073e4b247e292c714e22b6c2bc8aff1126053c58285cd0dae19642ef8a4904e221a4411882110ee52e4471943515d213bc58587f915e9177e56d8659122219d413982fd29fa4fbc15782b3232640140fc808129da01c430685fd2126177c368886f27f221347f98ae8892b160c24a46f18de24b229f7c67504e60bf4aac82b2a6db11b442b50a38eb6428a80cc75920314abe1409466a55b1d64a5350178eb2405a7e5c01d1f951f863aa94d681ff03fc3f0506d8eb641b2415c12f105547c602193eea3bb00bc9b651af88da15ec24946338c1e18cc8b4486d8cb647c40fe886c9003200444b518d862254dc31c505784e2415c31c4a6b94d62c248f68a14a2e31acc48350f986a629c2430c46109d5216e9c08ff529d118fe42d886111c6209c31f837aa1e3137c266507788fa2b727fdc1f104752b861d0895891db0b3ca7b4843816e3fea376d0c30c711b4e18883cb235d1ac633a8755011a4dd417e827307765372354d19f108650d231cc31121f1157e138837489531c4caaf439d8c72157c25483cd0dfa0e74a8090850d521bac3b785a90b3616844ec8af9147e2bac05b95068c73157c1ce83cd0dfa419433486358b362b7a2afc4a90d524b1a254c4a90c6a41dc25486350abe12a41ce83cd0dfa419433486a90eea1c5c5738a1908fa163c2798577130e2b643c781490746020ca2f46358d6255d41d389468abf12a42af90772aea47722afd29d0abd18ce9569562895312a42bc83cd073a421436986fd20ca18cca8083110abe166c31c875908fa18d45849517148d157e1e686fd073a41943348ae72aee25ea254c3cd073a421436986fd20ca19a431d95010d521dd438b878f0b3612a42af863992fe55dc57e455f879a0c449ce814906fa18e4411865308fa31a45738ae128a628ea254c39d0b361c5c3ba878f079a1bf4a8090850abe4a7425446d38daa1b5c36c8b0916065334537456385fa1a622afc3cd0dfa0e7483286692a021aa451d855f05fa4aba2afc3cd0dfa0e74832866915ce298c1d086b089532be451f82fd11b90e7635484a9116a207c2af839d0da6158c3b9439d89520e7437686a90ee6157c45a881f0ac716442b188b78b3625fa2b1d53b23b90e762af88b5103e0e744a3856313fd0e761ce942a8ac70c441a988ec8abf1aa42548fc50b221bac3b7855f117221dc2b186d70b362bdc301860d0c361a3c57c92af103a28fa2b1c59b0d5212a49648fc50b221bac2af8893011a1d544808ad315ee19642d28adf0ac62be43fc85a115d51fe633987550e264b7c8f984310c160c549fc86212a9608ca2b1c901117221dc37e94350c1e28fc8b893f929f9157e2cd897f2ade299a254c7f90d6255d41d389470ff21ac41d083a70daa22dc41e86a9079a1bf4188875312b243c44c085cd0cae238c276918d12fe157c2b1897912a20bf4254518d8d620e9c3a983110dfa22dc1e686a9107a0e844ac90f1130222e463488b50f2e467c2bc86d50b9a238c27686570eb255e44a8827305fa0abc15984a903f253b4306944ca1e3231436a8fdf21e225e42af897ea1e313cc301945b2b011fe63fc85a115e51fe63fc90778b362bf23fcc4f12afa1bcc45a881f130e54ec50c890b0d521c5c3fc86d716065604878922a8ff31c5c3ba878f09e255f437988b5103e261ca9d8a19121622dc41e88b910ee1aa41e686fd06220dbcabf834d2b022c0c83b871b0a8a1fe48c6842f16124534a1a904d148d1fe645b883d0e361514379890b07da531c8a686c30ff22b6283bc759121618343078b090ba61c4c96f866f062a0c5c30286970d2a41dca38827925e1560610991a71fbe10448af92a1062e501c28a907704f251e42ba557f907a203437e83450e3a087c3068603160645a4a4e8b08aafb0c44537898706a61b64476557b87f61062ab9c6c30a7907ee33a81faaad302b4076552b89e648fa315c62b05e112a61398675224e0abc10782b3012212a4a2785450e361834ab486988cf71d642e9867b203153b69d286750d320b8c0729005012a174c038475f8cde53b231ac63509da1d7c45185771f8e3fdca9544a9a32619d41399127055e0acc1078091011e12a425384a10d32041c0158109202610122eec699095618342ee556989ce55a2a95d065029254aa8f0c67323c1513e379851b082655a29f5d3a509a523b645b880311d94f960a793ea8ac70c443a9950127ca22e42b188b690f71f7443d456391c6158cab9455f8b02451431a855f11463f1c7fb944eaa2f174ca8b5579aae611a42b75577874e1ac2abac3a50d6155ce3a9866b04e2215a9c8c6d9272155c610492a0aadf22dc401831106a61b64476c39f0649224e476888f8a2a469a31cc3cd06221d4c1be88930ade208431c888eaadb052491f554b8eaa552aab5c3eb039155a60848062aac71b5c32c85deaa9f1a04ab146a98d52166cab54a59aad2261a354c7170d521dd43c7839b0d620f341b78a5907da4636886918c94b355b423e954f0eb20e6c1e683110dfa1ac4354836f078213cc91f814906ee209c45d90650b42) (ReplayFast.packedGroup 6 0x200438e461f803e124602b810a85231bc456d846d1312160c38b831f06ca0d4c18582951622176458286eb030a2afc3ad86fd0522286c8fd83b904ee54243b986590f4e0acc9d2861f29da12445249257109252744068b0b04460d1477f82c11b29187e36c83530dfa183430d86830e3a2c2c80282e3113a187c52444919fd6101c24884d909b61a643398ae88f4f0bf4154868f1492495ca4e8d150d47088c585465981020acc34785151fd50a4656d86d906a60c2c4c48185157e0ea4041865903f20c8c402880710961fbc3e890b71fb20a448c58ae904d60bac4f1905f1491196656d86611312020c36c8353052a2c442ec8b050dd61bf483085ed0c1a101c24a9217109117663a88989052a2c440c28abf0e2e17342ec86d70cb20d9487c8a71061615fc3fc8a1b075207f435183230c1a183c40287ff1616212c3d384ef15ea52748f9903315d23bb485b859315b51fe62ec86eb0eb647ec1dc808d25922b6c3fc81f9208a18cc585859715ea13c4a4e87130c42496a3fcc277011a0ee43ad906917620ad4369c68900e11a8e1d4886c8cb30a545888185157e0edc9648adb13120c4c2ec86eb0eb6244438b87730d46196419d88b30a1a44f4915927d1436517413280830ff22c2c3078d090b7a354232cc2951622061455f83b725922b6c32c85d9020e213402c86d304ee4b72369c717030a2afc488829516221bac1db92c90ee61a8c2ac805910be21ac833875b10de195433986d290df1c5c0c28abf12220a5458886eb076e4b243b986a30ab2016442f886b02ce40dc0d981bf078e495c5248adb08da0c4c3a8875b10de286ca2e821704d600a424284e501da0bac3f887f9161521be488906728764784369486b8506056c431c3f1206d217e1db875b0cea51d4a178167042e0234a05484d82121c5c0c28abf12220a5458886eb0bb20edc96487730d462b6c4c4935d03c62134141807d02b640dc4f183f103a219d485187e1169e020c50d484d852a2c4438b8185157e244437585d9076e4b243b986a3020e07e456d83130ab21d6c0b3947514921fe4585860f286a218cab147f9a5be1bc62cb8af48d470c4c3ad883b232e52241cb86490c9a194c14186d10de2085c030805904b6097c34c81070a2a13ac01586a308091bc68cb83130eb60e5c32686d10506194c324883b067604240838515227a48ac9a9802b080a0184132869909d61a8e215867b885a1c52050c9e3096a29241f880c101420f546d54295852a26222fed1c9075607f4aa288a88bbf137c3398694864b5134435919e852b0a5436a875d1222061455f87170f1e162c1928adb0bfa286c8cd94890cf621bc33984730bbe417435146d38b322ba2351d19f160919eea28815f299d17f60c28abf052a0c9456d858b0e2e1d743c786d523aa177c574859f15ea2ba431d85fd08ee213231dcae90b4e278a2fec5411099177e454883d115621dc0c28abf06261d6c37e87172216137c33984730d2a1834131871b0a8a151c57a92df1616207452490a306021744991926f0c610c962c587170eba1e3c8df88ab115a212c3e8832514360ebc85b8ae90ce6177c27985fd2586278a2fec47d1f8205242bb45df9436020c24385951aaa177604c93810a3201cc2694325a37e22ac63484870e2e1d743c7875b12220ed48cd948904ee51e40fc821304122c14a29944d07e2495c306860f02be055c5858aff2412527480842958daa43e4538830b075a162c3b188a910060c920c2c39d1312061458883a70daa162c3b188a31fee18e452486d313c622ac43b884b0e2e1e3c18886fd0cea0a5487c85dd10ce0ddc31d826d078e0cf450d90d305fa02dc05586970d362ba430684630b3217d42758aff0cf62c2a2eec58b0292053c57f84f31f8648fc56d8ae90cba42dc7f98a1b010213b613982fd0566105619c82b0852b0e744c4818516220e9c36a858b0ec6228c7fb8639149219d4454883d11561fbc38b878f06de1bf438e860d0d2a1a5c17582fd01d6286c1e1865f04da3d5c433829524fa05bc75c4185873a262420a8a1b074609b427685910b262bfc56d814f0cc2020c4338823104a212c3e8818489db0e744c4841514360e8c2768823104a31a442587ef0fa2177456d8661010642dc5748185253a2bfa0c2c589029e46bc2df81848bbb0dbc3758773077a286c136898907461bc458286d70bba2ba42cc914d15fd177632d847309be527c33985dd01023fa2276c39d082a286c13689890746219c0a4814f2ac22bfa20ac39d13120c4437e85fd082a20844128803107a217c47185790b22164c57f8adb029e11b42cb947d15ea13b435186ab0b322ba42ef90f914e21c7c38e83230a8a18340fc92cd20c22c2c8b48b048bbf2b6c04686eb0eaa24441dd88930ff22c1458585df0cb24d1452448e3882a208440185fd073a0c449ba90f914e21b6419244158bfa02341ce875513120c441b787170da618e44f18a49082a16442c98aff029e0ddc1e388e306ca43e4a7e904d21a61dac03c80b71ca244d40b648e38776413220ac39d0bfa18e4524827313121b4c4f1808d0dd61d5448883110e2e1dcc9ba876d06ca43e453894fd11c62b6c2c493e515fe4ab42408ae909b63d843468f69285641848ac82ad041610547fc84eb01d251faa15ca490eaa0234a7e898913c61c5c9ba836514e2))))) (q (q (q (ReplayFast.packedGroup 6 0x43b4588559b81422c3aaccc6a3149150b61cb91d5957e475458853138c9a2c44ac68989056a0ebc50d46a38d462a72913d10b27413206321864d06020b8c06f869a91b7236c91387390e7a174c2eb8265046e190c326931305c20ba406e8c81200e1a449914c818c86193417482e10d7e1b2c36686b7285a485c3489323036251bc29c8c80a627236c32686430ba6175c132823726261a4417180df29a2489c39c873d29ef32f42de8bfca9a306e4803531391b6489c39c873d0d7e192c36586cd0d6e4c8cac48143218e427c0d9959b28de320246dd2270e721cf42e985d704ca08dc09f836311b62924acc932318660aec3488c4a99232afc1e48a9c91b7489c39c8c91244e1ce413283eb07e204fc1b188db036649f4a4494f691b7193413292270e7a1ce409f83630d9a4c8c3488107299a0cdc15783972626056ca6888daab371afc36581b70a79566691387390c865664870869aab33489c1b080e712224a6a475c73904ca1afc35b88eb2b11236e5b788db253556562329594ab2f0994a84559584c63f6aac9c5d10bae5452ac8cbdd05122f8aac7c1d113c55636488864d0d9a371c1cb91d5157d562e32182610529562632186990e721a6aac3cb5b18da122c63954f78c8653dc074869aab0b2d3c5ee828b17b153462eb85d529a1560e10b83330565560615e8bdaaaff2e4c5b98191176508d612c8234aafb2edc5dd828b16950eae36685d10d6e0cec58283ab162155e65ec8be106422f8aabbc4651fb555d602d80591fb555be6228c1105162da2ab1cc372ac63012989c6430d961adca8984a72625558e1458b58aac309241268c02aabf1afc35b87450d1a1d0aaacc98913c6162c0e885c8875719341578a710756286a61ecc030bb630f2aa5c4a5083155162e885d704b6436410b50f38ba617542988436984730042ed8c2287570eac8795339a6722f6258cc57d0b0e2c62a9dc30d07420c8aa9bc1fd14352dbe60a8c4b05162dba90bc5d30baa485aa96c59715fd545e0799136854f17442eb82a72a2b096c10b51759822176c64c4a7f81f629fa2fac6f90dae183c8ba85f4a6834d04618550988c63f6aa83c6490d2d5406a808e3f02ee342aa80c17302fa33daa7bc0e72929435e23090d6a9db39f474d828b1a0d537676e85bf1f6d535e2a7873ea99b0cd41b154c582d20594279802128893eae6e884bf1f5551f623e947ca987014402a93fb0aae1c442789482a16b19cc021803d08e642d27ebc6f91fad52f684f87031085511ea218ff9288d52e630e94bca543082c9505483807e010c2a14ebd8b763af2826c15f29061b0c367904ca79f010c9e754a9849a48d28acc4f908fa4564a9650f58cce43d2a53c66b0d49482e1dc827724161dcaa3ec67d09ad1c0e22a8436883b1c0c20e54718de61d643258483298551be3ac94c50aed4636382918c9253174c38984310cf212a4368860b01fa24a223fc47f0166135aa33c5cd0cae41e4882512591461d92852d0a506f5229e35586a10d4e1ab44534fdb8ba617443184777a24a228a352c77728ce1a947ed5467a0ca1a7c3bb52bd8e024af2a2fc60b0c0e0ffca18545b8292219a87ac3c90c72088c87a82c4a8a71bcc92b823304ae0ceaa26c25f042d50ae18c82810731508e038903ea80b11d485153f784ae48aa20ec66508394f962408404a763163432e91789b570ed46d553a98eb252a28c3c637230e508c3b0535d838e01d40e544e189c24cba640d01119013e462df8f90a68b3ccc3b58f468abf430c2af52dd8b2e4ab62cf8adea4ff165c2cf8aa0a1e311cc878526f8ce20fa48d5525ba05a08e2424c03910914136a37878490af215c8264dab9b56522282ac6fb20a9485e22c8434a413016405c51fb83da0a128eac3a7131136ae6d5919aa35f1a54a028696a323037416894f68143028454e518b8b4e2ca28acc679086212a40dd84d6a26b0f4489a514395420e7456145f38c1e17ca89ac3d7150544967e3908ca1f3183c44350c58856133283dc16924a641a613b82b2a0c318c434e4f6d9eda3bc282ec58d20f54136455919e91631c044584fe98cea405a7ecd1f30d1a4642610c679184136ae1c690c128f2082483a4d958856150a417c4630c611b8e37186710e12179a30bc82f0c2d354633e84cc9a2b115c21b4d0980ea0592634c70d0e89179e31393a9224a179c34a90c50e8123be23193b091c715f48cf489383ea0c72437c14500c6115c23084ce90d713f40b6416b89e205aa42fc021004a05b2164c25503e20b24119484d8e121e12424c23f11dd1f9e3e287e724fd201e03380a2900b0aaca0c48018da249742b4816c8fff0a9c4d447f981ba4fdc33980be8f4f048c08e870d01f91c76370876c8bb30ee47e24559827a408a14ac78f0d2d0a4623984df095502864c482951622061455f875b12221c5c1488aff09e616442ac836521f23f141dc8a1b0bb22b6c7e18477070e057c0b1816120ce428ca0080a115d1176624380830b1254522acc59124c90a4614a8b11030a2afc2ac87510bb22c142e8829114e20edc90192c91f8a2b6c236889314361984083851522b2183430d86831616173c3788a4904d6199c1b3881c8de30c4c3ad827d28ea0e5ca0581668cb30264a2e8283072d0a462ec8b05052a2c4437e830b06a61b6414892c922863f741cd860d03f2) (ReplayFast.packedGroup 6 0x313c36685d10ba6175c35b8037068204ac60d823704760b6c0079005047a09645bf8c39067631fc06488e5150223e63088c4c869f0a5462785d30bae0c7c1a7892f183608dc11d82db001e01745bf8c3911f22e7c5a29023177d2d16035819d0fed24be14a8c4f063e0d048e88b9e91b700fc02088da8d471a8c3c9808d14e2286c1d489888f2729c458883ad13111a8e0f482950d9a17442eb86b70676244452486a3289a0234588958d284d1a8e4c486bf2b360a5435b87450a22192c32686cd0d462afc1c8839707c203d46e3850d24da278c8338773096201d492681dd03a2523a351c36f074656a48ea452797322eb42f88ba0897b2ee45c9834117790fe698b8bda83d3174c2eb82b9047607a41f59599183d07a615c864d0d9a12f41cc83f107f20e5c2e985d70476174458289112b361a8c5dc89890a4e2f6c07381b916f201ac0f4949903c5149e153817302de30b45aa851501c60aac6119499253630c225ec5d30bae0ae411d89110d46567c1f88c1e87f30ae42e995991222174c2eb82b90476307c60b83f1125e0e0c1cd82950d7e190c2e885d50d6e566c860802b00ca07a450d84bd0d2e1a6c3a18465289a18bc600828b16aa03940a0939483d3174c58587050cce243448785d1160a175c15c823b1772307c1f88187168a0a5460c808d2912327c5888a71115622a445786db061607a41a88877101a0d2c8e385f701e2149c1fc8792a183174c58587050cce566c2e88b050bae0ae411d8c1f07e224bc1c1839b168a0a5435f86b7218212f40469489193e2c4453888ab11521b6c1858877101a0d2c8e3881d0bee149c3068af50a9e1d1225ec5d316161c14333959b0ba22c1415c85d704762d1432186cb143609ac3c68b11220a519c45587f310ee0b1c40e85f70c1a12f434c8ae9247e137c57f846d15b54306acd85d3161617442eb82b90476305c14a86bf0c861adc3a087430c1a20744398797193e286ca26869b0c5e30041458b5501ca4f4264fc5d1160a192c365808d29122c444c48a710cae45e42bc85850aea2bfa497c64d0d9a175c2ea839702b6055c488802a8f632f846e387b09237371c02793e691b72e7c1a08c1a8c33088c611445d80be01841b142958c320a5422e85d10baa114c20c930d0ba6411c046885c88bb186464988db0ba624bc64f845b08ba2c2c48d85c72225327e14a86192652327c3c68364993f186414a85d10baa106419a92c8925f0a5430c8c9311b617442ea892f08324b2449184a5066a050c1b1805924f924be14a861911b61afc35b805f00c211741b5878d0e7d246e8608c9e894b24bc5f642959622236c32184a5052a1a5439d878e852b17442ea8619094a117420c891b11b6190c27490d50d2e1cec14a44a591b61294895958b2455129648d88db0c32190c2e885d30baa129422990470832137c34c851504c2192c25780e3206912962528922982711142218cba9247174c58544a58f1e246c9ab86191926236c32685d10baa444c491844326aa4304349845b0832121c25284e9056240d41af927d125e04c4609901f078a0eca609c03b03fe50b42f88b6d18263124067938aa85b300460b8b5501a64e2e14588e0a6ab324c46d864309b21a649c58c9311b649e49aa538b8aba4d562e3892ea64317442ea9320a18332cc2f88c269633050c821492f97b617c45fd4923a6ae302c30c88db0c8619342e885d51246018413084190d3230fc25282b116c60a2c50d492391b6246c30c85d10baa248c58c8419125e13a481a492f8c861a6464f855d125d2c6630c84131632165465149239246016c22d8c9f24fa24be2e38bec9247192c2e885d50832163c7e18dc7206a13a4257491b8c32324c46d86bf0d9617442e985d500aa014c01f8043125e106463690c10a7e42d4491859f123531b6ad38cc88c331864636833312c531b62e88b050c3231b4989c13f299943060a3873b06d531b68608c931846174c636887b0be22c2a636c64311b6098434b80610c32174c2ea8c6d086e0cd48e8931a9927174c2eb930a98db1cec9c5878e90f7324c2ed8c0a8c33236c35f86430d6e50b430c86970e7e4d5230cd0c10c9a1b342e8959b0f1a04fc9ab861906c6098480f82af072e567463695a1180d18669ab959b0f1a1c5c86088db0ba6175c18f835f046e07fc9898c6d180e306c22585db040621ec30c542d91b6190ca1695ad08c21a52ad6c1472182236c32185d30bae1754a1686950d2e09840758237272e4e5401593cf125e569e61985f1194d50b635b873b285a1e3a860c8db0d6e3324860873b0f1e4e2ca16c50d0ee54e2e3b595a6a1834e2c860805f299a50b2ad5d59f28c150b69c595ad11b631fc9c590c100aa56ac32686cd0ba2175c10b8c1314360a3c5b68dc728594e2e46d864d04ba09846098c49271631fc157828914354e2e46d8cc927161b2c35b851b066a1dac1e2538b8c86236c130869904ba1b2c32686b70562146c9c5801f26c556b6ad588db0c9a1b3409f94cd06c631fc19b91d512220ad46e38396a18356ac46d86430c961b2c32686cd0d6e04fca668c7f0a3647541c88397122240d48608dc70b2a13a425655ab91b633243c6922aab53023450d55a78d961adc28d83350e760d92ad2c5db181d326e6648c9b0bb63052ad1d33917f556862ed8b04ab3f055c0ad9066ab3b)) (q (ReplayFast.packedGroup 6 0x1ede0cc87b6a6674ccc0b9817118f5305e01f8c16a6672f3c0bf8bbe94d329a46354c9998d62dc464c8a68a653034c0668b56a61b4c343cf87ad010e4c865b393178b862da2609cc1319421144652530d826204a45d3526d970e170c5c4524d807600e461250c7a18e328a91ac13118b704bc62d522b805e00b45a9422181aa0882628c6430c9613349a64b3b99762cec65247bd98321ef462851d78476099a64fc0db03c531ae5b88c6b0a2a2e442e885d500b6475a635cb71193e14449908c6b17ed47de19c9330a3af106432592f2919f131482348bf8c861a5245ec8bf119e0e7445e47f780ce1fda8e3c6430c96134a8c1c4df208d45e609e90430d3143ce3218698a00f03a480350e78d222f72863ccb90a462ea264fcbef0a2a144464f50c180a2078a593c58b0afe2c9a64fc5bb0b6e32e264cc5d10baa116caa54c97994614a45d44c95992a147c2908ba0992b32842948ba6991f04dc8fb4c81807e03ec6c94c6b8b6a2fca629c45721e5313e35f86cb007e010c29f4c3d807a475a61dc2b10789307e0a09398982f03cc8334beb8afe2faa4c7c5d10ba6263a5f5c57d130d2f4e1b8834312bd2eb62538518973f46dc0f149a5934a161c4c54b178b12162c58b4b71973e2dc464c85b719292e7e5b88c99173e03a42dc8bea973f2e7c0a08b71193216e40f18bea973f2dc42e04b7f81ca129c04d808d0b292dc62868b71192e16f45f58b73827a437a51bc03d146d1c0e2e985d50e052dc664a85bb0a1a325a5a2c1b303b9220612a82d11101021603480cf01092c2e1699384960b1dac1e1492384ca1cf4a84490f807209143cf490d805a4daa47cc2ad2701236e0dc90c68fa701b481f479384860d0411243cb879a28ca1d5c0c701a62dea1a8c2592a110a565a2818903162dc20f4c295079618440f483c706a223e43c98a490fa6236c351959b07560e6c321869909b21afc35b87450a8a17445888b05220a22b43cc9558879707a41e388f90f2629241a888db153a190c32686cd05c2278c1e58abf21ce0e423c9c8f906a207a41e38a490f261f4e321864d0ba6401491e82e08f27236c1a88793153a07a432685d10ba6175c487833d121a301c60d934b0fa524361a8890d11b60f02487c8db06a21e4c48682950782313a486c8f9097a292247cca9d03d20f1c32686cd11f10d4654e81e9078e1934366835111f30f241ea89e3157e2444acf839886a329240f483c70c8619342e98351200a0b8417e959286a30d4417e8a9d03d20f1c1a8919b157e0f2c4f189110c8619342eb85d505ca02c43efc10700550d4614a86cd0d6e0cec46d81e9078e190c3268351008218441728a3707320f0a1a8c2950d9a1adc19d88db03d20f1c321864d05c20ba401e83508f7b0d0c5ce4351946e222c1e141e983d22a721a7c1b903b107a6acd81e914920d441a789110fbe1ef425e85d3161617445828611054e0a5435f86b70d1e0bfc180874511f2050428891d3279e308c62983410a4d23e614a8c6118620d048e98bac8fbf174458288db16220d441a7839b157e0c4488288a31fee0dd413682fd14351ef63088c810d7e1adc14a87410e86050494d46118ba6175c12a8236897b184402084bc87f30fe45f044bd8c8619341f087df0c210d463de8351124623e41f6818716fe0d3c1cd81e90c8619342e885d30bae2c1455f86570db60c4425e82e3046e1a8c11e8c49171a460c03587f6897b1ef447c86cd052a2afc1a8892307da193432191270d7e1b2c35b81bf038212f4a378aff029e262247cc34f13121ef43268643224e18444f1835112460e0c0ee81d116e62eca308c6cd2b550d461a8860d16fe1ef41a7839b03d20a5435f86430ba21adc582959b220a1d144c488ad0a8a1a642c5879909b21724aac83e111f10d4646d860d052a0d441a781e90d7e190c2e886b707820ce4582959b121e1d14308890c921f183414a86bf0ba21adc582959b187a14443a2490d8a221a64a0793388c23034c127860d052a1afc2e885d30d6e29c45858b052b36243448783390c221d146268511025e314a47cc2950ba2174c6288c3b04a204bc0698b0b160a243448788f896ff236c5884b7981b64fc25a2cb95033a2dd2540c6430d2d0d4618f88db069e1ef41a88b4515022dce0a486bf0d961b3435b89e313120534a378afe968b0d440a4831f11b60d3c32686cd07320f021a8c31f0c9a190c3de912711b60d3c1a88a8105ca28dc5e14a8187c20f021a8c31f0c9a190c3de912711b60d3c14a85d10ba6175c8e884bd05c608dc351805900ba08f48118bbd16e62eec5e98351006a0f140ec8b0b160a0a1c5d98611121a48d225eca3717860b6c25e4a378bae175403a80f5005524be1c183c09247190c32682e10d46323a472c26d0ecd1ef60f48a4885e71ef417948db91b60a5435f86b70eda4cccacd48db8f1a566a351c5d30bae096411b434f83d2248c351834f18d51f4e538953716090d3e14a8c4f11b61934366834f072e567c3e98be32b1e26223e9c6cd0c9a0e5c14a8c4f11b6567c0ee434f852a313c46d86bf0c861b2c32686cd0ba61adc4728b9f069e0cec80291d301e6061c0de81b70382419c5df946f17c62dfc4978065025e031c17180a3146e295c3da814f03af1f4c0eb434f869e29c2497c6cd0ba2175c35b833b243a545a472c34f052a) (q (ReplayFast.packedGroup 6 0x1b342e885d3169604d41008b5b072e2ae41b88b5f03824e8c29c90d7031e096c4fc85db16a508060a980cd06b2031c5a3888116aa4d6c3488b6d04562d8c2f8804d0ba2174c1538b530bb62c020a9c153044200f40368dc7182e03540a98ba306b201342eb85d1243a303410085db196608844408c270fa631cc061864d0d9a2f241cb817105322f4c643429984c61afc36585d30baa0b4c62893bf2026050429e420181aa175c1ac85d1243a054c60682211102309c0f3803d00da419c0778299190e08043ed8321182e2e8a190c0470092030c1a192888403079c0248201050e4c0a14cc3590532098406a85d70ba248740a98c0d0442220461381e7007a01b483380ef008e012406182d30f6e486405c8c5117460a1c0c390350402115c3ed8cab0f821484089429982a603541ac82211102309c3e98c730bae174490e8c0d008e012436685d30d6e315c19d832114fa080c3ee881506ae0a641118c8705a628aa1d5c04700960eaa0a9c359018e054c3498b8e845713143ea415382a600f46e34153807a01b4833835911021a442eb85d1243a011406186cd0b8608ac05e82b911161eac3ea87af01de013432586cb0ba62e4c5cb8b991742149c9b181e707ea486c55c857502a61f923eac5d30baa4fca3d7c06d182d1eae1ac86910f5508ae1ac869104561eae3498cc88457175c1ac85d1243a01b42e184b5098a030c3d5818f04551eae440804d0d7e190c32686cd0ba62ee45db8b93178e4e1c0f387b70be221143c2839917862ae43f181e907a2486a115c5d706b2174490e869100da170c25a84c50d9a1adc35f86cb28de220402480c3009a101c321864d0ba61ebc3db878507321eac0f480b905721f5461185db10f64e1c60485f1108a2ae43f183cd04551f562e8859b13e11ede0e082d301711ebe02685d10ba62e5c29393630bb64cec59c47ab816e0d6425a84c50d9a1adc35f86cb28de190c3268785073207a43d58693194d1eae01e806d20ce03bc1ac88810bae174490e80450f561a4c61947ab809a0fd42e985f1270e2ae4420815318120f441e68a3082a7013401885d10ba6079c2ed879102a62ce22e1c35900da00f483385d70ba2487407793630b72170a1d5c3ab022518ae1fa841e8b870d6444080470092030c6088c2d179e079c0c485c3017a0ae41698c8b0686184e3f481108b870434023804b009a12d42628c971946044c1fa83ab8f8e20e420f435981a603541d59329188201b42dc93631889021e11e824f04a2092c0438c36809b2dc4288804c824f11143d240b18ba2175c9a4921d03fd021e32685d10bae300cac1896280cf037458540658f3e1eb40b793b4809b2dc428a8c6b19320194990817d02de05ec5e78c7b260a021c0328c6b03a607540e88b710ba600b40be816f1972330462e8bcf08a21c641288a37171200d40338833009a1e943dc884710324eac2a5835d096a0c7c82391d1218d021e635806502fa2dc4534845b02de2f3c51b8b8900ce05ec63d930518ba03342e885d50832121c34886a323ee3114616956118220af4145862b06b101a6aaf8fda80cb29a4032812718d61a342e18cc480cb17442ea8b7114d2116c20c84e918d6049c09885d10baa2dc4534845b0832121c64c85d30bae184c9948069046e08f498b88cf00ca4c6c7fa8c1324761ebc51b87b680cb31ac64c8a690ba217545b8845b0832049c03493170ba6401491585d7046e08f402e823b0c264ca4098848701e6305c08e80650162021c3ea87aa80d3184c0938c9918d64c5c9a48c6b19324ca409381310ba217545b88a6908b6106424385d30bae00b4487931b1fea304c926879f11c21eb4143808727b60194034880720ce041c07a821b2af9201e01e926c8c27049c64c85d10ba61844403803f0086313c46588c9118e149c59d85230c26252c5b148078c22049c5b88a6908b617442ea8419193231ac4039317129718446358127026217442ea8b7114d2116c20c84870ba600b4066890f26363fd4609924d0f3e1eb404393db00d249b451b85c3179d243e63580cd005a04c460b8065010e1eb42e18cc1185a114448748cf8b8631123d5c7ab21b9201e36585d10bae08f40ff944f04311ebe01685d111c21e8c143828b0f5e40cc9da8bb68fab17442ea845b0832174c01d803523062e023d5c4510f562e323dbc02d0ba21e8c47087af050e0a2c9ed903316ed1eae2e885d516e2116c20c848718d6174c6099047096a1eda093c5d10baa2dc4534845b0832121c64c8c6b16ce033493487ab0f6a233c3488c43024e2e1c06686a318560af440381870322252a093ca6916e2116c46785d10baa10642438c9916ce31ac06692690f5a1f5401e80df146e2f345d38ca1024e48d413290b2994340ec6354ba7830e06244a5d1d3174d233e5b88a6908b617442ea8419090e32645b38c6b019a49a43d688cf005a32ec6508c13222630ac4a5890ea4d3021c9ed8069170e28dc5e6494b96ce19342e9933f246a0cd49ab82b518ee303c147894a994329a464c8b67119e304c65d8ca1007631ac066802d0ba217545b8845b0832121c365804126962e1c06f8a3711022f346218069049e021c98687af23a249a4a27534b819a00b42e985d727b61ebc11b9269847a095c91a9268919f17442ea8b7108b610642438c6b0ba6411c46784b5170e) (ReplayFast.packedGroup 6 0x404c35b86cb0d7e3f6c2a891190a7907ee33a90050e1618740fd89a920661bcc2f34b3581f64b448b74b0b8c42414205dd129017e02ec03b86750ca9262e2d2859913ed156e2ad8177091a262a045c0cd02fa022a556c28b136d01960168064951306240894a85a42a2562205c3f5087e102a53fc02d01a21e8253ec44700620354097879e8f2b00b4062879494d3131405d4a5ba25e4bc2518c4f10e1a32da515c75b06264b7a421c0b70d020f848b9447f8d021c4c218860b108611fc11890892272046c2a149fb907a203437e835327220d1430694a293f34ebc08b49f18e1a1b94a6b49cd8046009c0b649a381be497a4aec12d02563d924a5c279011e0ac2496c075124f45340b648c191821f5a491c12d0225243e13e82e091cb35fc74182bd1d1d23860758c6f21aa1d0246dc627227d233e31c88c9a1863f32445c3e50efd22066be82c31d0121ee13583a329361e7431c48479b1e0af474548458dba0e84aa648418ca612b241ac3c923dd20ce79b8d29051e3baa403c27121e91076111841c8c831d4432047e98ce21a5a3f2c30d24811f5637087d48fb715ac0b647d58f1a1dba3dec3d10f791f4e33794b88f7b09c4a5346a5874a1a923dbc12103951ebe385861d0e7d1eae36d91468f2313cc961461186a60c2c1914601806e45722f9d1591fa5170e2a386fb0e3d17060d08d5a8aeb1c44910453f8daa4b62293c65f11c9114e36b85f288471e3438e440d808200f4329864705d10fe6229957a875702f4011802100ee01e430094b308690dc60ab831b28c10d6606f8455098a4cd421a4321857a0bc214cca49044f0f4c519422181964f4a0edc189025240ba04fc7550eb60f02025c5030a261b42024c29f232900560a9801504422e52023c04d080e1702022c6cb0c9615ba00ac22103b6054c061804d080e1afc32586cb0c9a1b342e885d706b20eac5d980f1002a2fbc06580d716ea2f7401e806d110208049d29381243a1f4c5ed84ab050e2f645f18397064214345f9804504c240d42068bfb053211645f38bed0a7e0dc41a18523150901165f1957907f2296c1d38956802b054c1d58bb301e20d643ae81db0186192c36580150032007c04993630aea01145ee80c916ea089c04f8463264e054c0ed835907562ecc07880150d96030c00f80930c964d8c2ba875d008a2f740648b75044e2f6404f86a317b6079c026822b17da0fd404a8487008e012c02483f9251220d4204409f82a6013420395a3013d089e115801f26c62fdc1568be302f22fb435f86cb0a8614a49ef409f82a6076c365864b003e4d8c2ba8bf71766162c5fb85d10ab6268a022c01f26c62fdc5d9804d080e193436685d10bae4874348903f2b462f8c1cb8179020e257200ac1531766076c061804d080e17442eb820116ea0a54064806b17ba48743488bd92b46184400a80430e06115498d81c521aa0fe44e64015809a054c5f683f517f60114024803117b612940f380150f2220dc3f29387013e089a1d5c1db02a6013420385d10ba6175c1d58bef01ea364c100804100862dd40648bdd243a1a44ad184a5124d0eae0a9842286b3054c1ac83ab17de108e0658a3716e90eae0ed80c306b24f9c04680f502a6174c6c982010082010c4968b75094a0324873435983b6054c02684070ba2175c35b8359075608045ba80c917ba487434895a30846023428c84a70d261db2211cbb3052a17440e289fa87571b2c32581db06b2007c9b1857502a62fdc0618093011a2ecc02684070ba21adc28d810727a2108c1d582ad26ae41145f183f902f225aa1d5c0c303b60254243809301e2054c023804b009201342038bd907560aac5ee80c916ea08ac5f683f5081220d4ad1892304b20fe45ed81e72511108e2e8855b16790eae06180930c9a0c0c805435982a62ecc0ed80c3009a193436685d10bae2fbc06580d716ea2f740368881270248743e98bdb011a2f645f18397081a2fec14c8be706860dc4544432182a62f644408bdb03ce1b3435b831f0676041490f87db06422f9c16983eb27f64d4a100c5d70baa30f20edc359019e108c293931b0e06170c61f8b9b019e310c291804d07ea03145bd815317ba030c35f8643146e04f45dd81db01e2061c0dc82010755170e293842326361c0c0a9804d080e17442e986910b8618443d58b9517e62fec2528bed0a462cd49ab93388f571a440a1869322564d4a2e1c5270d22108c98d870306b203140a986110b862dcc35f86b70e8a2f842e98bf317f6129438c8aac8b8718441fc813d0b861a4c5d783411865170e3088b7d11b61ef2293c42306b2033c06280d102a6030c5f78ba3170631044408c270b86315c1a08cab17461afc36585268b8722046138cab17461afc36594d1190e0d0c293c53d0a422a42211c359084603440a98bef019e4b9c62044238186446c1ac80cf018a054c5ba8bdd0456054c3488881094a2fec5f6803d172a013420386bf0d9617442e985430a522cd499c825b0282435a1acc153169e088609e80c303c508063c285a503d1054e025804d019a031c1ac815326b62d1c348888116da2d541158b6307ea17c41008b49146e2d2c07881890442108c26a9324844308ac2948b62840303340a980c7168e00f453f8153019a0d640638b4711022d549ad869116da08ac5b185f1007a013435f86cb0c9a)))) (q (q (ReplayFast.packedGroup 6 0x2aac0a7896c95171d5c1e48a48946b28bc5d287590eae1b1c3ad8a8b158e0d0c19f84a9185246d462c4a2f8eb21d6c2cd8a2f150e0f5c51a4a2f879a0f4451741e1823a1d6432786450eb6134c5c281af036e2f2c64481e1158a166c55083cd15852b163ac87570eb62ca46398ac49e1b16642d28afe970b193c32284d302d705ac0f0c5990b4a1d5c3ac8afe82d71d6431a875719961af40b5959a823b1d643ab86c70d7a193c32289eb023a14f45d2814503c2134c5c289e703523c3208ec137023a03ec5e581e10eb21d5c327864509a62e144f381a31e1b262c4f44bf58c9612b24bbc5bb17e91efe25c89770f7e18aa781c1c123a538ee0de91d29a0b34140ba8e3a9dff1bcc19886d09dd700e401a8d7a9b97372c79482471dd9372e124824d1dcd35c66b88dcb049e09047864dcb9ae23bfc1228f2a9ae3090c128824d1e053536168811184aa08ca008c249067e4ac440988150f821f7400881109a8b4ebc1ab4d13a38600aa005c2bd00152eee0c785c082a325bc49b815112fd26c616c919c8b8326c40d185c0936335c40d48dd8935b270c0e88958891b26b42468d5509123512246c48b091a3e9a4d6cfa11a9a123c7db499f897612dc6e549678492093477548339066344c5dd49558f0e1c24855447f92c2486c23f91ed0f1a1e2491a447f88fe49343ea8327223a414c4a6c97d117b165c4bf447f8d86486c926847f120e26c223fc6bb0ede0e6c90d831306121dd445e8967030a1c044a6826d258a4904331866912aa16a44d689990b42250423f899e92cf166c8298966a49b1e343c4924d12c126762cd899c8af725e42bd897e936325b40c289b0a49b486c91ac185130948ae4b083c912a1488683884ac919323241bd521b862625ba90ac16d27ca00aa903c32b203d477676e81811a151b8e3c586e299331c2c64c51cda0e2409a8d9d2db0cfa1afc84048ef828603a447751a38ba219528c6c58712f11a9613686a4a3073fdc7e38311079a4af2196c6f3065945ce8e6908ca2bb03d490351598f1247b286bc03d21ad44fe0f68214a26b1aec367851a906f0a749b942e580ea01ec17247b380861164993442181ca116c9db4089887e0fd425c8089084220dc3d950e785a23ffa340c68121cd44660f98236a2270f244b64acd80be042a513ca270b3616845114a27944e165c5124ac7958e165c56650fda6ba05b287ad2ef039a071c06d8062a1df07d4142801f063943a6020825900c5439e05b9164a1bb143495d47a782721e9a863c3f9146129ee2cd85a114e529d653d859714e9219e1eb89508f3b1e7443350b3851e2cce2ed8a1293ef1c340b549ef851634e2320c3a30c8127ae4f585a90b46167459949eb93d627dc2cb89ee93d716842cd89ea9f6b16fc2de8fb49a1b00c4017802d1a19416600381f6a0a3169c2d18b22a02327944f4859f13dd27962d485a50b42279258ed0111639279e2d2859b0b52279a826d395272e05b2320c26d0cc2190281fc2d9225219521fbd44d06750b5e16b83f72a3940ee339931091631b741d088b08fcb0e7c3f2502f818202fc01080590465402e24094709ecb1b4428d840700993bd602b83629d170c6c0ab83929d03199ca824d2d9a5a05ec7534d8f86a61bf438f4d29901614a42fb4b318b42166c5984cc98c363faa65dc6710f121a523f3c33b062a08ca309c0e505460f2e03893d4814744d41e58a2c801b191c25080712771002e12087e70f72028c005800d0c2532e61f291b2996f11f47f1941327d532ce0e3922f038932ae12d833a99431154262940286fb0c440a7837c99331b8430e90fd25c252dc874873f08c2051c4704c97829e16141bc4c8b84a652c2643c7550cde1952639c14f133531be272932e98d701c404b4c578ea24db2628c4110fbd310e23a84049883042c0128214987b00a4615d0930809076e1a081da984f0524a954c238e121d0a610c6270c05304e0378164981309741b144958cc212525f3c277076a52241098fdf28f12f6e0cf812b067e2ddc9d79020810b033c12090dd01092f4e3ad875902d12f3614690bc979304ac40b82f697870acc13c827702c92eee69e828b1de92ee633894ce976f01f42424baf8eae543a5d3c6c906360c6413b91e0974704640e541a788c241620cbd0ef034e065c6fc4b77825604420fdc1fb24ad0c86064832083b703c40ed4845861a2112424c02f109117f636e85fc89a319cc5bb43db80f61342110c0350441089e1ed822680d3118c0344b9b8dba54ea58bc57f162d2e5e323945e89c311cc2704b9387924632534c0df14d118ae21f862a971f09649e24b8d847e4f5a3f4c7890fd12e1e2ea940497070f9482644fb89f654fa5bec6f323450cee379833a967313c459c4b7b848e47725bbc4732991203e382880e90db1c4c61046df8dbe21b2444c6dd1111004e096801296e300c49b04b5f8de640e23a5c46504c61d2a3ffc3390ffd2d560d791d296930aa4a0c463b8c7616a42d289d4950b2a141d783ad13fd0de61d383788eef1ddc8a24b47882e13dc8499071011e12c259ec6e10ee52cee2458ec491ef0e7447b4b39808600fca0845e7808600fc27c941089a30a049fe43f78bbe442c26f84730ce617542e9804d277e101c26894e925ee0fdc2a8c2fd27010b5e2ef910b04c6137c3398473222a133416b80dd08b2) (ReplayFast.packedGroup 6 0x38b479283411ec53a3606380cd19b521164fe8a19140e21144ff400b9d3e36449c98df900163a329c9cead1bf20d04746538983e208ca5edc2a50ca90a5614a957e96eb56045ba4a7b81a629ea599cbdb166537467a28f251ec638b49c48dd097d73d0c5f580c91b9d4e2e064800aa7130324095800aa70f0d0c1a08f5ca70b3894701833d1c1d3bde018802f1ded1dc63708770a6e339bc0ba8d54a5770b4c7fe4d039a0606047584f619dba3e340b88e6e9af333b495d8eb497d73d847a149a58a264b624a1c05500a2155a49dc6f3066a1d0249cc2ab28ed06760ce89391af206446f24939831606246b746258c4a018a1cac395078524d658b89a48a7f14fc49a865f128514fe4a0893b127214fc4a149a597d626929b6c10b2726007c0499334a6532df484a4e09a85e443c0b390891c113486690936d02fe4ca29b6ccfb03023a6a690cf351d2205f4690534b9bfe2a426b6c199032a35b2962d44320dd3d867158f611e46373c66bc12b19ad01fe23c807e8cb30c4c32c52bd824207328c5c5112695156e2ad8ceda58a33b469d816f1cb1156e8c5855b257a4d6e0bc818119cd4b160b8817f25894d56288850d2697307c259518ba65e462c0bf81811a05462e997918b02e639529a4c17f02fa34da2adce351d6a156c67f533f8c9612aa99dc57d12fd4cd632584b0a17341c485c8c2a9a274c047458d12a65f3b3c7c2817b1a914ca60bd8d26a64b0e0c1e1532192ee3cd298dd46f0b294c5e3ab925d23ce0f940b34f2b84ea511a771c27503bd37c637d86f915dd335e1a0800a918725bc4a889591112261a460c8c311812b0e01b8ac299a300ec01b8df08497334466b8ee304963caa988c937139e0e9c4f0530d83a2273a941c06125054b86462806299db05f40b98ceca5b3012c1979094a02b261480a8958a5a316dc75a52c582f633d295ed18b2577341c0ba8e3ca5632fac4ec419f9bea3b040cf8e3ca5130ecc936cbf717c605e45d94d7b85760b046bd5269873e0eb455e525f820e44da92cc2b7238646da926c12f2091491612a9118a483193415a4e399a0605d471c52358706549214fc29f0ca9470e32682b2a36f050481c92590095462e67f8eb11c6a156c75a5177802e05928a9c4ab012943ee1f281caa1cb115c21c509f8542195284ac14120952fbe943867f2a5d022602684a516ea2fbc5f68089169d3da603793889e9b4e9c0e54f079c0a3d341a18f06985730ac0154ec994be29745378a6d1452233c5304ccd9b1212fc76441efa77607bc6664c9d993a3da2561c03b1585389e01d80371c4d404e11e82391ae1354621b8d5099a3335c6684fa1807200dc6f34c9d81a632727b4cc9d01ae033c6814f0987161b42624c4cf08ae39d2601d5a32b0a284a5abc04d056e2d5c61c8c492166300a704c07509a532c6658824904a23bf26ffcdff1eb2387c1a08f1a9bff3c24704833d1bfd3c2619f83431e113a0e19f83431d053bbe2ea90fa9dd3067c71a4a7581b201b453a9244999700dc6654e7f8332356273ac67d1bbb134c6e2c4cf08f610da5edc0d317b5368e943867f22c9359e19e8de696672ccc5ed4d5d831e3772691c247049a39d2599c0d71665335e1278247049a245c7774cd1922e20c2666c5d70da1245e48b8d70906309241288ee88f6b0a245094795805e176c2258830814f1e543da80a6999700e401a8d5c99633bb41258f68832f065c6e28ec30322389251ac2511469220e01e8882995b42cc73f479383ce1e4a654c6f306be1d1264ecc9d019a03546914c9d99f6034474b4bcb979635f40628cfa98e731cc64e80d10196333264ecd03018a3622639c0cd01aa031c66b419d9c7e36440ce8df898b30f9c0e54c298a524dea527c5f1149d2fc601e80d900c52f6e8a990e51b452f2e06680c719a117962f2944c974b193c2574b85836e150a33bc7570cee502ca1e48c9940e282c4fe8a1704e2232240bca110b2e283a178c24d102e0bc2599c0c91b112b1e3899004958b0a2c5094ac3806a359a545c28b166529ee06480cf199929d658d80bc83af02943da81d6824f00ec0934a3588a24dc2517c1bd212915563a285550a9e04824bbc0f117b507860518a48823b04740f08bf112ee16dc2868bf88d6b16842cb89a683c316f42df81e10a1a32b2266ca7b14e907862df85b91961047693c811c828b00c48bb411d83c204740a286b50eb21d5c32786450eaa1e3c34c862f13d62c742668c6f027a404a35ac7570d7a193c32286b50eaa1e3c34787450aba00f42698cca828b07843ac87570c9e19140a28b1c823b04740f087590eae193c32285bb163a32fc0a2c4d3028a327a0f0c11d0eb21d5451a81e115161654243851d0b7632fc29885091952327425b937a83c3078482187550eae1e3c51781e10d8e1af4a4187590c9e191435a8ac515861a6429c861d2536411c21a91b7158d2ca62cd85a522862c92563c59521912b1632286990d8e1af423284590a712b0e3ab86450eaa1e3c39b8698946b1af4363853d0eae19143aa8a350f1e1cdc550d2e70d3128d636386bd0a7a04745458a3522352a2e2db8cc6946b1d6432787550b2a14248db4a2f8c9e191426980db03c6078636386bd026e051429e416b8b3a462a08ec11d03c206d40b5811d03c206c45e581b5037232243ac87570c9e427c5178a351516)) (q (ReplayFast.packedGroup 6 0x75e06381d69f273e4c2de85b51d813e4e7c985b91d7d28d60998a34a9af04ac6f946d38da64c0aa68d1fb050a07d419d54cd88b6115420254c9840e0ceaa5dc65500e247ea9c4c2572711040e023810296c32d8403783729f7f2acc1d3897c9f632cc47d84fa98b4254b2795c57b1cef16242bf8ad28a4737d476585231da9040e7e281029c1b165c55a4acd851639da513c3cd12c12296a668a26899b1d6423e8f2b2115040e26681031f7e05840af8acd0eb2289c7d888a51f5252c24aece0d12ba37d24e4c36113913ad6542898714320ea45374103959a040c75a8f25a9763c9450383af157952ee4b78947074a261aa22c36106be491aa02d4bb06754b1680281ed05be0a127d8d2c50b7a16fc7d852c59daa16ec76752a3a5361cfa566cacd0999491e27484e700c5406e02f924696871a1c5a14ecd84b6476a081c4cd02063efc0af92c502c6058401593012296191c23b8dab20360fc2566d14d1599040e0818ecd1d694a8651992a3148d3b3676684cd288e09d459b91d5215316942d08adc9f5311f431d4edd84ea00aa766c4cd273a03d47d44c6b81ea5482566cacd1827162c2c48ad8959b25e42c3898682071334a2194cd0f1e040c9ce914b0dca13cc28d80f5288a304c56692a10831304ea02872520152cde3ac90a882071d6423b856f0ae6040c6098b37288d304e60995210c9252ca59bc27529622cc62da85b90b6e3b32513cedd0b7a3ee24a0c78f1f19133649f8eb5166e25045988b1d13d61d6c35a83ad075e1334513948904ee055ca3c820923c12d0e0728c6a966f25043ad8b1d2a06217249fc93f299125064a08b3196622cdc2cb8b42a99f041c084802b21b2464aa66c5b50b723b62a64cafd0afe261a4a0c941157e166c55a4941927e250475acf890b7a3ad24a0c3a713120e9c45b493f8b164cea49ec93d1282183c49f54c781be2182605c6470d352e165c287848f2b01343ca8b7118150f3e38886f30cfa0f3aa62c0df0932428c05e54b997a22dae5fc816f16d54f4695d91410d3548de04790b899ab09cc33a82e305621a640f59237208a551c802439dab362ad4549839d15f5333e66a82bb0582333a66ad3d119a94186337949120c152ce25794b18d0e1952244c04d091e12245b240bb81be02ea9b7d36f0ca91d7e1fc875f208d3e66222844b1f31388e32f8e22a95745b46c746058cde18843024e2384da42920cfc19f1c46064c0c48e5e9c47378c0c68e22a94f19cc26b54a3a9463a6c0678d06a947034c0668d26a9231194230869ca91f0134225843f19490c9630783249fab2ae45418a5f0df23f52a46ca8f06a6298aa38c3531725519e33894eaa8bf0bfc1808062a1b30c0c86c53d58b1647029cad3d51d254d260e5838303893f9624c869a9cff4a3c34d49c986be018a3fbc2c10fed27060a490a48b9727242e589c09c5b11e405e4d87897612dc6c34d6ba9ba16dc2dc8ed285970b2c16a8654992335aca47499b96de251a4cccfe505760b046ce464f8c9e12b24b9c99b133225cc1ce896483c3028c64881e09777111c42445c1977617040ca8e7e95133f442ca49e981e22a224f3ce2d2729262e4c589e713d12e9e3668ba688a71be422952d9a91a5242927c6bb25b143c68da9348977705245dd50518b5241423edc07d0fb531be3398c6e996f32dc7e941fb808207ea544c12915110c861208320847f08fc9274831849a20c2006c64f0019321e2e98c86966b19cc87844fb83762cd223dc47b09f541b61c5906c91c311844704065819a0192a16c71329bd504637994c6a80b1bcca5551f18eb647c2a01c7132a8510be379842ea7f3523c0cd81951c4535ae0ca81991ad5245e0b9816f16d10f3e267891709a6010c9fc42998ba610d20b5c9e702d5089e14c8227079e2afa6d0cda11d254ff606d927ca7e7072ca3480fb00554fae06980d51e854f9e35b876ca7cb24d466240a981920bcc0544917899e471c295424b922e092a9efc53303954f6e3ad83852b3e1b429eacd01051639e252bcf0d27a9293652b85a50b36293252bca570b32294a4d3c5a50c6926564d3899b0b3626524d3c5990b4a269a9ebc9890b4a25ea9eac63515d1002e74f8d910192002a9e8c2bd1a314f1603793e7077205b25a1cb3116854eee23984aaa773194c0fb9088a5b31b2436692d89a47348c73982491d1d4e369c6941503ed2686203804d05ba0b6424f499da612071217dd3c703890be617d82f900c51ad64ce86b51341267635a899c9c1b04bc0948e0ca76f4cfc96c864f095533e6144828d19f12f065e0817102fe2f425e0cc7d02e62f029a4d25704760c5419d532f98f605c45e74d03a65e4d2468153b581ea4be4189816ca75f165c5084b3b9676341a9d5d3ab031e06546f153ab9c7a06846fa4de59bca38fc0d08df8a473037c8b74de5831e3792876d5011dba35540b78e6e9f5f43b491c4fa781ea05b2614cfb71c5e3ebc7d384b7185145de93b94f89f5345dca624dcf9b9e3ea274accfb1ce63a5474890b31d394e8e37287408b0328fc2c08a46a72f16547d5c4f30aed38b60cc81951add267e4cf8faa9ba338b46e84df7a4a607126b6cd6d1bed4e566fc81a91b212f2e37386eb07811b9e3b683c0840b1b9c1024a7b94f62f2a6c6cecb097e36326e7c4bf1b9d37960ca8de49e4b0e8c1d38a189c5b) (q (ReplayFast.packedGroup 6 0x2cdca53826904ea133418e8843250e29e4186837b1042209c41e88af23822c3454d854719331b646c74a7995762af42a386d91faa45b48e0484382ba1d5c3bc851710011f969cd8f8d03664ec2357c3a90ee20d943ab83e517064b6c8d98277250e472436186bf0b2a210c8d2908b07361abc5788af3152228f457783530d52088c5768f0b20c608e2357d1c90f7a151c2cb86d915fa2a4ca5586ae8f7b165c57d4771a7f60ea237fcab515fa222451f46e78b1615fc53c43a98dfe0ea4acd8c991ed90ea6921847d18de529c3ac83a90dfe0f1475a878f1f92320c8a6929d2a5605249d8911b035e1dc43de8af487530ea4974924307521bfc3c786e722160bf497785a115e21f9453252ef89be42d433982772102567c5fa82ab29011b9e37f878f223e0ea433992ef239216547b68cc5198e54b4a3d85471f72446c37352ef8eb211f4977952b294e052492a85a10f7954b62d68afa8fcb1bdc3f246ff8dfe0ea48a692e98b423db28e4c58b0afe2bf237fc3a919321bfc7b6c59b15d532662d083a8984f0f5c5494adb857a02a23c8d26914be0e9c53746ff8ce61d6423e94a70b42309c370878d0faa2994aac865519322bbc37f8adb08fa1d643c894fd0fcb2acc3f28a3c984f168423e94a70eb254ac0a4815f24aa1ef65798a6515a22acc7b686dd0cba0c343de90a5147a09b4a7e8a0e95b70ef40af92e88f2309dc0af92c307721b3c1cb461f8af24a721d4c3a90c3d147e28f85291c2d0ea63c89243143629c41d48911078a2c443f6858b157e4724186826d11463fdc613837a8f231e4457a92432a591e463c88adaab5336e470c8f552a333cd466b8f16a94f00f402194a6a7633ae42de8ee38a1a3e2a56dcaf52a5a2afc538830d12222c448ea81e90eb211f459b84cd29fa09e45248ee30292546441388af2762163c56d52eda5da2c423c8c7910c3f54b457a40998132187c04d4e3193fe285c1a98a0099d338c4ad4817d02e633a2ad4ce4b02de349a718ce311d3605dc67d547fa8fe56a40be817319d556a6719817719f9423e8478694ab4f47440e355a1836a134aacec673270244542ee4c578b9e199c62b5463805210da8b1ca6715260d4c57d4fc9a5de0f143f6484387c2518c82f8843078a0bfc7e49162aa8f19cc88a89fb21024e02976c3ad14e14a663728744a41f432421d4a778dba29b250fc65d14152166907920123f2287a3f6c15f20e64bb2357d201238229da320c26d29361fb442c8ff70d5d1596236864107461592373d2f921d91a8637086e68acb1a842b24f7f899e1164aa34e1382ee394a3ceceb91a7a05bc72d46ab8de61aaa38dcff903bd1ab636a871a8d5727243a146a784da1e74a4d463f82724a622b2c6ab0d4e1ab431f8564914f082c2f4458d874e1634453409d8292027408681cc8c7b180c55b45859efe148470944ef91462164454874d09de161431e559987fe2edaac7c2fd21a6559ca7e93a5200a52d2ac6c78920a527eea748ff5166912f63778fea881b0c2c4fd4371897a0dc41f090a328561032977c15f10ca1b2c91f440d89061204206802aa5d7057c97792ea8ee33e2c2908e1a8c7f1d4c31f46e78dce1dc242dd11510b62cd28ecc87723b13ed635f8fb4895718348b9449f9ff248fa049c09b0126148c946849f00e612aaac5c029041a19547ee8484a0bb13247de4bef85fa09cc5f782b0914f229c82e52d58daa4b54900555184fa5542ac2c49929614186830869aab071c8c8764d499d9e399c0b78d48a6531d6c99455818cea0bf434d550f9a7a543c7c64805900a038c9649252aaff1e3482955598d961afcaac557da74a26727a6cf4d039155ee140831903ed55e68a69253012a01cc7d555598d9a4954a37554d8e4e1a72aa5c67507d5029e01a80a699af032466b55478c8e1a52562cac51e5d550e8448c2aaa071bac3b74e359f2e38bc7b58f4b12ee39ba6ecce35034237aa6c8d0a91c6e06ac6ec45b58b6a540a062ce8d018a36425fac04d080e2fd2a9fd1c31dfe0ada7dac6b70d9a1b2c7b2421584ba08527b6caf315660e845324ed39eda3ed47694f6d9f6a3b62778c6b70d7e1d12562cf6d1de22b1469a4bcd849a2f32a8ec1ed2a294e362de8e3e9b8b3714a8e941aa0fb191c34c4dc58ce6134ca0d861d1b8936964d48da4a063461481884b0844f089c05189e28bc7546c15b94270d2e178c82281eb11ba41f2815d02b27194f365348023279954ee253811d251954de39987290da154bea8d8698a9bb192434c4ed38b763b4a854c1a1034a37b2771c75908fa3b8c8454ae9a1522bd42cf8ae896ef0cfc5bb538d850a47ec014938ca177424c85d43fd87fa53727d3c06f1f4d547622c84ceaa2f33fc0bb8e34aa1f05f475c4ef38dba0c34852462b81d618aa73dc12d1cf5148e07285230a3139ee0998de89c1700c40178e7a818f031c74c8d8b1d5237cc66b8e869a1f04bc0948e0a93df343c77989ef1e6518aea3d829f0a47465493144d59c7a3b546fa85231d963b14078862b09aa248aa82c4e309ca40d2a81cf470b7a3a6aa80cd4f0b7a341aa7cc6c10a35537e22d83fca9bb0fe4a5351dda3ba05ec0bf8d54a27f1cb439086d09dcb03949294da5a27e0b8a697cd2f19c20d0468d4d0f9a1e34941478ee49a1f0a341448d0e818f537406980c71b49537674c80c91b15) (ReplayFast.packedGroup 6 0xdce1b98da58b2212461a382991c450dce716868d1b9e0d1c2488db7126649e42ca878d1b4a133c218863123a20dca6d2c1b90d5d0dce3b586eb0d0638e414c81cd06e614546d24db79c7238b43468dcf0af216543b585c30a1a19fa248d1d11c5a12441a392790a1a385a6d2c5ed25f636946db4e1789e214f43898e7a89231a0c1a391d10a1a07140e3853b08b2485c84e86bd0e2644b421a86550046009c16c8491017933ae6758e1719f90dce1b991bd1ca938b66e783471c5a3ac45b9941a9d63165493c849320fa53746438e7ba3a2143497f916b0a7538b66e785951c5a373c14c83470ed6569c0e0850d09e214f429d86c31942537434c83972a95395e2e38eae99d705c40bd8cea9cab1f8481383ea9c734d9c6e793a51c5b47440e24e23a3a2385270bc1751c6538564fb878e9b9f164c14c83470f1e1c344ff4dc98e9e128c9f190469b6f20ec1f54a238576288a6dacf111e5e0af46d84d97848e09341208ee088a311442248f7a9087210c7c14d958eb653ba6c7d07d0959361e01591391b2935e629d804324591ae635986b90a79032e06584bb23bd35de6f18d771c96335c7234d379a6e458a1b1c11906c533b66bc8ced26b6545a6b3cec102de34fa6b0d1d113ed14ae297852a99e333c46e74d37911a16bcacd4cf1896e12ec6e44ccd9b0e333233fc67f0b7e16ec6824b318b763a62589cb3116263ecc2258f9c966311345984c67a08e2f2c256805b2259318e11d82390042016405e4a75826239ea531ceb314c6395a2adc55b0b7629d49a24bcba9ce38b42564b9b817a0a149b94b8595622b940c28a8e96c341641584b31888e113c7d14b13889211447cf4acd94ea3cca312c037006a3582311c6230c492a765498a8f0b5e2a7233fc67f0b8e3e0a546cd671bd129e61d98be28ab73d4470a8f310ab636d253acf531c2e36dc66b8f1494c705bc69c4a2999fe2b347484a238582365a2e1c5c31c7205c40bd8cf08b8734dc72a816f0b8521ae12b904e8ab7335c7894299868e1c44a3387892a160a642ad907f207a120c0de92f910d5156e3c48299068e1c4427c88c88533288c1a394670f2219c49fd87112a16535414c834709e20d941e08a6314520d1c27891d126fe071429e80ad0166132426285112776454c2ad4a63830e24cc0dc81b7222a14f42548b1725ce08e4ad44a5d9b72546470c4299868e13c4388950b053228a60de92f90a790a661a384f107821c44a85875705320d1c27887110eae47440e2853d14ea144c9449094853349e40db8b850a7a144c84a8eef0531288e1a3871113ff13c4464d1d1113f143429e489595ae0d4c546488da91a2b92435c7110a7a15d443548438b7a16ec7584809a602217a3f2cf011b3d04de09b81cc8093038c024928c8f7b0d94750477196e604f4821869a8d5f474409e8c9f03991a0602c8ef48cff19fc59885c28cff13647d8876b0b763aca2e1cecf0ed63ac2249d01b21bd11a602790c0873f5264821437182be0dc21bdc59117964e0a1a3c34709262b741cf837b0f12414c234409580b60252292ca2301062c4a249c59f068e124c1bd958d073d124e2cb8ade873f0e7c532859f068e298c1cfc34709262b741cf84698b322baa1cfc49315e60d1c2928af1075a162c90088a9107a22ac42586dd06f62e0c1e08ab315220d946c78353073e453451e8ad10b7616f41f3867f0cba11a47a88ea1250e283c80d889f03c514969fd837a8927167c1a38ae7068e0dec9ea88a9107a1b749fd8ae5291a170a234c26d01063bcc249814908d23eaa1d4d0e5241d0dee574834786f60d1c53292430d010d1e1d4877106f60d1c5788525147a187e3c492768a4b2a441cf86e715650e7e1a9839f0c720f245c98821081a2bba1a3c3a90ee20dec30f86af07520dec36c85470df61dc41b283c724861bfc18583531b1e225c44a8809068e1e246338c630a4a223237fc59715251b9e1f286af8f124e6a30fd2430f7913be1f292db0d86536a1bdc37b0c3e13bc532461f8af24a7437344ef87521dc41bd86ff078a3ad45368a6f14ba27fc35792010df61b5430f865f14be1b04188826d09de4294ab68a668dff1d5c5368a6f14ba1bec36a861f0d7e1bfc52f83a70622480427788a314ce3fdc23e863929fa28a237fcb830d03165c533461f94ba4b6ca718a5f145213361d38639218648021bdc37b0ee23ad42668af1141e2bcc54886d90b1647041858353115217f4401883d15da0c8c9c881f90c1a5022266c37b1d6a0f143b883a90d5e567434091c9099a165485089fb0c3e4a1a340c3a90ee20dec75a83c50d5e11f4279923f1fc2453463781490af21f9437f928714f2210c05b94ad0d261a0402e81e31e99210e4218b0d1536291ca388b0890870c3436e8e2311911bfe23e94a724aa05743ab83e70ef206fca3e903b08aa52c434690ef20551abe1d483e517064b6c94391c9099a1afcaa3859486f71dc41d486af078249a41bd8af115e62a44559858b23820d4c45488a3100620f47fb8b9b272218e40fc860d147a50241f3943286f71abc93483c10ee20ea433e875706f64724266859508e6428459a861f250e4de44fd8ff50d661afc14f93d90e9e17b49df8459004e18c402e810a8c3f47241e385970dfd13361b28f550b2e458a1bdd14d08fa49a41e0861f2a5605240ac8b610fca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbce14c834706f6027c8e882f3038a43b42a889ff0a1a178c36187131da614ec1de946106b11abe2ac86ae8b872dd473d437b813e0a641bd83b92a050dee1bd85c2906f1c343708b2c86f7027c14c837a8b87170c14c834722664474acd87b98b360e722e1ca57068e0a64853434386863c3a2a8c5512aa638fa2a8c17102f633da2a0c89514c112467568e5102de34ca182c3e1014b09f4868409fa3a20d1c14c911d014a3b5c1a38299214e02942a8809f07820f149a482fd060a0aac14e85412a2212446e74541855614344ff853b0d7e1c4c41b83591ffe14545e586470a8216522a8c3470532429c3dc85c30aa254447164551868e0a643c885510bc64be481e47b9868e0a64052850d13fe14ec35e86bf0e26178c3c88eb504ee296c76945e399fa3ae22e1cead1eae05fc7b5455187821e444a08eb902fa05cc69e8fa71cb508867288e0f044236ba2a4c277232913065868a6f06a62a6a052c347014a0a6488e422181e212ec8ef87b90f8a248c2db81af9ece14347b540a585320d1c85380a5013e0f041e28277044211a44998551035e06cc0d8815f2b3e434c2a4910910de229c84584c10a75152669b8f2d1eba15246d7455184421abc05283c107c208840dc83470532429c3b88b730c8e19cc2e18fd11a6e3c3c7968daf057a2932110c0a5078a0f0413b8347013e0884248c92f28d2567c0af91d125f2408c24893490d7214ec02f80570e262fac9b98435284a2e1c2ca4221814a0f141e08299068e47440e3934907c2088487689ff0a1a1c4c29d8359181615445444221a44e4e92052c2210ab20d1c14c82210a3a061c2f18eb51eae3cdc72d86af036e06e470d8dbb025603c4064806b02261f1c3dd80a509762dcc7c345e384421abc14c8347044213c45d38f371eae49e44998469030e06dc0dc8e1b1b76335c78c85e3027a213a5d3c3470f2234ec13b920d24d60e5c0db957284430a641a390a7174e3ad475c8f571e6e04bc126822125f233f62de8f8a84430a6475a8eb9068e14743ce8e5b23a24e040b98e1b1b7625044f48bad0a2a08843e34ba7868e13c414c90a719fa1e4413b94391a564694a3492eb174e295a695c7911a760d1c1f092570eb60a640c391d11a560e5ca4281bf25f2472421394131da534ae35d86c30d9a46dc29e4cfd85320d1c8538eb90b7216f4771894099ab33547838e1106823c42062ce8d018a342a110cf8704423df2620c5a50b362c925bac5d30e2622625a0cb7517b926667108dc31eb63c7466b8f3a8587266479e8f050586369a353c3a30d4d154687b8550961716942cd91428a930b0452642338a9208ca133c267248d229e339869a900b2d042cc8b2a8ed3302ca98955a8b871a6c34e866f2a51154634e8e7f08be0ac22a4cb0b047513760b78d4e884f38bc7938f6b1e96335c6ea43ff888611247cd43739cd605bc6a943638a9242f2179d12101310a661a3829905e60dcc130836306ca1e3470a43738aa215642a892f9068e0a642a884dd0b860dcc04f82f30d1e1a241ff876923a2408c213853b230245340289511288e0fe445383bc884f03d45f58fb524690ffe34786930d121e3c49783c1078a1c349528ef128d2057c0ab815b204e14e48f8853d07fe12cc08c8485084e43622e1c34705320bcc2e1855089bb47441a389f70a1a0d1c29d82990f1e1dac3aa88050aa20bcc3498689204603d44ff85910a2a017c02e80570d861afc38995252aa20e4432a81bf07c244b4a4c84b5050e38b46208f511b523d3c26e8d2a988334b42df8cfd1afe137475248058aa20bcc1a382990d121a3ca0c8c410ebf1d54046867e8b873584402878e8aa30bcc76b83470b8640f414c85511ac2373a2a8c2f3053247442a845c385e63b5c2e1467f81c61d7a2a8cfed038e15440e245c385e647447f681c705320d1c0e285510a1a15e43498e150ed619fc2e145518aa24e049d292ef07d535de17e808d1ffd3356783833f067a37f22a8c551269931063c7870d0a9e4a623afc04928f512464d2909c86e73f1471142358bfe08d2179c2f3068e0dcc3af903c85e70bcc2ac8c4105e612443aa8373068e3f143b48beba8d2474407a92f903964d7427890670a7614f40b686c3070e4dcc5f54c4185e636dc248875506e60a641a381b3037e06f47e2876926920ef41f5808d0cea557413991e7158e0ac2179cdb709221e341b982991b9e1abc14c83731b6e0bcc52b949f1e552fae2788f650a363f9c29d42f389220d1c1b9878d053236dc6e781b71f8a06e44998365030e04f45b9810b03c6030c66a920b07c231049698dcb1aee2fac7168dad1e5234c47858eed0976477c15e828b05e533561de8cd507d5373e1b28e2d28fd36de9b38db70922373c8e8849106e60a640e281c72702482c9178a569b9f408c07a8057278936de24883731f891d7ea108fe323a2408c97c901b0a761ae43af91889a771e448348eb48fef3d5479a8db91a7609343fb4da5a2fe4f8c11d43cb81ca0f2a6bbcd771c9d23267aa8e4f02ea34c22adc6870a450dce6d283471b9e36dc278878d06ca1dac3aa83730af20a640c391d10a1a156481180f50a2a232429d805d00a2015c35f871324a6385c339847b2a4a502c82f802b04720a049b98655225e38b42ad8d2d0b7e16ec0634e2da2c6166cacd4e178532295a6dbcdcf0b29) (ReplayFast.packedGroup 6 0x14c02c802b0e924002058c1ff081600242868cf28013102c0ff850d1036371c59c840b03fe292c286881b146e4be40729253090e320400a891b050e371c020804d0d9a174c2ea8d1503a61cec39b8b9d0676523c058800916e22d243fd8b81184a0c8461f41d383fe292c2e985d51a2a0394205850d1036494c2438c81002a371c0208033009a24145a4869101622ff40e98794920b102c0ff850d1036371c0208b3d0c8619342e991271216239c48288df0b16088c616481ba66649b2205c1ff0282153c58b88eb020e048402685d30baa07fc2a78d151496143458b8b63087e23ac19c8335080e00c432685d1002a48ec5ce881b0e6e1a4c1588c0316da021c5ac879f0fb2102a5b6cb6d02fa33025acc04d080e45d42ed817d16a5206e0ff8b1711d60cd45ce85d30baa153c68a923b002a0134525850d16c610fc19c831f0e2e1afc49d86911036348c6e5956102fa2d625b1cbed16c605f4651481b809a00c43d0881b06ba30dcab190bc962f07fc52580e5162e4be448d9253076a45347d34b1783fe153c28685d30baa345485f93fb0c86192c58e89eb09ae027c0838200949707fc02684070c96292c2568b170a1a452c7e2893518f62fdc0bd8b68962f07fc52588eb009a101c32584ad16fe1afc365893b0a1a15bc5ca878d162d2e5665785bf17ed292e0ff804d080e1afc36586cd0d6e292ca378b950a1a4cfc59e926d126a4cba5cac1ff0c862dfc5ca86989497013420380f50a1a292a5cac04d080e1afc35b89390a1a4eda525d33f14952dfe0ff804d080e192c39b850d22961c7499f93e491d7143498741ff83fe2dcc4754a7984be0cea475c1ff0d7e1adc475874524fa039cac448eb83fe013420386bf0c961b1435b88eb0e86077404f8a79095a11a4aac8fb50b2a0fde36685d10bae0fda475c1ff24fa016c02788ea87ef02343b583f694f34d9c0ffc1ff122f557c9a341ff922e28dc5bf87170ba6175c9ab901f260a0d7c5b3930b269e4d1c53c81ff1732013422486bf0d9614f400a8b950e06325253cd3470ba6175c48b901f26162dfc9828b6706be4d5c38b87390d2229e45ccc03f261254149fa4a79973229e4625491796fe1afc36586cd0d6e51bc48b83b31bee1dac2ca8bf51bb6557a5ccc04d08921afc36585d30baa14f400a8b99277e32545ca4ddb8c9a04fc9ab83351bb537de35f86430d6e453c3a18335013e35844f54b7f8c86192c3628b7f146e371c02a804309ae3ed453193469be71a349a34b7f8d9a1adc36586bf28de011c5bf93469bd7097c6f3c33b20452d9e5b38bf2972b0134018885302622e526edc3c522ce0ac26e7c6bf0d6e1cfc1329312922b16842d2891497c304cc0988be09803558461b4bb38c96175c2ea816327fd226e44d83c4972b04b45ca4b99807200dc5cc4b6796ce05ec63b4a79848e090460043b3876629e45a781751765245e48b8b4f17ee05dc5d94641813e07621d1c3a30c81370e9ec94ba91cb082414d91e0908f211c74e8a351d1d211e6b88c4d108e28d44724dbb81ca129ca3d4bc197822fe45da817917c910a60b49251206d08de0318429046d36de64d8b6f142536b63218dad0d2d2d2e02a80531fb5245e48b8bcf02fa2d2a5cecb9d17c204ac5ca4b9d825204bc5ce4dadab2e1a6a6d3c67522c9366e338869a8ed311dc3b44d998afe0e726bfc27b060d35d60a6814b1569355e6ab89de9a833984761816f1a81337666e89ca9aaf151c4eb4d4b806200bc77b8e0b0b8e3be269ec039006a3bac6cc85c71b35334601d80371c4e33442e38e2886874e1419f83429a773f9432a4d378c6253721b9c3731db134b615e8d7498d719243288c6a9a5705bc68e4d05825e34124fcc9f920412f5e5eb8bff02e6331a364c6c90202549204cd2c9013133f6361924e977b027c1b28d1317c22ef40b78b5899bb33f419f833d19ba376c0b78de699fb33f41a08d191d0a05bc7214ceb99d63932689c9c313be0d4c4e54d05825604cc6f94cfd9bda337c0b78de099ef44340e889bb13be27744ed86a9139533ce8ee950e8f2b2dc43ca8ca497d74c3c7da418d9da205ec6a54189831206347748dea97973a8c1a08e84974f008400b801f04f247825c3c14f13b12dd6338947b01ca4caa4e8c14f13a12a2678f93871c4929be3449100831b064c0c68dde83133abc70881891ca5137626e8ed494c7129c9834a6183e208ca511c47d203527d634d869d0cde18c24f9c2a3234641124a0ca751a1e535c754489580b2017499e45c38b862742437c0e727e11f966ab8edf02de39c23ceca631a0a05ec0b88cf2899313242ca45518aa21e72357d0290869170e0a789f289971c6442944c9a9d21454a4f437b8afe162c4fa43479a26056c01542f394461f9214cc6f724461c7a0ead3a51bed027e1a38299013e07544fb89f10232374a110c513265107561b2809e818707540e994e4813f0a641a3911d05e615641a385c31fa60bcc49982992266027c3aa851d030e1bac8e8813d16e61abc5ba810b2086078c0dc8025018608dc6e88e2d04410bce1798299068e170c1bd809f20a613c43aa91d125f2408c07a853b0a7a014421586bf10de4d740e5816d0056132c26482810ca921bea8185e387060ef22e1c5e30532027c1a392790eaa1bac2e1876c8bc70bcc04f829922424be4811901b1da5)) (q (ReplayFast.packedGroup 6 0x6d48e9411fa6a60cea045c0090ba2174c4c1898713020c944c2404797fa320c0b88bd4806700242e885d3226e17040e28107177a24f200ac335103500260048033009e446c00a4045874a149a004c033189e010c01f8009048d00ce00a8045281e00ca022c0452abe00ca022c01521c200ce023801525ce011c0228033009a101c99f8b3d002a074c39b804d080e192c365864d0bae49ac49982b30ade476c49a82a6808f011c022c0330faa005402684070c9601149b384ac808b1adc042801480670054022940f006501160198045002a02263218aa0810b0c840ee40458066005432187370e961a6a019c0150d7e1adc01980e9008a49f43a240698c9a1744158956f1425011600a803311de24cc0344033802a1afc35b8033008a2c643a2404580661afc35b8619002a2c64019c64300661a6201acc45185a0af45c44033808e00d400a86b70d7e00cc3a186cb0c9a1dac0ee813d26ce47dc94d82b101b60f0c9ed925e806b1adc35f80330e8600543628fb512661dac9b3889a80670cd400a81431ba5005601a81db0d2600d408f86cd008a07f419d9593050e17442eb921d063e02140ed8737028e01040ff8043291e01340188033007e00545ce879f0f5a00f438b80890a1a0a54244808b0b8a2d920a3c035023e01140fe80850aa6051a0fec1db006a1a4c01a804512b62cf40428141001248f402684070c96042c0fe801f01c6454a0ffc1ff04a2091460c41ff98c2090c61841db806a047c35f86b70e821a4448b41478d9a0cec0a09544823f00d42eb85d326160984042873d028e1cec00486bf0d6e22fc07588e1279e174c63688ca806b01140428009009a101c321864d0d9a174c2ea81ff12b64cfc99a846101ca0d6c0ed833b0282122c2a781071a2a08042ed806304a60b8c01a8b41094a254a01ac1ff009a101c4ad933f266a039404280450d9a0d6c0ed814108c20cec004848b0bb6018c11e81070402153c6c9811f0ba6175468a8035291e00c40a987d726122e722edc0091189122e0268407267e4cd4072846104be4b820edc35b009a101c0ff895b266a121c04280090c86192c36285d10ba6175c2ea86b709161cdc12593370bb6086c4f991d10a9e00545ce8b711a2a31545e38ba1184a076c5f645db92b6013420381ff266a02140a0933f01ca011435f864d0d8a0abc9b6448b808a0d6c0ff804d080e256c99f933501ca021435f864d0d8a1adc3a09331055e05049b6435b810a190c39d873d0d2d07fe042800903fe153c3c5828903d10a9e32682af009a101c2e88c7b188a330460891750f690a56026803117ee493462e42898b4225f208fc187023e0a520ffc95b008a1afc35b81ff0e824d5c35b876f0c9a0abc6628905123642fc49a41ff808a1adc3b780850ba2175c39e850d0a9e07fc49a90bf051251345e2935923850a2685f81410d9a379a0ffc08517ee0d6c62241ef85120a345a94045810a013420386bf0c961b144ad81ef0282011499f933525ee1a44155936d0d2624ea022c95b008a108c042895b03de1c7400482a712721cdc3498935009a17446578c1119822da42ed848b131907be4ad8009009a101c0f7878b03fe0a449eb41ff92b61a8c0f7878d0c961b2c2b7893483df002402684070d7e174435b81ff0e8207bc64d898083ff02142a7873d0e3a121c2e985d51a2a47dc0ff8ca717fa0134018815326c204bc632471d92b61c74351893512b60112351c95b0ba61754042854f1a2a0024026803117ee328c0a9803b087e292c39d873718ba3304128812f0fae061c8dc819517510d6e02685d30baa3454651843f0076054c004871700621cf462e812f06b609343eb86a3030e30b48dc83411751292e4ad8cc492c70ce410d495b8a1a021248bccb517f9241632682b1009a101c2e88db6917f021439e873b117d1fee366805d1bd518663478742810b245c3628fb50ba6175c042930b146e4c1448293570012013420386430c9a1744a0987fb22561a4c5ab82e3130225444c189610c324d023fdc5d30bae4c2c321864d0d1a1a441718c330ba625444c1822312c1021636280851f691e565ec95a32b22284a042c90526ae17444ad87952482021439c869316ae23ac32686cd072e1f547924085920a324c9ab86bf0d6e1cfc348800912b61e54042876f2482193436687fa8f2b256c09f83351b9e1dac8b3881a810b01340188c77177e1e545ad8c071872306c224828b007202124adc6bf0d961b3435b84a7175a023498d4905920a4d5c004804d080e174499187392b462602482d3230e724d5c004804d0ba24d4448285db1301241660785c7181907be02684070d7e1b2c36285d10d6e097419981ee91d701342e88b5b180e2a2c63f48c782a62f740678b4e903719344b18c3a83fb490432686cd204607f43fdc3971e4907f6920804d080e192c25685d12b0e301c4c6895b03fa25223cacbe3026231da205cc15109230ca123cc95118d07fe6009561048e3012058cbe118b62fca01ac03b006a2e02004c00916e602c400481ff0a9e190c32586cb223614340ee804f01b615bc04f91c7020e44dc0d9884d16390c86aac859483a7190c34d40b1801249ac0ff400983fe013420386bf0c86192c36586cd0d8a174c2eb85d514961184205800911d60ecc07a8a370a1a153c058873b0e6e1a4c19d953f23b6) (q (ReplayFast.packedGroup 6 0x2484f47a78012479a3cfc009236d1e5600490948cef002433b476b80124732196c00906591d2e004903e8e7b0024873473580125492309c0090c250036004800c8e63002452d471d8012555205dc00901751c1e0048bae809700240254703801251ea378c00928451b4600493a88d9b002437846cb80121fe2362c00910011afe00491e08d6f002484046af8012428a352c00929fd1a8e004940a8d0b002480c4655801253d2326c0092529192e00490168c870024a7e4619801221922f6c0092881045600481148bb700247ff45d7801250022eac00916f901c600480708ba700249be45d1801249722e2c0090e6916d600492f08a6b002429a457f801247d207ec00901f915960048b5e8aab002494b45278012479228cc0090d091296004928c892b0024398448f801230d2245c00924c51226004906c88970024450444980122242205c0092071101e004889887fb002481343f7801219521ecc0090da10ece1d38aba86b700243ad86e5223a1e9c4fb435190ce25821a3c6f3041a17b2192c1ab1bd10c8600487570ef23c22153c14f0ac90a6e33a8562852b309c51f42678822085a125c0830929091e01180290902077a122cd7504672e1c4e7422b930a086e4b7818512c1081698083468403466c5dc8daa83ff26dc1d789e083df283c1d78af283d3002409f917b2a6d076ea498199032a35a20c7cdd9031e06546ef4089811236440ca8de083a7066c6c84193926e0f644b0418ba0e651241e0415393c20eb44e14111822208ca098c1111b4902c61d08ef2813715142da4099a93e40c2046d11507f9004609480108067008c019408b85922982044c18f2151021e0988d0e810b0a6ca8e40698e0e34a2026c2b71d29011e9f981c88023064c00840358dca1552019c01d1879005632f86a48013011c004940f002a011c0448008802b011c004820122350026019808d009a101c00a8035266a4cfc24380470012192c2e985d50522307c357851d17da4dec5f686bf0d96150c25f9343182d00d600a8035010e0134203864b0d961b142e8808b00d202345a7848f010a15fc5f5818117c60ce42b79339162902362dc80348117021c01a808b091202146eb85c502fa2d92045c0150c1a190c6e390bf126a0234a3b8698810f00d404385b917f501a600a8dc70a3242fc03440878012011c00a8087183e00d4100868d2a624f9c7f18934810f00d40438dd70069021e00a85c5222d01a60468934806b011c00a8009009a00c42038bf702a6050401a8cc1089601a4243933f266a118460f80e51b8e14740318bcf047a021c5d480370252456c4f440878a3a00540268c53182e328c036937b097e2e22034c015008e050401a8cc117ee022c2308087013201a2043c0150d263312034c01516d201340238141006a33042258bf702a600c42e885d7188a021c034935718ba04bc04d8253185a00e485e8bcd050e258c63d409b8ba2175c2ea8219042e041c19c92a68133054c00a804d080e03947729307274a14640318bcf096a2e24143823d112a083c0c591df063e45d41028c1080d30054026840722ea01a2045c015172900d600a8bf702a600240268031080e17442e99595040211940458c45271e43a411e825f18ba30b40978039013642f462680992ade0ae401a82912699026e00a804d087e111c6518caf0456314c6488b8919ae2ea204cc015185a00e4622804d006242f462682872ade481401a408b801255da042c98f00122642023c6c51f6a005602384690029011e00a803380122d2c0218041007e1afc36585d10ba6520c4a18c951242247448f860f159e129200ac0151dae005428682450d2653da00ac01516e643cc0e98015808e005404686bf0ba2175c2868085175a022c3b5890703d200cc9ab821b20660c7c2c888b701360132045c0471501021687980478a1a005435b80471be61dba023c0150012190c2e8876b0d36542402e8591008e1afc48381e9011a175ca26899b010a0edc3dc40858d7e1b2c36686b713fe408c04f946f13d5011e0468643175a02643b5869a802b00545b9801503fe1adc5fa80848067193415985d103b62d5c47581ef1426013456785bd2b4900560ff864d002a0acc0238a810af2002402685d10bae1e3c286803303f24d5c10d9033063e022c04dc3b316ce28dc224934f013500ce32682b300121afc32185d10ba6076c5ab88eb03de3c944a3909b212233da00ac0090c86011c54086990a1a07fc463804d080e1afc36586cd0d6e00543c780b10f0a091c19c91d113fe0f04125892f0e0642448f1946f0b2a1324243914116e200cc65242478d7e190c3c281ff002a1a64365864d0d9a174c2eb86b705620f141e1932523c651bc11d85950212099a023c0470d1a09162869346808f175c2e881ff0c9a0914159944d0012190c6d6869b2a12266c3fd8046848b07fc32586cb0c9a47dc15882450d1a2fd42ca857717660f0a122d1f7001207fc46386431b5a1a6c1a8850d01621934158804d078a0c7c5b78cbd0892102a0ffd3670a1a4d1c07281fe84030024aba41ff894e55e42ca41fd81d6118486a409b8162231c0268031080e0ecc5b38a370f6228d4423882b18fd026635b876f011a00242e885d301320fdc9c7805b0b26026a0e9c00903a5076e32682af009a101c2e8879483a749e44998fda828f) (ReplayFast.packedGroup 6 0x39404b409b81363d1c2dc8e988bbf24cc7a642e58b7e2cc2149d11508e619f43ab85df0f06442c899826324320a7c4fd40b181621c4414992430dfe2a42058c0b1120e2a6a16fcbbf234d0a4e54d80b18eba19dc51693fb15321d741f3927729c61c3c37a86c3214202c444480ad0cfa1d5c54880b721a62a0c14983a514010a4e2a386d5016e434c379875d140622a441e90550e3e0d3417285970c1a434c50188ab0fde28145548a1d04da183c55385e90526401434982de85cb02dc869847d295a54ac349889907860b94962833a816322243ae80ad12be538c1f380b70d82434c5418a0104da197c4ab80b102922a4491f86fe92af027c4ab4a038daa2c647e68a0292bf027c3ae867712a122263ae867729aa28b23b1d4d512a2127c04f4677815a19dc9d983c70ec6257c543809f15264a742bc888912ad2a1e549849f8eae1c442bf831509e2520c9d9929d2822127c284847a92bf1c44278948327661d5c543952b02ba05640de895f1b0e027c43cc3150afd1d8e54193b3078e4fec1388a990daa21e233bc6770b2e2a4233bd3fb015a19f43ab8677152611f494e952b0af2057454a8a991be21d8c30692d50a8e2a4254aca83074e25823b1c6d505724804454883d152e2a444b09055013e183c3798a950bd2180c8fd83f68cef0ae454981f1a50e463c387875708fa54ac0df8159244a51f43468899085a438c0f886768ddb1bb43b14bd588e60fda59fc6f3280e0f62569cf330b7a3a424d7c27507ed25d60109407139253223fcd1ef0ff2157a43ccc9712c121a60568abd0af2162c2be929d12e921360568abc902f027c4b7437d935e0df459f409d86220f24138887310f2207c3cd881110d20b1c04e834a857703d439a40ad8cfa02b404f94eb170625320f7ca6515220d4c57840ad87ca4b6c36086b30cfa213494394eb1706466c5ed8be30bba165449a8be117aa02b45f58bf303de0aec40b859715a5205e04193ae857734fc69382bb1a3907be0f78ad110b21974455881715de09ac62b8aea97e728f45f6c597147d02b65f083e52336526482180ac97c32f8c82f80b717c12fae5c1867d29d62532056cb8317c60f949cd85950cfa53ac8cd884d0d262f847d880ad25060c1a5f1c3e523364a1c33e94eb10b52f861f2939b250e19f4a758b830d2616546ee8c4917bb49e47d84bdb8cfa53ac5c18af317b3165c57e4bd5a1e23fec92b823b047254a41ca802900ba24cc94185e925024c7c7d84bcf89ae00f46154bcd8f222df64c3879116fa1fe25e3c2fd2aba07ac15747f98f22256235cc53b0d7213c4ab29180811f11e400f8b15011e1fe25e2d1d30f2a14f25dfc41116292ef603a92d8925324a484191f3062a45fa5d9c7550d7d2ebe1db92129753474c2e04ba78e22227e27891d3113d2e86375950c8ec30edca1b919b2912443c2444583a3a602222afc55f0ec10a9e2c182a686b70d6c4f54b9d8dde00ac20892fa97371acca7c4601889a42c2121c243068218025ccc33713510eae06f84c507552e062b5859496eb2e045ba4b95865e0f625c4c0f30a2603fe07f93c707b117fe09f8c08846b116411a85ff28c52dd674f8b750b7a14347a44b878a42045a5c0cb811e9614347a48b7324e52e065b985b71e89049e128812696ff071c0e2934d05b20b742454b7d874225ba5bac5b91e95298e9b18bad0012298a4c5c4e31efd05ae0b5898a96e316fc2de8f5e96df342c2de8d5296db027c4ac4b69a2e24b025b3c09f13112d961f88bb905c52d8e2398673221601c414f930295c32b844c343d187a2444a5afc54f18d124f66ce83411add14fe49e853e96731b54022425584aa2ce25adc40b21b9049601f912281fb03f40924b5989e21bac3834b578e1a1b425a9c75320ad2d3e0d9948896971e1c97149f38f0e47b2060d19d13e6030231bc637230644925a4c70d0dca13c41ec4b43841227fa5a0c32b07b12cf67928c849673495c3f34b378c860faa58cc65f0ec12c5e94393b3086d2c5613c8edc910335ec4404497892e0fda567c1c5038e0f9c05e4aa18daa4b5a50fc65f143d074e76181951c4902260e9808895171bcca1f411fa932545408f4a818c621a52537d089218a00aa530c66b0029296e5498a3f103a2be2525d5810c8644a48694a1d8cbe197450e4a37aa2a0cea4ffc70d227217524f9c07907ed24ee338893b2a25274602c825b20f505360a689d0934b01d4a0645858ad641bc5db451f8a3e16124cdc3c109da0f0a4c8c9dd1396088c4dd498fa942091a4c6d5510b69258e8a082dd0e95256e06f9156801300245d34953801236ea1e5c00907951b2600486c89287002469d48e58012239249dc00916e924e60048c6a92430024ac2491f801229ba48ec0091b2914ae004852a923700245cd40498012012233fc0090cfd245e0048bda84430024110455b8012156a31fc0090c7d2416004904a91df0024ac548eb80124ca2049c00901252386004958e91970024a9d48c7801254da45fc0091dfd22860048fe88c57002431546d380121b4a44dc009227d0a7e004829e8a4700242914899801252c244ac009166d2246004908a90cb002497a484780125312415c0091b85206e0048b4290030024a9042cb80120b2a3fdc00926dd1fe600494b28faf00244d247b9801244023dac009262d1ec600493d88f5b)))) (q (q (ReplayFast.packedGroup 6 0x1e2400d4005966a42d43ab867d08e600044d7800903e6001459a90b5000211cc33e875717aa0024152829f0e9e11640a783fb299d053e3ab80010012193433e8473135e2cd400287b117aa0a940a7829f0e9e116430684df083609a485a911507fa4fec0588291234e15e49c7863106764acc4998317280e14349bc8ff1125a091c1e3884304de0a4e4c283b3161909be1378293157a2c249508a5911a90a4e37e86ad0a8e3efa137c8970f2e1bf41378293233e0e9c55b4293912e207c44e887724620df455c426f912e1e5c40f889d10ee25444c0921b103a467c1be414f8eae1c3c21685652879001600084730cfa0ff43ab8bd5029e09bc1528bcd000909be59a90b5000211cc33e8757135e00240f9d4e9293e0fec38d84c883af186ca52414f813e4fec058809d930a0d4c4ac40058cfa02c4239911509be00043ab864d135e04c49fd8365013a01a2000c0010f12001204ec1b92b423352034cf510b7e3a82000c0010037463c1494005800244540598b350eae175c85093fb0cfa1384056891b005207d40028069292a48a43a7910b162e006c1944069a3f60f0c19d4005800a000442d870f015a027c00090a126f20f1c42e857911850016000911501662cd43ab85d7214219f427093b30e2253ac0e0891b03ea13c4383853d0a1e142c1484001800a01a44268069000219f404e8aaf0f1253c204ec61f248602c433e86e7140e2ad451987890cc21d44236826b231e1e0c55c83c70fe101a60028001016201a423e809d29c61b042bb814924862b6450c86a7130d027603480050002490c56c80b11432291c43d898680d301a404e878922650276034861f00d20004058814f013a284451f887b12fd053e51c878916d2463c1cd880715a90276058878916d2463c1cd859715de201c51e4069800a000450c8ad915fa0e8c4c3400581621d740568a1f000a0c4403486d500ba09bc9bc83c7013a053c49a804513fa282c508884504e207ca0a7c0b106221d740568763093e1fe204ec75d000a02c418880690daa09bc9bc83c700ba287c056814f09e6075c04e414f84de4de41e3805d0162001403486d506221d7450f80ad126a2fcc02282710ff2053c505426f80ba02c400280690daa0c443ae8a1f015a1b04388809d0792075e792855e829f07cc508405da9c653541f39277016e017438786931cea017c93c8f4c80d30004002875d27f62b5c50b9249074a09b442c88ab0fde526c4c240058eba02b450393fb15762abc00080b10cfa1d5c8df88ab0fe601a455993b329aa0f1c519826b000a2ae433391ce800b1c44a6a93b3015a1d5c00281d71f5d01a655791bf11561fbc3ae8597156a11f45038aaf1e4a25bca4d826907ed000633e875705d64fec0a780ad00024ecc9bc92870d661b0437a8069143e09bc55d8ab310d22ae42a38aa10c1a183c2cb8ab7156a01742f4847d0aee0fdc0ae91fa84df01a400093790d824ecc0a793fb016209bc50b8af124920e94136859710b22bec451847d0aee3fdca2d426f80d2000417586d500ba02c41888069143e00049bc86c12766053c056809d04de0f242af409d943e43ac4fe8bf304da11f44e0857680bb4ecc02e406980024de437a86b327364a1c9d9814f015a4fec17580b10cfa1d5c55e8b0d15e62c242a3806900ba291a034ca1904da0bac15c83c90cce088c2fa809d1606207430686990bd2206c92b8d19051a01a202ec0b71b4601742ef4001829e02b4792800083af1bcc0eb426f829e02b479241f38de61d5c8df88ab0b2e315c5078a150e22075e2bf84f1125100061f383c7029e02b49fd80b10002291c5228a33147227f450f86d5062209b43b38579253a1602000c3e70002075c0a780ad016219f450c8ad903e20f0c2ee89871612027c041822321e2345a0ebc001029e4fec05881d70c72209c45781f3141646fc50b41f3816218e441388af104621dc188847d07ce0f1c9fd81f12a56452c0df857928fa0114153841b0d3e3a020ebca1f0002053c0568a0705de09ac17681d71566127c40b41d7815a2abc9fd8abb237e22a441e88ab0fe6228c36a80b10dfa23cc478874d07ce0f1c0c384b50a8e415438f835503ae07c455c41d78b9e199c111861510fe0b1c3d1846f279100060a780ad27f602c4000893517b221644518ff712ad00061f383c7029e02b49fd80b1126a0004387800510b2286455e8b0d15e609ac27886fd210610c42a1821f021a202a002c70f07ce0f1c05693fb01621d5c45488a31fee18e45598abb25fa420c20681f30afe3b22000c9351596061c1378001157a2abc55d8ab9140e2ad450f846d237e173c333826b20f1000617584b5062218e413888231042209441387f310ee20343cc88af054e1c14333881d04462e4c1a5860d04a217dc163812b088a0324002941b00020afc40c84d903ae0c7c1ae87190b910afe31c8827115e130450f8764854f2c249008b0684df24d404f8595078643c478b8223057e2ae450a8af9054e2b520a7c2eb016219f43c48b690fd2463c3c1913324ee1a6c1cd860d07ca09bc4448873147a2bbc5758ab3029e2352439cbed12be21cc2cb8a5a92bf207c4abc6391c1922264a88983128e25bc4bf89790b9e199c330846d16a509be33e878307ca118c93b9133231e1d5c23e92a902ba1464137946305091bfe87e81c68cef) (ReplayFast.packedGroup 6 0xc2c1a986d90dde17a40fc8323075a24da021c7110b0e26442788042809f1b6402740878e22019610f80438db2010c2a28c99112e1e5c027d14513a5010e18589d30dfa46fc454880d0692043429e403f86261d5c021857f002e19c4021909123c61d5c01f878b009e44f422591152452175403284010866181481a40658baa46d400b831309e6466427b83f720e207dc199943680ab16fc7a0404f809e010c8f18671212200fc3c4878b0eae021c04980170baa121c279919909ea13dc2eb83f720e20774060843b08f223bca1794370b82522429f84f303ba17041bd8ac30fae141c282833912ba3ec434686930ff632c404d950100aa3e6407e8065020b16f473440fd8b82363426a4093802e021c02191e30ce2175484887570802024c32585d707ee11e45cb9093045e0774a1b87d7021214149238fb08127005c37982830502102c015408780860c4c3ab857e80ab2ab477e404f808619c484883130de61d5c2bf80fc809301247418bca80932a346f64043802e010c01f877923361c3c388885b229a013c189836f0ce21d5c3ba93090a1a042428a804900520084980828111de4abc21d83350672232c0c38d0d03ee015434c846728be001a02ad5290d1e507415c843d24f2334464e8093010e348c08287a100aa1ff41ef41059a0a29d47544087810e041408883df105a1f1493f8116812732746688093020a044419f8b70822316f47c84105810e2dc40828e210b76387a082c3dd105a1e8c124824d1bf5024e64e8d2300a634143d087fd07ba015674993952509014e75385bb1d51012600b810700a20124038869924f642e2028c0170a2a041c9104043807e1de48cd870f0e22216c027878b0de619c43ab83a900860b9c02885490f950146049918a8087005c36083130de6146c20b8413020e010c81b83f7067241c40fb941d22f23ec2027c03f0e1e1c44360875709be139c21c804f002e128c24c8921080a0a0c14087de809f139c388870f09be10e401f86c10f161bcc33887570086125c60f851a8087005c1418281020e42e201fc6710eae00fc021914f0efa425c853838107ee125c24c8c1f1735010e01f83b50ce21a6c34a82630086039c85783068087429c33886951da6119434d803f076a425c1f1949927f6155a020c7570e2215fa01fc03f214e425c00b867122161a5c34d846309d24fec18994d90de61d5c1f293d10082403c93d9327002e118c189833b04be117c9238631234e310c082820d0056148c351828300fd010636090aa807f4fec00b831329b219c401f883b29120e5c0889499023e194c9a981d70676096c183924725ee117c34a403f802e425c37986710eae1a8ca28803f0e1e1ed201fc0170eae19c41c683f708ea1a8c18994d921e200fca1d80f50ed500fe00b949926a60cec07a825b00560c1c923820d00b62a0201ec4490b2900661728e96802f11a400b80190b36240200cc019008600f4339847d09ad006601f8017003224542f385a511a62464474815f11ed00fe2d48017802e244200ec1951b05006601e803f00a6015200bc051009e078c00c88d1118a005c2c593fb007a00fc62c90fb121223d447384cd11bd006601e93fb2986049401f81db1212151c47f40179216006400e801700820594027805103b200f401f80558b822342020c0410b2201040278043007a01541aa94211fc613ac1d18cf111f90e8e462858911f50d5623484230082014402a85571f620d547dd4053807e00f40e24041807a013c0288053003a0154826803f00810df633883f6808311a40e2401d918a010c00e803d007e0df404f86f3076e499490192c10faa11a40e2946902be0e3428692c90a0a04942ea8715190e01042678bb686fb4cb41db86f325824b1c00c801702ce2eba1aec3b9072d0d56027805508fa11dc27542ef8dee461a176c2cb07e1010602180410d1a5522121c12b04850b5613982af056a0b5433f42d78e724ada15fd1d31bc90a9e8a5847d23a61ae2152c7570f120b5a148c7051d0109be384878723d507ce384878723f9040608093ed02c904ee6c28199032a3592057d48b032a357204ed1f308ca420c12c87130cf252dc27884a90276018c04e84cf28ae02bc436409d89e212a409d91f30e2619e4a5b8465210609642728062803749dc0a780ad27f602c433e801b05262aec5228b07100e18e4175882323b21a5a00dc0b127f6053c0569277013a19f43c183c70efa1b043619133000a00043ab801b03e6304c18f828704de29ac4858af3148e199c1118bd90a8e11f42bb8159112a17d416f8b0284df48044518ff704de28cc5f9956d237509be90088ab10ee1b543768ab9103a50d4306863c83e702741cd826f22be0cec9508c1303e62ae455b86a9157907ce107911f074e242c0f9401b81624fec0a780ad24ee027433e8783078e1df43618001223e00143ab895100360d344bc88c5130e25bc32e86d5062209c48c6876707360cec10781f3820e0424472806309c61a6a00dc951078e006c4a8809d073643c40f9831104de457c4c0880f130509be98e9229151646c49e08213271e1a5c452871d08fa16520f9c39b12e22ae41118f0f263a2a2c0fc82130c66260204ec09f06ca0f0404e8b7d1ead053e058800127f61e245b484ef22b2463c93b839b013e254404e801b92de2e4c4c14005800a)) (q (ReplayFast.packedGroup 6 0xbda150c3391352027c150912911311586124824d0ec21ffc674433d889a1f1c3e087a50c020354683425599da036c09e81470c820c7c2b08203067a0b4412a4561a7fa33b219ec8c90d1618ac0ba93211ee9080e1018229827a327a101c76719da1d9419a947f04060cf46b342038e361d943b38ced06721d840f3833528fe09241978b6b0de60c7c3b5877b0ea24e743cc930909e215fc35687070dea13740998357102620543d487dd171a08a490f82030572173c32d877d1526566c1db856101463f3a3cccb4926111df609a80f30ef91e0e27887068efb1e3ca85871102411dee08681c68e371d9c676833528fe0ce43b08249063e474c0cf87510e361dea3b3d1d10ece1e0c09f877c8f07042c07b80f90ece2dac8e8876b0efa21941b2477d833e027c66e947e8ef734fc0b78b791d811dae8768d5502ea16dc3b3831f066a051c717813d021a410c71a4767827a036c32047659a563a223b1cec502de350a3b0ce7d02de34423a8cce302de37d238fc70d16591c766a781751f111a2e3458ce288cb1194874471b81e20cfc0958d4516ed1a2e0ba8e188c57338c6938cf51a7e25dc698449b8d161c0c24d862a8e0b0384abc915c8b6f16dc7c587050e3516de2868f8d0e3a16dc7c3471d96e61c6e75c85b90b7a3b8c7c6470596e616ec7c346e7a8124c7a371c33722f91afe3ad875507862cf2204c3f5087e1022331cc7917ca171c63a401592d225b44a2866300291ab6299857e84cf00a413346ab8a3217a2353c0e500c51a7e34f81950332337c2aa8d628d3f37b468081a90aaa360a0d0c69f034606846b1469f9ae606a46f0467da3a602ba22fc6f31fd6083422f467b8dca1c3488e81e913e10be617c827305660abc048820f00c517b635187b48b9b289c4b744018cfa1ada153c3bb23da0a9c2e685ed0801081674582048cf30eec3ea4667881e1772330c4df0ce6423c885463d85fa09cc1584225844a1f8c53f409d813a4b32287c50f023d18ce97981e28a1f18cc1db850e89ef07340e380db01790c6e27b831b07b118ce1db809f131225fca33859712f9047e33088b7023e3f14a8186eb25821f5441d82e5013e0c4c2ea83970c920a0c28a84bd19921a3438a81070b12295a08fc6612982047c287c09f116d047e3ea811f1f8a1bac96087d510760b9496483132912175431e8397050610cca6e821700c201642758515020e143c319802a8cc31bac96087d52b3518f641d82e5062652242ea8397289a10ca08fc83b0626522408f44338506194c1898fc50dd64b043ea92c9067644f491484330a2a041ca6e846d005613ac319c47b0cf5188e13b9479286e274410c43d787ae27aa2e4c51529a515961c4822e89b3189c34c40b589b202d455e44d98f12188a00bc6eb002d02d631994d50cce2ad405a854523a615d205ac63329aa25bc9868667156a159427c8a830c7a46fc4568799115220f433087110b0e1d5c2d385c919322ac426c8a5f207602d42fb46678b3a1982319c633156519863198ab329aa273a31ec6230f162aea319c59f15620174319455d89ca12a2266c55d00be1332311d2770c4618ce2d189ce8c47452455940178b22005a30fc6c30d824acc43293528c2b09d46f74605a1e2401413982af205a4914545405396e2014a2e6c6490ef640da218c5bb1b150f5e04f86b486eb19c40804353875e2c62175c67528b20c4c379827d0eb60ff417e94272872464c0eb81df27420f6456382e2858b21dc3f986730cc609ac1eb8223103a0b1430682eb0d310a9e379919b23da0f943b0409d886202720fec64901be112a00bc75928864e748a584f307b201f400b41639f86058c7e5801683e70c441ba4101a33652243798757007e1a8c10087b4810f03f429340658b9a195c42b404f8f1207cc9d18cbb03fa1fa2021c0430af20404958404380ca0ae438b8353009e22a4451883d1f8e32649c8908d0c1a274c6ab80a10086527427880868203274c38b91bf115220f464c8545054e355a032c06513a5005e00b810085bf005c16f45f7802e2cfa2fac01712e9023e00b808e8bcf005c5ce45df802e2eca2eec0171629162600b8a6e8b03005c4ff4565802e263a100c0170401157e00b8b428317005c0c54247802e091a102c017040907f600b81fc8abb005c3554549802e239211bc017046d150e00b86228a7f005c3f6450f802e550a285c0172a81141e00b950489cf005ca2244d7802e42ea26ac017246d133600b92a28953005c4e44103802e040a251c017248d127e00b945e8913005c86c42f9802e0be2237c017277111b600b8c2a88d3005c85c4467802e485222fc01718a110ee00b8b4687b7005c1ed41a7802e069a219c017264d10be00b929a885b005c8054413802e5192206c017288d100600b8daa87f7005c37143df802e513a1eec0170d7d0ece00b842e875b005ca4343a9802e3fe21d2c01725950e8e00b944886f7005ca034355802e213a1a4c017254d0c8e00b919885cb005c8cb4263802e44e212fc017091108be00b913a83bf005c83541d9802e15720ebc0172111049600b907481fb005c838409b802e424a049c01703bd00ae00b802a80c7005c03140658e2e46fc454883d1932355c2788093237e22a441e93910c1a0d4c2c389bb13b645a44ee871300ca555a049d1bf115220f49c8860d1006) (q (ReplayFast.packedGroup 6 0x1c1c1ef84d703c208b4a1d40bb8172004c04f814700220cbc9848c8d0d5a3e4a05cc0110172071a04cc37b0afd004e00193810022483400985550eb209145e840138006026400940b98006026606c8b908027004c04f80032702004490680991d81004e04f80032702004490681cf002602660e3938101b24e94984813509e2026417c934d2766078204cc0610a9a0f7a009ce5f02e23dd2008c00327024e9403680d90132027c0dc81c1291200bc1f5801100064e9406c806d002602640dc9381013e0704017944b016e0b6c16982d916fe02e41578337017603340618e88819b030c75583411539030e0b885bf1f0902ee70c81711be902e6001809903724e940e08011016e2dfc4d082d305b60ae49c0828711f202e405d8df50b7e38aa05dc09f063e02ec74d8ec51d9e39f422380d7109204ac19a8eaa8177027c18f93eb025202ec7738f4317763cfa05dc09f063e0904804921f0b7e3bea05cce890b7e3c8a008c003274a0364036809903724e0404f81c1005e512ca44831f030e2f045fc8bab05560cd46238c5f00220d041f582db185d026663885548077144429d4013800601b406c93a517a215540dc81c1002600be0028ace8027000c5e88555037238f40e09381013e52249d28cb316fe0262008c129049a0d5c40987c11f52045a001c02f17a200447818de3006e000c1148e3d013e33b419a8e4f025e0ce4720824919ea033401685bd0b7e39a473390ed0a061f5c28880d50ef215c47318e651e1a0fd4294843f107d00460178229000633b471e8bd10b7a071c73480f3278e1f5a001cb79005e474c6f18cf51c7a33b401d831f06720cd47208e4f0176000c0098ce90516004472f82db205d004e1688ffc800702ec0178ced00760cd472783391c82092418f8e3d17a2474c6f18cf50006399c06180131cd21f5c0688e4b01ba0b4405c80211a99034612480cd025200dc016828b26d60044220844f1cbe399473682db0a5e08d2061c02f0006399c05d8ced00760cd472783391c82092418f8cf51c7a474c6f18129006e0cfc72f82db018600840f280b901ba33a414585c7110a39a43ee851114fa398a061c02f1cce38f467a802d1a9a45fc6748e6d0516113ca544003817600bc676803b066a393c19c8e410492474c6f180df098a52bc001833f1cbe0b6c05c802104764bf4a1489ea8007378c2628e650a52037c25a8cf51c7a03340948013000639a4222814108ca39b205dc02f19da00ec19a8e4f0672390418f8cf51c7a2f448e98de3025200dc723834101a239a43eb80bb0186399c26293ab1cca14a412a81168187030c22385111cc5030e12480cd121902ee0f38de30682092471e80cd025200dc05d8e67018611042238e651cc614bc8c240d19bc6391c1a0824919ea38f40668129006e004c06880bb1ccd03460f38249089a030e1128b7b05723ff4725401399ea38f40668de3025200dc01684b5002639942628e6727560cf45c340bb97a202ea01dc02f1c7a00ec0858141020900ee01791d3275600ec737802f0a22398c6768bd10fae03bc8e98de31c7a00dc67a802d0e4603442df8e6701aa307c732851d087e030a068c02f028238f411e90d7013316fc733403b820a38f2017c03b19da2dac0178335203a03e407b83650b8a2194452402f82de00eca3f80d109ba04cc0178f030ea203c467693ab0b7614840898d490f8e080c09384550131080e781853b08aa131428e84dd02662dac05d8187013e070419c87510a7653ec3b080f1022617bc3e487e3040608fc1d5876482df00ec06884dd005e3c0c2dd816f1a920a8429d8713098a411c89784b0854300ec360802f01a213740b785bb1a9215c445287790487137c58e416f807600bc781875101e251fc06884dd02664eac2dd8521022635243e38ca1024f05bc09988a52a0216f4349868d005a3b6ca51812681a300eca3f8b6b19da00bc3eb85111e061d44078812b0ec6034406a816f07ea10fc121851d2756044c3e187c70fb220e4204841f090e12d4a634243807633b45b587d72b06307a06ac4610a5e026604c8ca081a3140c017803b16d633b43eb8cfd028203440b7852f08ae498421c905d0ae60a82068c03b005e3c0c3a8947f0a52352467685110ec6111c018812b01e200dc06a8d071676034412187650ac2214206ac447006204ac078803719da03544f482430f8e1d942b093d2854343b43bc87230f1e0f5c9de92830ce61a649ba921882df3b2c0b78d4684ab4d943e4420385720b6c3c98764833f131c3a581fd0ba500ee01780db027a0d3a017c19f028e09540cf91d1066a0cbc19c86f304061dac5b582f50ec251fc0178b8909ba0bdc09993090a6a2d2476582a10076110c67494a329da42f217bc16f2a010a868e8877d26ea46420cfc255040608a40cf84dd05ee0a84a8042f784ae4c4a17ac23d0ac24c4ca3f419f8ed6080c12a822916d633f4025872305ea51fc2b0819e85eb0cd412b836c833f080c1148b6b0ea2359c17b94a319d20504078819f28fe2ddc4bb87c9063e1fac04f810b0c020ae417a4601803e482496942f785a21dec36542a1840609543b5822928fe15843a880f1033e359c5bb87c1025600dc3008d490d261dac101825504522dac3a8803728fe04ac078819f1ace2ddc2b0816f0f8218046a482a10f921fac67494a329da) (ReplayFast.packedGroup 6 0x98465541218626503c3ad804b183e1cac05d8313072e0cec1f2800b041e41a477294130946050408140bb86260e5c0ad875b1c7603d419d83410de602e4109943b041e41a42af802b04c60f6438980bb27963b94a098c430a56432205dc69d20c218c4212853a817302ec2db8313290a0cec1a083e5030e002c87b83971c7637440908961114e02e425d897a8243480c4538121075e284450d85af141904865888afd0b5e2b9a05dc313067606fca448397001643dc12d921880170c4c1f083e50016254409081bf0269002e189833b07c20ca45ba8341030e16dc05d839728da38ec0d981bf23ba14344a0800b02f634cc6728d1f19ae336a05dc31306761d6c324838d01762dcc2a8412186260cec1f0832906821bcc1f28121051a04d61cb883b02690a365ba81870b6e51b40d9894712c20a349c980b91a660d0c68f413586260cec19495070c1a513446e898912c245cc4c141218eb606f409a80f302420e5c41d85350ca60a0ca8385e508d9004e2db8f251d6a0c4c19d819d28ea0ca44a886f30d7e40dc8e293010506004c0dd809b07b20b0c5c79506865303ac95f40138b6e3c9475a83130676495c0098960833b16dc7928eb5062624dc94591d3033a0ca481b945901f2065a0cec397033a09f407c43298b6e3c948e9928b126e51b4194806713cd0ca61c185b716ea251c1468d0b1c760654672426f8f1e3c942db41ff878616da0a3c5cd131104a61a88988824f027c02740818b3a013e02180810b362762021c9e30eae049c02189e10dd62e8428281290e12013c0f4826e8253010c4f0878903ba24dc093912103ce020437592c1212e46b41b992e51aad010e02189d5010216644ec40438eba1d5c093808125620e4c4eb84f10e224ecc8998539078e1e2c21589df0daa010c2ea857f0bee273c1848009008a26da021c75d0726275c2788711276644cc093853d0a7210ac094878b0086277a094c78b024e1d5c26f85d7065244540a3807700a617dc689412781022764093859b13c5049e093850d1741049e4f0808113b204a4306812713b61b6c47188a9107a0ddc4eb905503fd0dde04089e1024e276c32b81290c1a4ac42a2854f13be0ddc55041278252183404092b113c215144ec83fb0c36277c4ee85970df2275c96a84f10e22049a094c12913b61bbc2888fea825327841c989d70a9e277c040854513b2238c454883d025227748f9859913a907fe0ff89de872702042cb89d883ff02044ec854f0b2e275a080c1ff126d0206040929d13aa04042cf89d6820345341c993fb13be02048a5958d13c213cc388842d008502061c9808107560c82040c3930ce216444f0858f13a6197449b857909e627541e789df0daa46fc2cf88ab13ae212c38891ab216e3fcc1e389b7010204044e783cd0b1a26ea1e6c7590c86509c21683c0820319c44f081010087272c02189c2824f24dc1e68126879f4fec1c943cd8baa4c421c9c39313c2490c1e7439387260f344ef86d50eba278c37b8759090e19741e7867308fa1e3c2c391bf0b4222a44eb883d0be63f8c65b89dd215a24dc0ee83df16de020c4db86190c86089a1efc5450a122a84094860d097a276a1e6c3cd079f27542d289e2879b0f344eb870d113e3f8a1e6c5a113c50eae384878b20050dde37e89ca86434a741908ba713ad0c864ef86fb0a3a355c2cf85a10b2e27544f189d9253a54ac92184f3229a15e44f089d3237e197445488a3154220f47fb860d079a0eac4ed812913ba4a1c28b832126220f1c0a4900f06420c241bb89ce879b18344ef918f13ba183c4ed83ab8a2a12f21c9d14d13a50b2616788ed0592495c15a437d816e02cc14241a5897612dc6df41a1834206ac0d681a51ab10db613b836d29120e5c35d875b0d86101a1b6c36d20d206cc382436da0d20bc490643598e1640121abc5bd1c0104ee6b681db1abe28d4018813a869f25040638acd02f634bc6928ce119b24e2c68d434399ae0af4672817b12a10d06a3a9256867b45bc8b0923900b6354218dd01f203a03dc1c942f99d6e3aca17bc75706f90bd60a0902310124ed451b411182223af475f42f18ab203d49f4952300de466c49342d38e3a39a20c8ce1d1b7a064475d42d186560452150d14d12fd0a2e1978b4884ab0f0c01f83c48493167449b423f879a0c44380863682c74a7c0b184488037400c387801a846b182ca188606821f2764549810f15d508ce379876c845306c40ee422587fe3e9421f8fac817f02fc339844a819f033c06493dc819f367c0678cd284431bcc26642038cea2f1a0fec0290be9079e3ab893a83cb1d546bb40c386b2030a0e7c757079d05be26f884682a72f4c4004151848a05420a6c0eb093504be36c861082531b5c7eb404f8e12013a093c09f02a5045e28182208227140c475410588ea4ad207cc65103f903c63ad831a81bb13bc05640d5856e2b12069c27516c103463eb925881874d3463340bb8c26148a05cc93d1b5d004e1a18a888023170c0a6814b1591000e00180130aaa00446468bd1034a1d643ad82328027000c9c080130556004414393a5013e0c7c8cd80b9028e512c05d80c30eae2fe4623833501a6317c09781e1057202dc1788b0b0141030e05d80030172004c00880c2819b3ec444c88a481874e0404f919b0de601b406c93a501e60cbc98484f10d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e428283d902020a04219410180660c4c3ad8899227a48a49fb846f09d503e6056803306521e3a05cc267005502b618994d9007e1bcc960800b017202b45c1820128aa05ec07c8779032e48e44f3810081f305ec05c803f015a2e0c100831321325364005803301761d6c81b91c5260254f4329837707b603e484b86c1299a19dc387868d288629eca2a90f119960c7c28a84bd08da10e419092d903b635b409d83370322168c4be822f147905ee0568b83251502b65b980b902f61de481b82830ca64c048e2919b0d1a0c4ca6c870f0d8200fc37992c1001600cc05680f9033a138ca0a906f086d06760ce80f500550676a6684eb00b2099c54540ad815a3a2c4d2901b0f6d05ee0bd803f0de64b0405d85951149065e0bd8313007e1bcc96080bb072e194c9cb88a482f732e494540b986261bcc3ad83d901720b9419190370de619c42f640b989fe0eb41ed856d05ed004e10b8a8a80170c4c379878300160c4c009839702121d6c05c85b528720acc10780e50946494a05cc0b900162f9c1898013072e40dc08480330176191c03e817b067603d410782eb07e206f41a8820924ae500c417417ba63a0daa05cc00b00261d6c343869307960aca005c31300260e5c81b8109006602ec379875b0016139427480b911321e3c3b9856b2b3214ec0de90cc8173002c0758059002640dc0848033240605ec1b580b882f700cc009800b01d6037c02c903706262ee41f88a8b03d60b8a005c00b02f602ec1898013072e0424866875b25be06720bdc75b002640dc5dc83f68017065c1898013072e40dc08480bb0de61d6c0de81b328da14ec96f84550e6216dc005912f00c6097413288a516de1aac4198515128e05ec7638cad1dbd065e1898013072e40dc05d875b1132065c0de853b145644ba0cbc75b00260c4c1cb810900662264379878f0ee624842c284e300c6094c07a846f040e177a009c01304fa0fc40cb4101820216da0cbc10900264714866827d01f2065a117c88105e605ec66785bd1a4906460c8869f216616f473c4197a222471401980f5009e10a4963878f032d004e08490df0c921d6c13b82cf0a4608141899485021200cc117878f06ee541c1a184a306d61654679801286ef0c4c07581352aa108be141828104c6194ca6683130de608bc13b92030ee61a4c34683290866099c02c84eb0a2a11ea133c26723b50ca63799368859f0c4ca42827d04ee00cc1c682cf06760ca428780b98f1e02e21afc981130e260c4c286a912c10b3e379803302124d4c324836b04ca1a5c189825d045e0a04219878e83d70c4c1cb90370de61d6c16781eb200a237438982170ba20baa1a8d25723960672146c75b07ba07f6141802a833b44bc29d41258f16308a019c10901761bcc0ce835f0c5e1d1c634878b006604945b9858f020504960ce835f01761bcc3178c69062604d4019874f0e8e1e2c58e4033833a04941af80bb0de618bc63487470f160c4c19d820f254a018402c825303fa04d43ea875b103613ac01991a125860a320d3cfa915d6166c57a40338506194c3798c6926120c7c07a802b16e6040c2ca8515006614fc9e68ccb14f604ee09d804e824b18bc05d835f0e8e1e2c3798c6900c201640fe87d506261d6c81b839711322d1407a80fd024a069a0cec3130eb62d2425187d501760c4c3ad93fb033a03acaa8898d206e0e5c5a28b8102050676251819d06a2444419b80bb27f6040c18991a1282641a43ea875b0a0e16542b488651066279450d4351a7f6128c3ea80bb0a7e0a362ca8b730205069e2ca8102833b4fec25187d501760c4c19d819d01d2039406f810320d2069c29f8594834f069c28a9024834f40cc10b81ed16ca4c020cec31306764fec25180bb0eb6018c217845b08aa138c3a39025033a44448d0810301ea0bd42c28898833b1a1c3ad853f033a085c3819068833b00a401081ed090a2262090c267080902ee05d846106261bcc3ad8141034e0484146806301ca307c28881070a561e0c83482f5033a0e5a17ac65305060a04236428d862605040d381210de61d6c146865305060a0417a83408687099453c4341820e144423642f588c214ac2ab428d862605040d3812108c21bcc14687830aad0a3605d88630626094c0a081a7024202ec3ad867504fa536417191a12252190c0ce425384ae094c19d419da5561434379946d0ee61e3c2db91dd0339069e09a81a68243096c189872b06761c8c0fd87270e1204840a080bb2a0e556c1cb80f517720fc4171807512b629a486b82070a222f3a12dc3130eb6012a090c3130eb6466c81b945900961cac393872306760ca4a8340bb86261bcc3ad94750176466c81b91c5040a194c141815f0282012c2888033134614ac0908727204a1c8ca83872b05e904869e18f4c8177096c1c68461028202ec24494390566083c35340bb8eb60c4c025825b0a1a05041c6815728ea0a3405d8c1f0e461cac0908329067502ee1f2947506261bcc3ad93e10e1a43c43b981f70f1e0cdc19480ba851b096c288875b0626012c281850d02ae056c0de81bf02be0f94a3a81870de6514c015828d0a561c3423d8c430ee6218449a878f227a03ac213428d84b614443ad831300960e3460f87230e56409451b812084b7503ca3a83130eb60e5c41d86530506012c0838511278e11b44d181c4826b) (ReplayFast.packedGroup 6 0x27c2ce80428437563410d87750086053c9fd859d15f5086e0a7831f013e0f943bf898481bb0374000414f864e0c7c185821b013e25f4ac6814f12fe16ac4bd4327a5ca086e18f830b013e0c9c10d88b6864f0c7c5b3830a853317641dc82770b2651e210dc31f0616027c14c84f904364b0c9eb4299863e0c2c04f871704560c7c185809f12fa151c38b89890db2490c4bd8669202a25841b8886705310c2e18587750086168c2ce830b174216449728aea8617028410bc5a9009d00960128ab5061628441dc897f013e085c4ec832715fe0d948b1867d0b4e188c2008ade86170c2c57f83278b520c9c027430b95ee0a1c57d916315260c2c1a1860f067e1c3c57c43438f121b7c1cd9502867f2bdc57d860d0c1e2be43f488711976438c07588ec804b0dbc1b2916312fe027c01281dd02d20544719432996da013a193c09f12fd0be617c8ea0864304d4545412f907a200c9c89473025d00960e8804e803f009400f832086471a74a0f869b005217e2190c5d1012507fe79281fe85eb06ac0cd8df885e7381c0ca8ea285d707147f685da837b16fc0de42cfa59e10ac16742e5864e2d22167c4f91fa605742fb42c584661a82016c02d01064a1205ac0b514650a4618a943b04120cec12b8a8a851b0bcc6da40898112013a144c09f2029099e19991b503ed09966d081ad033635f212ec48b1dc9094e1bd833a81ff03cc07f42518de62e520dec5bd1b990636391804a81db4b24ab885df163900c696481bf037a056c0ab809f28ea0c4c379831f042e0dbc3ae875513ee4b7c29590f10016332c076828717ce55c445983f90056083c21286e30c6200e401889411626404c09d8b331206210c3d18829076103b604f81bd13ee002c3aa86f3062614ac96481bf042e51740c6805901da00c4545418d842e06f44fb92c928ba027c08481bf001651d4189875525be43c4379852b030e094419d803900624e7c0c64251813e0f9400594750a7e1ecca4a941b14ad004e0de80130a1a14ea009c09f001606fc26792c904a21e341c683e528ea0c4c379853f0a0a175428a8715199219bc6438bb70052514c00986210c110946901809e842f077404f92652406077410b81b301f1085e0ee809f062624cc3aa90372602466c19182510026085c432833a84a3077404f90370a7e0c4c5b9919b238a194c3249301040a0c8c11484d312661d542e4841123b6226c3c489a72b35011e4e6804684973dcc75f81711cb9091e7cb82c11ba904ae19f812b13f1090e1238fab045f120c01541759c863c440ba8d188403310440241eb96522aac2cc8aa48303060472f8d3f02ea3dd20c0c1811a6a05e467741818302384a0edc7690aed06765249085148628b438090650cd228ec2d0859b147a17cc51f418d9086014c1a787190b7606320cbc68307ed04ee019875b02761bcc189878325be0cec802838d078e15fc0c885370836145408481070016061c0df878f25920674076939f032d0676019878f02be0c4c19d945d0412177c52b41979ae22c4c599894100a6566c4438719069e230406341918a2a041c17a90371c7614ea01cc6f306261e0c019803925921e3a01cc13b0a2a041c01c8ae508f6064441d828c8323002c01881db0cb21bcc189878303220674084875b25be401401981970ce60fc434c81bf2ad24e7c2674197871a041ca3a81970f1e4b1c0b34039801600c40ed8659193a1bcc1898783066e04ec0c8819d078e145408481070eb64b7c80284b503d638ec01c41eb872e194ca6e82f5273e03b49cb80f913610676005903728b2537454c8a450956566a01cc6f306261e0c01c875b25be002c0f5819c807300e401b83571f4107ae1c68110833b00cc005831f0eb614ec25a8053033a1a0c22c912d07ed06764a08b131ae206720edc191027600c419b85150212041c3ad831325be4014379878300160c7c5f3919b04ee522410782b305d6082471d806f00560f749a68ccb16660804929805b0c6241f4236841b03d6076a100c09109aa109403141eb9282494c02d8631162635c40ce805283b729445518b2b211a21d4148419d8b4a24c482441918eb60c4c96f8b0680630cdc09d8515020e1d6c18992df200a1bcc3c1803300160c7c34786890cfe06447f58b1307ee40dc1cb856b078e019c71d86cd0f1e332c63989410a764b2420d95990a92014c0ce8b072b36221c84282511172212c82480311226233446b824b12490676acd819d14262c04842859b11722a9c1628a54833b43e42cd8af8832f1d6c03a815b00fa2ee41f882cb05c5064613b82830502537422f95148277002c7d8411f8676099454541019da614346b540ad86261d6c5a44033806614340058d6a80673b4c005c0bb240602b40058313023e0404019839702be090c2ca40338202047c05d9203015a002c019875b0c920a0c13b813b0a4606442a8853f071a4c242ca816f03950646144959a827719243b8411f809e02ec945800b28aa05ec4f340f9a58e047a05dcb730d1a02b40058033017603e409d945502f6013c6af81db1ada1c6458785b315e105ee3ad912901be1abc05f413b815a002c29f81a68203002c5b980ad0176040a07cc687015a00cc3c780f9258e041c36683f10852471207cc0ad00661e3c29f850f066e02b405d8b730016040c019878f0d260c4c379875b01ea)) (q (ReplayFast.packedGroup 6 0x1ce04c803900aa4b9490182330012366c5d680110002005c0398b250b2e2c7a008c025002e07740b48011271a0dca04cc0550a1a08ca01cc955002e01543c6803900ae026458e40578e1a153c110403980aa1f541db878d00b6016402b803912aa03b408d849f1106410c1f58f4c823701543ea89550f1a03b400b9109163902ee02b805b078e02ea076c75505ca20da05dc1e10cea127ca9a4039a7f6005c02a816b0072015c02d8017004a1f541db816903ba1e343aa86732212127c37883ef044e350201cc039013304243c69107084612a4217850d0e8d025604a80170f1a1dd416281a6812b005c98c405580aa049c012405580aa052c1a293fb14d901562d88054804b0254012814b12fa25644c4847f16b1025600b88b680ab005c0a58a66803300642de80548113067c4b14025802e22f2006c59912f500260128009002e00341eb4047838e0222006c67900190096006878722a200343c3870913e62d2c012809f07d21e02012c14b22b22562006c095002e041c0068099008e009400493090dfd003604c8047004a003400b8095077600243aa9279126602ec09e81072086078ca8d80db0e6a4af205dd3a52a4604dc1aa4099812a4dd42828047012a026436183bb26ea1d5445f82d522b20faa04cc047004a003404a93750de61d5444783d901322dcc083893324f24dd41dd8ed726ce14548de83492a361a642fd8404813347b43bc809901760024abe40bb8776509c1f54099802e47b41dd8755020e1cd4a3586892a35011e01280950776005c00482a704ee52240ab80ec804b005c004804f0b3a168c575400d8012003402392c90776027c00b8099004a29cc2d189c68133027c2ce859713da053c4e240958012005c0a58a670b2e2992039c59f0b322cba023c6e900124b242c98fdd082e0ab4105843b2316146a006c985029e0ca44ac40098012011c00680090d761b0c3678755178900365ac800c80df50bc0b380fb1af1009e1f291a4801b00241a78009013e003427e80170eaa1bac5a483d90e26009c8b18d130b62566a013c34b03ba005c0b5867300de0ee48d2802705321adc1f8900527dd01be1b283ed06163a8a006c009001a011e0a58b6c801b0034013800903ba0fb41a585e1002e054471b402784ee0d72006c0170eaa05a40b3807d0772469403782ed1785002601391ed0f1200343aa80090071009e1dd802723da1e240068039008e139404c40478776009c30a8673020e1622013c679001a0eec9ba86f30eaa13c402380090ce64d8c3af8699004e0f6408f8713041e084c1518631094a0252023c00d23da1e2401cc01702d5009e361889e801b47b41dd9375002e1d5433c800d007201cc1fb87e104f209d43c4802710560a7c4a994dd023e0c5c3648589269a4d9cab54027801a47b41dd802718de011c04cc69309c60adc107810900c5011e006802723da3f643aa807307ee09d413c87e100721e241f586790b12046c18b804701ea071a023c3bb24f224cc8d8915f1dae34da013c755001a01cc1fb827504f21f8401c91ed0f120fac00b8027281a2dcc02381c8804f1d54006807307ee09d413c87e1007247b43c486790776005c098802705761c4c1f581e109ee14cc29b809912e604440da81a481330fac0f080170175009e3aa800d00e60fdc13a827904c61f8401c91ed0f120fac0f0867907761bcc00b87a701320f64013847f285a02ee0ba820103d629340c28223157101ce3248039001a47b41dd875500e61e2432188911132065c34483eb2a5e4d349b381c880e700e400b83bb0c9200348f687551132065c3448fa72a5d00e6006867923da0eec9ba8755233609dca4483fd0522055c0ad80bb190e065c344802b04c654bca1c85930366494c89e85150a1a101401c80310276260a006c67907764dd400b800d29120a440ab81d701fa56642868190801b191c33c9375077601cc3888291001a11cc07e84a10d62046c8de83eb03ca03d476b81c2801b0eec33c807305221c4c30287110c8e4dd49f7810703ae1f6c19891bd001a4e94ab543318e223b5c0f2956a80e7194c1dd8755066201cc15a84f1117d0cc63798755077621e4329809904c611d41ec833117610d5ea44815b0b010ca62c99374802f55fc00b836f06ae1dd492185a51709005e921814b002e2ac42d28356802f0ca400b435b8b3e28921abd58d2afe566a00bc04f248618ec2d185a715ba1c4400b43518ace10b200fc01f07ee054c13f827b01250c2e0a5830a869f052c4ac430b8616172a1a5c14b13590c2e1858345829629c21a1cd390b7a33fa167c70d059d0cfe7ca85bd1d850ca65b683b70a7d0c2e1e98a5e858f2ac451d83c9151d097ea93878e834b06946e084bf1f1d07f6a1581fd073109363ab86a507ce4a1c470421b8de6466c12f948881930f2418882710f362044163905b068a0d2c064824d1791060e0a583b70651052e0a7831f0436052c58781831309085e2ce85a915fd052e3c6814a8307027c10b414b8296108c18f830b013e086c2c8835a8297086c18f830b013e1f541de839b0846013c0a585a9157d052e18f809f009e074410d833f0af20c340a58182867f1d541e38a4b044d0c9e2d185a915e90c2e829894d058b13c43aa867a84370c7c3aa821b06161b84384878716b60b12185d58d0eea053c18f8afb130a) (q (ReplayFast.packedGroup 6 0x43fc111898281430efc33a803105fa5604321827304be0f2ca13809306661bcc19682090e3e02840fd955d0ba64fec58e41798542264a097c70b0a861d0206ec02723c5010e7b0817902fe38fa013c0270eea010c5c180dd25b9043e98481cc8087168c02140d58b4624da003d529000e556a041c21d22c20e62013c0d50e221c245788027141e1b543618083147a53641cd8b19115a1f44455884b23fe05244be821715a242dc7e08add00ba013a041c0d50e22009c507865f0e122bc436a870f15de2a44359826b021e0e6c58c88ab11521fbc43b881d286a183457685e9025e07e45328297007e2b44041897c821f1c4401380d504c61c44548870f15de088c15c8027141e0354361877907223fec087804f17060374575859915b9043e1ea810f1e21098e50785b7021f0ebc4be402781aa1c443848af10e1e2bbc54886c30d6609dc1318a3d044619c41fe826f004e46941cb804f145e1de492d8e030b3a169c83b810e84df0e6c1da8a6512fa4f542c588a90d5204bc57642638e221d5c1f1919b12fa027c869855517dd035638880d484c302540cf85b684bf19d41399581079618f208bc75b10f103a62c5921081cf1d1401b873e81a32d3c8cd40979722025c28682e70e6e039c07493fb20fa506c8a58a56812f2e4402d813d0aae14345c880e101d21444259851301ce097c08b848d012e1d647958cc6812f03443eb879f0b6e20cc4a48a09074e025a12fcb9101ce03a4aa64257a73a3caa12ac6510562052a122c1510b6d08ce3ab87090fad00760d4801c843b09f48ce41199c5e04647dc88a50b76437c7db4037806e1c9410e422f82960264421422789c6157210ec32b08910026004825e842f002412a403d801200f210ac00906bd084e004826e8417002449f420180124e5a0ffc00915c107d60048bcc83d7002426041e78012266a0f2c0090525062e004818a83b3002497641d7801213220e1c0090f2106d600491c8834b0024950419f80123ad20c8c0090729062600488c2830b00249924183801224ba0bbc009249505d60048b2682e700248ea41658012436a0a8c0090f1d053e0048b02829700241e141438012291a09dc009164104e6004894e826f00244b5412d8012261a093c009161103de00489b281af002457340d580122bca04bc009144100de3928097006e03541bf844881ab025c01b93050825025e00483c1006d024e00483c080bf2ef40b24037a03e0eb43ac8725006e1cbc205403781261a0402f8739006e19d445080d50042035c2b1809681af049c06a8037012603dca1388a10cea017c26c929305c2087412b911901ad049e06a8021012600dc450867508ba1a0402f878b0eb21c9439d83ed295a049c0ec82cb05fa525c164887d220644b496781030ad60baa093c0370cea017c39c869881af00243c587250e5e1cec36881f7275a050c01e810281ab1c9418e8448806f00240498bcd08ba017c3c587590e4a1cbc39d87390e2e0fac0f08f711eee3dcc22680f71e5e035c12780d5063a2194368863f1c2200dc09686990ce619bc43590cf1e223dbc2f889030c2d03567bb8f7108ba1a040148021024e0354339866f017a46d421a8db11e220a347b784b9149d035632584d9012e106410e80d4824f17fc15740f788ba1a0428540938d02017c39c94dd04c203dc04982751afd03de004805f0e7253748b3813908ba07645e6878b0eb21c94397873b0ba2049c1f581e101ed049e32982cb059a070c2f080f79ee2395c7b9409384c21a043ac831d10ca13fc2ee802b04fe0c1a02fc78b0eb21c94397873b0d0e017c1fb868101ee049c049813702b2057493e810311261b1209bc4f300be15da049c68700be049c3ac83f702be0a0c1408092824f0024343805f024e2f341fe8eb4824f1cec3c59007024e17841f68f730b7a3aba093c0090e7603dc3c59007020615e439787250eb218fc343805f07ee1a4c1a683fd0d5e0a0c140817b042a0fc49c488db2a7a0a3401584ff10ca0c241c78189137226f44da85fd137d03de3ac868700be0fdc392872f16ae07d407b8565063503de07b831c80bf017c23e84770d0213aa02fc72f0e4a017c3ac89048237061c2c140f980121652076c4e3244902862018501045d02660048f2480e701cc5da817716a101ce0b98072812b00241e2407382fa2d3202ad19b29120ed40d9803280730c8415b4031801207fa012c00915660e9c579401380260c4c3ad8b492a562ba200bc5a506b5004e3ad83131692069a008c5c1009d002600987890ce2005c4838b69212e1acc1c0950d0012232c0f3400980221c5c01280130f12005c9018009212e2da42f1809f03ba0d9424882bf1a25005e018801325ca005c2cc859715b9005e00992e5002e4ab45754031804a004c0048017000207740b482a52b3a013c12281d119ce009400992e50012005c2d1859d0a49004e01881870072004438b80170b36004c0c1839c80270094004803900221c5c01885a5002e18d433981a70b36027c37987550ee60154351839d02ae002c2c4801326010156018803900221c5c00b859b01f20e72018c017042e013a009c031002500e60508011812a00e40088789161d004601c8095161e00e402a86f30ede480c11980090eaa19c484b809900e61bc4008800107ce0e7c769869101d60c1c0308593235d) (ReplayFast.packedGroup 6 0xff434c872d0e42226c2e8856d02cd020e1c18385076a019c13b875b02f615540418647019202fca0b916100b21364158889503fd032617e863d2ace1364822406b8eb601ac2aa9427019101ae8e9804f25b2019c3c5804f019601aca13818880d709dc0359036819716a40ec898880d70e2c033878b04ee1d6c1f88bb905fa190c082825d0d32077c44d406781a203a41b2806700d6027c0a380cb01de019c86940cb8252032a077c06b028e034404f806725d603bc09480b7132903be035814701a2019c1b280e9019705447ae406b81a203a41b28067009e4744035855916f20682035c2f303360c92033c0d106ca03a48e8806b009e032c5bc8067015d032e035804f01a247441b280e903ba357a035c0d123a20d94074836f030e027c0a381ab035206cc09e810b01de05447288daf1c1e01ac0aa87cd0f9e1f143dd80cb1ec6503c7b38521124506a60a380d106ca03a40d441ab81a2051c1b280e9037206a60a88ead0b7a16e40d7407980f2130ca06419d81f23cac7b5406787061d6c2aa8066810709dc3ad88910c86020a068c0d1076a06748c9821b02a106760688277076a40dc17e818907ca05420c4c277076a40dc0d583f081a30624068886f076a0db40c4c3b5006505e60278da9033206a475091a91c09050e6c58e87057a3a62049ce591ef23e047c287bf1b71023632881f080d32ffc2de8cbe806b1c342a78a310dca00d4034918108b2189c04640698e1a153c5a48a310dca00d489a90c9283e440c823400982860774004405f809e05e407a8d08801300240e18093028601a402791d101ea017a050c01d033606b46ad4069812606740a1804f03ea47440c74045894e03e2004c00902860282004c01512de2564186805d0eb2067409686dd0742071c85386710012024c1e381eb031201144a3836501d2509c7aa895300d107ae2bc8587284225e20e3c96f12b2050c09683a10dba0054186804f131226141e982ee833b050c0ee4015802a01720a1c09f16da07d44b7805d033a1d5ca6a871112a2050c4b0419d813e04b44b78b6d131222c44b04143825a1b7441a86ed0cae19742bc8981038e25e200ac70d002902d605a8a330caa2aba074c0e9202a050c2d3888c8287050c2d181ee8287050c2ce9162828713c40c3819d03d6050c91f914d08fa05242a09147115a1f4410a8fc11c6219c43ab864307fa49ba10ac1c30c322a120ced59b051216a468941438daa29da074c2891a25015602a888b0eb6254404f831301d2228c7e3819d078e08545a48a3c81d3050c4a8858b013e03a48cf89fd17ce290210ac055111629242d692eb147d015602a81471491015602a83c725d6166c14a405580aa25440a18775148a27f436a83530fea067202ac77512a2027c0a880548407044416081bd086236220ffd42f043107e63ac82ce824313d409041f384822b6a0f4c45f281106ae013837483471ccc0f4401d83560072082c27b040503b64c580ec8197068c065408f89ea0412011c023011d07a639481e883e30944a9f41d3803645da008c1c50021071e20b86ef0f2a46020bcc1791d5e06b46c0404d867627bc2de804d19f228a208dc11b038e19c48d593088237046c027417f8e121c4494141798336547a033c06720d105de2b580f902d61274a744147804e0f94a8540b38ce602cc2c44139a0a2404209bc6f304421d0423084a8809b04dc19b82b706561bcc5ef8e910132141428a83d9009a009c463815116e904de7488337056e33ec739828f1a42251a026c5eb0099045e2c583a7047d03de2688f2a81c30bd40e940d58296175404a40c9a82e41a2054c3570e1a045a02ec97d00ba16844c440a1849225fa02ec0d500ba006c096896f0ea602844bd896112f219742359277231e25444c182710cda10742e7836680bb01742cf897a8143165c150405d8f1626142a386fb025a25bc058805d000200144a88979119e161c32e81ff1542165c306897f0c0607c410a401581421e2c054801512da16944b2401581421e2c09680f70152005406489510cea051c4b78139116204dc4ac88b518421e5c4c0919f0f56082c3428978802b051c4b78099002a03842c3857d128e09b40f98827117605e409bd0850b4a265a054c0f7025a02843c580c912a2051c4b780a901320054070857926763f8c4be80d508fa3f8ca2194bc81c308fc4c440a981ee02843c580c901521a3408e80a10f16032407b80a90e6e1a344a88273112a0bf433a864d11c203e41f6954f200a18f438180e11f6102a64a88273112a0bf41438675028e0a6c3a7857b01f202a41e585d3226102a625a8c8d1986311c1f6922f049e061c0548b8a81ef02843c580c912a2187407b8273026e47cc44a86b4826f1f4c050878b0192254430e80f70536265422a82730cea04da09cc0a10f16262209bc759219e190c1e5842d0126509a07bc0a10f1603244a89103046204b44c4809912de258411f8579267616a42068936819304b407b82870e2e25bc4b08137074205cc3358701211a22ec064821f0446440c4c141378c72209c45788bb220a42344d592b9132605dc8fc40f7828e25bc04c80f7026e25b45308944826f18e441388bb211a262207bc0f7027204dc3359538814300c49fd828712de02844a882710e2e0f44096896113121c04846866b116222e445d87f30192)))) (q (q (ReplayFast.packedGroup 6 0x17659b822e802b2b0409d8a9f022e2c8a006c12d001a16844be805d12fe13e40068065130a005438686e50a9e17540b180e712c225644bc861d0dba19742c387771306421c4a883710325019602e897f001a1dd438b86d502a202841158a2b0542260c4bc90ad078e0e940c9405d8b3600364c48081003601dc0068979010200544c4801b12fe082c02e896f00121d3400294d512c225ec4a8922b062211c43368271010a3f7c0328980801b020400a89851312006c4bf805d12de19748df88ab0b3a013ca6a895104e2315c2788983013a0032040c989003625344c4801b12fe519c040401f8eb23ec400f9280816b038c34486d30e0601c414f8067055211d41298008816316dc019819e812b0284018818500650226139825f05fa5604525808915c60fb40fd8066811700240ee8067012a3a82042c96f041604b44a38b39130901de0b4808280df0cac02540618e1e08d2024c079281a01dc44c401f8c96288c1fb401b8ce2007c38480270e221c3c0248779229a01841f3801b001201bc0bf82e724e221846cd8d6b060e14248d393150d2901be00f80270012042400f871100c201243bc801b07ce4534279806f0aee021424990431b3502167698079133901be2798049003e1de4030871100de009c004801b07ce1c3c38487570ad605740d981591da6504c28a80850162322c878808b05620612042c6b30d224d4c2da8feb010a4acc14e8184816319c405884630d2d02c6004843908ce50ec018406f8ae206cc4524061803e0124388802709e619c43ab8061024601bc063857080df0fa40278009010607742b58643030a026496c81071a11018600f802700bf042400440498092007c38880b50106046c93c89332612042487a4049803e009c38786710eae02fc2c7856b009201840ee805f0132238435180c880c3007c3889309003e1b0c38480270e221c3c05a80bf0b1e15ac05c804900de05640ae909703964e9438780270e121b0c33887570212143428a82f701622a2c08f80390c3e018402c8699000213aa058c08503da11b4650822f0d32083c495406f830e19c49388c8f045224cca708b731516134c76b90051b4601ba024c0b9017e425c2b5801f0e1e1c4401387090ce21d5c58287b92612012493c89330c622dcc34c4049817e15ac3ab8671212e007c0138b050f5a163c38788e10d86245c06986a301920ea411d871109e6072c28a8165080a4d7c65080b1009216fc6ff40c9804e1c44387804f22aa52840ee833d003902e605f856b003e009c17b8939017e15ac17b87570ce21a8c05a801f0e1e1c4401387090d861acc0ac82df029600040648211041a00ac05c927b0241032608f85e8817f02d400f870f004e1c2436186b30ce2510c05f80c7075253cc10686530bd207dc08f8629047209340a540c781ea054a05fd443229a007c35980bf2312106498f8bdc817f007c38893092196009c02e80b50e1219c493882e7229a55e4430810702a6509412681e70132340c2df92d0816b007c0138008803f19c43c2875709e602d437783d907f619c405f8009085a0c5418b82f705be031c1428b1b003d031e05a84f30eae19c41fd80bf001210b417b86ef07b201ec1d140bf89e61bbc1ec85d500ce03c418c83890bce120c1fb40b5816a19c43c293fb00122e0c04180dd00ce013c0ee818302c20d94074819f0f7a05e40ca84fb1c0902860508008816b13cc21685770192032c3ab84f30de60f6418b842d0baa19c48a5914d0a1a02d40a987570de60f6418a86710f0a41041288317085a17549bb80d100b2494c0f840b589e617543ab8671085a1bcc1ec831701961e1471d914b0a1a15d402e90ab0af20f1c9fd8251029202fc18a80d7030e0ea40df840501a2106c17b8269018e1a4c347884309a652940f280250a8e02d2063c2870baa017412881f12826210c00c81e5004a151c063859f037a16fc0f98f2081af19c40a940d1a15619c43ab822f11321a8c0a98b1b29a102d605a814f156e1b541bc40b5816a049c06b866508a502d636b837915062ae435480b481971d5c27986f3168103260ee81b32a1502fe279842d0a2a452a057cca90945028603382608107474c0578009020e020c02781dd008e170405080bf0eae1554338848f011203040a58099031d030606080fd041252d2060c4ad0cce0fda05fc3ed008d02be041804f03ba02fc05089eb007e4fec0748365015d028607c80a0817f13c44fb8067017e1c442ea80d5033e063a05fc1511bc9028679593aa81073eac8e981dd0142020c23e86470eb2013c02385c10aaa4aec06080bf031603248ff815120fa13cc44d40c98ca6002420a814a817f063c1d691e90131028615f804e810711f489484772036013c8888ba8803b028400e8d63033237b2037c06b058e167c56884db269501ae03585bb133101ae70f8f1b1b823ce466b8f58807b0774033878b009e09dc3ad806b076a0e0c041803d0d260aac48f868902ee03242eb88951c123cac07d93f8807b01ac1c1808321a6019c3c5804f04ca00f403786870ce604e42a785a90b4e080c529406f84ee1d6c12e80be807b01ac1da80670f1609dc3ad803d0d0e1a8c064889513d6153c386806e8193358409c403d870a019c3c580bf0c8e1a0c339816b027241fc2a7870d007a4b3c6e484ac817f0e14033875b0d46) (ReplayFast.packedGroup 6 0xfc2000c0830042027c002832b066a04fc000850d0de6001c282946f07b203e43ab806909ce0042003c0010d82145404f800506560cdc19a813f0a1a001c9fd870d00261c9498480231da6011c27383eb01f23fb404040078d7a4d4c914811f000e298c0058039042615443bc811a800f41f434e94dd040212b40a8867109490016000850d013e0084002801b001e1b04063801902a23b4c2bb84830ca648fc04f83a300024d8c2a8833900ee07dca068007038a0ecc9844019800a003c36085770906191c8a6809f021248fc1d1801b0eb20084000850d0de60c7c38b8b570e16004c9848fbd00460714023894103aa0bac21780bd20fa0b6c276807709d635c404c851f0f3a33ac21e88550a95003e04f800507460004379850528dd001601080010a1a027c37980f9020e141428a800f0baa00bc3ab8671024a001458d83d904a222fc18a80fd006a014c11788431a960144098828703ca4d3414f8d3d166600646cb81a5019204cc1b140358002027c07c800f0a0a00bc3ab88bf04a22c6c85580050a1a1bcc09285d50a2a008434980450d1a01240f8879d19d6343441881c514f60264099930908a214742de82f914522364429402f813e0004282800f00421434379802f0e8601a41288101008a1542017c09f0002141400785d50a2a042407c80210a1a1bcc0a887450c5a10bc341868d0c3a13840119309146244b42568091045d008e0e2804701560faa007c09f0002041c07c80210a1a1af4361802f001e2d2400993090dfe071465983eb1fda0b7416c808712862484117400f805e00040108151001e0114080400f805e054436186bd0002145404f810701f2008428686f303ae0dcc2a88491067201dc0998d0d163a147496f80232ad607140e480c506d20e0429a807f044a11a40fb800f2a52259c26587e48047027c35e86c325be01dc19c81070002318c0618085011e14ec24c8023038202740c8402f8d861af404f8001020e03e40108671008200fc00293090dfe07143bc83e703a6154406080308043027c000813d24f224cc5b9904306aa00bc01a80f900a2141428a802900420d1c73f928f0c9e363c2fb87210c6250740a8871300c100d609e904316e6027c000801b1f560d44605907d0e420542017c0012a56075a011c5dd02960e040fe40118eb619143ab83bf05ae1a64331809902e60a6c18780a3049632242e38be880071d6401b81a30d390006000936700464c240088001274a000c7e181b48047008c017815117ae020c0178001004640f401a81c5021a027c083804b02320bec021404b800240f401a84f1013e1bcc6cc8f2b062617545b180ff0a6a2e6c210899f02e900d6001938100ce3662017c70d0106027c3798001005e13c42a7810923020a2c45f82d1280a18bc3168bf1006900be04180011782027c379833516be0ce446d854f0eb6052c0849181085e024486340238046429c04193090046074c00040238002020c0119309038a4e9406c806d005d008e041809f0de61d5c00094d50e22102c011807300960c5404b806f038a02cc9a6406f80021e2c0118083013e1bcc3ab8711081601cc04b804b062a01bc05a879f0a2219c48d5851d030e051c00d81c10a62073c0388099012605d42dc8ccc80e319c43ab926700e20d0204bc083013e1c443ab804b062a1e2c03780b50de61e7c338855b01ca499c0388703005e14c41a040738106027c37986710eae00047d8814d0ab60394038919309ae1c0a011c083013e1bcc197878280030004a4f8083013e1bcc05c8ced00e60cbc19a80cb012e43b403b821700461e0c9849355038a50347d840cb817243b40a88083013e02e4676832f00e60004a4f8b491f862c7205cc13d0106027c00080b90eae19c40f18b730c661dc406d84b308ea11e41bd81150ef21c4408740b9800202e45b992750ee102e60008083013e04f48218b730c66054483e8ba5096611d423c872106f60452000c0010105025e11981248003095c000809f19da0cd406b8073012e00d60e2930901e600d204bc09f065e1bcc0e2810d261203fc08c878302a101de03b809e804b1d6c12a4001a73a037409e80d7013e410c00084f1004a1c3404b833901aa094432882b0812f027c278870d0baa1bcc046809918fa2d0404b408d811a0aca04bc1870fee06040db89f6804b04f40f1893309e2410c04f818729c2009446480970eae19c4a33871129aa46ac0f888bf0fce06dc04c8a5c812f05449b88244804b027c379832f0e0e05448848a5680034e7406e80d7013e4c2404b81cd01de00045b9811d004a051c0a880ca804b2dcc19c813d2086052c0f380b905620fac3bc827904ea026c1284001812e04f482182d316e6000458e814701f607942a3802481f716ec7c24001914e48948de800102a103be06b813d20864e749fd80ee81e3410c077cb731b8a2c7206ed39d1ced035e12b80028087010c5eb87d681a307841f5833e8087010c2db40cb9f7216ec5b98fb680e701cca5c40c1820e0bac060940d00f21eb44a5408784e6021c29384a52876082439e94b48193050c0b88e491a5a3912063c107048502fe3a28359280902e60a5893324f204f482180a186aa43dc7f789f4813b16d4158406982a22ffc034850d1839021628a884103ee0142040d52b03b501dea5f81e680cb0444117864303c1)) (q (ReplayFast.packedGroup 6 0x2c0a8815b021204049cc80111149003e0018001000e00240a3800b02a2056c00780130376005c29d89a31da5005e0099381000200240dd800f0a3a000c0038147001605440198387012a057c0c383130de60c7c3ad852b0a1a4c1401d801700f216d44d284b116ea03dc0ce8f97025638ba00bc4b3091a39dc61440138016000400380030012051c0a880950066072c009852d27be0352009c0090006051c003800b02a2000404a81cb021a005c0af8a2b001e004c02c866114ad005e001800102be03e473b81188027000c02a8001000e051c0a8809504720b0c18380eb002d003e0018001000e00240a3800b02a200cc1c3809502be0c4c379875b0cea003c18082ff00262e8c0e582e900c608dc076802901fe005c2da84a3176d005e00381511da5004e00782ff06020004a0c8003000e00240a3800b02a200cc1c3815f06261d6c0dd80b72322004c29d86b914561cc407c83390109004e0a0854d00c5003e33a800b0002001c0018009028e054404a815b06261bcc3ad8305121e417c0dd80ab001e14ac0098259045a556c1a0401382a252440a08062801f000c29d86b9064605bc650400b80060004004815b06261bcc003800b00660e1c1c1800f0b02015c38f854f00b21ebc1338675060254ca008c16f01f1003e0048003028e00040af81a68017000c004800102ae056c00880130baa002c34980170032000c980800e80331a3c34480030de6044c00080030baa24740ef838702be1bcc003875b0e8a3ec41b0833301f23d34abd94cb0e79005e05680028017000c00985d5000e002c34687370a0a3ec2005c01300164f8c00180110012004c00594dd206e41f42ea800102b60c4c379809b002e1d143578266802f000c009825a8017000c37981130006002c3798001260a1d12009c007000600240a3800102b61bcc3ad86c10e1a1c84391801302060e1c00b851b03d23ec4a6f80cc802f000c000800702060e1c3ad8fb10d0e125c28d40138e421c94386801100060024000815f01f2004c001800102be051c3ad8387002b175c58e401380060814980903700164acc2078ecd29b9004600380030012051c000815f06261d6c1c181bf031a0044386810301f2445458e4011800617542828009000600041c18007028e0c4c3ad8b490205003e27a802a80131bcc00380030eb6000402780050036009c01f942f20de174407c8e77005601d4a858e3b1921001e0008b45000e0004178813d00064a440ee815f028e00248218b7302a202945ba8c0b095e015473b82468013000c0ee8147000e054400486470ee1002609e8515173e000c0ee800102be03e2003c001027a000c2ac83130eb62d243bf81dd02be06c407840038002000c0038b4505e1001e00080031f4e1d647b4800f002200248a695791dca517407180190ade190c28681e107d60442001c00100be001c279801100121bcc00b801516aa2d141148b731266410c0f180030026187438580e68027003c00981871b4e02ec11c806a803310b483e87211815005e0038001229a0064279800f002605743ac8011001214342a9840d2886452c18a85f70c8e125439191ae802b001c00080f5229a13cc00780130022002400a86530c8e1f6c240842d003e10344528fb10e421b9c106931e802b001c3ac800f003a004400080f500be001c279856f0a2a453400c800f002605743ac8009004219ec06893a709da079c04c8023085e13ac09b874708aa1b0c806846d0a3e09ec00a85b5002d008e004800f00420344276809903ce19d4000805f000e03d42798759002219ec9d386f30f5e15bc28a80190026057402d80df01d610e4236851f062a09ec00a851905c61d1c5cc8017809a005a010c00101ea017c00384f30ade14548a68019001e004c0ae87590022002437980370d1a22643a28c690e160084275843901be11b49198f4c8043002422a94cd08da177413d814b29a10066003875900be003c009801100121bcc23e929d18de14340f1842f01ce1b0c385801d09c6089c00c80630296079c19c830301a6475a00ec05d00c9006600486f3000e0004007801300be4a74286801108fa31bc21780e70d8607e49d381e30a2a12d40ae8759030e138c11380630e8e02fca028941047a081c09a8899041e0ea404c828506fa0fcc3128acd019e2b4c15c8451068600b405381451b65001e00080f500be004400486f302da01f403d8075000e006444c851913e2007433984e509c6089c0978748803b001c00080f502da01f403d80191132146400889f1001e2c7200cc00716e6017c00880090d7a1b1c1df868d0d260064046809917ca2d740be8c7d0a1a02bc07c401986720092003c00101ea05b403a807d244a047400c800101ea05b403e807b001e004400486f3163a1c3488e854f000d006600080f502da01f400c84af1cee01d403d800f00224c148069207056a02649128c7d16922c7200cc00110be002402880f8802707740024011801e004409e800924f224cc0a88b732086028401840118012000400781510062040400888a5282613b40684011801e1434acd859b0b4a0e7494e8b84801f19c400d875705760002002c00507da001400080f51a12474c00e804e800b00140a8804f23a627dc1934007832e1d12002c00117a6001c0028001000e0e0c0584007809e474c07040058112) (q (ReplayFast.packedGroup 2 0x7440454003800e002404f93fb0009000600180070012027c00280270ce2006c3ad800100ce1a8c3bf86e50f69002600380030eb60004189800904ee019c1da8033031a00f43c5815f0152040c00a80f88013001c00180010012051c0058151012a003c00881091e9900460048003028e003c000815f000e) (ReplayFast.packedGroup 0 0xd001200040cf80030012027c027836501d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34261 : (runProg 6 (evenMask 217) (s34261,get4 s34261 0) p34261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h74 h78 h91 h96 h106 h111 h112 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s34261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R (R (R Z5089 u32 32) u91 91) u96 96),Z887,Z887⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7222,Z2658,Z2658⟩⟩,⟨⟨Z228,Z3803,Z228,Z228⟩,⟨(R u117 Z1067 117),Z5407,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z6564,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2848 117),Z7411,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4440 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1218 120),(R (R Z5638 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2128 121),Z6784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),Z7568,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z672,(R (R (R Z4832 u32 32) u78 78) u96 96),Z672,Z672⟩,⟨Z1475,Z6074,Z1475,Z1475⟩,⟨Z2356,Z6936,Z2356,Z2356⟩,⟨(R Z3260 u111 111),Z7750,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,Z5136,Z930,Z930⟩,⟨Z1788,Z6416,Z1788,Z1788⟩,⟨(R u120 Z2699 120),Z7260,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z301,Z3868,Z301,Z301⟩,⟨Z1107,(R Z5456 u91 91),Z1107,Z1107⟩,⟨Z1959,Z6634,Z1959,Z1959⟩,⟨(R u57 Z2916 57),Z7434,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4612,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1299,Z5723,Z1299,Z1299⟩,⟨(R u47 Z2196 47),Z6819,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3083,Z7618,Z3083,Z3083⟩⟩,⟨⟨(R u47 Z718 47),(R Z4875 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1507,Z6206,Z1507,Z1507⟩,⟨(R u48 (R u47 Z2407 47) 48),Z6973,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3352,(R Z7807 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5241 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6470,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z7316,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z333,(R (R (R Z3997 u32 32) u78 78) u96 96),Z333,Z333⟩,⟨Z1137,Z5533,Z1137,Z1137⟩,⟨Z2004,Z6694,Z2004,Z2004⟩,⟨(R u121 Z2937 121),Z7457,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R Z4748 u78 78),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1349,Z5836,Z1349,Z1349⟩,⟨(R Z2240 u111 111),(R Z6855 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3100,Z7673,Z3100,Z3100⟩⟩,⟨⟨Z748,Z4938,Z748,Z748⟩,⟨(R (R Z1549 u78 78) u96 96),Z6256,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u48 Z2465 48),Z7003,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3741,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z6526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R Z7369 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4220,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1177,(R (R Z5602 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2060,Z6759,Z2060,Z2060⟩,⟨(R u121 Z2973 121),Z7490,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z644,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z644,Z644⟩,⟨Z1436,Z5998,Z1436,Z1436⟩,⟨(R u47 Z2310 47),Z6907,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3180 u64 64),Z7719,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4989 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1593,Z6306,Z1593,Z1593⟩,⟨Z2584,Z7179,Z2584,Z2584⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,Z5103,Z895,Z895⟩,⟨(R Z1734 u42 42),Z6366,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2662,Z7242,Z2662,Z2662⟩⟩,⟨⟨Z251,Z3830,Z251,Z251⟩,⟨Z1087,(R Z5429 u91 91),Z1087,Z1087⟩,⟨Z1935,Z6580,Z1935,Z1935⟩,⟨(R u120 Z2894 120),Z7419,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R Z4460 u32 32) u96 96),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1235,(R (R Z5645 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z6791,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3026 121),Z7582,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z706,(R (R (R Z4837 u32 32) u78 78) u96 96),Z706,Z706⟩,⟨Z1484,Z6086,Z1484,Z1484⟩,⟨(R u48 Z2363 48),Z6940,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u120 Z3292 120),Z7759,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3601,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R (R Z5195 u32 32) u96 96),Z941,Z941⟩,⟨Z1799,Z6428,Z1799,Z1799⟩,⟨(R u120 Z2705 120),Z7273,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z306,Z3876,Z306,Z306⟩,⟨Z1114,(R Z5483 u91 91),Z1114,Z1114⟩,⟨Z1968,(R Z6652 u64 64),Z1968,Z1968⟩,⟨(R u57 Z2922 57),Z7439,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4683,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1316,Z5731,Z1316,Z1316⟩,⟨(R u47 Z2207 47),(R Z6828 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3087,Z7639,Z3087,Z3087⟩⟩,⟨⟨(R u47 Z723 47),(R Z4892 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1517,Z6218,Z1517,Z1517⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6982,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3359,Z7819,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3674,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R (R Z5246 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6486,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z7338,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4028 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1156,Z5563,Z1156,Z1156⟩,⟨Z2016,(R Z6710 u64 64),Z2016,Z2016⟩,⟨(R u121 Z2941 121),Z7468,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,(R Z4756 u78 78),Z599,Z599⟩,⟨Z1365,Z5962,Z1365,Z1365⟩,⟨(R u48 Z2259 48),Z6870,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,(R Z7681 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R Z755 u111 111),Z4951,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1564,Z6270,Z1564,Z1564⟩,⟨(R (R u48 Z2480 48) u64 64),Z7018,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3776,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1023,(R (R Z5346 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1871,(R Z6532 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2820 53),Z7388,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4328 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1181,(R (R Z5607 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u120 Z2072 120),Z6767,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2977 121),Z7510,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4808 u78 78) u91 91),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1444 u91 91),Z6014,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2328,Z6912,Z2328,Z2328⟩,⟨Z3197,Z7728,Z3197,Z3197⟩⟩,⟨⟨Z833,Z5011,Z833,Z833⟩,⟨(R (R Z1600 u91 91) u96 96),Z6316,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2608 u118 118),Z7191,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,(R (R Z5119 u32 32) u96 96),Z905,Z905⟩,⟨(R u106 Z1746 106),Z6386,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2669,Z7248,Z2669,Z2669⟩⟩,⟨⟨Z270,Z3841,Z270,Z270⟩,⟨Z1097,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1097,Z1097⟩,⟨Z1946,(R Z6598 u64 64),Z1946,Z1946⟩,⟨(R u120 Z2904 120),Z7424,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z514,(R (R Z4468 u32 32) u96 96),Z514,Z514⟩,⟨(R u57 Z1248 57),(R (R Z5652 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6802,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z3037 121),Z7588,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z710,(R Z4846 u78 78),Z710,Z710⟩,⟨Z1495,(R Z6100 u64 64),Z1495,Z1495⟩,⟨(R u106 Z2380 106),(R Z6945 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z956,(R Z5217 u91 91),Z956,Z956⟩,⟨Z1808,Z6442,Z1808,Z1808⟩,⟨Z2716,Z7295,Z2716,Z2716⟩⟩,⟨⟨Z321,Z3880,Z321,Z321⟩,⟨(R Z1125 u118 118),(R (R Z5510 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1975 u118 118),Z6660,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2929 57),Z7447,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4725,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u74 Z1322 74),Z5794,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2224,Z6835,Z2224,Z2224⟩,⟨Z3092,Z7646,Z3092,Z3092⟩⟩,⟨⟨Z733,(R Z4902 u78 78),Z733,Z733⟩,⟨(R Z1522 u32 32),(R Z6232 u64 64),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u47 Z2417 47),Z6992,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3376,Z7833,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3691,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z990 4),Z5265,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6498,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7352 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4072 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1161,(R (R Z5589 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2026,Z6719,Z2026,Z2026⟩,⟨(R u121 Z2945 121),Z7477,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z615,(R (R (R Z4771 u32 32) u78 78) u96 96),Z615,Z615⟩,⟨Z1397,Z5972,Z1397,Z1397⟩,⟨Z2278,Z6876,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7691,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u48 Z762 48),Z4976,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1568,Z6280,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3784,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),(R (R Z5351 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),Z6544,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7397 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4369 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R (R Z5622 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6773,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2981 121),Z7522,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z655,(R Z4814 u78 78),Z655,Z655⟩,⟨Z1450,Z6034,Z1450,Z1450⟩,⟨(R Z2344 u111 111),Z6917,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3207,Z7735,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z849 65),Z5030,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6328,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2623,Z7195,Z2623,Z2623⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u66 66),(R (R Z5125 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R Z1761 u66 66),Z6406,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2692 u56 56),Z7253,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3860,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1102,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1102,Z1102⟩,⟨Z1952,Z6614,Z1952,Z1952⟩,⟨(R u120 (R Z2908 u118 118) 120),Z7429,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨Z526,Z4544,Z526,Z526⟩,⟨(R u121 Z1279 121),Z5686,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6809,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3072,(R Z7596 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u47 Z714 47),(R Z4856 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1499,Z6182,Z1499,Z1499⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6965,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3337,Z7799,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z5235 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1816,Z6454,Z1816,Z1816⟩,⟨(R u53 Z2726 53),Z7301,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,⟨Z1129,(R (R Z5516 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1984,Z6674,Z1984,Z1984⟩,⟨(R u121 Z2933 121),(R Z7452 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4742 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u74 Z1331 74),Z5823,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2236 u111 111),Z6843,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3096,Z7654,Z3096,Z3096⟩⟩,⟨⟨Z739,Z4921,Z739,Z739⟩,⟨Z1535,Z6242,Z1535,Z1535⟩,⟨(R u48 (R u47 Z2458 47) 48),Z6997,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,⟨Z3385,(R Z7845 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3733,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),Z5305,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6512,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),Z7358,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4179,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1169,(R (R Z5596 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2030,Z6726,Z2030,Z2030⟩,⟨(R u57 Z2950 57),(R Z7482 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z638,(R (R (R Z4786 u32 32) u78 78) u96 96),Z638,Z638⟩,⟨Z1418,Z5986,Z1418,Z1418⟩,⟨Z2295,Z6901,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7699,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4983 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1572,Z6294,Z1572,Z1572⟩,⟨Z2560,Z7173,Z2560,Z2560⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3792,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),Z5395,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),Z6552,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),Z7402,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4411,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1209,(R (R Z5627 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u121 Z2121 121),Z6779,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),Z7541,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z662,(R (R (R Z4826 u32 32) u78 78) u96 96),Z662,Z662⟩,⟨Z1471,Z6050,Z1471,Z1471⟩,⟨Z2348,(R Z6931 u64 64),Z2348,Z2348⟩,⟨Z3244,Z7744,Z3244,Z3244⟩⟩,⟨⟨Z864,Z5042,Z864,Z864⟩,⟨(R u1 Z1674 1),Z6336,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,(R Z7201 u64 64),Z2646,Z2646⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,(R Z5090 u91 91),Z888,Z888⟩,⟨(R u65 Z1703 65),Z6354,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z7226 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z248,Z3806,Z248,Z248⟩,⟨(R u117 Z1069 117),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),(R Z6566 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2890 120),Z7412,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4449 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1221 120),(R (R Z5641 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6787,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z3013 57),Z7576,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z675 u10 10),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1476,Z6078,Z1476,Z1476⟩,⟨Z2357,Z6937,Z2357,Z2357⟩,⟨(R Z3261 u111 111),Z7754,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z5157,Z935,Z935⟩,⟨Z1789,Z6418,Z1789,Z1789⟩,⟨Z2700,Z7261,Z2700,Z2700⟩⟩,⟨⟨Z302,Z3873,Z302,Z302⟩,⟨Z1108,(R Z5461 u91 91),Z1108,Z1108⟩,⟨Z1961,Z6638,Z1961,Z1961⟩,⟨(R u57 Z2917 57),Z7435,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4620,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1310,Z5724,Z1310,Z1310⟩,⟨Z2198,Z6823,Z2198,Z2198⟩,⟨Z3084,Z7619,Z3084,Z3084⟩⟩,⟨⟨(R u47 Z720 47),(R Z4877 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1508,Z6210,Z1508,Z1508⟩,⟨(R u48 (R u47 Z2408 47) 48),Z6976,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3353,Z7810,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5242 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6474,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z7323,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,(R (R (R Z3999 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1146,Z5534,Z1146,Z1146⟩,⟨Z2007,Z6696,Z2007,Z2007⟩,⟨(R u121 Z2938 121),(R Z7460 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4749 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1358,Z5837,Z1358,Z1358⟩,⟨(R Z2241 u111 111),Z6859,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3101,Z7674,Z3101,Z3101⟩⟩,⟨⟨Z752,(R (R Z4939 u32 32) u96 96),Z752,Z752⟩,⟨(R (R Z1550 u78 78) u96 96),Z6258,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u48 Z2467 48),Z7004,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3756,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5341 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R Z6529 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),Z7373,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4264 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1178,(R (R Z5603 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u120 Z2062 120),Z6760,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2974 121),Z7501,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z645,(R (R Z4801 u78 78) u91 91),Z645,Z645⟩,⟨(R (R Z1441 u91 91) u96 96),Z6002,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2313,Z6908,Z2313,Z2313⟩,⟨(R Z3181 u64 64),(R Z7722 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4990 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1594,Z6310,Z1594,Z1594⟩,⟨Z2601,Z7184,Z2601,Z2601⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R Z5115 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1736 u42 42),Z6374,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,Z7243,Z2665,Z2665⟩⟩,⟨⟨Z254,Z3833,Z254,Z254⟩,⟨Z1088,(R Z5430 u91 91),Z1088,Z1088⟩,⟨Z1937,Z6586,Z1937,Z1937⟩,⟨(R u120 Z2895 120),Z7421,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R Z4464 u32 32) u96 96),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z5646 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2174 106),(R Z6792 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3027 121),Z7584,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z707,(R Z4841 u78 78),Z707,Z707⟩,⟨Z1485,Z6088,Z1485,Z1485⟩,⟨(R u48 Z2364 48),Z6941,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u120 Z3295 120),(R Z7762 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3602,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z942,Z5202,Z942,Z942⟩,⟨Z1802,Z6430,Z1802,Z1802⟩,⟨Z2706,Z7279,Z2706,Z2706⟩⟩,⟨⟨Z315,Z3877,Z315,Z315⟩,⟨Z1116,(R Z5487 u91 91),Z1116,Z1116⟩,⟨(R Z1971 u118 118),Z6654,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2926 57),Z7440,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4699,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u74 Z1317 74),Z5751,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2217,Z6829,Z2217,Z2217⟩,⟨Z3088,Z7641,Z3088,Z3088⟩⟩,⟨⟨(R u47 Z724 47),(R Z4893 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1518,Z6220,Z1518,Z1518⟩,⟨(R u47 Z2412 47),Z6983,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3372,(R Z7822 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z986 4),Z5255,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z6490 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z7339,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4032 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1157,Z5564,Z1157,Z1157⟩,⟨Z2022,(R Z6712 u64 64),Z2022,Z2022⟩,⟨(R u121 Z2942 121),Z7470,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z602,(R Z4763 u78 78),Z602,Z602⟩,⟨Z1367,Z5966,Z1367,Z1367⟩,⟨(R Z2266 u42 42),Z6872,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3105,(R Z7684 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4953 u32 32) u91 91) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1565,Z6272,Z1565,Z1565⟩,⟨Z2507,(R Z7021 u64 64),Z2507,Z2507⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3778,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R (R Z5347 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),Z6534,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R Z7391 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4340 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1182,(R (R Z5617 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2078 u112 112),Z6768,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7511 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4811 u78 78) u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6016,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2330,Z6913,Z2330,Z2330⟩,⟨Z3200,(R Z7729 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z840 65),Z5021,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6318,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2610,Z7192,Z2610,Z2610⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3581,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,(R (R Z5121 u32 32) u96 96),Z908,Z908⟩,⟨(R u106 Z1749 106),Z6394,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2670,Z7250,Z2670,Z2670⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3854,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1098,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1098,Z1098⟩,⟨Z1948,Z6602,Z1948,Z1948⟩,⟨(R u120 Z2905 120),Z7425,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z515,Z4501,Z515,Z515⟩,⟨(R u121 Z1268 121),Z5672,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6805 u64 64),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z3039 121),Z7591,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z711,(R Z4848 u78 78),Z711,Z711⟩,⟨Z1496,Z6170,Z1496,Z1496⟩,⟨(R u106 Z2391 106),(R Z6958 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3323,Z7787,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨(R Z964 u91 91),(R (R Z5222 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1813,(R Z6446 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z7296,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z322,Z3881,Z322,Z322⟩,⟨(R Z1126 u118 118),(R (R Z5512 u32 32) u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1976 u118 118),Z6666,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2930 121),Z7448,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4727,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,Z5795,Z1325,Z1325⟩,⟨Z2225,(R Z6838 u64 64),Z2225,Z2225⟩,⟨Z3093,Z7647,Z3093,Z3093⟩⟩,⟨⟨Z734,(R Z4903 u78 78),Z734,Z734⟩,⟨(R Z1526 u32 32),Z6234,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u47 Z2420 47),Z6993,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3380,Z7835,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z999 68),Z5267,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6502,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7353,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4080,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1163,(R (R Z5590 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z2027 u111 111),Z6721,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2946,(R Z7478 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z619,(R Z4779 u78 78),Z619,Z619⟩,⟨Z1398,Z5974,Z1398,Z1398⟩,⟨(R u106 Z2282 106),(R Z6877 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7692,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z4979 u32 32) u96 96),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1569,Z6286,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3786,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),Z5382,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),Z6546,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7399,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4371 u32 32) u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1205 u56 56),(R (R Z5623 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6774,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7526,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z656,(R Z4815 u78 78),Z656,Z656⟩,⟨Z1453,Z6038,Z1453,Z1453⟩,⟨(R Z2345 u111 111),Z6923,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3209 u118 118),Z7736,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u65 Z851 65),Z5033,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z6330,Z1659,Z1659⟩,⟨Z2634,Z7197,Z2634,Z2634⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u66 66),(R (R Z5126 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1765,Z6410,Z1765,Z1765⟩,⟨(R u120 Z2693 120),(R Z7256 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3861,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1103,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1103,Z1103⟩,⟨Z1954,(R Z6626 u64 64),Z1954,Z1954⟩,⟨(R u120 (R Z2909 u118 118) 120),Z7430,(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨Z532,Z4552,Z532,Z532⟩,⟨(R u121 Z1280 121),Z5699,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2183 106),Z6813,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3073 u64 64),Z7599,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4858 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1500,Z6186,Z1500,Z1500⟩,⟨(R u48 (R u47 Z2404 47) 48),Z6966,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3339,(R Z7802 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3639,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z5236 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1817,Z6458,Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z7302,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z329,Z3886,Z329,Z329⟩,⟨Z1134,(R (R Z5518 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u47 Z1986 47),Z6682,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2934 121),Z7453,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4743 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1336,Z5825,Z1336,Z1336⟩,⟨(R Z2237 u111 111),Z6844,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3097,Z7655,Z3097,Z3097⟩⟩,⟨⟨Z742,(R (R Z4924 u32 32) u96 96),Z742,Z742⟩,⟨Z1544,Z6246,Z1544,Z1544⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z7000 u64 64),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3737,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R Z5313 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6514,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),(R Z7361 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4188,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1172,(R (R Z5597 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u48 Z2032 48),(R Z6730 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2951 57),Z7484,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z639,(R Z4787 u78 78),Z639,Z639⟩,⟨(R Z1419 u32 32),Z5990,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2299 47),Z6902,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7700,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4985 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1573,Z6298,Z1573,Z1573⟩,⟨Z2576,Z7175,Z2576,Z2576⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3794,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),Z5396,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),Z6554,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),Z7403,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4424 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1211,(R (R Z5629 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u121 Z2123 121),Z6781,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),Z7553,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z666,(R (R (R Z4827 u32 32) u78 78) u96 96),Z666,Z666⟩,⟨Z1472,Z6054,Z1472,Z1472⟩,⟨(R u48 Z2350 48),Z6933,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3246,Z7746,Z3246,Z3246⟩⟩,⟨⟨Z873,Z5045,Z873,Z873⟩,⟨(R u65 Z1689 65),Z6342,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z7203,Z2647,Z2647⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z890,(R Z5094 u91 91),Z890,Z890⟩,⟨Z1706,Z6358,Z1706,Z1706⟩,⟨Z2660,Z7238,Z2660,Z2660⟩⟩,⟨⟨Z249,Z3809,Z249,Z249⟩,⟨Z1070,(R Z5422 u91 91),Z1070,Z1070⟩,⟨Z1919,(R Z6568 u64 64),Z1919,Z1919⟩,⟨(R u120 Z2891 120),Z7414,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z4452 u32 32) u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u120 Z1224 120),(R (R Z5642 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6788,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u57 Z3014 57),(R Z7577 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z676,(R (R (R Z4835 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨Z1479,Z6080,Z1479,Z1479⟩,⟨Z2358,Z6938,Z2358,Z2358⟩,⟨(R Z3263 u111 111),Z7755,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,Z5164,Z938,Z938⟩,⟨Z1793,Z6422,Z1793,Z1793⟩,⟨Z2701,(R Z7264 u64 64),Z2701,Z2701⟩⟩,⟨⟨Z303,Z3874,Z303,Z303⟩,⟨Z1110,(R Z5463 u91 91),Z1110,Z1110⟩,⟨Z1963,Z6646,Z1963,Z1963⟩,⟨(R u57 Z2918 57),Z7436,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4637,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1311 u10 10),Z5729,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u47 Z2202 47),Z6824,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3085,(R Z7622 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u47 Z721 47),(R Z4881 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1509,Z6212,Z1509,Z1509⟩,⟨(R u48 (R u47 Z2409 47) 48),Z6977,(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3355,(R Z7811 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3649,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z980 4),(R (R Z5244 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6478,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z7327,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1151,Z5541,Z1151,Z1151⟩,⟨Z2010,(R Z6698 u64 64),Z2010,Z2010⟩,⟨(R u121 Z2939 121),Z7464,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4753 u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1363,Z5903,Z1363,Z1363⟩,⟨Z2242,(R Z6862 u64 64),Z2242,Z2242⟩,⟨Z3102,(R Z7677 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R Z753 u111 111),Z4943,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6262,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u48 Z2469 48),(R Z7008 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3425⟩⟩,⟨⟨⟨Z175,Z3762,Z175,Z175⟩,⟨(R u68 Z1016 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R Z6530 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),Z7379,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4309,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1179,(R (R Z5605 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u120 Z2066 120),(R Z6763 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7507,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4802 u78 78) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6006,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2320,Z6909,Z2320,Z2320⟩,⟨(R Z3182 u64 64),Z7723,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z811,Z5003,Z811,Z811⟩,⟨Z1595,Z6312,Z1595,Z1595⟩,⟨Z2602,(R Z7187 u64 64),Z2602,Z2602⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R (R Z5116 u32 32) u96 96),Z899,Z899⟩,⟨(R Z1738 u42 42),Z6378,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2666,Z7244,Z2666,Z2666⟩⟩,⟨⟨Z257,Z3835,Z257,Z257⟩,⟨Z1090,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1090,Z1090⟩,⟨Z1939,Z6588,Z1939,Z1939⟩,⟨(R u120 Z2902 120),(R Z7422 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z493,(R (R Z4465 u32 32) u96 96),Z493,Z493⟩,⟨(R u57 Z1242 57),(R (R Z5650 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6798,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u121 Z3028 121),Z7586,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z708,(R Z4843 u78 78),Z708,Z708⟩,⟨Z1487,Z6094,Z1487,Z1487⟩,⟨Z2368,Z6942,Z2368,Z2368⟩,⟨(R u120 Z3301 120),(R Z7765 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3609,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,(R (R (R Z5209 u32 32) u91 91) u96 96),Z944,Z944⟩,⟨Z1803,Z6434,Z1803,Z1803⟩,⟨(R u120 Z2709 120),(R Z7282 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z316,Z3878,Z316,Z316⟩,⟨Z1119,(R Z5500 u91 91),Z1119,Z1119⟩,⟨(R Z1973 u118 118),Z6656,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2927 57),(R Z7443 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4704,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1319,Z5790,Z1319,Z1319⟩,⟨Z2219,Z6833,Z2219,Z2219⟩,⟨Z3089,(R Z7642 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u47 Z725 47),(R Z4895 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1519,Z6226,Z1519,Z1519⟩,⟨(R u47 Z2413 47),Z6988,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3373,(R Z7826 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z5260,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z6492 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z7343,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4037 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1158,Z5565,Z1158,Z1158⟩,⟨(R Z2024 u111 111),Z6716,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2943 121),Z7474,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z603,(R Z4765 u78 78),Z603,Z603⟩,⟨Z1394,Z5968,Z1394,Z1394⟩,⟨(R u106 Z2270 106),(R Z6873 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7688,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4960 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1566,Z6274,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7022,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3780,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),(R (R Z5349 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),Z6538,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),Z7393,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z384,(R Z4359 u91 91),Z384,Z384⟩,⟨Z1183,(R (R Z5619 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2083,Z6769,Z2083,Z2083⟩,⟨(R u121 Z2979 121),Z7518,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4812 u78 78) u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1446 u96 96),Z6022,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2339,Z6915,Z2339,Z2339⟩,⟨(R Z3205 u118 118),Z7733,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u65 Z843 65),Z5026,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6322,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2611 u118 118),Z7193,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z911 u66 66),(R (R Z5122 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u106 Z1752 106),(R Z6398 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2674,Z7251,Z2674,Z2674⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3858,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1100,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1100,Z1100⟩,⟨Z1949,Z6606,Z1949,Z1949⟩,⟨(R u120 (R Z2906 u118 118) 120),Z7426,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨Z517,Z4520,Z517,Z517⟩,⟨(R u121 Z1270 121),Z5681,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6807,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R Z3050 u91 91),Z7592,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4851 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1497,Z6174,Z1497,Z1497⟩,⟨(R (R Z2398 u78 78) u112 112),Z6960,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3327,(R Z7790 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3632,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z5227,Z966,Z966⟩,⟨Z1814,(R Z6448 u64 64),Z1814,Z1814⟩,⟨(R u53 Z2722 53),Z7297,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z323,Z3882,Z323,Z323⟩,⟨(R Z1127 u118 118),(R (R Z5513 u32 32) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,(R Z6670 u64 64),Z1977,Z1977⟩,⟨(R u121 Z2931 121),Z7449,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z4733 u78 78),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u74 Z1326 74),Z5802,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2230,Z6839,Z2230,Z2230⟩,⟨Z3094,Z7648,Z3094,Z3094⟩⟩,⟨⟨Z736,Z4904,Z736,Z736⟩,⟨Z1531,Z6236,Z1531,Z1531⟩,⟨(R u48 (R u47 Z2455 47) 48),Z6995,(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,⟨Z3382,(R Z7836 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),Z5286,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6506,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u117 Z2752 117) u118 118),Z7356,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4140 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1164,(R (R Z5593 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z2028 u111 111),Z6722,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2947 57),Z7479,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R Z4781 u78 78),Z620,Z620⟩,⟨Z1404,Z5978,Z1404,Z1404⟩,⟨(R u106 Z2284 106),(R Z6880 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7693,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z4980 u32 32) u96 96),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1570,(R Z6290 u64 64),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7033 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3787,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),Z5389,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),Z6548,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7400,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4372 u32 32) u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5624 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6775,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2999,(R Z7530 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z660,(R Z4818 u78 78),Z660,Z660⟩,⟨Z1469,Z6042,Z1469,Z1469⟩,⟨Z2346,Z6927,Z2346,Z2346⟩,⟨Z3211,Z7737,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z6332,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z7198,Z2635,Z2635⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u66 66),Z5130,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1782,Z6412,Z1782,Z1782⟩,⟨(R u120 Z2697 120),Z7257,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z281,Z3862,Z281,Z281⟩,⟨Z1104,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1104,Z1104⟩,⟨Z1955,(R Z6628 u64 64),Z1955,Z1955⟩,⟨(R u120 (R Z2911 u118 118) 120),Z7432,(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R Z540 u91 91),Z4600,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1282 u91 91),Z5717,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,Z6814,Z2189,Z2189⟩,⟨(R Z3074 u64 64),Z7600,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z716,(R Z4868 u78 78),Z716,Z716⟩,⟨Z1505,Z6190,Z1505,Z1505⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z6970 u64 64),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3341,Z7803,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R (R Z5238 u32 32) u96 96),Z970,Z970⟩,⟨Z1818,Z6462,Z1818,Z1818⟩,⟨(R u53 Z2731 53),Z7303,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z330,(R (R Z3992 u78 78) u91 91),Z330,Z330⟩,⟨Z1135,(R (R Z5519 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1990,(R Z6686 u64 64),Z1990,Z1990⟩,⟨(R u121 Z2935 121),Z7455,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z4745 u78 78),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1346,Z5826,Z1346,Z1346⟩,⟨(R Z2238 u111 111),(R Z6847 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3098,(R Z7659 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z743,Z4931,Z743,Z743⟩,⟨(R (R Z1547 u78 78) u96 96),Z6250,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u48 (R u47 Z2461 47) 48),Z7001,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3738,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6518,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z7365,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4196 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1175,(R (R Z5599 u32 32) u96 96),Z1175,Z1175⟩,⟨(R Z2053 u56 56),Z6751,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2953 57),(R Z7485 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z640,(R Z4793 u78 78),Z640,Z640⟩,⟨(R Z1420 u32 32),Z5992,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2306 47),Z6904,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3158,(R Z7704 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4986 u32 32) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1577 u32 32),Z6302,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2581,Z7177,Z2581,Z2581⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3799,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),Z5403,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z6556,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2846 117),Z7407,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4428 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R (R Z5630 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),Z6782,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),Z7562,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z667,(R (R (R Z4829 u32 32) u78 78) u96 96),Z667,Z667⟩,⟨Z1473,Z6058,Z1473,Z1473⟩,⟨(R u48 Z2351 48),Z6934,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3258 u111 111),(R Z7747 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z882,(R (R Z5060 u32 32) u96 96),Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z6346 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z7217,Z2648,Z2648⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z892,(R (R Z5102 u32 32) u96 96),Z892,Z892⟩,⟨Z1712,Z6362,Z1712,Z1712⟩,⟨Z2661,Z7239,Z2661,Z2661⟩⟩,⟨⟨Z250,Z3823,Z250,Z250⟩,⟨Z1076,(R Z5423 u91 91),Z1076,Z1076⟩,⟨Z1924,Z6578,Z1924,Z1924⟩,⟨(R u120 Z2893 120),Z7418,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z4459 u32 32) u96 96),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R Z1229 u96 96),(R (R Z5644 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6789,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z3015 57),Z7578,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z705,(R (R (R Z4836 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨Z1481,Z6082,Z1481,Z1481⟩,⟨(R u48 Z2362 48),Z6939,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3291,(R Z7758 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z5171,Z940,Z940⟩,⟨Z1796,Z6426,Z1796,Z1796⟩,⟨(R u120 Z2703 120),Z7272,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z304,Z3875,Z304,Z304⟩,⟨Z1113,(R Z5482 u91 91),Z1113,Z1113⟩,⟨Z1965,(R Z6650 u64 64),Z1965,Z1965⟩,⟨(R u57 Z2920 57),Z7438,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4676,Z546,Z546⟩,⟨Z1315,Z5730,Z1315,Z1315⟩,⟨Z2204,Z6825,Z2204,Z2204⟩,⟨Z3086,(R Z7629 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z722,(R Z4882 u78 78),Z722,Z722⟩,⟨Z1510,Z6214,Z1510,Z1510⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z6981 u64 64),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3357,(R Z7814 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R (R Z5245 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6480,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z7328,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4016 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1155,Z5558,Z1155,Z1155⟩,⟨Z2013,(R Z6700 u64 64),Z2013,Z2013⟩,⟨(R u121 Z2940 121),(R Z7467 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1364,Z5954,Z1364,Z1364⟩,⟨(R u48 Z2248 48),Z6865,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,Z7678,Z3103,Z3103⟩⟩,⟨⟨(R Z754 u111 111),Z4944,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1553,Z6266,Z1553,Z1553⟩,⟨(R u48 Z2472 48),(R Z7015 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3763,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1018,(R (R Z5344 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1865,(R Z6531 u64 64),Z1865,Z1865⟩,⟨(R u53 Z2819 53),Z7384,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1180,(R (R Z5606 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u120 Z2068 120),Z6764,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2976 121),Z7508,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4805 u78 78) u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6010,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2326,Z6910,Z2326,Z2326⟩,⟨Z3183,(R Z7726 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z814 1),Z5004,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,Z6314,Z1599,Z1599⟩,⟨(R Z2607 u118 118),Z7189,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z901,(R (R Z5118 u32 32) u96 96),Z901,Z901⟩,⟨(R u106 Z1743 106),Z6382,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2668,(R Z7247 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z264,Z3837,Z264,Z264⟩,⟨Z1093,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1093,Z1093⟩,⟨Z1942,Z6594,Z1942,Z1942⟩,⟨(R u120 Z2903 120),Z7423,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z512,(R (R Z4467 u32 32) u96 96),Z512,Z512⟩,⟨(R u57 Z1244 57),(R (R Z5651 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2176 106),Z6801,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3036 121),(R Z7587 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4844 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1490,(R Z6098 u64 64),Z1490,Z1490⟩,⟨(R u106 Z2379 106),Z6944,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7776,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3611,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,(R Z5214 u91 91),Z947,Z947⟩,⟨Z1805,Z6436,Z1805,Z1805⟩,⟨(R u120 Z2710 120),(R Z7289 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z317,Z3879,Z317,Z317⟩,⟨(R Z1124 u118 118),(R (R Z5509 u32 32) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1974 u118 118),Z6658,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2928 57),Z7444,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4708,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u74 Z1320 74),Z5793,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2223,Z6834,Z2223,Z2223⟩,⟨Z3091,Z7643,Z3091,Z3091⟩⟩,⟨⟨Z732,(R Z4896 u78 78),Z732,Z732⟩,⟨Z1520,(R Z6230 u64 64),Z1520,Z1520⟩,⟨(R u47 Z2415 47),(R Z6991 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3375,(R Z7829 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3690,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z989 4),Z5263,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z6494,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),Z7349,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4040 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1160,Z5574,Z1160,Z1160⟩,⟨(R Z2025 u111 111),Z6718,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2944 121),Z7475,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z609,(R Z4766 u78 78),Z609,Z609⟩,⟨Z1396,Z5970,Z1396,Z1396⟩,⟨(R u106 Z2271 106),Z6874,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7689,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,(R (R Z4966 u32 32) u96 96),Z758,Z758⟩,⟨Z1567,Z6278,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7023,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3782,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1036 53),(R (R Z5350 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1881 53),Z6542,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7394 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z387,(R Z4368 u91 91),Z387,Z387⟩,⟨Z1185,(R (R Z5620 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u57 Z2095 57),Z6770,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7520,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z654,(R (R (R Z4813 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1447,(R Z6026 u64 64),Z1447,Z1447⟩,⟨(R Z2342 u111 111),(R Z6916 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3206 u118 118),Z7734,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u65 Z845 65),Z5028,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1603 u96 96),Z6326,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,Z7194,Z2613,Z2613⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3583,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u66 66),(R (R Z5124 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u106 Z1755 106),Z6402,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2691 u56 56),Z7252,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z277 u66 66),Z3859,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1101,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1101,Z1101⟩,⟨Z1951,Z6610,Z1951,Z1951⟩,⟨(R u120 (R Z2907 u118 118) 120),Z7428,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨Z518,Z4543,Z518,Z518⟩,⟨(R u121 Z1271 121),Z5685,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6808,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3052,Z7593,Z3052,Z3052⟩⟩,⟨⟨Z713,(R Z4854 u78 78),Z713,Z713⟩,⟨Z1498,Z6178,Z1498,Z1498⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6961,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3331,(R Z7793 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z967 u91 91),Z5234,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,Z6450,Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z7298,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z327,Z3883,Z327,Z327⟩,⟨(R Z1128 u118 118),(R (R Z5515 u32 32) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u47 Z1982 47),(R Z6672 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2932 121),Z7451,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u74 Z1328 74),Z5816,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2235,Z6842,Z2235,Z2235⟩,⟨Z3095,(R Z7651 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z737,(R (R Z4908 u32 32) u96 96),Z737,Z737⟩,⟨Z1533,Z6238,Z1533,Z1533⟩,⟨(R u48 (R u47 Z2456 47) 48),Z6996,(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩,⟨Z3384,(R Z7839 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3732,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),Z5291,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6510,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),Z7357,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4177,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1165,(R (R Z5595 u32 32) u96 96),Z1165,Z1165⟩,⟨(R Z2029 u111 111),Z6725,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2948 57),Z7481,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z637,(R (R Z4784 u78 78) u91 91),Z637,Z637⟩,⟨(R Z1415 u32 32),Z5982,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2293 u112 112),(R Z6883 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7696 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4982 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1571,(R Z6292 u64 64),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3789,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1058 117),Z5394,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),Z6550,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),Z7401,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4380,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5626 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6778 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3000 57),Z7540,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z661,(R Z4820 u78 78),Z661,Z661⟩,⟨Z1470,Z6046,Z1470,Z1470⟩,⟨(R Z2347 u111 111),Z6928,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3233 u64 64),Z7739,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,Z5035,Z859,Z859⟩,⟨(R u1 Z1668 1),Z6334,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2639,Z7200,Z2639,Z2639⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5135,Z917,Z917⟩,⟨Z1787,Z6414,Z1787,Z1787⟩,⟨(R u120 Z2698 120),Z7259,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨Z1105,(R Z5455 u91 91),Z1105,Z1105⟩,⟨Z1957,Z6630,Z1957,Z1957⟩,⟨(R u57 Z2914 57),(R Z7433 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z541,Z4604,Z541,Z541⟩,⟨Z1288,Z5722,Z1288,Z1288⟩,⟨(R u47 Z2194 47),(R Z6817 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z3075 u64 64),(R Z7604 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z717,(R Z4873 u78 78),Z717,Z717⟩,⟨Z1506,Z6194,Z1506,Z1506⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6972,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3351,Z7806,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5239 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6466,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z7306 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z332,(R Z3996 u78 78),Z332,Z332⟩,⟨Z1136,(R (R Z5520 u32 32) u96 96),Z1136,Z1136⟩,⟨(R u47 Z1995 47),(R Z6688 u64 64),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2936 121),Z7456,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z4746 u78 78),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1347,Z5830,Z1347,Z1347⟩,⟨Z2239,Z6852,Z2239,Z2239⟩,⟨Z3099,Z7663,Z3099,Z3099⟩⟩,⟨⟨Z745,Z4935,Z745,Z745⟩,⟨(R Z1548 u96 96),Z6254,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z7002,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3739,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6520,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z7366,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4204 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1176,(R (R Z5600 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u120 Z2059 120),Z6755,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2955 57),(R Z7488 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z641,(R (R Z4799 u78 78) u91 91),Z641,Z641⟩,⟨Z1435,Z5994,Z1435,Z1435⟩,⟨(R u47 Z2308 47),Z6906,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R Z3179 u64 64),Z7718,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4988 u32 32) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1579,Z6304,Z1579,Z1579⟩,⟨Z2582,Z7178,Z2582,Z2582⟩,Z3491⟩⟩,⟨⟨⟨Z225,Z3801,Z225,Z225⟩,⟨(R u117 Z1065 117),Z5405,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),Z6562,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),(R Z7410 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4436 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1215 120),(R (R Z5631 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2126 121),Z6783,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),Z7567,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z668,(R (R (R Z4830 u32 32) u78 78) u96 96),Z668,Z668⟩,⟨Z1474,Z6062,Z1474,Z1474⟩,⟨(R u48 Z2352 48),Z6935,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3259,Z7749,Z3259,Z3259⟩⟩,⟨⟨Z885,(R (R Z5075 u32 32) u96 96),Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z6348 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7221,Z2649,Z2649⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34261 ok34261)
