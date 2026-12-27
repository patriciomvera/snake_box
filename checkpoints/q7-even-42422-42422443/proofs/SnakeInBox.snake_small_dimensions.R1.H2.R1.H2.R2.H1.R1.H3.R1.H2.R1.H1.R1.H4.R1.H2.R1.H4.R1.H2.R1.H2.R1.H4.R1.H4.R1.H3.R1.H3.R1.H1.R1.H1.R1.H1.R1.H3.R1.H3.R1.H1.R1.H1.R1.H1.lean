import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33504 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 126450683084828) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015844126878) (lf 1022418280818081818) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859755) (lf 846767993437601812) (lf 1859755) (lf 1859755))) (node (node (lf 1384593) (lf 10604290078) (lf 1384593) (lf 1384593)) (node (lf 15637749925) (lf 837765194645454894) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1022431477776384068) (lf 13893197963) (lf 13893197963)) (node (lf 2007221) (lf 7010483408616565243930) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 981886982274367546) (lf 11879456909) (lf 11879456909)) (node (lf 855780697969049742) (lf 113262180548666) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12618104419557713788998) (lf 6493974566855176880140) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211529) (lf 108862389141536) (lf 3211529) (lf 3211529))) (node (node (lf 120409073901723) (lf 11543085084) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416614568) (lf 125351037239372) (lf 12416614568) (lf 12416614568)) (node (lf 1585320401323032608) (lf 7674566188674247294990) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522871) (lf 1153042462697816112) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 102265185058846) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 1022425977802244128) (lf 15369543875) (lf 15369543875)) (node (lf 7449731119) (lf 140750105313300) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 1026915281966759980) (lf 11476787339) (lf 11476787339)) (node (lf 12550758563) (lf 837768493180338228) (lf 12550758563) (lf 12550758563)) (node (lf 12322920480632667160590) (lf 1044959922616074328) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 66527500640313) (lf 7674692296060883664922) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29139004465171) (lf 1089632) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 1135009369001033786) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 6789149493632830849036) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178773) (lf 8117396144929766834212) (lf 3178773) (lf 3178773))) (node (node (lf 33537051025421) (lf 1135006070465789980) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648923) (lf 1022407284762116108) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076771388835266596) (lf 8117414147233648443406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 8560280143281303289912) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 981871588239163422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1044959919126413348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974899) (lf 6125039690877872898070) (lf 974899) (lf 974899))) (node (node (lf 43433863536651) (lf 12080021511) (lf 43433863536651) (lf 43433863536651)) (node (lf 97318390292621) (lf 12482723894) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 8117206980551277395980) (lf 14027448521) (lf 14027448521)) (node (lf 14020088513050675347516) (lf 90170691190816) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339638464533) (lf 13825409102) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191374874) (lf 7969840193544191967244) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3211553) (lf 8117396146029278461990) (lf 3211553) (lf 3211553))) (node (node (lf 18144022454295) (lf 102262634922012) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860061) (lf 1022431474152505358) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108013067185963174) (lf 792716001010696212) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424599) (lf 114361960628286) (lf 3424599) (lf 3424599)))) (node (node (node (lf 204817) (lf 1089564) (lf 204817) (lf 204817)) (node (lf 2751782949) (lf 119858310889516) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1022425979412856888) (lf 14564270279) (lf 14564270279)) (node (lf 1859795) (lf 101165136543766) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 119855693643830) (lf 1187857) (lf 1187857)) (node (lf 61026184060967) (lf 6443073590) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698569875) (lf 1044912086343385100) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 1153022670414479392) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 117656804851798) (lf 12416458905) (lf 12416458905)) (node (lf 1098981675520925860) (lf 15301640288) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725718605901) (lf 120955675049996) (lf 68725718605901) (lf 68725718605901)) (node (lf 3457327) (lf 6936804530807277813808) (lf 3457327) (lf 3457327))) (node (node (lf 87421577519247) (lf 8053686300) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 138003473989652) (lf 1564735) (lf 1564735)) (node (lf 15638257833) (lf 828750296124751892) (lf 15638257833) (lf 15638257833)) (lf 3375457)))) (node (node (node (node (lf 155655) (lf 3506539) (lf 155655) (lf 155655)) (node (lf 10805821592) (lf 126451891093532) (lf 10805821592) (lf 10805821592)) (node (lf 139650795946142) (lf 1022435873004388378) (lf 139650795946142) (lf 139650795946142)) (node (lf 137454121730218) (lf 11811553300) (lf 137454121730218) (lf 137454121730218))) (node (node (lf 1646761) (lf 927828393717252126) (lf 1646761) (lf 1646761)) (node (lf 1400875) (lf 11677728814) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1022435875957178438) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 1153009475872096282) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 1089612) (lf 14027202705) (lf 14027202705)) (node (lf 26941189365777) (lf 125356808634426) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104419007622332438) (lf 7674566187574735667212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326217) (lf 120957017227296) (lf 3326217) (lf 3326217))) (node (node (lf 981871590588432522) (lf 1035922479140667420) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 101716906541208) (lf 1135020364117508174) (lf 101716906541208) (lf 101716906541208)) (node (lf 827491) (lf 7305658328797149446158) (lf 827491) (lf 827491)) (node (lf 3359035) (lf 7674692312553558081592) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 9297996769550045495326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 1130524463487221792) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248690353) (lf 972886377069330452) (lf 17248690353) (lf 17248690353))) (node (node (lf 7453250302387237781643) (lf 95666437537838) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 119858847760436) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813078204559) (lf 140752723869788) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643491687329514818043960) (lf 8117423161029972967450) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182836929063844724740) (lf 15301640199) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 13825065036) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 6789194529629104635916) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293461) (lf 1153024869706203172) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477269) (lf 113254932594716) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911211163) (lf 1022420478901846028) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003056068993060733092) (lf 104463134605326) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342663) (lf 104466221613116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 783720899605282860) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1022425978204897318) (lf 1646665) (lf 1646665)) (node (lf 111830139851395718072385586) (lf 7969714098252183502870) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96217938927759) (lf 98964972765236) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511141) (lf 102261024309302) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 720652908340871180) (lf 6107619411) (lf 6107619411)) (node (lf 141304224719069) (lf 91270202834976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214797335) (lf 963883578881130574) (lf 2214797335) (lf 2214797335)) (node (lf 93091568007182266614972436) (lf 14362083414) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439131) (lf 1153024868095590412) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195173) (lf 103365233573926) (lf 3195173) (lf 3195173))) (node (node (lf 34636831121431) (lf 14362001436) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570745373) (lf 124804636262420) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500755045) (lf 10066509844) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211609) (lf 17181425726) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598041) (lf 5100503047) (lf 598041) (lf 598041)) (node (lf 3288670245) (lf 11543707692) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 990893079735795768) (lf 15638012101) (lf 15638012101)) (node (lf 2007157) (lf 8117423158830949711894) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 8926462006) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 117654187327542) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443482309) (lf 6124994649384040972300) (lf 16443482309) (lf 16443482309)) (node (lf 140754603163838) (lf 8117414157129253093408) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 32437673631771) (lf 126452763508832) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307680279) (lf 17046683744) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332555702301) (lf 720654007852498958) (lf 53332555702301) (lf 53332555702301)) (node (lf 3244337) (lf 7969822198936891752496) (lf 3244337) (lf 3244337))) (node (node (lf 7010483411371519295630) (lf 113257751363612) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576082975) (lf 17181728788) (lf 34638576082975) (lf 34638576082975)) (node (lf 909421) (lf 972865486348091412) (lf 909421) (lf 909421)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 95668115193886) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1044959918455324698) (lf 13624729795) (lf 13624729795)) (node (lf 8389501005) (lf 12348489748) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812045835) (lf 837764097616855084) (lf 1812045835) (lf 1812045835)) (node (lf 3959808043) (lf 927837187193028654) (lf 3959808043) (lf 3959808043)) (node (lf 100344237589254090412032012) (lf 1022435876628267088) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523800631) (lf 6789194537325686030362) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 13825531982) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227708629008) (lf 139650460008506) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 119311441649815) (lf 1153009474932572172) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539877081226) (lf 98959670804508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 1035947767908532314) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892579) (lf 6789194530728616263694) (lf 1892579) (lf 1892579)) (node (lf 3506491) (lf 8117423177522647384120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 119857371365406) (lf 125905692565667) (lf 125905692565667)) (node (lf 118210990497987) (lf 1022408385884373028) (lf 118210990497987) (lf 118210990497987)) (node (lf 17181573296) (lf 1044953867785797652) (lf 17181573296) (lf 17181573296))) (node (node (lf 80999653353768227677749252) (lf 11678031918) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 12080578612) (lf 33538124849165) (lf 33538124849165)) (node (lf 114363102445710) (lf 2097403) (lf 114363102445710) (lf 114363102445710)) (node (lf 1007707) (lf 108861986488346) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 983045) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 15435874380) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 96766418878476) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277079) (lf 114360215797796) (lf 3277079) (lf 3277079))) (node (node (lf 51131384602653) (lf 8053506076) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224218816401005428890) (lf 15234859020) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798918) (lf 118756785979406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 108864268189756) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 95666437472284) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 94563100704812) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 15235072038) (lf 7047028807) (lf 7047028807)) (node (lf 2007219) (lf 7305658333195195957270) (lf 2007219) (lf 2007219))) (node (node (lf 113810124955787) (lf 102263507337270) (lf 113810124955787) (lf 113810124955787)) (node (lf 846773498580123812) (lf 14362001462) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1761491) (lf 828739301008375820) (lf 1761491) (lf 1761491)) (node (lf 1153060609606975676) (lf 96767761055776) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3825410069) (lf 113258758340686) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 138552827412566) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126020867820241050) (lf 7969876222341210996748) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162407) (lf 1153025969352065062) (lf 3162407) (lf 3162407))) (node (node (lf 34636696870927) (lf 15435874332) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 124805710135316) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500754985) (lf 855768595756695572) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342681) (lf 118761215164496) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1253511) (lf 8053293063) (lf 1253511) (lf 1253511)) (node (lf 7046832169) (lf 94564443062316) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1022424880169648188) (lf 1663051) (lf 1663051)) (node (lf 8389566565) (lf 114359276273686) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288604689) (lf 12482723845) (lf 3288604689) (lf 3288604689)) (node (lf 97318524477583) (lf 1035947767908483126) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154915823812) (lf 5903651734897633214476) (lf 134154915823812) (lf 134154915823812)) (node (lf 3195139) (lf 8117423164328507850784) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 1135033558861054054) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104703966975552176150) (lf 15436021862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16913244378) (lf 9529622542) (lf 16913244378) (lf 16913244378)) (node (lf 3375413) (lf 103365904662576) (lf 3375413) (lf 3375413))) (node (node (lf 855771900802154638) (lf 117655797940252) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216672815) (lf 1022435872735952918) (lf 69823216672815) (lf 69823216672815)) (node (lf 909411) (lf 140748226035732) (lf 909411) (lf 909411)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 10603642910) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022413883174158368) (lf 1613893) (lf 1613893)) (node (lf 7449927759) (lf 936852081955274772) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 927836090164428844) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 12080037940) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 140752723771472) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114783975) (lf 8117396139432208695322) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 14630821978) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 981886979791339578) (lf 11879702673) (lf 11879702673)) (node (lf 1108004270019068102) (lf 7969732107153134878732) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244303) (lf 7231916400593078714404) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521691) (lf 981883680853491740) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559987) (lf 1135033558257041510) (lf 105016045559987) (lf 105016045559987)) (node (lf 64328477483077) (lf 1153018271159943182) (lf 64328477483077) (lf 64328477483077)) (node (lf 3277117) (lf 8117504242315940200504) (lf 3277117) (lf 3277117)))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 10604183582) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 1022421580024102948) (lf 127007486173379) (lf 127007486173379)) (node (lf 958547) (lf 2097172) (lf 958547) (lf 958547))) (node (node (lf 79174300680324) (lf 1026916381478387758) (lf 79174300680324) (lf 79174300680324)) (node (lf 90673421238057828838834188) (lf 981883682867068980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412361) (lf 5903597691702104670220) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056411) (lf 1153042461221421082) (lf 2056411) (lf 2056411))) (node (node (lf 118208171548823) (lf 16912523388) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286643) (lf 117661569302606) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311374549144) (lf 101164465455116) (lf 119311374549144) (lf 119311374549144)) (node (lf 3375389) (lf 8560081975002093977638) (lf 3375389) (lf 3375389))) (node (node (lf 51131384569869) (lf 102259682131996) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 1022401787338113038) (lf 33539064504349) (lf 33539064504349)) (node (lf 135805324288167) (lf 17181032462) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457359) (lf 1153042463503122492) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204807) (lf 8925921308) (lf 204807) (lf 204807)) (node (lf 1035920284480454790) (lf 837764095133827116) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 1022420481317765168) (lf 7047094345) (lf 7047094345)) (node (lf 2023603) (lf 96767089967126) (lf 2023603) (lf 2023603))) (node (node (lf 7600770206283894702214) (lf 1105974) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 846773498580074636) (lf 15435874358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698602707) (lf 891789696731086860) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884832141422) (lf 7674674284960909033504) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5973155865) (lf 117656670437462) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759972) (lf 126458467762266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 7969930265536739541004) (lf 1810525) (lf 1810525)) (node (lf 3375405) (lf 118758396592166) (lf 3375405) (lf 3375405))) (node (node (lf 105014166282395) (lf 119852807847964) (lf 105014166282395) (lf 105014166282395)) (node (lf 138551150198964) (lf 124807857881108) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282196222757367775272) (lf 140747823333396) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473755) (lf 1153042465382170712) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253509) (lf 86870344515614) (lf 1253509) (lf 1253509)) (node (lf 12416524455) (lf 810743596881182766) (lf 12416524455) (lf 12416524455)) (node (lf 5167996939) (lf 1044959920737026108) (lf 5167996939) (lf 5167996939)) (node (lf 2072821) (lf 127553416003606) (lf 2072821) (lf 2072821))) (node (node (lf 10805715087) (lf 927843786745823290) (lf 10805715087) (lf 10805715087)) (node (lf 105015105872015) (lf 139646433230902) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587207) (lf 8117261023746805940236) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 7674728328156437577760) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776339) (lf 86867861291036) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136297) (lf 17046683768) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287299617) (lf 82472901722126) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 108863462883376) (lf 3522869) (lf 3522869))) (node (node (lf 53328528777241) (lf 1035947767908483100) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911243935) (lf 1022405086678351898) (lf 105015911243935) (lf 105015911243935)) (node (lf 811051) (lf 855774093314916372) (lf 811051) (lf 811051)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 155653) (lf 155653)) (node (lf 10625756950164750401552) (lf 8053850140) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139650796044462) (lf 1022420479841370138) (lf 139650796044462) (lf 139650796044462)) (node (lf 2056395) (lf 11140382740) (lf 2056395) (lf 2056395))) (node (node (lf 1646737) (lf 10603446279) (lf 1646737) (lf 1646737)) (node (lf 12416589993) (lf 11677564974) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 15235317828) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 7674566195271317061658) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 102263507648570) (lf 14026940557) (lf 14026940557)) (node (lf 855780147877691534) (lf 117660227125306) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104419557713788950) (lf 6789122472035066576908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227913) (lf 7969930276531855818784) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 94563100622876) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416614552) (lf 138546787385420) (lf 12416614552) (lf 12416614552)) (node (lf 1585320401054597152) (lf 8117288046444081840142) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227961) (lf 17181311024) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 8043618172535514284062) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369576645) (lf 1022431475360464928) (lf 15369576645) (lf 15369576645)) (node (lf 17248886993) (lf 990896377800671252) (lf 17248886993) (lf 17248886993))) (node (node (lf 13624270987) (lf 1035922481221517356) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 12080218164) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 140752723837016) (lf 114912858300615) (lf 114912858300615)) (node (lf 13872496543863466164312) (lf 8117414153830718210074) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 29139004497941) (lf 786439) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 1144016568389992506) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 6936723446222775697420) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195157) (lf 1153022670682914852) (lf 3195157) (lf 3195157))) (node (node (lf 51129237069837) (lf 102258474139676) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399583387) (lf 1022408384273760268) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108474179749) (lf 103363622961166) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 1153042463234687032) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 1144001175227203614) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 140752723410980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811091) (lf 6493974572352735019030) (lf 811091) (lf 811091))) (node (node (lf 43433863667727) (lf 927840488210939956) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460059301) (lf 102259682132022) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448465) (lf 78074720927756) (lf 14027448465) (lf 14027448465)) (node (lf 14020088513050675216444) (lf 1153011675298037792) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963857191877664902) (lf 17046683655) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661720085) (lf 138552290541646) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388745191309338) (lf 8117414146134136815628) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321))) (node (node (lf 18144022454287) (lf 1144016568389681180) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 1022435872199081998) (lf 33538661785629) (lf 33538661785629)) (node (lf 1044962122311188646) (lf 828744798566531092) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3473751) (lf 118760007204926) (lf 3473751) (lf 3473751)))) (node (node (node (lf 335889) (lf 229383) (lf 335889) (lf 335889)) (node (lf 3288670247) (lf 11543511084) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1022431476971077688) (lf 15638012103) (lf 15638012103)) (node (lf 1859763) (lf 8117414151631694954518) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 8926265398) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994319) (lf 8053686326) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836819) (lf 140746883760140) (lf 14832836819) (lf 14832836819)) (node (lf 141304358953151) (lf 7010609512704666730528) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563942553) (lf 119855827910746) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930791) (lf 15435874400) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133398229021) (lf 1153042460281896972) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522863) (lf 7231952435987167510576) (lf 3522863) (lf 3522863))) (node (node (lf 105014032031895) (lf 139646433067036) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148527) (lf 1859604) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241481) (lf 846764694902669332) (lf 15638241481) (lf 15638241481)) (lf 3408225)))) (node (node (node (node (lf 286727) (lf 3539307) (lf 286727) (lf 286727)) (node (lf 10805821584) (lf 138546787581980) (lf 10805821584) (lf 10805821584)) (node (lf 4765294659) (lf 1130524463084568602) (lf 4765294659) (lf 4765294659)) (node (lf 8389501029) (lf 846777889042399252) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379454317793767374980) (lf 783720902088310828) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 11677925422) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 15235334214) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 6936714446720102334490) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1105996) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 126456320278586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 8117288045344570212364) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 1153042461624074272) (lf 3195149) (lf 3195149))) (node (node (lf 981886983952621714) (lf 94566053412892) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 981902372954128470) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 8117315068041846112270) (lf 843875) (lf 843875)) (node (lf 3391803) (lf 8117414170323392626744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 10603823134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 15235022880) (lf 56630687948871) (lf 56630687948871)) (node (lf 17181769936) (lf 13288128532) (lf 17181769936) (lf 17181769936))) (node (node (lf 1155085) (lf 95661135872007) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 12080382004) (lf 33538393350181) (lf 33538393350181)) (node (lf 114363102478534) (lf 140754334482524) (lf 114363102478534) (lf 114363102478534)) (node (lf 13872496543862660726840) (lf 104463939911706) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10182836931263069331460) (lf 15435874309) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12550840499) (lf 14362001484) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 6936768482219049484300) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 8117423166527531106340) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 117653515976732) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227824150620029098) (lf 1022431474018287628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099004218327990436) (lf 1153025967741452302) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375437) (lf 1153025970828460092) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 113258623778823) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 98967589650476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 1022431475763118118) (lf 4899528773) (lf 4899528773)) (node (lf 2023669) (lf 87970996813846) (lf 2023669) (lf 2023669))) (node (node (lf 113810124972175) (lf 1026919680013271092) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390243469) (lf 102262634922038) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 738667307118788620) (lf 5839151171) (lf 5839151171)) (node (lf 141304224719037) (lf 6789194540624220913696) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825410071) (lf 981897977390645326) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 125358687682646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510733373595) (lf 8117423153333391573004) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227941) (lf 1153024869840420902) (lf 3227941) (lf 3227941))) (node (node (lf 34636831121423) (lf 14630469660) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714816837451367415836) (lf 124804904730644) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 57731273498697) (lf 720660604922314772) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227993) (lf 118760544075846) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598057) (lf 113258623778844) (lf 598057) (lf 598057)) (node (lf 3825541157) (lf 138550008840236) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 12348842040) (lf 14564335817) (lf 14564335817)) (node (lf 8389599349) (lf 104463671476246) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731789) (lf 8053506055) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155307) (lf 117655797940278) (lf 105015240155307) (lf 105015240155307)) (node (lf 1098999269854691524) (lf 6493929530858903093260) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204511772862) (lf 103364830920736) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 50029859676187) (lf 138547391594592) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638307581975) (lf 15301804132) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725987057693) (lf 738668406630416398) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260721) (lf 8117396151526836600880) (lf 3260721) (lf 3260721))) (node (node (lf 720663361889681550) (lf 1144027563506122780) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705583) (lf 1022401787874983958) (lf 69823216705583) (lf 69823216705583)) (node (lf 893027) (lf 990879885126008852) (lf 893027) (lf 893027)) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 6862999530218191224862) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 140752723329050) (lf 14161600707) (lf 14161600707)) (node (lf 8389500973) (lf 140749836845076) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885787659) (lf 11543814188) (lf 2885787659) (lf 2885787659)) (node (lf 11745468587) (lf 963865984212058158) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 1022438075651555408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798679) (lf 6936768489915630878746) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 14362001415) (lf 5570224147) (lf 5570224147)) (node (lf 97318524526761) (lf 102261024456762) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415255) (lf 6493992581253686394892) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326221) (lf 8560036937906308562980) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 837768490630152220) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550600218) (lf 1135026961187078234) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859779) (lf 7674638246268285353998) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 104465953177656) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 10603986974) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 1022413883442593828) (lf 127007486189767) (lf 127007486189767)) (node (lf 140753059315888) (lf 140751984590868) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 81000833945388945089052676) (lf 11677319175) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90671650296583557193433100) (lf 138550545711156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 113813011087502) (lf 140753059471464) (lf 113813011087502) (lf 113813011087502)) (node (lf 1007675) (lf 114359544709146) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 1089656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 983116) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 6936804511016068513804) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293463) (lf 118758262374436) (lf 3293463) (lf 3293463))) (node (node (lf 33537050976269) (lf 138546787041308) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 1044959917515800588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 120955809267726) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359055) (lf 114361826410556) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1630343) (lf 98964972404764) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 981879282806997036) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 16845684774) (lf 5436416069) (lf 5436416069)) (node (lf 2056439) (lf 8117315072439892623382) (lf 2056439) (lf 2056439))) (node (node (lf 113811198697611) (lf 102258474139655) (lf 113811198697611) (lf 113811198697611)) (node (lf 792728653582860428) (lf 14630469686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794259) (lf 846753699786293260) (lf 1794259) (lf 1794259)) (node (lf 9445872513900345000124) (lf 8560081971703559094304) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972893717) (lf 1135020364721520718) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447589) (lf 139652339056726) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020867820175514) (lf 7674737324360576057356) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227943) (lf 107763280150566) (lf 3227943) (lf 3227943))) (node (node (lf 34636696838159) (lf 983068) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021037) (lf 124806381305876) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500738633) (lf 936833390257324052) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 120960238452816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384583) (lf 138547391594524) (lf 1384583) (lf 1384583)) (node (lf 7046897705) (lf 94566053675052) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1022431477239513148) (lf 5302231115) (lf 5302231115)) (node (lf 8389566517) (lf 118757322850326) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436088337) (lf 12483338298) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155279) (lf 119854821228598) (lf 105015240155279) (lf 105015240155279)) (node (lf 134155184259268) (lf 6789095450437302304780) (lf 134155184259268) (lf 134155184259268)) (node (lf 3227907) (lf 104464342564896) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707979) (lf 138547391594616) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730988573316399126) (lf 138553901154406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555800657) (lf 5903633721598635327502) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424565) (lf 8117423173124600873008) (lf 3424565) (lf 3424565))) (node (node (lf 855771350710796430) (lf 1135024762163740700) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216672799) (lf 15234940950) (lf 69823216672799) (lf 69823216672799)) (node (lf 909387) (lf 792723697592205332) (lf 909387) (lf 909387)) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 963857187447685150) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 1022418281220735008) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449927727) (lf 990895278289027092) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 963864887183458348) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 98961147215924) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551622) (lf 1022438076188426328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114783959) (lf 101165404979226) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 14630469639) (lf 12013756563) (lf 12013756563)) (node (lf 11879686313) (lf 981886981401952314) (lf 11879686313) (lf 11879686313)) (node (lf 972895731106496662) (lf 90169349013516) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260687) (lf 8117360116132747804708) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 1026919677798285340) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 124803965157388) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139018789) (lf 6936804512115580141582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 114361557975096) (lf 3309887) (lf 3309887)))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 138549069316126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1022425978070679588) (lf 127008023044291) (lf 127008023044291)) (node (lf 958515) (lf 84672461881366) (lf 958515) (lf 958515))) (node (node (lf 94567463469188) (lf 1144009971319816199) (lf 94567463469188) (lf 94567463469188)) (node (lf 90673421238059478307602444) (lf 9298140896832749518900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395921) (lf 6493893502061884063756) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056379) (lf 127553684439066) (lf 2056379) (lf 2056379))) (node (node (lf 118208171532435) (lf 16912449543) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638579221) (lf 119860592590926) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 1153022669072302092) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 1153018272770555942) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280076) (lf 927843783054671900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 1022405085873045518) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608413863) (lf 720658405899026452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 127555966140476) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335879) (lf 3624108039) (lf 335879) (lf 335879)) (node (lf 1035923583082487942) (lf 11543347244) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 15235153968) (lf 7047159881) (lf 7047159881)) (node (lf 2056419) (lf 6936804516513626652694) (lf 2056419) (lf 2056419))) (node (node (lf 7600842263877932630150) (lf 113258623778870) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 983094) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 972854491231715340) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529086) (lf 8117396142730743578656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 117656804655190) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675520925874) (lf 14630715482) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555817037) (lf 8117540246923703418892) (lf 53332555817037) (lf 53332555817037)) (node (lf 3457325) (lf 120957419880486) (lf 3457325) (lf 3457325))) (node (node (lf 88521357582479) (lf 6443073564) (lf 88521357582479) (lf 88521357582479)) (node (lf 138551150198956) (lf 124808529051668) (lf 138551150198956) (lf 138551150198956)) (node (lf 13282196222757233557544) (lf 738678302235164692) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3490139) (lf 17181638744) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384581) (lf 86865042718727) (lf 1384581) (lf 1384581)) (node (lf 15637749927) (lf 11677384750) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022431477373730878) (lf 6107553867) (lf 6107553867)) (node (lf 16980549813) (lf 17181098006) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456911) (lf 927843783054671879) (lf 11879456911) (lf 11879456911)) (node (lf 855780697969082534) (lf 126451891093558) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 48934106587159) (lf 84671790792716) (lf 48934106587159) (lf 48934106587159)) (node (lf 3547567) (lf 107762877497376) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 1144001175226662940) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136281) (lf 139654889193596) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401323098192) (lf 84671925010446) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408183) (lf 114361021104176) (lf 3408183) (lf 3408183))) (node (node (lf 10625473221738958618640) (lf 119854821228572) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551866543) (lf 1022407285701640218) (lf 140200551866543) (lf 140200551866543)) (node (lf 614443) (lf 11006148628) (lf 614443) (lf 614443)) (lf 3457383))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 88521290481808) (lf 1035953265466703900) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044446) (lf 1022425977399590938) (lf 139650796044446) (lf 139650796044446)) (node (lf 2056363) (lf 828759092217905172) (lf 2056363) (lf 2056363))) (node (node (lf 1384601) (lf 10604306462) (lf 1384601) (lf 1384601)) (node (lf 15637815465) (lf 117659421818926) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 1044959921273897028) (lf 14698504331) (lf 14698504331)) (node (lf 8523817079) (lf 8117288053041151606810) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 6936696424625011425292) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 114359947362336) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868939) (lf 963864884028997660) (lf 120409073868939) (lf 120409073868939)) (node (lf 101716906541208) (lf 139646433230924) (lf 101716906541208) (lf 101716906541208)) (node (lf 12986944727638820388896) (lf 87970459942926) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277113) (lf 7010609525898806263864) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 837756398552432670) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 1022435873407041568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248886961) (lf 12751192084) (lf 17248886961) (lf 17248886961))) (node (node (lf 11476885643) (lf 1135001673023848492) (lf 11476885643) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 113261777895476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300559) (lf 15235514460) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872496543863466164280) (lf 103364428267546) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83417800140907063963435012) (lf 1106016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 8486529196882861523002) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 8117315066942334484492) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 8117414159328276348964) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569883) (lf 442396) (lf 51131384569883) (lf 51131384569883)) (node (lf 105015911276715) (lf 1022413881831981068) (lf 105015911276715) (lf 105015911276715)) (node (lf 1099005867797004484) (lf 1153024868229808142) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3211591) (lf 17181376568) (lf 3211591) (lf 3211591)))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 1368103) (lf 8486529181489698734110) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1022413883576811558) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811059) (lf 6789122477532624715798) (lf 811059) (lf 811059))) (node (node (lf 81604190059559036492267526) (lf 963869285229969460) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 963872580610506806) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791167120) (lf 675616911396077580) (lf 114912791167120) (lf 114912791167120)) (node (lf 14020088513050138345532) (lf 6494001599448057430048) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963857191810515078) (lf 17046757502) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93091568025198314593337380) (lf 139651802185806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584816600607743361050) (lf 103363488743436) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277089) (lf 7010609516003201613862) (lf 3277089) (lf 3277089))) (node (node (lf 34636831121435) (lf 622620) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 1044959917650018318) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108012517094375590) (lf 846759197344448532) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490135) (lf 120959030493246) (lf 3490135) (lf 3490135)))) (node (node (node (lf 598033) (lf 1105948) (lf 598033) (lf 598033)) (node (lf 3825541159) (lf 125355869110316) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 972878681226281016) (lf 14027399365) (lf 14027399365)) (node (lf 1728691) (lf 103364159832086) (lf 1728691) (lf 1728691))) (node (node (lf 2214731791) (lf 125353251864630) (lf 2214731791) (lf 2214731791)) (node (lf 34637770711055) (lf 113256140750902) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832836805) (lf 5903633720499123699724) (lf 14832836805) (lf 14832836805)) (node (lf 140754603163894) (lf 7231970441589584003104) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 14564139161) (lf 1035947769988956250) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930775) (lf 983136) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725718605853) (lf 17181016076) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178801) (lf 7305739412282139934768) (lf 3178801) (lf 3178801))) (node (node (lf 105014032031887) (lf 981897974504865820) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 2056212) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241449) (lf 855771894291628052) (lf 15638241449) (lf 15638241449)) (lf 3473761)))) (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 88521290481808) (lf 139646433427484) (lf 88521290481808) (lf 88521290481808)) (node (lf 13356277955) (lf 15234973722) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 855785088431357972) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 810742499852582956) (lf 1138699) (lf 1138699)) (node (lf 3020251171) (lf 138550143057966) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 16845946950) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 90170288537626) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 13825515598) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 12483231802) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 87970325725196) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 127554087092256) (lf 3244301) (lf 3244301))) (node (node (lf 981886983952621706) (lf 810743593928343580) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638710399003) (lf 9298140915524447191126) (lf 34638710399003) (lf 34638710399003)) (node (lf 811075) (lf 91268994875406) (lf 811075) (lf 811075)) (node (lf 3440955) (lf 103366441533496) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 113260301500446) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 1044959918857977888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17181769904) (lf 13959299092) (lf 17181769904) (lf 17181769904))) (node (node (lf 42334217707533) (lf 837765197128482862) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 125356405981236) (lf 26941055082509) (lf 26941055082509)) (node (lf 936862535504150670) (lf 15571116136) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1024123) (lf 1153025968546758682) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 15436128358) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 14630469708) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 7674638245168773726220) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 104464611000356) (lf 3211543) (lf 3211543))) (node (node (lf 33537319477261) (lf 119852807667740) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227824150620029082) (lf 1022435872064864268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 8117459183229922230286) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 107764756545596) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1171591) (lf 139646903238663) (lf 1171591) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 810742497369554988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1022435873809694758) (lf 5436416071) (lf 5436416071)) (node (lf 2007267) (lf 1153009475603660822) (lf 2007267) (lf 2007267))) (node (node (lf 113811198713999) (lf 1035926879268028468) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915728511117) (lf 622646) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 747674506507747340) (lf 6107586627) (lf 6107586627)) (node (lf 141304224522429) (lf 6936768493214165762080) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5972893719) (lf 113258623926350) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447603) (lf 126458199326806) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410684874907) (lf 104463000387596) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260709) (lf 8117423167627042734118) (lf 3260709) (lf 3260709))) (node (node (lf 17044242358287) (lf 786460) (lf 17044242358287) (lf 17044242358287)) (node (lf 11658900734476825231388) (lf 124805307432980) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 57731273498665) (lf 828746997589819412) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277145) (lf 120959567364166) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 125351036682247) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046766629) (lf 139649520484396) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1044959920468590648) (lf 15638077641) (lf 15638077641)) (node (lf 8121131109) (lf 108861718052886) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473613) (lf 138547391594550) (lf 3288473613) (lf 3288473613)) (node (lf 97318524510351) (lf 119853210615862) (lf 97318524510351) (lf 97318524510351)) (node (lf 120960776290500) (lf 6936651388628737638412) (lf 120960776290500) (lf 120960776290500)) (node (lf 17249067261) (lf 8560136014899087638560) (lf 17249067261) (lf 17249067261))) (node (node (lf 50029725442067) (lf 139646433230855) (lf 50029725442067) (lf 50029725442067)) (node (lf 93696104730989123407855654) (lf 138553766936676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718491165) (lf 846754799297921038) (lf 68725718491165) (lf 68725718491165)) (node (lf 3309873) (lf 8560118009296671146032) (lf 3309873) (lf 3309873))) (node (node (lf 855771900802187414) (lf 981902372551442460) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 69823216705567) (lf 1022418280549646358) (lf 69823216705567) (lf 69823216705567)) (node (lf 893003) (lf 10737680404) (lf 893003) (lf 893003)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 98966650126366) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1022407286104293408) (lf 14161633475) (lf 14161633475)) (node (lf 7315497005) (lf 855787287454646292) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812062219) (lf 11543085063) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 981880382721572910) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939107644646129676) (lf 15235416144) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798647) (lf 96767358402586) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 927843784262795322) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 6789140486433576091660) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 6789194542823244169252) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 12080021532) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178115550791936065562) (lf 8486529214475047567450) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859747) (lf 8117360104038119899150) (lf 1859747) (lf 1859747)) (node (lf 3195197) (lf 1153025970560024632) (lf 3195197) (lf 3195197)))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 99517413531813) (lf 125354929586206) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1022418281489170468) (lf 127008023060679) (lf 127008023060679)) (node (lf 974965) (lf 14764703764) (lf 974965) (lf 974965))) (node (node (lf 81000834017446539126980612) (lf 11678048302) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 139650057355316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 639588114242846732) (lf 1712209) (lf 1712209)) (node (lf 2072827) (lf 118757591285786) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 983047) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 837768498751226002) (lf 16912449612) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564384969) (lf 7010591487311040937996) (lf 14564384969) (lf 14564384969)) (node (lf 3162395) (lf 6789194543922755797030) (lf 3162395) (lf 3162395))) (node (node (lf 51129237020685) (lf 139646432886812) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 140752723214348) (lf 1548349) (lf 1548349)) (node (lf 108203214782563297027211302) (lf 1153042460416114702) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408207) (lf 118759872987196) (lf 3408207) (lf 3408207)))) (node (node (node (lf 57349) (lf 98959536390151) (lf 57349) (lf 57349)) (node (lf 783718705347707014) (lf 94564442882092) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 1044959919260631078) (lf 7047028805) (lf 7047028805)) (node (lf 2023651) (lf 91269531746326) (lf 2023651) (lf 2023651))) (node (node (lf 113811198828687) (lf 1089590) (lf 113811198828687) (lf 113811198828687)) (node (lf 846773498580123788) (lf 786486) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728707) (lf 855760899175251980) (lf 1728707) (lf 1728707)) (node (lf 1139548161054572732) (lf 6936804522011184791584) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825475609) (lf 1144027563506122759) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025317) (lf 14630518874) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224362949183415074970) (lf 7969885229540465754124) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 108862791794726) (lf 3260711) (lf 3260711))) (node (node (lf 88521357615255) (lf 16912449564) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 124806918242324) (lf 139100905971885) (lf 139100905971885)) (node (lf 66527500738601) (lf 990876586591076372) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391835) (lf 17181573200) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646727) (lf 139646432673799) (lf 1646727) (lf 1646727)) (node (lf 11342766245) (lf 1135001672419639340) (lf 11342766245) (lf 11342766245)) (node (lf 5167996995) (lf 1022435875286089788) (lf 5167996995) (lf 5167996995)) (node (lf 7852564533) (lf 120956346138646) (lf 7852564533) (lf 7852564533))) (node (node (lf 5436219409) (lf 12482723847) (lf 5436219409) (lf 5436219409)) (node (lf 96218744414351) (lf 125351037239350) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184308420) (lf 6936669403027247153164) (lf 134155184308420) (lf 134155184308420)) (node (lf 3260675) (lf 1153025968949411872) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 86865042718748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 6124994650483552600078) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473717) (lf 104465416306736) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 1144031961552699420) (lf 1318945) (lf 1318945)) (node (lf 69823216607263) (lf 16845553686) (lf 69823216607263) (lf 69823216607263)) (node (lf 909355) (lf 828752495148040212) (lf 909355) (lf 909355)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 86867861487646) (lf 12013887651) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 1022420480244023328) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523735119) (lf 12616957972) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 981879285692973100) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 98962489393204) (lf 12550791339) (lf 12550791339)) (node (lf 12322785372643846045710) (lf 15235481688) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16577781975) (lf 1153022670011826202) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 14630838362) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 9298140900131284402234) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068054) (lf 1153011673955860492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293455) (lf 96768029491236) (lf 3293455) (lf 3293455))) (node (node (lf 33537051025429) (lf 1035926877187244060) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559963) (lf 1022401787203895308) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 8117396132835138928654) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 118759604551736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 8412490009117514285188) (lf 139648580960286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 1022431475628900388) (lf 127008023109831) (lf 127008023109831)) (node (lf 974947) (lf 1153006177068728342) (lf 974947) (lf 974947))) (node (node (lf 94567664820356) (lf 98964972421172) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390292645) (lf 1144013269855109172) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 6789041407241773760524) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2072701) (lf 17181130778) (lf 2072701) (lf 2072701))) (node (node (lf 711652314142883974) (lf 16912539772) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538930286629) (lf 13825212494) (lf 33538930286629) (lf 33538930286629)) (node (lf 50033349713947) (lf 7010609501709550452748) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 6936804525309719674918) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663780156267462668) (lf 981886979388424220) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 1022408384407977998) (lf 33539064438813) (lf 33539064438813)) (node (lf 135805189808295) (lf 738672804676943892) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260753) (lf 17181409340) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598023) (lf 102263507337244) (lf 598023) (lf 598023)) (node (lf 1035923583015338118) (lf 113261241024556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1044959919931719728) (lf 13490512069) (lf 13490512069)) (node (lf 2056403) (lf 7969822184643240591382) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581174406) (lf 113254932594695) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994343) (lf 16912449590) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 990868890009632780) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884832141374) (lf 101165807632416) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12416393367) (lf 1026938371845161046) (lf 12416393367) (lf 12416393367)) (node (lf 1098979476296319140) (lf 138553095848026) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057755) (lf 118756651761676) (lf 68725987057755) (lf 68725987057755)) (node (lf 3522861) (lf 1153042462026727462) (lf 3522861) (lf 3522861))) (node (node (lf 105014166282391) (lf 125351037075484) (lf 105014166282391) (lf 105014166282391)) (node (lf 1135011022429913260) (lf 124809065988116) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15638257893) (lf 747685501624123412) (lf 15638257893) (lf 15638257893)) (node (lf 3539291) (lf 17181671516) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646725) (lf 837756401035460638) (lf 1646725) (lf 1646725)) (node (lf 11879653541) (lf 95663954509870) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 15235268670) (lf 13893198019) (lf 13893198019)) (node (lf 2007269) (lf 6789122479731647971354) (lf 2007269) (lf 2007269))) (node (node (lf 14026940559) (lf 927843786880041018) (lf 14026940559) (lf 14026940559)) (node (lf 792729753094504590) (lf 138546787582006) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 48934106488855) (lf 1153006176397639692) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 7674737335355692335136) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776331) (lf 810742494416699420) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511025036863824265240) (lf 119853210615884) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12986944727638820388896) (lf 6493974567954688507918) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 118759067680816) (lf 3424567) (lf 3424567))) (node (node (lf 87046200935750735069642768) (lf 1144034160575987740) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551866527) (lf 1022408385213284378) (lf 140200551866527) (lf 140200551866527)) (node (lf 109412288176133264657432618) (lf 140748494503956) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303))))) (node (node (node (node (node (lf 90119) (lf 3457387) (lf 90119) (lf 90119)) (node (lf 88521290481808) (lf 125352379449372) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 1022431474957811738) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1663147) (lf 846773490995822612) (lf 1663147) (lf 1663147))) (node (node (lf 1646745) (lf 927828393583034398) (lf 1646745) (lf 1646745)) (node (lf 15637881001) (lf 119858445107246) (lf 15637881001) (lf 15637881001)) (node (lf 981897982089117834) (lf 140752723673156) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 87971265249306) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 1144016568389681159) (lf 14027071633) (lf 14027071633)) (node (lf 26941189365801) (lf 12483035194) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419557713690646) (lf 7010483400919983849484) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3293449) (lf 118757993938976) (lf 3293449) (lf 3293449))) (node (node (lf 837756402512576650) (lf 94564442800156) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416516248) (lf 138546787582028) (lf 12416516248) (lf 12416516248)) (node (lf 1859683) (lf 6789149494732342476814) (lf 1859683) (lf 1859683)) (node (lf 3309881) (lf 7231970454783723536440) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 837756400163045406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1022438072430329888) (lf 1630279) (lf 1630279)) (node (lf 15638077617) (lf 140750239547412) (lf 15638077617) (lf 15638077617))) (node (node (lf 13624369291) (lf 810743599364210734) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1044959922884509788) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872496543863466033208) (lf 1153024869035114522) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10182728842672787832836) (lf 15301910628) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3557187603) (lf 1135009369001230394) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348809) (lf 91268860657676) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 103365099356196) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 5100716060) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 1022418279878557708) (lf 105015911276699) (lf 105015911276699)) (node (lf 1099005867797004452) (lf 8117423154432903200782) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260743) (lf 8117423179721670639676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 95669054717996) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466157489704943750) (lf 1022418281623388198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 679987) (lf 6936696430122569564182) (lf 679987) (lf 679987))) (node (node (lf 81605370651179753903570950) (lf 981883683739484212) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460059277) (lf 981886979388424246) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 693631310173995020) (lf 1728595) (lf 1728595)) (node (lf 114852565098911132447113276) (lf 6936723457217891975200) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910037) (lf 9060483148) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 119861129461846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388194831515674) (lf 8560136003903971360780) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178789) (lf 8117414160427787976742) (lf 3178789) (lf 3178789))) (node (node (lf 18144022421519) (lf 13825064988) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 140752723230734) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 972859988789870612) (lf 1908841) (lf 1908841)) (node (lf 3178841) (lf 1153042463637340222) (lf 3178841) (lf 3178841)))) (node (node (node (lf 335897) (lf 5100503045) (lf 335897) (lf 335897)) (node (lf 7046766631) (lf 126455380754476) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1022435875017654328) (lf 14564270277) (lf 14564270277)) (node (lf 9224480056518695862450) (lf 1153024868766679062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473615) (lf 126452763508790) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 113257751363638) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482329) (lf 6051207673089068548108) (lf 16443482329) (lf 16443482329)) (node (lf 1153061709118619838) (lf 7674692299359418548256) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1269787) (lf 1135026961791287386) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 16912449632) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057741) (lf 675618010907705358) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211569) (lf 7674674293757002055728) (lf 3211569) (lf 3211569))) (node (node (lf 105014031999119) (lf 1035941170838618140) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 127558583386132) (lf 69823216705591) (lf 69823216705591)) (node (lf 1049465172316979368) (lf 936836688792256532) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 10805772432) (lf 94568603549726) (lf 10805772432) (lf 10805772432)) (node (lf 13624713411) (lf 16845586458) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 990893079265738772) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 94566925910060) (lf 1006739467) (lf 1006739467)) (node (lf 3959791659) (lf 139649654702126) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947140) (lf 1044959921408114758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800663) (lf 91269800181786) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 13825064967) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227842846736) (lf 138550948364346) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 135804250415303) (lf 8560009903114404757516) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260685) (lf 17181179936) (lf 3260685) (lf 3260685))) (node (node (lf 981886983751221386) (lf 11677319196) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665770) (lf 1035945568885276758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876195) (lf 1153012773601722382) (lf 1876195) (lf 1876195)) (node (lf 3473723) (lf 1153024871048380472) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 117658348077086) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 140752723378208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15570960560) (lf 14496235540) (lf 15570960560) (lf 15570960560))) (node (node (lf 42334217805837) (lf 837765192095219719) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 126455917625396) (lf 33538393350157) (lf 33538393350157)) (node (lf 114363102478478) (lf 2097379) (lf 114363102478478) (lf 114363102478478)) (node (lf 1040507) (lf 107762474844186) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 15435874311) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 786508) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 8117360102938608271372) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 108862657576996) (lf 3227927) (lf 3227927))) (node (node (lf 51129505521677) (lf 126450682740764) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150619963546) (lf 1022438071088152588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731273252903) (lf 114358739402766) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 8117459208518689669180) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 94566925828124) (lf 1237127) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 11543167020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 11140882470) (lf 5973286983) (lf 5973286983)) (node (lf 2007251) (lf 6789140491931134230550) (lf 2007251) (lf 2007251))) (node (node (lf 96217938911371) (lf 1135006071070359604) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460010125) (lf 13825065014) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 792710503452540940) (lf 6107586579) (lf 6107586579)) (node (lf 1153060609606975708) (lf 7674638256163890004000) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2214797333) (lf 113258624122958) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740197) (lf 14362280022) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867820241098) (lf 1153025967607234572) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3309861) (lf 104464745218086) (lf 3309861) (lf 3309861))) (node (node (lf 34636696870935) (lf 15301640220) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399665325) (lf 124805575901204) (lf 103916399665325) (lf 103916399665325)) (node (lf 66527500755017) (lf 846761396367736852) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293529) (lf 17181491270) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1187975) (lf 126450682527751) (lf 1187975) (lf 1187975)) (node (lf 3825606697) (lf 981879282807177260) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 140752723574840) (lf 15638143177) (lf 15638143177)) (node (lf 8121131061) (lf 1153030366324899862) (lf 8121131061) (lf 8121131061))) (node (node (lf 5435957261) (lf 139646432886791) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155303) (lf 1026940568519524406) (lf 105015240155303) (lf 105015240155303)) (node (lf 134155184308434) (lf 82472767504396) (lf 134155184308434) (lf 134155184308434)) (node (lf 17249059068) (lf 1153024869437767712) (lf 17249059068) (lf 17249059068))) (node (node (lf 50031738724379) (lf 125352379449351) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407855638) (lf 139653278580836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 990869989521260558) (lf 16980353243) (lf 16980353243)) (node (lf 3326257) (lf 8117414165925346115632) (lf 3326257) (lf 3326257))) (node (node (lf 855771900802187406) (lf 1035945568885194780) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638307647519) (lf 1022431474689376278) (lf 34638307647519) (lf 34638307647519)) (node (lf 892971) (lf 1044923081459761172) (lf 892971) (lf 892971)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 9371756724247253647390) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1022408385615937568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735143) (lf 882808885621522452) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 11543830572) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 1144009971320225838) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 1044959922079203408) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 6936804518712649908250) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 14630469637) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 927843785873408058) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 6936714439023520940044) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 6936768495413189017636) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477275) (lf 98961147199516) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124557991190806554) (lf 1135026961187274842) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 96766553096206) (lf 1876069) (lf 1876069)) (node (lf 3244349) (lf 108863999754296) (lf 3244349) (lf 3244349)))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 126454441230366) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151171) (lf 1022420480512458788) (lf 118211393151171) (lf 118211393151171)) (node (lf 958563) (lf 140752253059092) (lf 958563) (lf 958563))) (node (node (lf 774698310208405636) (lf 95666572099630) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 98962489573428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 5534662810227242549260) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089211) (lf 120956614574106) (lf 2089211) (lf 2089211))) (node (node (lf 87421443301523) (lf 1106040) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 17046683724) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 8117396131735627300876) (lf 14564384921) (lf 14564384921)) (node (lf 3195163) (lf 8117360117232259432486) (lf 3195163) (lf 3195163))) (node (node (lf 51131384569877) (lf 12482723868) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 124804099375118) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805324288199) (lf 127552879132686) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440975) (lf 120958896275516) (lf 3440975) (lf 3440975)))) (node (node (node (lf 139271) (lf 98965106622492) (lf 139271) (lf 139271)) (node (lf 8486285992611741450374) (lf 102266124582956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 1022418282294476848) (lf 5973352521) (lf 5973352521)) (node (lf 2023635) (lf 1153012774138593302) (lf 2023635) (lf 2023635))) (node (node (lf 6420178585566483398790) (lf 442375) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 846771849111306380) (lf 15301640246) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728659) (lf 882782497342128140) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 7305739403486046912544) (lf 2089087) (lf 2089087))) (node (node (lf 5972959257) (lf 981902375437156438) (lf 5972959257) (lf 5972959257)) (node (lf 846777897163571364) (lf 125358956118106) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126020317460381850) (lf 108861046964236) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309863) (lf 114360350015526) (lf 3309863) (lf 3309863))) (node (node (lf 88521357615247) (lf 17046683676) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916332548268) (lf 124807186710548) (lf 103916332548268) (lf 103916332548268)) (node (lf 13282128667113555558440) (lf 10334978068) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440987) (lf 120960775323736) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1187973) (lf 783713199668314119) (lf 1187973) (lf 1187973)) (node (lf 11879653543) (lf 98967723868206) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 15235252284) (lf 6107537483) (lf 6107537483)) (node (lf 16980549861) (lf 1153042460952985622) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 12483354682) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904783) (lf 138546787385398) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 7010456379322219577356) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 7305793446681575456800) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 10603446300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279136309) (lf 16912449656) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555735073) (lf 7305586271203111387150) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506485) (lf 1153025970023153712) (lf 3506485) (lf 3506485))) (node (node (lf 53328528793629) (lf 119853210615836) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732412989545260630046) (lf 1044959918186889238) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 811083) (lf 846766893925957652) (lf 811083) (lf 811083)) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 86869472100382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495683) (lf 1022424878290599968) (lf 13490495683) (lf 13490495683)) (node (lf 8523735087) (lf 1044938474622779412) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 94566926254124) (lf 10403045515) (lf 10403045515)) (node (lf 11745452171) (lf 102266661453876) (lf 11745452171) (lf 11745452171)) (node (lf 12322920481182758551566) (lf 16846094424) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139654554501334) (lf 7010609509406131847194) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 945853788618670227) (lf 786437) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 797232803100295312) (lf 1026922976333529146) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 6494001588452941152268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 7674674287159932289060) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069845) (lf 98964099989532) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648939) (lf 1022405085738827788) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598678076773038304280612) (lf 101164599672846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 120958627840056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 981871586628550686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 15235055652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 974931) (lf 6051252714582900473878) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 12080685108) (lf 1171471) (lf 1171471)) (node (lf 103915728511147) (lf 1035926878395613236) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 7674485122781442850828) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 14020088513050675347548) (lf 6936714450018637217824) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7895918115861830975622) (lf 17046683653) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 126457662455886) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191374922) (lf 7231970430594467725324) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3178785) (lf 7231952430489609371686) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 102261024309276) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 1022420479036063758) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108013067185963206) (lf 747680004065902612) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3342673) (lf 108864402407486) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335877) (lf 229381) (lf 335877) (lf 335877)) (node (lf 1384489) (lf 117659287601196) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1022420481854636088) (lf 14027399367) (lf 14027399367)) (node (lf 2056371) (lf 8117396137233185439766) (lf 2056371) (lf 2056371))) (node (node (lf 7600842271574514024582) (lf 117656670355510) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 17046683702) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 9395404812) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884832075838) (lf 8560118000500578123808) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 1098981675319574692) (lf 139652607492186) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332555816989) (lf 1153040261258608652) (lf 53332555816989) (lf 53332555816989)) (node (lf 3408175) (lf 17181229094) (lf 3408175) (lf 3408175))) (node (node (lf 105014166282383) (lf 126450682920988) (lf 105014166282383) (lf 105014166282383)) (node (lf 138551150149804) (lf 124809334456340) (lf 138551150149804) (lf 138551150149804)) (node (lf 15638257865) (lf 792721498568917012) (lf 15638257865) (lf 15638257865)) (node (lf 3318163) (lf 17181769832) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253521) (lf 10603446277) (lf 1253521) (lf 1253521)) (node (lf 12416524453) (lf 102266258800686) (lf 12416524453) (lf 12416524453)) (node (lf 14698537163) (lf 16845881406) (lf 14698537163) (lf 14698537163)) (node (lf 16443547829) (lf 6936696432321592819738) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 963872583764852794) (lf 10805715085) (lf 10805715085)) (node (lf 855780697969082510) (lf 12482871354) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 65426915254295) (lf 6125039685380314759180) (lf 65426915254295) (lf 65426915254295)) (node (lf 3178761) (lf 7969885240535582031904) (lf 3178761) (lf 3178761))) (node (node (lf 120407194820747) (lf 94561624227868) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511308765289616048152) (lf 1135026961187029068) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401323098144) (lf 6789122473134578204686) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473719) (lf 120958090969136) (lf 3473719) (lf 3473719))) (node (node (lf 10625756950164884652056) (lf 125351037239324) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 140200551768223) (lf 1022413882771505178) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859787) (lf 828753594659684372) (lf 1859787) (lf 1859787)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p33504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eee381881b0f75449e02683028e97206c3a5418d82ca022a0c5c18d004a062a892c28f077e0e4a891c31505fd44861c991190a8d13d6134822689db13b432784f4a23f15ac88ec1f70b01446e209840d09d54056358832902e240542a091198f261e7c3ee51178d6e1a64373502b8d660f9c86947d3a0561f4a87dc69721f541c635c856f20e14456082820c8f83208c3e04fe389a63f8a81bc6b302de158c81b51138f3e1e4a888c77f0ff7203c3fd50218bfa40843c750758d660f9c83a510f8d660ca41f2838e907b20f43c486db8d5e1b6c320838ea21b40c4417510b899214fa884c6b302e2150a883c6bb0da219441d55105a11e1822881c8330fc5440641787b3907e1eca83cc58b20f143fe34686170db143f607d80d8a1f704bc1b950918fce424287cc5690c2a02bc81350f7833206ac6e84fe98b8e18aa7f3c6bb1fce0ec47f483310666428239ac82b0e6943d63a290f38e0a01b27f3c6bb0c0e0a841518fe68f07206c3c147878fbe1e1a878c4c90a0543be35d83fb0dd11bf637e8758a1db41dc36c50eb900e17f2874c47f0c11439e34d86e4a13b1aec3328331066642742ab46f78dee20c283bc5650d6220f442086fd0dee20bc3ea90770bda1b12844c6b108ee184484450e58dfa20bc36050e3853a1822870c6bb053a0fec37586590765437e06a84aea1bb194486dc66509dd436641f87d2a1231ac42a185410be6424286bc6cd1e1d1b7e35786dea1ab1aec15181850761434e34886dc8fcf1ab441e88410dfa1bdc41787d521a51be637c87e6a1a7150c2a085ed0c721afa868c1150311433e08a8144a19b0fc41248f4ea19719e427750c983423532863cf090af23f4a862c4d509ae00c2861c6bb07fa1baa290c6bb03023fda28dc5210cae146a860c61f0d5e1a441f886daa17f120423e8030a17b1abc35f876321771abc34686170db542e614285e68b6b162c2da50b78b2210f434e85c4a16b1bb437350b384f609d42d350858bfe09ec13a9084a16316442ca8256a15f124c83787ab0c86200e37e88030bf920162fe82e7100a20cc3af50ad8d8e42ae2fe882f107e200a854cef905a20c5412b47db8df21f6a853c6110ac21abc85286bf202f20bc37e87d3107a405a852c47b0c3a1abc31a86390db240a429f50a390661f52850c4852139427e0538183213b120c0185029a0521f5284dc02d031142663339097814e105408e8030a12b0f4c1685093a0f6210a848c63f0db1423e2c985950061423634786d8a11720dc3d7c80f0f5d422642086f70faa20f437e882f0ac21afc31c853ea10f1abc36d50858cfa169a841c58f0cee169a6a7cef51c4e069c6a7508181aa41fe14e83f905fd41f614e82fe8ec741ac41e46fb8df61d8a83dc8230ff10e0e1c185fca0f310ac2da5021901e201a370d0210dc141de35885650a7e18e4361507586520e3a839c29106520e5a36cc6af0db141c633c86cea0df14fc24987d3107e1eaa836c7d320d720fc4174761901e1d82834c0df01ba009403f813e8e0b20343825067881a11021b0c03f04ea084c11f435786ae19441b05065820a083a05bc03d059a02da0ffc14f021e04940ff90638e46418641687409e0713642a8405f80c6017c04880b082eb001c00481749dff0cac1d54efd8cb2199428c4edf9dfa3bfc2268f029da73b7c76582731da53b7e13782711dbd3bf622784571df9417e2dd8463209541762c88608a0b7084c11e50598d020d6a82bc58f0b26109277cc27704ea0b4277bcef7089a112c77c4ef79dfa114c77b505584320a92829c6bb052e1822825c0512095414602882790115413e137837ca09b020c040806f209709640178442a093014c231808aa08f04742698188a08b164435b86990ccd410e1689041807a02da3a4c82d0e9140f613a903ca07f0584106503d80a2084c12c503b80a209dc12d47a38026001c000806d085a1bfc41587a2a0731ab43c487910dfa1be441787db0a82150c31c85ed0d8d40de1ca86470a8940d6357869107e61b822f5c5eb0d8e20bc37e878910220e3c2fc86488bd717ac2f78649071e204c411878ca01f1ae480748098f6217f437c8808a06705ec0bf80309ff3136435c8ff90aae120c2205031907e1e22817c6af06521a441cb90090db540b6809857aa05720fc3f050298dee2102813c4b708e6124a105c20b0aad409621b8030a04712dc2c0478b8d5e1e2c3c886f70df221043ed86d90be6150a802c6152009408680483928b43162433a860f0b41407e195835ea03b07b417981ea8b4b163c2d2501b8e5e206c38c501984420c1415a50178d5e187423d86d90c7e14fa80ac171072d404e7f687e0a0231ae426c900f88fe153a806c6b91ff1402e3398613078a1b02804c841200f20cc3c55005815e0ae2801c325071d168611285a09dc30e047705001896e15ea7ffc6af0fa61f5437e86f7105e210435f85e90db13fee0b882911ff615027fec3770d4d3fee32383969feb1abc36e88410dee1f5423b86151fea190c29f4ff988fe3fde26c85569feb1abc30f828b0db617f44208383906620121c0c383010a0e027f9c66b0c221b027f8c32907293fbe19882589fdb20fc41e4feb8cf21b527f4c5550cca0ec20ddc0af03753f9e2aa820b89be13840184209841201fc1054fe58822111a7f1c56f0a9d3f86239842b0935) (ReplayFast.packedGroup 6 0x3f861f3902e9e7f18647f04cf98b16464a41fc1ab19f120ce35d8f3e900f06a4403482d8d66400a415c047226d208e028914090430a0c896481b8d5e41aa40cc6b32249205e358910a89eb00e427a4815809e41a2408c6b72169203e1f19072901b1abc86947ff8132411a1c9c6b3072516762c4859c824b00dc09245b18b1616c2114c039045108ae01c822a844f00e4113441d8076107205ac035016902c601a80b0816700d40594135808e04d2099c047026504c60238130825300dc09440c5808a0312063c045018d0936024824c849f0124127424b8092092a095c037025508b601c822c824f00dc09347f58d663fc2217c04b085d10b6025842c8dbb1abc36e45b38b1616ca3f6c8330fd91c1e41f87068fd320fc3fa4017901a005a3aac80d0ea91d36406874c8e1f2034387476b901a1daa38dc80d0e351e9e40687a68de7206c37947a190361ffa3cfc81b0f411d4e40d87528e5f206c397472590361c923c0c79f0f011de63cf87788ebb1e7c3ae473d8f3e1cf23e2c7e90f891ec63f487b08e771fa439d4801901e43aa3f7c82310411dce41187728fbf208c3f7479d8f3a20023e8c79d0fa11efe3ce87be8f531e743d4479b8fbe1e6a3b6c7df0ed91d5e3ef87568e9f1f7c3a746f1905a1bc23cac82d0f291cde41687368ea320ac3a8464990321922405c8170c911c2640a86488e0f204432445fd901617f2036c70900d91c06383806c8dff1c0403646f58dfe01b200bc6f5002d1bce37980168de31bc400b46e187d6187c357816f05221b823c9c7930f3e212484347d587da05c41c886470d5e0e4c2fd86410bea421c42088330faa151a1c7c6b3071d0e5e359839687231acc1c843958d660e5235fc6ad0d7d1b1e35686c68d8b1ab43624ff38d5a3fca2a1c6b10a85151e35885468a7f1ac429f45418d6215022a2c6b10a89167e2c4859ea31b014c8c6518f80a6463a8c5c04d231541860279060a1fb013487e51238526448a873c6b721cd02de08080b69fd71ad47f550b38b1e42ca833c05320cd425614b9094a19f013c867519f8c3a42327fbc6b91fed3c0e35c8f029dff1aec77f505b84ea416a82fc27b20bd0956028825484af014412b425980a2096212ec05104b9110e0298442888f014c223444180a6110221fc053087d111602984449fcb014c7f246e78d6e1b9a374c6b70dd11b9635b86e48dd71adc375425b80a2096a11ec03f04793fbe0288fee8aa71ae42a945518d7215421d9c6bb0765155e35c85568a9f1ae42a745558d7215527f1c6b91fc51b4e35a86d2817700f405d40b9807a02e210fc595043d105e2c9841681b7013406d40df809a037a2e2c5910b8904fe027813e8283013c0a04145809e05120a1c04f0285037602680dc81af013406b40d9809a036205ec03d017904f6027813c8b4f163c2d345a98b1e16a22e1c5910b8517062c885c08b7f16442df423b807e08ea121c03f048508fe01f823e848300fc1204425808210921d5c6bb07550eb635d83ac875f1aec1d743b18d760ec2805c6ad201516ae2c785aa8dab1ad436a46d18d6a1b42367c6b50d9d46460269190a30f1ab48c350b180a242c282bc04120ad467606b80a12337028c30440a98cce047c05451998c020a8c1508667232f136c26e8030815318042ff80a9211d46560168025090d3ebe7d785af1e8d464e30b85b2a32303f4252918aa31f128c8c6c4110881462e05180d8a313013402882fca30f1ac43598b1ca30b183c11282b4a307014c28d51818b2a180411f82d2a2ff11cc25b849e9ea30c748b44dab9b560b7c7a8517d89a213c28bdcd4b1c46069c778517982c6083a67cc193034e33e28bbcb7308562d428bad175035606bc66f51759c6a069c6b051739d8237b41a08edca2e3341c6f281b51de145be6d48fc109323efa8b6c021004606228b5ca3b16ce07dc4ea5169898618c23f5c6ad0fd5459e2c5861b0d2a459a881c671052220f61f5883c9063440c4185167849216ca41ec61f0f131ab441e46fd8dfa1e228b2c6710c161b0635686c0a2c70a5c1695161a1ca373a3adc80f0eb5457e0cd8bf89d8b069c762515d80f2456e03b820e8d871ab436150038522400a8acc2bf0c11455e6f88d1103363a22835c4c90a8120f6360906b10791ee640787b8a1cb201c682819b1cfd201e0c981a719e91fae87287888a17142c33344898c1a19d42c486b305220c941c787890f1e20fc40787eb100e16742fe848b09122eaa8aac3350ccd454e359829107c60e3a3f8c3450fe2203c3ba5151807a00fc8a7c31505260b4a8a6c7610f1d452e1308c549e7f0bb417983b28ff300fc0208f111e86166c79f47b78ff2208c3db5149901e1fc2203c6b70d760bcc203514794421ef61f98ac0840312fc10087bd101a1d12381c81b0e0601b23ddc7bb00d945163f788231069450e0ae808aa2830bbc12b513f8a2207c2395c82b0e5544b60b0912ca27b44f452b83bb149544f61df83c5153d44ee52383bf14fd44e6036870310361da418747c98f921c8e41687228e3b0c3c062876d0fbe1c7289bc10d026541860af813c8e174184385477d90461df289ac6751027208c40986488e2b20ac38a47cb8f96206c3a151338ff61e3a898c82d0e1544be0b1912d820a022a895c10701151dee803877aa253041c10747cd8a661c1603687050f99)) (q (ReplayFast.packedGroup 6 0x12c0238e6c8edb1c043b6830c915722ec45783e711554d662bc8fdaa6af021429c535580fe14e29a9c131002a092a9a8c161041d4d3e2318444a69b192c32b84eea697058c9a293498106083a9a3c3ff0dd14d160b18538a6870454830534181fe45e299fc4510e054cf630382d0a67719ec36a47098ff61c2299cc11b0ccd4cde08681268e23199c035c217047d01a613a825480cb01a4032806b044e1d3c3948711266b049400780b0a59f01a40328011002a4b3a999c51102814b3e05892cf024d4cc604c80b8849f093c3a88746a65f2d94599856716ed4cb603f84c4a657025c07b80d88db71acc99488010f1e211436d53298c7a1914993d087264b40241c75323820602e2990c47f0aad40968cb93070a3204ec812531f84fa08fa939c55d24e5276e2b0856513b540fe082903ea63b2acc53583b7161d4c6e20180d508094c6626c851ca62f1fbc35253158d1214a428053138d024314278459d8cda1a143528825103a45247f6859d0bd2421a988c0e701ca3b3a987c0f301d235f2986c457192d101e07d82f3080e40da985c08701120e1a981c08126054c260ae8386a60f465c28e53058cb2199428e530380fe0e1a980c087070d41ce22e9072a5ff414c20152fd8d1a42ec8ea92fb8fde210a97cc211044d4bde165823ca5eb2f9c1a18c40a5e70ef44ca52f1a5e20edc1dc8980a5e3295c1e189b6a5df0bcc07d831ea5db0f1c4c047bb86560ec43dd83aca5d70f24974c6130d894b9e14b92e325894b9614b83aea5c719441d852e181fe02f296fc15b02854b7607c80dca5b71c8c39652d984e2449296bc09903114b5607b80bca5a7187c8434f3f8cf60f4436847b3896e43e479f87b30f554b4633586c2a59f1c3c39352cd853a0eca965c47709294b2686c8738a58f1a1436e52c587a61b42961c6110d894b0631f85f30a7d4afe191836ea57b211c41c86df0dba17a431a86bea5771a0433352af8fba1f6c8898847255d4ae60b3828907614ade34e843d0b7d4ad611286750b3d4ace1f9880ca5630c8c40952af87da1b7c36e85f50c820e5a956c3bb10594aae33d86d0a5531a1c40952a785260b52952c29305fd4a8e1498608a54305c41ca529f87f61baa94ec23906bd4a6e19591991dfd4a661d08666a52f40a42a15295a17e1822949c7690f060dfa854c67f21514a4635f87630db9497e1e0816f24bd4a3e8cc83b0a51b1644945c69d0ccd4a2633f85a4a50f17dc29f52778ce6184c93b52858b8e459a941c6130d7d47be33991eea50318448e24fff9ffe424293fc32b076149f611c85a6a4f7092417352798d3a1702888d11106d949de1e286c6a4eb0cac1d652738fce1b72938c2a3075d49be1f2832902e20e5c2fd9108a4db0f1c33986c2a4d71e5c3928124a4d303cc87ad0f503f5499e20684f0a2ff030c310917ea4cb19ac8db52638c0e0b52930c3290721497e81c8390a4bb057c0a1525b84f2096a92cc5c70b4d44160c281830752441292bc083084949562af8f08a1331b8c84c9052a4a7020c106525183ee3c1a927c4d109dd49368368542a49705841c3524989fa3f32923c16907214916195835aa4873bac7798e8724830e740c5523f8d361baa91ece73038e36c291dc15b027948e639186fea46f08e42d55235864a0e52919d0130afd48c61ce8404a45f13cc0b184670a7148b614b83aaa4570cac33347bb853a102225ec45904e61eec25e52298fb6211c36e52278d0a19ac90952258c1619c435f52238142037a910c2971dfd487e150921d8546431290dc09b2081486611782d0a42f158c2a152158d321b92909cfff0a7e17b42f986bf0ec61b62908c5290afd483e3f187e10dee3fb4906c6bf0bd21b62905cfed0a7e17cc36c4ef584123bd2904c0270669481e2ad816b037548163b186c0a407085c11d5201881a10fa8ffc567236e12dc8ced19d107147f6360910d072147ee34c846108de16fa8fcc269227147de13d8254a3eb20e435f51f38fb6211c87f51f1a14614fa8f7c3c70d8d47b60578d0ca3d707dc78751e98cee1b3a8f3c6a323cb1fa440e51e3853a0c0a8f0c37506b1202e3ed880aa3bf027c06b51dd8dee207a8edc27f070d42b623990aca3b304548ebc15d0279475633685c90d49474e35391d18fde1f5a8e7c2ff06020a6c12c51cd8a02472e3e087d6a3930a741d551c7813e037a854c23906b13f7e8548fdea38b41b436347d383ee05ac3e94135826a1cac37a51c38cfa16928e0c6770b4946fe04f80d8a37b04540c351bb8ab611dc40b51b989a6153a8c0c55b230106ee0fb81ba8fa715043e9857ea36f159c8dac6110d7d46ce25b8f3ea3570a448d551b18cd646be3088561232646b683686bea3570f0436391a9a21a0e4a8d3c0fd01b946963dc87d8a34714a47ed51a1820e081a8cec6f90af5464e2648561230311dc29f50ad8d5a0a441e090aca28311ec29f5137805a04f2896c11502794496380876d062142f630885672179448628d851909ba04f2885c4d90a9d43ae30586c6a1a714a435150b585220e5a857c0fb01b942a67d286a11fb541ce2068442a0df1724351506b8d6242ba38ec0e70e3941a63599120a08f1ac48374ffb87d23fea2f5c6ad0bd540de026919ca05f163c8c0501588ee40da801c3e520293fe602890a883ff064c0ff420b8d72082a7f8c0531ff1) (q (ReplayFast.packedGroup 6 0x962a01c1ad17354ffe1af8380988b311462e826318a93116138826718894fce63c81a90799327664a85791939456e5ee857917b5329e6118193180d2fee075809117f5324e400878f0729309e040807f07112ffe043808907112ff638a80c497f702c438581fc94031cfc39581308b0f0ddc4d2448989120f542c38bfb14022ff4616942727fe2aaa5fec58f0b2216548ae93f3041e021c042823f0bce50445554a018b0e50542c7859114022d8a5fdc5870b222d8c24483d522b650544ff8c2d0b0e163c500c5c916c127fe2c78591050e179c043838890af163c2ca94028b3b163c2c88a010b9227fa244c4890b0e50542c78591139a2d845b185c92826329a244c58707a60f541da86550b1e16442e3859d10ae179c236846917f61b3431882cd062a122437383e116c22aac5b18b07165e507c54444898b1e16445b08aab16c62c1c5b48b2f1512185c1f5848897f7198432684ea90af1674044942a8e3b0ddc56a459d87aa50542e3858707a6193438e86cf0dda1672404c02501711676330858f0c9a13cc20c8b6115562c1c5b48ad506ee0f9c2ce471d8c020f54a1385910b1e11bc2f3828505a60a1c040858707a615bc05c8b55139a2aac583809902de30045fd83411795161e1e983d50c02161c2c785910c9a309c25a8857192650bc235941d0c46509c2f3828704f60a1436782d304be156405580b920e2023404c809705fa50ec38e89cf13a226dc4e289cb131e1acc30684770c360a4440484928e3b2fa40fb819317fe2ff45dc804905be1c72a1dd3ff17f2265454f816f155150e64ce85c9133550de2cd8c1ea83b50bc613941d08d6415aa1ac5c919595076326941d0cc213caa0ed42f19260f54366862d05920c6c617941d286705941c4541d8b1e18b41668c6f17d2310ca0e8bb50682069c4cd543181e24492a17cc27285b50ac2329424a8571984326905709e1504e3668cb299270f546138857282a19842c785910c9a456c8bc820f010e02142f38c930d9a13ba651c6550cc21472613d41507aa163c2c88c2722b645749f99179041e021c04285e719461b346494ca38cc219342774c939966328c3508c6e984f309c649858f0b2218ac318831b194b11bc2f34c938d9a324c6154c9b93a217244e74c99819612ba649cc950aee3292613cc990d9a324c61394131849324e64985790aee326a649cc930aea3242a14c5fb0a89509e2c78595050208faa12c6610c9a13c2a11c16f284313242a0502f863a18c242bc0770102040c084902e90a7214c42b808aa83f186c2444c99994632642bc8c2ea83b163c2c9862b0c5a32cc1648c430b36321ca0dc46508495056a0a94198d9a32baa0bc31b050e18b2a0ac3d30c9a1b3c37689d3076a2b6c2ff86610b222dc45bc8b0d07ce42ec420900724c2059c0b7855516b5504e2b98c22a82331045f3834118d94fde4208bdfa00e0e425d7d3f7184e2ebc0d38bdea7ef4fdc5cf81ab17354fde0d781b51799456e9fb816122b5503e12c82faa81b069c5f3540982ca022c1419408a8170d8417d540984fe0b4aa03c103098950160bf817b211d500e13f823ea80319d42cd8344a7ff306c60a834117994ff618a8402a7f7322c64e84fd17e54fe60f284b2a7ef4fcc9a853f582420c9c1a344758c1a106c23a8494994f329c0d58be6a7e7020408280ff205d4fc6040820ea7df1f748898390a7db11ec2a153eb812e02e29f4c6ed0dc94f9e1f086eaa7cb19dc36a527d8cfe49f2382c7050a614f8e10d8334a667057c999496f8d42166c4b753e188fe12ba9efc5150a2e199a9eec6a112694f6e13c8258a7b3084c11d53d78202410298ac4c926294f56691836b19d94f4e11f8361050217029e8c33105420eaa9e7c5c523ee16fa9e6c5ab05021692745ce8b1a2e066c6fb53cb9a8a3c9c1568f70a6eb4dd42bf53c99b0a392c0e98ef2a78f013c02681f2a787060484e93c2a78b4f041d853c383024f041d9509d8cca42729e0c60705420a8c10553bf820a45e29dec28702c20e229ddc6ed21cd4a6e34e929aa76f164434e92bb89a24aea940c68f09924eda8c9d1930ac24a029dcd2050db14ede2ae9212a0db41b42a253b58d7e41b48a053b38d12157429493b18d7e4ebe8ee86a2a75b10f495b93a50a461714830827b005609529d5c12f1c954ea60ae81428fd31fa441753a780fe04f284ec557090a42729d2c43d0d3a14629d1c4730935148629081810c0e0eca9d0c56f1fd54e7e42187ef0d454e760c09320a7371bb4368539984fa0c7a9cbc60d23c14e5638680b0a72703b418580b122621d9a8f2c6a323ca16c29c8c32f06bd4e3e84385f5071d4e362ee862aa5f74bec843538b8502090a383c3230e0d4e262348424a70f1f6c41c86c4a70b0a3c1c7521d8cca4d8c90e83b0a707120c21251e1908a210c8a487ef0b3e1a9411091e0a70319641d8537f84720b429bec4d10a711fb63f6881ea6f70b6416a822f053200c29bcc3c1131d4dde33983bb0d814dd680986d8a6e7065c2bf537188fe46e294dc6bb25354dbe07281c303f54db60a0936b8232045c3335369812e03dc05c53678f521c7a9b2c10d02514d8e19882a107614d860ae827907091d4639587510262092c0df82db01ad4d7e0758035008e043437f872326bb069c093535b821e064c0934e6d88de22ee2d585e6915f) (ReplayFast.packedGroup 6 0x3f82a4acdb11fa212647e5472182ee1cd43905337828e4cda99cc5c10885047608e9338a7e302149f85493858a182204ac09528b552463d4806ca91f1c640635313804a008c00d802b262552362d185e6a91705941c3548988c6110aa43c46f0a7152162d2823e940328040fd548381fe02e2a40c12520c607ea059c0ff2081024604880b2a8ff03e4106547d811e038c063547b8e82080aa3cc115028151de99583f9282551d62698550a0870264821533f80964cfaa39c01b0046022aa38c217066951be00c802101150d561aa834f0ccd4cd68989334a8db01fc041937ca8d711ac08384c4a8d3103c2125467850e179a9adc14f26b5519608e84d3031d518e04d809d0c11518601b82030e821d0c39187030012049aa2fc5a30849517617280c4a7b309d49ec545b8932031a244c0370911516620585af085d515e0f291de816b023c24680b48da719e4369545589a2148aa29c03d01fe022aa28c4a50c11513e33586c0a89b0f5499d53f9a7f21ba2a25c4a90c110bb61768608940b13f409942bb84ca2812159c2b30bde0aeaa24c4630b7646323e5c1fd0f9614c2a23c7010f0e0df23e4c153024e1f2429854458d9a1bba9a2c02901b5494e0b192532689510e01380d684570984108822aa1e70a1c13f85a6800b1e9c87980050859510605082ed01b550fe0fe9063024d50f604a80c4900f201c663819719a550ee33d8677047d4fce16882d7020202e29b7c6010b1e165464d80b90102040411f82d097ef13f45fb5349981215e4603526b9ff2265264dc6011935451e8a38b1115be0f9451e5147a28e0f9c1f68a18a2970f9c56a505787da28527fcd26b186a317c1a18bd4978303945e04c9b85ae4c7c16a4c858cc2193420c84f099030cfc0a88124978b051c0868130940b0d8c1be49df990232142298c969047326c8a58c408f2b0d0c97c45cd82ae053c5ee4489a1e61c9c09343cd89120a9c35e85cd1046277c9a4943b27e650f47fc815520ae281462e8c1104de03c4a1f83cd0f321e543b5874106164dbc0fd82db178a06fc07b809701ad50fe19f8be6a87b122450353f389124d244118a070b9a4d244ef8ff906364fcaa1dc5cd0c9a1224300866305ae0b54a1cc35b263d4d262448601269250e416b827d05a950e69a4942b81024cc29a4c58f0c9a12242e686010cc616549a49439020250aaa1cd331091217342c7864d0c02198c2ca942aa85f00fc01e82d6a85750ac16b53498c02198c2c785950c9a4d22a12d0f30d421e141bf53f38912277c41185cd054e1af4502858f0b2a31e460893f3047e310419e8994a7e731e4331858f0b2a193419b8359079a4bdc3cc8bb30e1e42e607580910161415e5028c789ff3281463649df8b9a193424486d10c02198c31282d106b6509a411c58f0b22277c7fc90b90b9a193424488231ff21804331835b263e0b5c080917920ae30b298fc58f0b2a4c7a7fcc58f0c9a122433185cd06b618042ca82d505a2509c11f8081010a4cc410786630c9a0d6c60d8c1d185a2fe45e6819d067e3fe24efc5930b1e19342448823157e173430086630b2a02244ef9349a8560b424efc46b08de0224041858f0b2a3094616905725ee277a82bcc1d18361804331864d05ae0d6460a9331067a2fe45e6819d1ff130960439348957f119c21248238b9a12242c785910b2a164ca1293f3084a022482b88230b26163c212845d08d2022404380830cc616442ca864d041e0d6c60d8c25185a305c610823f24d61a842d78abea0af122432685cd284a4fcc30086630b1e165482b82d704fa50ae1ad823ea0af198c30084890756193436a85cd284a4fcc165810106b24cc482b80870ade083ca1d53f38c02198c2c785950c9a0b4482b835b011208fa980c3ff0dd549ae9358bd7067a2f3a935c33f068230da60fcc730af231d22e6c5cd0f2f16442c782872602179a2e6c601091216442ca94110c02122432686d128561e5c60e85cd182e307c314810318324cc405c8bf9012e2f345dd82fd033a0b7c4c74c1f891219342e6866324d51e5e2e6864d0912198c3cb8c1f24d718bc16593fe9ff3163c2c89439133d326e13682671861320622c84551901307e0819331140a281e50381a9032e2f2a503cbd70326300a502c58f0b22326c4e947978b9a1804244864d0da20a9c35e8c790f2e18a408182d12662215c608833717ce0674087814f24d64fca3cbc48918f2173430085910b2a0a9c35e862f05060b2c18e8ff91882315413082110f2e065c9988c108f2f2734a0a816507120cdc113874b0f2e0f322e6c64d0912180433082d704fe17341c3816509e117362ca84890c020b5c13f85910c9a1b44a1582d5062a095c42b83370c52415c22484670b9a30746168b9f179a308c60b8c25006a06cc077804904ce054c438cc1f0dfd1736a01942f1406456c01b814f02561c9c39185cd10db03ac0798baa8b9b163c2c885cd140e21b450285d121e51736a1e8a0910e21734879543d8b92175443786fe94071674501542fa82a2732386c7030dfe1c3499ac7232669307e391812a93bf163c2c88c1d185a2e7c5e68c23183e06cc24689e113be17244ee542b82c2083c08280ff05a9500ea018ba9034e2f5aa01c1a92805507e010806f017150761418386a82b325c2bc8ca0977b01240228bbca827025c06d54119df2)))) (q (q (ReplayFast.packedGroup 6 0x425431285a6900b162c30d82491009572e06a83009f2b3e543668f90ab930604a9255c7849216d2ae2c81321464a1a324c6af0c912a4630f8a90a71f40a48a053298f1a4e3a324d3290c92204c889938f90864e3a994c5f92651570e0f881ed2b83027c06d4a918c3a2a42a6dd4db105956fe28e851b09b61102adec6b721c556ee34c93008dcf1a6c37355b98a9e56de32b86eaab6b3c2c71b81a71ac556ce1fe86e8a0d305bc8345591ab220ecaaa5c3fd0302552aad8c3a30c1156be2ee862eab5b1a6c8614b818c222e0292cc2210cee4962ab8d4b52ae156ae0d98cf0ab534c0c9a855a7aa724f3aad2c3d3245908360b1820cab470fec8e447078d161c1aad0c3cd2545567e25a84b0802f005c099559d8d364c02acdc041007e16aa954c58b2551406631790190b4d5666a3180baab2f12d42495595a142564e2ff8666ab230a5c1ef50a1865a4282ac7d4b10ccd56361d983af06560f7aac5c19b1a15562614e83f9075d561e1959524ab0b11cc40050ad8c22188485655838c422002ac0c05100a617123aac60705a5092e12587550e6155fe0448256aafb084c12b557b821e0492ab6c58b2ad9202603f8808a2ab00b40179154aaf304740c350df88fe437a00bc0170e6155de0578d42aaeb136433355738a8a17ec1c94ee58132063a70bcee5034e385aab8c11d031d1e6e3cd8732aadf064c74c45f78a8a17dc4095535852654d2ab6c693102554161969504aad71a642e05505852a5412ab4c2450b814a76014802d030d064608e81908cff19fc94e52b18d164ac2ab3c0af0c2a0adaab2c08500fe0c7aab1ce1b1a86069c77455618c2a2002aafc283063d557611782d6aab706cc0da8ee8aab3103c24355579cca071c6d154e19dba53847305555833a39f2aa9c29706560f3c1d85221879e4882aa8c47b0a8d553e14e83aea7834f0484e83b0aa9b15442a986650c0e0ec2aa5c3b30c0e1bacaa4c6570aad4b361fd92ccaa8f3a6476d81951a6d33860d481ad19c1551623b8544aa87518c05c5541835206b4668553fa7e6026416b553d820202f284dc029213545ee1fc9516a2e345ec8b881ab035e3352a9dc5c70442169aa9cc053087600c2a9bc15f027d54d616a9369254954ce027804d03e154c677e90610a4554be1c3835caa5b4f0484e83b2aa5703540f753cd8b564f3411d55298ff616d2a93c3152101549614e83f9076517f623b85fd1002444c3ec9014aa4742348f8c4c923e22102a90c7db0a85547e04c80baaa3b1d843bf5219852a4862a8dc15d027d54662e383750d49545e14e8efeaa2b032c25853c583024f129d4d3a906b5544e18a862d05a2171c11095118c1619c42cf50a18cca0cbc8508556a1ab0cac86a818309b2423c915550f8aa2154c270950d890a00c2a85c4df0906153a926c4770ac249349125509a7fe0d62a83c03100a6538aa82c22f043d443e360910d221d540e14b82d0aa0353dc9b14c938522186c3598c92a223092488894ff8b92459aa7ec293062a0bec1b082d0a9f705c436f86dd0bea17cc31f906888c7118c21f54f988fe414aa7bc02700560622a7ac027052a4fcaa79c0af0786345a883c297220d1d763ae883aa40b48148435377a6ee443495654f1864a0ee49235385864a0edc9c254ef86ee1a2c3525461829e5182a76c59125294a3e35d928ea20b1aec882506b88ee41aaa1fc14f287d001602580048fa7157c3e951998d7646620ddc5690375411e23b90469ff71acc7fd54e78d22539a5fdc19517f54d7e0a4935e9cdb0a1c73653298be24ca292fc56524bd07fe01b81fea9cb0ca4a72453388b614ca095c151025544ae027912a812b03a404a545b81d2516aa2cc45528b128160a68a04816b03a405a479584c21e529aec14f26b94bce1db92f2a99715744ed52ed878a4bb28eac68723a953060af94caa91b0a04a46547788c653023cfc2810f3d4cee1e8933a81ef03dca3b545f850e50ca234c46928bd4be613092f8a173065485c52e787a64b9a97bc27d25ed4c460749310a61f03d49874cf98d1a33e2415c1471055203e359880e97fb039c1878bfd0ec9510607d9440a82703dca0954eb8d321baa91bc67f246d480622e9200a31f117c8c7506788ba419a82dc03f20b553a606a8302a9cf0f9c3c99074a9cb0a3c1f3838ea9c71a649e754e1838e367aa58c32f2961537e0d38e0aa9bb0c5495354dba22620ec36154d982de150a955c3d52555535e2649068a9ab44641ca54d38a8653468149086a99f17a42f79326831b0a0c0c654cd84fa08eaa65c5130281532608180bca98f19f42d4548d88d25232a62c1e1237d4a2611d92890479466e07d80db2882466aa61c29f233553062dd84408f3f168c11f453382b21a84299441d80761e7c381800d083952fe0809496a59f03ec8ef470b8c0e12ca032d2cf00c904ae1a0812a84071c2c10154bd82064cc2a5dc74103f550f60e1943c8e8b1dac3a254b9820e45e2a5bc0fd01b552d605380a50c1152ce8598258a9630cb401854af82121312034c21300d152b607e84c4a957082ca54c1830061123e30884770ac2123a895c15b22551dee19483730ef60e3a915c6bb2455529e1ff86e6a94b0cb419790bea94711cc24754a188be11029aac08326a9527e118821ea93b03e48df549b87720e42a4cc0ff292f02648204fe18522) (ReplayFast.packedGroup 6 0x4da431782fd020640f405c859128c504ce25b93a2802f1a2cb37837729de0dbc1b686a7029a04cc13387330e5a1c8c09383490072005c12643798d161a8c1bc86a6acef15742b38a6eaceb184430589dcace7149427843798d4215fc2bd80f308b20de2b38c4b50af51d163a281faa5231574948566f8092011c1b954f1a6d212ba324c8430fde1a9c42090070ee60ee4a789327068a19241a3824d09f61ccc415549b82de526ab36d463264556163089584acd7109427956698c221584948454facca11c42a75667877e1b6ab32c6b30c3e0a4440056638cde53bab2dc22f29e943d642090072c46210c3f7877d0ee60f9c345832906ee19bc1dc965b068e53c41b6836f264e0d14294882b049a1cca123c23906ad005e345836d06de1a9c123814d002d0de61bd837921e959860b7855f0f16533ab2fc5291ff959760b39320a6530f9c345832906ee19bc1dc93290ee61fbc1a2925929dd596e1f3868b06520ddc33783b90d4e1fbc99455a18d6a5682b1fd36903d553ee20181eea71f119c27950698c3a58fc9c790691089534e253851aa71f4e3cb1f54cf872e17d42fd94d2a0d3190cab04bdf8b8e1f26336860d0b3d14c63e483b507ce1b6c298902b1082401c9308bdf13a93bd68b58ef48f9341a41da83e70652134c99081670f920e42834c3b507ce0ca434590690db6533c29894fb0c3a421c4228841108e1ebc80386f924c2275459a93f7896e4fdaa7dc3b50db614c45a1424d842209329fbc5692cbe409a834c531076a1b6c5b347d58faa4024a7d4bdf82de2d7244bc293062a0bea2a3c5f30a8d1f1e06484c48db71a2c335963c8a6314c43368639076a1a2c9fb86db17be0f5435a83e7130229942c787c70bea17cc3ab906914c11f1e1f394e7210e2104144900721d249840b78a608db71f1c9fb83b517be0f54345832907ce533c35a8a5d130218748438841200e49840b3816f14c215bc2698f03112e1b6a5efc7c727ee14c4337868b2cc22f7ab2cc0d505f91f1e9fb965b0f8d590e2b794748f8f14c43378aaa8eaf15bc9b84531876a0f9c194868b26521fbc3be8773264e1b5c1c58649098e19e43e3833706ee53bc1a383450a620e04353836f06da099c0868147042214a429284ef0ab23e541eb8405054e06fc3ab81328f8f0ed41f3868b06524fdcb2e964317be0f544c08a6102de157c3e34bdf876a0f9c1948aa920562654420816f17bd590e1da93f72cba1a2c1f383290c92131c35a856f2cc20f544c0889714be403c52e861d210e590c42048978d1614a48158841200e41d42fa88972cb215a452d5661876a0ca41f394cf264e1ad453b8a4b079a0a4c95190e9132a11c45528aa30c3a12dc2b49087108a210442387af200e1be424992612cbf06542c0565da7ee2aacb2dc3d514c54fde1da87cfa9ca1f26889884920551d5e399824d8eae1d3c12691d504511f1e3c583908a630ed434583e70652192499487ef0efa1dcc993837729de0d1c1a286a706de0db4133810d028e116c27d82110a621f243e787c70eae1cac12681330c2e4fdaaa2c5632a89590e80396431e0517de0b785f6912f11fc19494e727ee0a241478a0f0c12224c44b9405264159661f394e7210e0a3c4238a5d14b61be480046db94be2ce436d8b2aacaf10f429156558aa2193c367563f8c3a421ab1ec32907ce533c360963d2c7d594e14982fcaca34da417e42bd857a1822b27c48501711c262c5870922cd59363fd9166ac970f9cb11938513413f8630f8fe0ac930a5c16a56478186367ab12c4d90d721a7494596250a314afe1bb92beac8b0a5c18f564382ce4982b20c3c1139958fea679204ac7b20bc2fa903120e958ee1489630ac7305a48fe528b8b224a2a51fc16f147d58de34e85dd0b7d58d61948396aa9311fcaa486e4ac67045c0a25631871e4434363562f82ce203aab4c6992ad158b63b98344ac5705e40185629886e105ab13ca910db1589619690a1087640ca945c4d92515588e1de94e4ac430a3ca73561f84921e343be836cac3b00ac0c3560b89b2582c8065287906a20bc40990d9250d586e9b58144aa5354a43e156198ec6467ab0bc80f2266459ab0ac30104f6473ab09c15d0281584681e82faac1f0a4c9bf542982de50a41cb55c5a056571442185f110255836097816b21e2472c2a055618d660a3c2399560ac171a7421e93a52686148ab04c27b04b514860c0909d0a41581e40d902921195816a5a818eab8b1ac436c88432b8a2102b01c0992905580630e93f69abf578c6af532787d6187c1489326abff52d40c353f782d20fb49fb9086abfb187ca9155fb90261f5c29f55f9817e0c0aafbc5dd0c59560e23d9582abeb03540f8550daa1654342a755f38b9233e2af8c6170b6920f61df828f0c2620f2af7c5f5072957b63099290a35346a436155eb85220e52a6dc3bb29b5324e2c58c92abd303e406c4f898d9a3e22a9ac3152a69579e3038483090a50bc01855e59a6e155605d951f013a1552af1d4c92a7a18c2af0c1811e05577e34d8666aaf31ae434d910b1e0617fc2429578abbb356c3668d5eabb71bb436746db851e1b6aaecc6150db5575e1a88666abab148c230918caba3136435c851d03c65656aca8ff698eb31d4ae855d3807e0d7a36dc61d08e61b6aae8d5991a814f3e21e869d279d573e32c86eaab9b)) (q (ReplayFast.packedGroup 6 0x5c35a89d706520e2c3e48583147a2a3c3d8856f16be05bc1c883e10fe60e048a992a32a6a448c36680a301aa3a748ca818e8fe70f54a9a47b1802e1b6c2c18a8f0526275c3e48a3d079a2da433c86b5128a250419486d5289a1b3c1c09153156a4a8c59b85690f622d7c8748483168a12dc7cc86231f421fcc84191c1059e08c42119033098a041caa347f3951e1ad41e692a313ae28f4a268381156a1ec45af8483128a25045b785c916ea1fcc1c88e9907c240cc12988968fe7059cb2147b1a5460e2c29d816f29363a641f094b52246063c06a91948db70f3400b8b690cf21ad44a2894113ae0ca4359868b076a0ee47f593a1156a2cdc2ac8b5f099a05bc5b785890cda18343d88a8f0522203c3c7878d0ff6560c40994ff168a13245ba86db16a51ec659b860d128a250414983152546571416882d5243240f411080ab049a518c2e385b9218a167c33387f3294a1ec48138b44a597158c96555c585260c54b2882d4aab70434244551988ee2002a77d08327b217023eac3ed0fa9438e35d90e2a9cb0ff49e154cf834e556a874c6b921d14a2e35c928aa8531a34af852b58c1e4ad2883c3d3220d426635d909886f317241bc91d48fe3183c95a82250fe14e8e30785c9256a1fb48ea52598ee61fbc1a292590d5145d68ba8f091bda06d4686539782ce0e42994c28f148d49be194961f0b05408614890210b05491e5578b732556299a8f0c64b27d1454e1bb8ab4a1eb11ac26245bf8d3216fa3afc75f05d117e63eb87dd1026444c2fc8394a0d3160c53b502b843209727f0c3bb13293bd685188168a0b012c023850497bf01ec01f8079070e0d5a5abd51f017612147fb485f896e528a3f4d10d0b051f2619483e5248d19ee91287e929fd19261bb8a768b070ca48a9454f85220e3a298c69d2cad0de63f687c8802f40ac298854f1082401c00b83790c7219a4851868b0daa15bc5ab858316ae272a1bcc54f0c9219ec29886d50ab2005c194868b07ce210c3be966f108e1be4420900721461fbc42286b30ade2d5c42f8981139a27144e5828f0c2a46ec834926f230211dc4e489c7098e190c1bc88010a4a185c9d289d096af0f9c194962314c259845314649802e21048038b57130219245254b57a5e65392324c8430fde1df41f3868b06520ddc324472d8b8e13ee25a862e899b19e4368823924fa091c312930326fe0b6414c80b8802f0a9c298854f1fd615642b786790da2005c4209007214621143fd83e70652133431c866d09f650a42c1c9c52302273227dcb5724fa171c2ee862516b2583c8b38a86899b14c42a78feb0ab2210485184cd09f62734597853d82de11dc2a144fb899a1a2c29888430fde153c1538feb0ab215bc00b93970d6a2104803884522920f9c19486b32cc25714a6789c5139e190c29e860d2cca263c149831505a20b541108bdf04991336345853110861fbc2a782a71fd615642b78679002e4e5c1e686b5108e1be41f383290d66272c48c891d165a2d545ab85890c1a204c9d18b3b099a13ec5ac86db168e14a42c186a30e5a4c9c18a8a868db71ad434e93b7256e10f42e2832d294a1784ad082548b070ca41f388430a9e14c47f5856f0d161fbc1538559002e4e5c5ab86b30b12204c4e58b55099a211c37c85290d4615fc3968197062a3f8454344fb923a246442287fb0d1653fc2e48a8723c2529495144cd8fde1df4345836f06da1a9c35291d509f609142e38b5924f22d1a00bc3e70d160ca400b866f132a2aacb308aa8802f210480383e70d160ca42668583002e2734a4d8aaa8b07210c3f789cb15522d5c5aa94ef0baa43d2266c54f07ce1a2c1948583099a005eb308017138913364e693291555005e42090072146210c3f7877d0ee60f9c3458329237659848c0926f299e265426684cf002d160e4e593291551153e2c186db2cce0f044c085830db60f0433583e70d16153c4e596691389153e36d83c10d660ca434588430a621fbc1dd89951dea273c422914910821bdc91285590cd6162440984c70c161ae42a7898f05260c5416882d5044209342e395109deb19ac9cb46ab852a09522c1cef516a2592c420900713aa588c53588430fde14c434585830cda2db493e82470b8e0dd4355852916cd4e5e93e9519048d160e77a8b511082401c4ea962314d6211c37c88430fde14c41f386d70d160e2c5b386ef0a521a8c2e3862d0c560c5425a8403151a160c7d581971fc13bd64ea8ef516ba0ca434583e72cc22d9a77ac4d12c961a04420900713aa588c53588430fde1df429883e70d160ca477a866d16da08e493e82470b8e0dd4355836f27fe149409696789deb1b5c377964b0d02210480389d52c4629ac49e893910861fbc42287fb0a620f9c3458329071659f41ba824716da579c3518525272e3bd4b128b7329fe54d4546539790861fbc35185250d0224f449c84052ba219649cb8b34abcf1ae449e89390b8e17245b985910d3a4edc196832f0b7e579ca9c82990c1159f63f7877d0d160db435282450b8e49f45b691d524f22dcab25c841200e592c42187ef0efa0f9c3458329156627541bb866f0c9353bc1b7836d04ce1922b3dc40d084959e632c851c802f05cc00b567186ee2aca9fbc4d326414e8e2b488450f5e409c25b88470df2210480393f70b0206b41c8472d8b8e1a84b38862e849b) (q (ReplayFast.packedGroup 6 0x54a621b84aaaa233f140e58db2aa131d8c36f54d1877e58f2a40c3eb0dbd511e7b78da105be3d1a9bac18b266259229a9c10126610e0e1458382a62f181c25483028a1354a428452d98d222b6a887c28f077e443a856c56d21594af60879105829e52027fdd0d920623fea84fc3a9220a54fc117909ea4ef10dc29152738afe15ec0aa80f3288d47d630e86d8a3a7534440d4d2188f634828e0c09f237946b62308442a2a718442ad863f0c6a46b48c050f38ab6422495e86dd0fb618fc8c047e38fc61f848518fed230218fc36e4191a96a06423e9c4c90fa542463f3909124e61b7c3ed86350bd247d2823c16b1d0d35066dc81c71cf533fe2b18cfe9a431874a914cff8c2a02bc8234c698af6109cacf4c658aca3e825bac6850db11fc619187f096df19f42d34b378aba489249fc3050c6120a6342855f26e91eb60b1808b08c211ac258477989ba063a3bbc0270056063a3bac7b909411d4e397875326a51dc604780c48db70b34a5f45e18cce04742a4818e8b470f4c7f544fb8a1e12c2126c9d70db62dec15b8b11049a2d7c269856f09220e048a98feb07a629b45b48b37099b02bc2b495e4892315bc99d424d8db62dec33c82b71622093455a83d109220dd492244918bc22dbc1268ab50db62dec33c82b716220f44922867907a20cac7f59509046608dc59b84cd14da18544eb80af08ee15642c7894512820e1c0b28491151e0a7487183b1212e059c278854308321f643d792ca892319e41e8832b1fd6542411b838702ca1564266849104661dc459b89d714da02bc5b4894512820b6c27d92770b4643140fb84f1147a1084b1545a385b60f4459b8feb099a29b430a8559065619e435d8945128208dc1198069218a1dd498183872496557c0b28cff09e209242d1951116e91dd61e88679248913ee80f8237100e13ec925924489f733c40ce8cc889230cac3b88b3714da18544eb80af16d21244547828b09f51dc605d951f05460ec227dcd33260643cc9a883872abe4ffc68281651a5601a46a08d230af20b848354491966e275c53680af16d20cac14e917b076228f4104951f03ee3412126cb6913ae2cdc2b18337070219bc1bb83230bc22dbc36d8b7b0d1609345a985291016162c6348c6516ea13942ee91c0849b2cdc23b89d70ac60cdc1c0837706461b6c5bd85e116de19e415b8b110d76250c49f868b0eee29b496283d3052e573411087750ee21de416a936909f609342488a8f00d21eb493c877d16ea09241b68f3505c6361a27dc66f06ee1a2c2e385dd0d4a2dd481e82fd104a593454744918b4a106427d84908ef30c541658625151e01a493c8d2104922dd23b8c4770ac619bc0d081b306921dc486c85428eeb088423b85630cde0ddc191868b068a1dd43b887790f5e436441486a72cc614bc29685c70b4a106470591d30336150a8e9cd3309220b2c25d92d91ec11dde59b866f06ee0c8c4eb82b716220f0c05791d304420d143ba87770f5e1d6c39d90f9200a0acc9038b4505160c1451e9081151d474e59b861513ae02bc33783770db62dec2f08b6f0cf21a2c84185ab0b8e106496593170f59178635889d70db62dec15b8b110d16162433691d322a62ad41918b690bc229b41e182252a260d142e385c90eea1dc45ba87af0e0e13245a992b7168a43e459b45e196d219b42cb85890cf21aec1e68b372a8e08841b0837916ea202c5a984d124f21a742f0871090171ac48dd84c91015551e14b83cd07a61aec9f9946305ad544e1e187f0a3a71b6c5bd82b716220f4433c91d3203d54469db8b530c5e132425a9046a3a71b6c5bd8b69056e2c441e88b37065619b433c86bb0d160884922837506f22dd49db8b53237614a48e95277854605f48cac4091dfd1b6e36d89d6a28b49dc1e282252c5a20d27d0c4c92281217e2e387b1aa22451491246db8db60adc5888b3716d215ac35e86ef24ca20dc41c87af0e761ec453683c921f22d1442f84d31f424e7451e4fa188fe06ec0b3855690bf29b405785711ac61f2605d92d52992027425747b196d2499441b91490d7a1bbc1e792212aa60a5ca9f823916de544c20481810ae23f7236dc66b0d7a0adc588868b0702454c55a8323078e1b6c1ef8b690dde15ac6378fa30d8620dc41a87af0ee61fbc1a286a50442171c59b85710c2253e45a2885f08325004a638b6e8db72ad41e3915307021af43778f8e856f005c5b4801713ae1b6c5bd83c10cd615ac361882f2062160c54787c9147a20e437c88370f5e1bbc19482b722a61ec43fa8391051e0f845369123062a0354064862d0c6211b426247b18d0215ac0b3816f16be134c9908b37168a184425b902710be065420c96730b090ade00b89d70db62dec1e0866b0ad61b0c41790310b062a3c41a87ef106e1d6c377838b0d161a942e3862b0c5a0c1418a810914da0f6c309828f1f1e1fd415b9351032a3bba36dc01716d2275c36d8a6d077a0a3c3d8856f16be2cdc0b787f50f221f6c7d047b1802e275c36d8a6d16d21ec43c787910f5e1f6c59b90f9168a3e849b88b5e9f4315a429e4e9982de1fce2af93ec8f63005c36d8a6d051e275c1de87f502ce05bcb218b5e8db7005c4eb86db0f221f6c3d885590ade2d7c29e8b368f631b6c3c687ef002e2da433c868b289a454c55a866f0d4e149429484ef09a22d4a36dc6db079a) (ReplayFast.packedGroup 6 0x30acb8696d9261a163c2c9853318ce318c5d38bd50af203cc01b842508ba318402587050dfe13f43918bed26b6592c600453399065b645e18c35140630acb86930d0fa2320cb6c8c2b175632445ee8bad01e65bec29986ff2dde4d225d5cc832db230ac0fa86a116ca15e48ad8bab2df64da4653934917821226087848897875c14b8547d1986a280c02293dd175a4da45e145339856320c37f806d0e461f442998bdd175a4d6cb7d8c08986b18042c785910b2a097c62a827104e609b41338c57186a311c11e96af2821315612f85910b2a31b4132825918a9280eb888c2b01d6320cb6c930d14065034a308be6a81b50346154a0398565c1c50181a717a9280eb888a02ae0f5c44b89970717b95c4eb888c2b034e280ab88cc2b19065b6464e570f83860252624c04b00923122b86c15702aa319a858c25f2162208a5e0c0f317815c2e01b8039179d2fde6508bf7191d5c2607c820eae0f1a845b2570593be18bab80c5950b26013404b80310cc2198c0ed81d7023d119e2728466ad8f5b1c3184c2bae0230aab81c5ff095d5c06b808c82aab7051caad57018b1e164c61284248d8f0efc36344678cc2163c2c9864d08ce1092b7fc071041d5bf62af8b8aadf7163c2c992578132495c05c564b809e0454b254bfd83aa081a5c6c2e317f92e0ea658b8d0abe158c5c14b8da99627525bfc5690ad62dfa5c5cb8b13da15ac5c6547f83b651fab7cc1d90411592e2ca8593007a592ab7bc27705e242c2095c7410e4604aab7ac2d307ad5bce04780b0ade30bcca2b56ef8e464d6ab75c6cd07b550e608796ea93bf198c32696af2871112622496c713bd5bb604b80b6add7053c09256e987ce29fa3a2c0f10e8a0c2a893c927256a224a659ccb300a218041fc91271967198c65956e7873a0f62b72c28f2c615b8e0d38ba0adc309ec12c56df8e7e07ea42fc85f0c5d5b762c785932db5305e60b8c20adb71174212530da61a116c22c8c90a61b4c3465056d98b1e164ca0d56d782c2419260bcc170b5e30b2b6ac5910b2a4f6a659d6d32a49321e330864d09e5310e6598c870b36310aa1bd43718595b4e0bc817d211d5b461268b78ad9f0bf420456cd96220f8c56f56cb88de5b1a8afd15f2d93069c0ca8bcaad8f0a14ac156ad8b1e1654b5656c598320aac60e4c71975231c42468c72ad8708f41a982d4ad830b7c60b556daada20d2b5fc7df106a402a8afd15f17995af603d8077063d5aee04180812b055ae613780f106215ade30885670d8950dea1b8c14ad6b18041698315063642c2b59c32507760d12637cc4318de0d045f456b18caa1984331865b0c9a07740ec80a8ad5f163c2ca82c92d5b09f411e51e7a81a2eca233c46709dd16ce343866d0b92479c2d94f25867e0d047925591863218b2a14d4291be206bc671542983565642849d0ff212650a2ac8c1b51a213b0eac883ac9a3b00f401f8dfd1a3a069c76156ab90e60f0c46756a9878a0f2442950cb89a2432ab53c4c9244d5a960c5818709a6009ca8656a394ae02bc4db56a19fa636cc24c8fccad3f3f547e784991b715a7634d84d92a615a6e23f84b2ad3301c403a85390d361344a98506f8d0e41bab4bc61d16e95a5634c9580aa1f542c819950e8707184c1c1569388c24ccc288802d087d53d611894f4ab9f0ddc6995531809e014c2914f998cb254c27c4cf891f31552eae7954aad2313f473d551da1f65474174560b83c64d0a70bc4d908fe385cb05549b864a526aafcc2452bf155b6264956cad1f419c28d568d883213b290bc477242d453630d914cad170efc14783eb2cdf187c3c4453dacde1f6c2b2853ca5c70f4c14b92e30da95a262b091b4ad0f184c1e486c6ad0b069c69e5683838636a2b40c5f5210d5546264955099f342ec8498cf8a0f31a4c83c558f8d021ae42ff84852b1d564e35c95930aad565634086b909b21a6caca510f8c26443a937c69524dd59fe2c8869d087a14c433385c526d64f8ab3ec5890c1642ac8b247eb8fd60e522f5c6430c6e18f432285eaab0716442c785e6a64b560c41747898f1259f431d9324acfb421c31a8788acdf0efc309828f0f2220e42b2816f0d8e18ec1ca44638b8a17042088462acd3059c3fa514d87c6160c124914d05cd599e340806904aa09e41ac5665850208f2b30c33105420eca1adc68106be0d6c13f924aacaf1bb479f508da1b23fb42a185410be618fc84345479fda43642648547211959462158f96a0f3186483c564d8906105a909c4c90d1e484a8f7c56d0c2247bab25c099006148a69148542a13f0f3c84f55758d7255d2ae9c1ed013e07c294dc6810656574c94d552f8d0201ec01f80792a5d427e340832b2ba6427a2a7d10d0a9d58f639286f300b20492b1cc401247d3be677c825aac5b09a418587690e961c0c0058226849f084412792f8a54305c495086470a8158ae2b691aaac4b44348b2509fa13e554ab11c3c12c71434e34490d2ac3f0854152509fa13e4882a57c62b295e18b2af9c1390a3952760eb949c849b093456f521183ee484270bc43d0a6207842594d3f9c2e34faaf8caff2bcf005c56655e59602005c567559f87d6567aae6c837106a1fec3f795f306c647528f2c5c923c9567e1f88ac0ab073fb4860520b857203b415a51f5a1b2482a814d02923e908060ab80f3040125d61fa83f112e9))))) (q (q (q (ReplayFast.packedGroup 6 0x2202103c01b003206fc103818707f622ba103c07900ee06fc10387cd0d7a22bc1fd886111e605a41e0885722a20f6a457c7cd00f2010403e923f0a7222bc26984f10c961baa457c04100f201f429c84ed0d7a15c2436c1f7208d215e01e91608f9b248403c8077037e081c01e801b003224e4430867903ee1f342b78919031224240b58cf1015e21368a888928f9b218403c8077040e006c00c804109e6134c48c81890abe1f32425d1090bf64a820e6c1cd1c9520ce33284f29047192c32b84f28fcb199427847d1a7de15023e6c03d0f7f37acac58e848f4b334c6f181951b9d1e5634d93188ea319ac9d9474d91b6253c1bb88c28e8f23b4467837712e51ca630996e48e3f19b48f24709844a02bc68a47058b12200c3ac91848cef19dcacd45cd80a201343038302897f1174b3d4043808a35e40248e55115e2fd45f9804301f603f425f82f5019a18242d7d4490c5d12fe0228d79008603f407d808100923954457825b0b7618ba021c0451af2012472a88af17ea2fcc021849d2896086425f825480ab0154006800b0012001c02b8343036658f49ca44bf915e012472a84bf0b762fd40228d790086127425382770c5d12fe45780491caa010c5fa80451af212745f9902b2895127606d8029004e0284051905d2afe1102021c0451af2012472a88af0086012c5fa8bf305ea0bc417c94c3289639ac30480d908e25124208862f096a117c8c7843f0b7a094412994eb097e2554426849d01164c1c3dc81630a4a1f94725896d1b9221d40d5857a897f22bc25f88dd10960f9ca9c846711f512fe022804b093a18743dc88450db25a5c34888ea88cf05e41999524857703f422f84a7268a1102115c2f12896466a114c4592271084654781ff87da29fa0b9c1c10292280209fc6b50d760f62092c6950e11025e04b806682170b341ef40978832321a031cc8500cd018603080eb1761018623380f300c2038403384190b1e16442ca864d007a4bdc09f8bc12dda30f402680972dee31cc8478c4b021605cc2cd8c9700c608a460382110b9a04945ed8c7b0e520d0c0e2878703fe0aec6318e6d193908a62ca858f25ee30f45ed8795054e52fa108c13f1782013401e8097211e1984331811e80c703cc09f80670b2a119c2c792f7187a05cc2cd8c9717825bdc6258211009a00f404b908f02165bb403080e10caa180433187470e9a1c9c0928bef00c631ec179862528ae036c37283b1263504960928c7282e703cc2ca84670b1e4bdc09f8c3d17825bdc6258211009a00f404b908f02165bb4639806102e631ec11487470e9a1c9c0318bef024b592c5038bdb06860492031c06100c603841b58750845308440318229054e4f5a0b9c467027e2f04026803d012e423c07086610cc60bcc2e69457023d04fe23380e5027e18a45e3413fa97a025c23396f70b2a163c97b80e10caa198c2c8817321fa036c1798833027e12fc1159301186230ec61c96d10b5e2c2c1f38ad8897f16442c994a0845704fc04b8467097e2f8c04b80670b36013401e908f02165bdc11583432dda31da25fc0b7140d08ae03081250e4e1d341158c50827f04fc23341738b2a119c2c792f70c4e025c026803d211e042c25f8497094e05ca2e6c1e705e6035a0b9c6630c9a1954330959308ce5bdc02b80e100ce00ec300858f0b22314461f8c0d17e6322c65682110b9a102c2cd85af28b229145ca87a503ce1bc41d98173164917360df81c501ae0bcc63e4533881610b225fc097009a00f484786610cc604b408f424b849604c2233c0f118b507f612f827104e609b425f8c56827f189c65640679906119c033408d821e070ca1f40679906163c2c993890a6602340338ca104ce5b546264067811a14cc0fe808d027e099c2998c832db230ac2e68c4b0af2019a2e6d6d50a651676a0196af2dc62f3a25fc6010b1e165461996c310ad019e033806304be163c2ca96d517a22e8c4118857047a0cdc15381a70b3904fe046806700c6097c2998c832db230ac2c78595282a2f9c09f8857047a0cdc1a982a718f206a425f8bb30b3b4cd4a3d44fd81f65bc225fc533011a07f609f858f0b2a4bdcb6a8c44827f5b54411408d811a2f7461585cd0a66280c5e18c832db23244079930d174e302409f96fb175904fe0468c2b19065b6498685cd17ba3244079853314062f0c01b86ff0e463284644933f0e865c440d3935f26ba07f45f8810b037e475a046d7110a66320cb6c930d14061f44615886d011a2f8c5e1815717da1f342ce81a71761023664196d9261a14cc50185930b1e21b45d58425010e020c5e18c2b02ae5bec9b480b9004a023425f8037174e1c0c3828c0517721c6427b84fd28b62fac0df813e897f2f645e58bb709325c3c38f87bf097d21b664196d910da30aa048c19501212fb601b803517352f0eb6a8c489757320cb6c8c94974f064c244486d81c22f049f5886c94075b7464147d19906163c2c996db1856055c64196d9282a1f445d9940d192e03cc9868c8f009600d4381874303fa06fc37f87230a661c145f384f717ee4d740ae810b027d1f46647804b1856320cb6c8c9701e650540ab930d17ce00dc3e8453399065b649868c2b0b1e164cb868c35140614cc6508c97176650540798be7084a00dc22e8c8f00961f4638286ff17ee1c8cb25935b182114ce6418c351406) (ReplayFast.packedGroup 6 0x228c4738225078a00ce1bb83230689006e03d8079070a499441a87ef0cda006c03e8539028200cc447965f113500ce2ea85d3007a00fc11280330d420ddc68c80af10b100ce1129265106a1fbc2b3866d007a00cc01f91451a2a37d43538e4f06460c9c05681470a52011c09a44cf92aa01e401e803f00f6233c8a888a510e60e143a3870888372554499801f124201dc03e84c5099e454420d44cf9266248400c82070d0223ec2ac84cf24ca20bc7f6969711b6024c00b88f8899f01044b3895309a659cc426441b840e01e401f807b0836133c4528953044a12dc1c287471e3d133e1039265106e20d441791490ee63fb4b4b8879078a168446d874d0646500220dc8c3119e017eb4b876324c9007e4908019040e24cc342895522a2007c02f96971296226445789530ace253c3d88681044a230a02fc01912662554103805f113a238400b89010126231c95a87ed2cc5024e195952e80bf01e4020807d09a622bc46e855900be024c34084f10a720a3670b900c812722bc46e855900be134c4908955126619b404988a5119e5aac47687470fe1024e103868524ca253c41a84e70fde4e9486986a511be0ddc462405f92aa24cc10386850032248400f828d00be024c85d428d840e1a044a789388127017c0499265114a1d1c9d188ce812720dcae69149111e4ad445e405f92e2228c46682250f61007e3368843003e1fbc869805f113a255c2688b9480bf007c26988af172a229200fc66d0082210c42087ef0dee1a8c91285250ab213b200cc9550c1a24cc33682070d0a16243578019003e14ec23b805f012614941468487129a1874b4b90a7108a210c4b588010fde1ad414486a30c1217242c88968851b01e403e89551266017c049853909a21494306866d040e1a1414686a3104a207c40e91490dee3fb42cf968912d619e420d89690b221a744719151002e227c48182252456232220dd0ff040d0a362e385c9256e25a2049c66d040e010427685590126253414691b52d4e20bc4ac8fed09a24e944b490bb2b9a238a146c2070126253402084ed0ab211dc342896b0cf213c4263866509a22564a91853f0bea1f6c42391510dba227c1f088e3002e21f44814093808213b42ac84770c3a429ca91896b10d6256202fc47712aa18344998589040e1abc16d80330ab614f441387e30a4a14a4296852f110e187425b9697108a210442387af0f72200485186f9204e528c24d849f012646042a19023032a03ac20d804b287a133c38c87170de61c0c898828d00bd221e0208953129221ae33c917c8fc7006429d801f104e121c1038955126614f42ad803d003621344a988790cf223ec43587e3031e02bc47c816f077a33d43668cfc8fc700fc020807b00fa1f8c87186632b06310c36691c8909b400480996968fc7156c10383e10fc6400448648278a7a081c4aa89330d0a01e4020807d109a209c1f086dd108a210c42091490fde428c8c084c71406171c2e4888709e225b429c48878cf224e2413c84d0a7a156c23b8955126619b410386850082221c52289730b8e2c9441386a30d4a149447f84f10d0219e43a348ff840e134447f4827840e24cc34289550dae0104412881f103a209c8a490a323ea1be495a8543098e059c50084f10a4a15fc0fa952b228d2c968dd91d121a525ce522884d040e2554499853d0ab619b434285890d5e00cc592918123ea1f5c3ed87e1103a1f04409884721fe24b44b9852921e24c5486986a70af614141b4844d0baa23441929272964b081c499868512aa131c2648973164a2e5487f892c972b211442191490fde280a592c93312aa17244964a45909a081c4aa89330a7a1a1436e8845108621048a487ef214646048dd84c71406171c2e489731259280e3368041256a1a8c29284f114031a0433c88ce92e7081c95b88ff91fe005c46f4887910e0a742ad820708ee2554499866d0d0a01e4020807d108621043f790a32302150c26381670766194427885250a721a8c2e385c912db4adc4964887909a156c1038955126619b43428079008201f487f86d90bea24b443e86510cca0cac27885250a724adc2e386a3104a452495a88be90fb0a7423b853b003600648e483b3076a059c2a187d90eb6062484083052ace218229ec2070a76255430689330cda1a14948924d07c2059c29e91511266081c447801712da224243cd151113114f64aa8207249a059c30689330d0a19b494883e10ab6489c3239089214e14f443c888710fa23e400b88da90fb24cc93288350ee620dc8a48955040e0a74a9283af0ca20cac1da894f11861d34a0085a090f3081c95988da8a7b2554103924d02ce183449986850cda4a441f090890a7614f44b9887d002e0efc3ea887892e70f844b6487d840e21f495988d092db1af414e83b30ca215c447d453d92aa49340b38207126625b447980170a7a21624b6c0d500f2420483281ee92ab23ac493494f8d0a01043359265106a20bc3f790d90d46434c29284f1098e134c268918112ad23ee03c804100fa13b49be84f291d700fc020867d0b5522be26980410cf222ba46ec079008201f427690110a7122062c49134840f081c4a04857855e3c72103c2070cae215a3e6c5290d121a9a103c7cd040e01e4020807d110213c23e6c2070c961f32440c5392b3a2202457c56f09e5215e10387cda602)) (q (ReplayFast.packedGroup 6 0xd66340835886bf1a041af4043808e010a443c4c92c1921f6358928690f31a5488848738d024ea2435c69d27592186356958490bf19cca6d47078cde1c1a246c66f25610a1600c846f050a44ba048c48d012121767878fc9039636e2216c42d07920f1c5254859878246a2429d325236921461e993e4909f05c49579108907b15b48da482782ae05543534825839607246bc45738ae63c12405d1bb234a46ca3fcc019054252a23f8c2b714711fb608a93a723bd1f8e161944a8f4f0674640435d8d020d72227c7a71ab2113c6a947a7889a115c6aa408d81ca0232216d2ed1329004e38d87a7018e004c216437d82a20d041be479ba31e18221fbc1310f360fda3dbc6bb06564eda3c4c42b26291d362d887b7093519d606a83f923c5024607580908b431fbc3be868b06ee598c1b685c72ad1122617182df1e990ede6ca8d8b05ba369a1a5c2d90442217a15ac3b7051e0c9411286750c1e20dc41a882f22921d6c3b990310b420ad490582b92d660d2c1ca845504de066c0a884888e1338840d38d488cef00a4016818e8ba7006432c86652a6258a40184597948628741f38a248b13078c8ec42578d024e42101c195040642e2049c3d1203d01e63c891130fb620ec2a285ed0d8900fe76c8d7f09323b5a00fc019009e450a00dc511266600b4221401980f2006c00c88b111e6007c46a858912aa00fc1ab83b52c4a160a03ec58300f744347f940798126006a020c28b077a559c37e8582807b19cc1dd963a803b0f8c9bb401b917e006c4a0807b00f20e242c48955126600742e3807b00fa165c2f3804111e6095c312803d11265afc893403d807a00fc8b14257803a171c33b88d522ca4774b3140418d321d3200ec041124e1e2400c801d00f6095c384892c84af0064458801d00f616b412b85d28f130064458801d00f61a6412b892d0ba723541bb85d28e9b182c00c88b127ce4dda020c03f0082531a2c4c58912711c2612a85c08ba709243fc45898b12174c01f870906ae22fa384c5d300f201ec5ef83888b1316242e98079007e01ec19b87090e9a3ca41a083851f1d1d3619b858900f201ec3f14709866e16242e9807900f61f8c71046778f121d322c4c6ed0b11174e38486810ba6162490a87ed0cee01ec03e85e68fdb1c2400c83d52d7a18b2384c5890e121a649f447098e1201ec1da85890cee01f42f386ed0c5a0c1400c88b1125a23cc46a874785224532384c5890dda0f4c33b87091266249c4968861117e2354449866f0b920c8c1bb95128e1348542c445fd8d12202a2c4c01b128114be145822507864012245c6b10bf901de340901e8037006c49c848b0b1201e401e803f00f601dc1da82ab055e2f7c66588bf07120cfc68a40778cee249c2c4852f0e1222fc1128747007e00f468b8df700f201dc430820f034e3afa3a3c6cd0d9623ea384c52f0d022f7c2e9c6cd11f514be2c4852f0c3e174c38488be8ba719dc4938589044a21848ae8d1c8917162424583b50ba619dc5ef8747054e006403c803f00f65af44938389044a3c5419f8df28fc71e241c2874c8f1300fc19e833f1bf91d3601f8f230686384a3a3c48b076a2f7c45f4705864a4c9a245c01b12721d1c29785890516187c3578677054e006401e803f00825af445f89270c1e08943828d131e32122c48447478a5e162430f85d30e132f7c1e888f32c4223522c4c5890e121e2444947098a5e16245ef88bf12660c943429327077221822c4c01b0b1224e22e9c01b127116262c4889307a60ed42e946f38a96063a2e9c8f3117e14bc192874d264d16261da852f0c3e0f541e888910522539c447432787d61bca00dc8eb064e1c2448480190036229c44588b9044a006444588a70d7a00f401f885107be53ca00dc709064e1624450888d003645944178fed2182223a2c4c3270ba61624805882f1fda430447245d380f201dc03d807d2d520a2c30f89090d5e01e403b807b00fa4594b3e88372292174c057848b0b42214a2e9d165105e3fb486088370eb6242414586110572089445e43278e12006447587470ba60c9c44545d38e12242447587470c22187c3f188a1120a0a2c1df85d28fc71c244758747112619c441e87e3079221723f1c671107a45944178fed218223423a3c681007e407c1da8019124e22c48b2882f1fda430446a4709807e1c243408747079e407a3a3c7090e8e23cc02092371212184400c8927220622c23a3c3b517bd1c2648486110e1214bc3a39377117d1d1e3a383b50f1350bc14b88f28e8f1d1c297861f0e12242430892050e9b1a1434888e88e8f19c433985888e13006438488b08e2f1a3c9dc470987e22352379c2912cdd174e1f58788864f22e445688a90ce20c9a2c4c8eb119514f61f592ac8a5f006445844cf9bda38b42bc8e2e883705040f843278d225342103c305210102b6023955a803f01e403d838680370f1c42740199212006400d88af1231006e4aa8933003e17242e38019083602b400d8327040e024c473801716150c9e3408079008201f495b8539026b13c426985708037007c2e389551266172420d892100f201dc01e803f008201ec03e84cf22a2006c44688cd256e214c29c88c5015e14a46a8859b1a3102b603c804100fa13b446e8539256e259200dc9331242255400f82070d0a499441a87730b92171c336801b256e) (q (ReplayFast.packedGroup 6 0x33dc36b824b056e1f3c4c5424b8ca21b3c2ac86d1076a0c844bf828f071e444c424824b20e226b268cc6ed1a3226926a8c9c50ab6272a68ec9b5056e283268dc9a506a2194436886ed1a3332cc68bc2b713a5030e124842b01852006309828b0d5a11ec3108d1710021f6441b91410c724a0a68bc6430c6e4ed267bc32b136e33dc32c8d17134a0f8c980898e9a2f26941f389d69a2b103477e41e9828207a203dc07b0729344e1f289b499ef32cc666c97707ca2692659c32b136d32b60c7964d0061329e785819f1be1328626491cd1f41327634c8810985730acb4b484f8ab611dc4274c998526163c3044c97938a159c4e64c95abaa237a15ad00b124620dc8a482b525691f2e34095d68f53184cb45477f89a214d427847758dda4aaa061c0c30c4243eca8e877f0bf61dd2389c21504751c3604f80a505fd112e01b870c8817055c3e540b58896102c24c80b5085e1ea43894c9185e2466a647c1152a3507360e181cc99173cac7c883411c45206e0b783952232206a644cdd11d02069c67b4c879de2388c0c98ea8990b086c12c4c839e620d047cd4c819d36375c1a08e8c98fb06640c98e349493292452c4c638ade595262ac32518c52c660cd81951bc9292652a83e3149128fe4bc8ebc93ef047462a497993ee25e451f8a2493ef27dc4df816b163127de0b4817113ed31ee63d8d6119be067c67d4c7b98f63adc0da8dd698f7066c0d18e34948b0a3c5224c73843a0a94012833498cf1f842bf4c6386462b22630ce3903263c3a62dc0d5239d0e4e0b783b92a420e4a62bc11d0cce3156904818e98a30a3cb1a4c07836606b46f64857a796215c15582b11a61215e42b8d1a97ef2fdc6838ee3036637925fbcc0703522fda626d3591fa9312e1f8898e8dfb1bf43fa4af99a8a38740d38eea8b2f165c1f68af898930ac4623c59b14c9122e1de848a988b3ec41c68eb095f32be41f28b22952f31145918af907c62a5a622cc4515020fc45644c4587d60f9c53e4c3fa076087a1b6c69106d930f60b7847729ad30eea379473031d30e6b5c801185be004261ace3b038e35ea245c28f0c2a122a618c2f723221822615c8470df2408a606c3b90e0930262a58188980f5a1470a4c05865a08f2600c21d0c112ff626c88ae81bb037c06e8027010209524aac48312a916c633384eb0832019a27cc68920f61fbc95485b109f21a8a3efc33302f20eb2352c61b2b8d167e33687df0fde167c352822106ea0d625fbcde5035a33525facddd035a33325f9ce151c160d8c7004bf186ee1a2c3534bef8366340a5f6c4bf09e12fae859825497bf15bca264bdda0b61d9481e4bdb85020a1c1ae4bd9876a2f46308938723751d962ee85a489eb4e3c27740c5852a527a008c0e70ed21d943a5871509ea004406246ab85261aaa5e5c28304fe0b62115c10505924e62006c6ed0c55002e006800b0012001c0d3822b27292f1e1d893630cc60ccc4a54bc38abe536225ec0f30d4e1a8c41384bc978317cc2f895fa8ea7567cb748a7a8e33518ca41424b8c821b7436f87db258108a61388228801f098c3a98719018a003c008824a977311fca5e94f0976f0fac969453f88ee158c29f4bb184fa0d625d6c45f094e52b21cbc32902de0e5a1c9c16f108e1e441c886470725203632383908c83211c963880d15b50e4e3e883930c825a025d5c16f0aca21625d3c4772d1215848364ba38d6a18225cac4c319312e4e80d947c96ff518c8204b258cf213c2522d1bb02de5352521c6b12a3128764648416940711dca914a0184664e0a4b9c099030d1d763ae82b88edf1e743b74971852e0f3caa982392a7d25b6932910122fd25ae12d825d011200bc2204969970609845c94019803232ca4b3c0192da5259600c96b092b30064b804957803256524aac0192b1d254e00c952c929f0064b52494d8032543a3d6c0190f59252e00c929492930064ad3494180324f0249cc019206524ce00c950c8a430064290492d80325742493c01929c9248600c9538923300649e1490d80324282484c0192a0d241600c93c49207006486a4901803244aa47fc019294923ee00c94b091f30064a55418d80320632479c019280923b600c940891d7006490f48e980324872473c0192139239600c94ec91c7006481248e180324a3a46fc019260d237600c919691b7006484c48d580324662054c0190151234600c9096919f0064897482180322082466c0191fcd232e00c90be91930064862420b8032082a463c01920a1231600c904880630064018408b8032022a461c6bb0d72062a45fc01926f5227e30f889e917b0b5414c8297030d22e60538486916319c487547078e0e2072457c6b72bbd22b600c865f06660cc414b92949153198432b865d0c9e586a453c5ef0bea542435f48a589be136422348a3a8761b4222bc14b026108ae01b963c8403115c100420381d6080a0b9d6f7045504460888172807b0c9401e43838d5a0e0a450c6651f31227e34791d2910f19cc8a246978d2e221a3fcc0a50ff102360c9808c83ff0fd40ff489d8ce65aca44dc15b17f91b1e30986c684c3157c5bf424f84c2093a44cc3e324dd1e9e08787a68a67112c2994893832650e2049c6810125006e230801a80ab0ac402a48918dda18b2447c3fd2a95136e26d96288ee3038c3b8488d8d024912445c6812455) (ReplayFast.packedGroup 6 0x3c2287dd0fb1e1d43f607e91dea1f73af40e08e7a9a1744f498e494f9a16253a875ca870ac22a32872c57121ab134c2ab50c5821a0e1a85fc3db07b20b3c1ae50bba6aa4cc2859d4292b6936de6db8f0c986330c481b50a7854e0f5a384c7091ddd3b3e767816520b13b3e82c91db06bd34768ab8d1d1d9e3762778cef10cf20f62778c6cf07b132ee7788cba9c6f06b40d48ce299c3058c88a4cd199c206540c98cd09ac73ae471b819b1ac5428614194329e2f0ef41e08a6a867b0cf478b509d91f60d7a84cc7130c11064633e8190807b291c5358a57007a292a57bcaf71669030e1f780c2a12f0f3408e508f90162bfa73fc1b70362067c73f4ca7a11e329c71b81991bb13a9e10c82549aa7064c0d48ea6998f0b1c304433d9aa6381419e8df297775b045dd483f907e12240cc81af198d3bc60788ef0a11f329c0c981ab1d71329e6538e8899eb06d40db8cf49d9f069c67e4d939b263b3a355c6ab00d20b4a845c0e7001d3cde9f18335043a0bf2766c2f3215d2e0e4b48b829cf301d40388538900f196408f47bf859a54f2244c8070f7d0ede24483b71e6e3dca6efd58d07b5343e75b81c11ce906c60d581b10332373a680c55d17a1333e6808d0f199e06b47034d019d9a34040d98dde9b6f39e46db50898296351a687c1a7035234aa642d03d190a0d72113c2271a1d264e4d08993077e25f26b7c5c529c6086c8224cc1998235ba602cc0520b136569e887df1b2930166028356a0f70e741ed4f3785ca3cda78ac6b7023a55c41fe81889d0b0a544a64e51833a3a1224cc663140e126271fc8fb20b1387e3448687169935de99e84ae9aa73c5c1a1833f1e29351e1b3800e808f011c6bb4cf3865a0d7266ec2651ca21c0a403c83f1baa065466e47a5900e1e946a995ab1b95338667981a71b992e764bb8a21078228ea3a4ca2103ee2c1a00ac7230029089e6708d47034e387a086c08926ad00563a48129002a04341138e3e9737457c5cf96c91736064c5ce506d93a6161c4ca448989120eda5ffc16517fe14e279cc3b9078e2c3a5c1cb8313953bb683681ea92d325a42b58f3884ef09dc6424ea18c020b5a72cc4d32a1659aa70cc11d073a58122a9d64f0aa50b0616086089a1700840c34d059c32064c75041b99cb234146858cc9037237aa72cce59035a06a40d88cdc9cb3558c0d581af19a5342e0db94cf1a15341668294cf1bc537be1fe81f09a1f3bb46f781b31a1d32fe72c8cbea09311842224c2385861822610c1932091305ea759610816b019c60b8bbb1846308405a8b9ea0db0264a324cc1834e06ac6605063a8f207c250eca1d14d11ef61f687bc943b293c15b8a5680a30c0417f80510c0e0a6c14f8a1c9e2f3c5c7b083411c0d417601380a1281d2bde2ad8b5c95eb396c7c2836b1e790ad657a8ac914aa0ad457b4a1d943a00c2828d1771685412678d906326b540ce0af94789d7f2a7c54c8ab3156229dc03e8aa29b13012c02480451b11335e98f827d0592480c3334ccb806e00ec01a8cd680d752140358ebe81df03bc6654d77809635da65fccbf1b76052c6f0502584be096c1324d09888612aa077c0f101dd332e07780f501da342262eca8b07c62c3262cc037007200d46654c49896211848054c3380ce0b645d28c5918ba31246194d979b2e3b4280fc36506d63d02419c6511065404e2c991549aeb011c6ba500b895e12c423e84429ca3011c7284d9381e2364a802d4eb239d3b3e7678d929fcf07040e48eaa9cb3053c7f34d979b2e3962791c6b70dc60e643334ecf81ea3c8a75fc5950ccd394602580491ca135d602480451ae936060288277011535f62bc8f7c90e300dc4384d2d84e63afa65fc151029e051c72240ef81de03ac0798d2c81df34040778ece997732ec6be80e31a0103a665f8d8101de03a465c4d819a12038c6c04cbf81d603cc0728cbe9b2f071c6cb4fe782aa05246e14f9987fe07c26c9d311261e364a7a1c27d05060d7265dc0eb01ca32ea247d08b091d3ce6597856116a93cd60ee85229e63181c20b49098d6e52d4484407b94ae296c5238a69052201ea795ca5b14c22f4452f4715829e1c52185d29306153c8e0738d8088bb014c22e808a9e4309fc1af4f1f8d3a40f278ec45b26bd3c6e0a781fa9aef01146bb4f19855a311a778c0e701da32e273cc1c71cf137260e38dc89c93071c677471582a6051c72440c7818e1c54b6f4dc78292055c6e34e2988b611447144ed98b2a198c944835c997b039c0768cbc9d7f116ca1240b1a262001c0584e4f83c6433a716c753151d385ea4182d29bfb04547724df790564b6c99b4df588c21444658c15f0a71197683984f08ca732c435a86b70ddd14ce32e865302b6058c28e449997f2306c5e69059183a0cfc0ce8994812b126404a93670a65099e1338f6b04d23c82133c26b04de3c6a132c26504ce09c41318f4284cf099479a82671ed90996132827304de3ce26cad2710061228619988a0900f1e940d688069b174a5c5ba4d5986ee09241b64349833a0d226aad2f11329354e0ce81a119911e9687287a4801f0b7c0074d1d832a064c67141cd9a2e07340e08d789a3326dc4bb81711395345e74381cd1b0933de50a8aab03ee2652125c9a51966092c95586ed1a2d21264e491bb1395092e32c8cb31a32092c9f48d1c8497194436883b51966)))) (q (q (ReplayFast.packedGroup 6 0x38540cd8d3ca47319e436847219a66382c0cd8e96839f073c3908ef29bd330a438a8de88f4f00dc91c87a6a5af1a04b0d45278a5a149c5a752c191d60eca2d8c64d0cc619842d8440d881a11a28bfc6632d5a0d7a82ac9350a52244a7f3cb5116060eec5534e498b1e19f408e4c9999320a4ca054e3b84de4e4a626cc4d1e1d178e2f285e3011505de003800902ed378e9b183a50546047c0184dc99e0e07147e149b5a7b226d20e7c721039d07fe0ff87531479363682a8dc885bf3dc46d182df1e9135ee02480451b192dfe5bf81c52d052dfe75581cb1af51c865bf8fe71c75043e08787212af52dfe0e281c11cd50b0608082c116fd115e1b284569b930a94b0f802f1bc5330e6e48d70970b34347248cc2838f36a473581c71de525eea34897a970319cc8bf4b2396460f241e08a58964729d41de8b2095c3182c5c04a2596262e1400b8ae08b2f165c5918a2507e62b22958c673064a1faa664c2bd199139761658cc8930b262c29489849a5b05540a48e5c839f3a1c0e78e4a822303cc0884713a7b21c4ca74497b897e12ca4bac98f12ea25ea4d5c68f0d2226aa4dac71305f9031e07280c682b30564696497b92f60fbc4da421dac3e0a9410e8358a55f119422f8416a55b1824a31961e9d4f09e475352a9a712506c31752a1a6de026464d4fd18d1e1a4457445738ae63f426a8cd51253315a42af8b2c80ef3fac03b5297a5e24bcc525529587722a92926cb0523762bfa919caa923762a8a466c3e7134915d69268fdc80ef15d403b9271252901de9379233119a060c0c285752a1600c403b8e85252b2d9c4e692931f6d3a165b389cd078e2aaa03bc22f00ed29c635c847f1d0a18224c3ca710ada261a919c575252a48cc7db52958aea2d9c4e692938ada2cba947c52913a54a1e21689d514d60f0c5594f17a50e3c5c52b83c9161d4a1e4db8981077e2752941d03d042a0c041525273810e4cb2922ca7f26f22a32863c295006115d62ba92449fa3431c7eb45778ad615a459a45758dde49322b9c5750ae63c1a2bac5750aee3f42938cb6714c60f244e6526f97064912926cf0f0aea3f6a922c6ef1fb948ce583964116cd276e5a48b5516d22d9c4ed96a6a457478c5b2522796ce2c1c1dd8aaaa43f38947c983411e5948766c281d31c95482e07e90f4a41315dc7e24f359e6a1baa108c69b0d020842902c68109e652341ae5203a2ea525c63e51e5a4665a5a8f1cad5056e2c1a8edce391aca069c7874e718cd646aa6d7ce09034e34c26a3cdaf1ef63e6c7ab8d471ce147664658b949b073af46b2819b1c7133066608d82a3a74da404c908a8fe328643f88a2086c30d84b1b903ca3a326dc4e9801713494736b688b0515a6005c5ad4f379e6e37b4686819b1d0d3c4e138826904c63c4a79bcf371bae065466f4f37834e064c67d44fb89f63cda8d4d6c70c5540261f6938520124b1a57bcaf7234b15742b38b2ca33312fcad79066a32f2c2c5878b0d158229fc33d8b08a317184c8bf5185a3ba2fc28c0c46f08d618ba8bfc28f0fd545de237846b0c65458e2e487b09ffb2c2c5608a9f0d0e3ff28b0cacf06ee2a928afc377113145762ff88f31fed456e026805309610e7e199839f129536ce6d981c31d6d455e1488baaa2ab0c6c18e808aa2a315ac936514d8aba405a8a2c1f1073a07aa8a1c611064d405e85290170d8544d68fa87e0a0af0c94b00501b804e587250bc1670fd50bb68c582ec9427285c82b8a129c8310dc0184e2d9e1e36e40e18ebc9b573f747ea85771e1d0bae17586089b1f3c2473a81c71b6527ae6d582dd05c6363a3b8d01b0ee127a64909454937727ac4f489bb002e26a26b9c2872915345e3a996cd1c5930d66b982df1c81174e60085d281d703ac61a8d16a25f3fdc2b8512ba5aa525c0f940139056004c3984d419a823c3a893c11525ad3ace75981c51f8122b633188ac92cb077c4b2471f8d0e1c7a100c57904014406aab8eea839b496c88040eb82ce0732005c0eb00151bce05386f297732ee4806437d84d60df288ac14726c9371e23e95289853053c6e347198c061c625d1c59117451fb60f087ec92af5a744ab44db88fa136a46dc3a711b5133615384cc8e9b00e4b1642298c321d3207ac0f50451252634e8948925b1a0449649038d02240a605cdfb055a337a5f0cbe1181630a2888d5111e1108462588f37095e014c47f41ff842207fc1f48b109ca3518c7285097838a25da845c1f12a6604540184dad809601146d64b93972620aa774c6b507a63ba279bc4b12e06142a774d097031d3ab635d929899cb33940da8dba87431aec1d04d699e6e100a1d0c3a112ce199a65cccb9036a35a2729c36506c6394a73fc099292e0f4c0c74e51998e410271ace7b1c723e946dc8fc91f063d7c0a383652115389e713819f1d5937ae0298031119210342794de3a6721c2c10f4c0b8356064c6054dd5a98207aa6e5d34118f506c66f18e35036237ac0cb8dd4836306c40d28dca9c6b378c73f81a91ca1378e71a8de30362386a71ace7f1dd2064c7514c7d9c6a31f4743819f1bd931f663e81ab1bad38d675b8e3503263c22881c3571a364162880c06904ba0cb41ac4cf1a8e20cd410e82d0999309f4880483fa97e06e2244c489107e332467881b51b9533260d1819f19914406602824299eb067c67a4d0f9a1e) (ReplayFast.packedGroup 6 0x4c04a7583e10b9a1b04361855926e246e42318ae100d217745b745cd906a20bc81885cd0f8e29e455047c798aa16822e6cac90f8e29f22c6c6c1105e43640b785650a8615042fd86470fd5132e2c684cb1025151e54a858315d9124633a825311c9081e4e68b69040e48ac248854707a245ec2e64547a456081c24880c506562e0c2b888b724e21734a92816716ce2d245aa8b2f0a8e20bc96148b7a442554c1e783e107f2059c0ec807712b6258c44f88b689230604aa98491030249c49fb8b6716922cbc59e856d2c324b0a103d22b14ea261c10385cc971f02bc6b28d610d9a3512103caab1692298c6838b55165e1a3c26483c30bea18742b191f5167a1d641034987930e48ac1e98b8f07f254d25c7ca750b9b2a2430f8d068033006423383f90b9a438a53ad22b1722261e53a922b130e0f7c98349879fa20f7c0c095891d0a4fdc5c788410dee261c5b3929325d129d653a857124dd2e3e5488b8f210d29d69158e8514ea4a4c5b34a75956e29347e88a74956f060435d801908ce0fe495185cdacc2173253ad62710821bdc5b392c324da2ada526c18129f21984990498794ea29344c3926c840f081cab345cd890a120c2e64b918302590a2e6c5cd00612e3e1f0891983024f1c48c4a798f8e29e2114c42b04512c7e8999078903705bc40d85f52c0d2ba6192866f0bf31acc2fc4a4982de55424edc7fb250916c632a85b08f8f160c4168a9c89f3186433e8837106a1fec27c90790b8e09142d2862f0602108c3e349278cd645942e484f9106914fe83b90fe824b24e499040c5939a14fc0628125056b0ff41544125818a14fc9aa934b024a1bb435b82b527d1154e597816f08ee154a3aeccd1163d1a8e5838aab15aa2d8c8af8a88856b1954aa18d1c824b031433c853f0d6e4d545b281672bb61bb491c85590ade0ed43bb8677056a0f841ff81e527d2485432a94b5024a0a943048471160e154e56a8a63165e2d8c54483290c2a324a092c6ed242a46b49f48655076a059c35b87750d4612cc2388125060a2c1c4ed8553099215143ee911329362aaa092c7751122171c5838b490d662d545558ad516c62a24264866f064a0492351d0f51172456431842b58a7e0314154c6ed0dd1031629f934b018a0aa435183fd05691a8e35183e105524c3a351c2a9018a14fc9a582b58dd607b4325865702be14e42b884f48553031429f93551cf204349a5888f27ee435498e90f50c0e121424187a505520ffc06d948b07b60f640f588fb06ba057c16492f2855314fc9aa934b03de036c5498dde818b14fc0b380c51cf2249c5b28b5516922d9c5d38b2e818b14fc06282a907fe4c3c5838a8907c62b52154c10d291640cc29f80c50cee1ddc66a93551cf24d2cae994eb0dd6096432586590552525c1ed8e3f03722fdc11d84e50b560ad49ea8bf315ea069c1b28e46856b0ad454e42a9aba6519433b93310ae206e427984f507b21094902927c818b2d9406286890d162ba2062c53f16ca03141ff8b67160e19ac1f08167165e2a24308962a818b03141ed853f19aa1bac5b386590c9614fca75810d291640cc9aa931d1cf223cc269816716ca4d2c29282a92bea4124656829b0d46156464446a38cd653ac35b92d1106a1fbc35185c716c617243ae903d1f5e152c304475d8c96169c5b042a98d6e570c18f937108fe15642728b8f17ee416466785ef14924cdc14782a90eb903165b3853f26962d949aa816719aa39e4479931d20662e441ff810d24064854372825b0cb203149b8932d21d1031626993551cf2043487a862b209211bc2f380c51959480e2698cd502ce1adc371920323721824996c55905122e3a901c54b12aa0f640dc4b919526570c9b890e90ab20a245b38b8fa5a220bc8188b070fea2b52549c3150526305c16949db95d22a4c3a38b8e8aa72a545768747172114fe4e6855313b614fa8d4d31b1a39318e1e695428aa7276c9a5855327421bbc98f932d19a9154e4ed8c630f7e4d549a585530dde3472631c9db26aa4fdc87a86b92696154c37791771a3a46a4aa1455398c615bc2a9931a9cff17ac8564d4f8cd64ebc9684b23853a59124edd34b13b64d549988a8093b74d549a589db245605e40c083d31cfe480c36691da93b72d94591818113b52e9e33584c9174d2c8e9a58b230dde4d5499890b296474d549a586ef1a9e2c8ca4b83db0e11353e73c857111e6152c35c92a326aa4cc4377934b152e100c6a75337a13216aa99ac5f50fd54cb6742955324e14c3e4e68b5516ce2c1c9878ad4a64f281c60e5325862a18c298dc4890d9a1e928e5c3d325c9341e5aa8b49165e280e2b18a029a070f4c36a4cd596ce0f045834c8994c6547c597856d2aed2c666448b191a0e064c66a4cdf87b20f6c196822f06b931866308ebc980f198432a931a963f3784681819b1cf92c4e8ba8af98d9a2a066038af88a7f4d2c2928f3726d207ac0968b4916d22d54597868f0992472c29f48b19e1205547cf475d963e2a0452c8b1311620a2c057875c980f301c68681a919bd4c7e7778d531c41418e83181eea397472c878531da66202e404e90d4a5831994960531b8cc623ccac953119b463e347328f7121123d22987c32924bd4c367a7908981ce4222983c57117063a147db52f3a90e18ba976c603095d32b60bf817b129a13946564d3d9d3e)) (q (ReplayFast.packedGroup 6 0x1f043208aaf092a43c420c8a990eca0da4556866d0bf9048610383270c6e1bf4b6886790d1e1abc6a8852b0bea13248fa87e1103a15ec2bf84b503ea0ce438b8bff021a39e49aa80bd024248e436786310c560f5c27284e32d960c7c2378d1d1d5a19d41fc87130b7222ea090c0bd0d1e13248fa87e10afe07e40fa857b103a1ce435a8497037e0cec7f58baf07ae0e2c396860908e2205ca9187d70fb6187c30b87c10c8214148788121006a05b40578b330cde12f20b6ca470922299a090cd3706ca04841fb816d03790cee34784c923ea1f842bf81f515f104861b281210676206c1fb4339878629a4536866f0d4e0ce45e047179aa21a3c26491f50fc215fc2d881a71f6a3f5c3668e328beb081c19386370dfa5b442958d5114c21c5c1e185b117fe4d5405e85f516fa34ea2fac5f516fa34da396c3a3263517d63668b7d1a6516c635a8c750b621b346af45b18b6256646ad452b8a4e14ac294905512622ccc5ad8a692376185450184c9078602bc3ec85f50c3e33fc3ad9567057212ec8fc471794c202bc59646fd87be4a1c37782610ae23ee231bc7570c6d1b869789297153d18de19383df250e1bbc7de4327864e5b4410386370e2e35443708b2b16062d1c5a78aa708ee0c941dc816f0d0a1e2caf78d8a8dc3354434786e101aa5684891847107c21b748f891cc8dc31b845548a9f0dfa29da370c72d150e29fc1dc86e08e5b1a3c30f8c0d15fe280c58247178eae0c9a31bc3cd0d6a293414b952707a6414c6a8863708e21c5c5a38b4f122a2a145e3861f02ce362a38bc7170e5a2aa4afe8a768e5b14a4337872d0be2187c5438a8314f60c8c2fe472d8cde1b64a91884315a61fbc5f8471796b657f4545458d8a52210c42387ef0df2434c396857a864f081c3778f512da20c9c13085710b1a32a46558aed2a8614a47ec917921650c9e35c847f149a4fdc5bd8167266223cc38b832695db2ddc5768b5a8b1b2d445a38aa716562a54339861122a643b42c6861f1606549c54246e18dc239fc53f46e18d1e187c3708a0315fd07a6a8f92e103d13b6e79c8a9f07822aca73fc32510350c9e5a88aa716562c0c7f386730c220c9419387eb150a0a3c9518a5e97033e0c7af8fa51b72422473d471787b239fc78b8d450e2e296c5518b3515fe184c1928b808e2f3c5cb5180af14d6292c3088673064a4cd438b4e7f8d1e11fc35c90e925460a2473f8aa315fe30345414e7f9cfe2a7c5598a770782450a73fc68f1e7239fc5878c0d151939fe30891ef0ce620bc38b90310c3e48d453f449188ce1242683c55926e1335688c94208bf317e4a104cad9b42398c7c58f6f21123d1a5bdc04d00a612ca575caeb16f5324e7088d39036a3e7a644ca4b14d20ddc52741999912324c0d581991b99324eab78e0e991339f476d819f1bc1315669994df1da92fce244839d22e129b65368a5f1406296a5d3c58b0c36290a5c8c02f08852df65548ad306ee2d6a31bc68f0c6d2c7e1fc9527210219d41ef83171fde4722576c56524265a9c5704aeb878e2ad2574d11b088d2b863398ab08f6b1ed437b91ee957340a49f64a95878e2a9a53ec1a91c71128630c842b0f721fec25095f920f129e63088a5a94e74ba496892c314e524160c088e712091d66968926d157107a605d80bd25aa009403f81e88a8b0a3cab3875921b240c480a448b88ee122c1de85448a8f0ee42a346378d0a1a4457545478d12151a2a2c6370a8929d6aa1936925d9292649c820a930f4db444fc65709e11bf61f5816f113d191614786fd2acd190e0ae936c8c7b2a1c5698b5904922c7c2c145458c8618f432285f90a89258e16983dc92b72b4400b8b4e924f225c12984f89027579c599480dad2e1d8c96847f58ce21f1e1e0856d1cfd1a8e0b380bf025a07ca32ed27d161117de41790d9106a1ab426485650bed151e264816f15d22922103c9cd018b081c06282b50a8d154e20888b88a8f031410386ed0dca48549a38b650c961b441da848d160e1a8c5aa87750aa513e618a9123112e4a8c9b4903d0ea912363769070818b2d9c10380c50cb212341da8cd507fa48b4938448d9692081c5b2866b09f2223c409882f21b220dc41a8547111e0ff43568ad516aa2d8c264858b091a2aac9108a630c26197454490e102ce5514597465d8b160a2c30d8a43165d13e65b2866b0a8e13e43568ad5160e2d545b18b4910260ca4ab644f9840e03145b2866b0cae13e480785590d8620bc81886572642059c23f86550d6e2c1c56a87f50512182227cc20716ca151c33586ad160e2d8c5a48b3d0f8e2b542c5861907fe0ca459789271fe62d8441b84f92ac20c5453140c5840e430c062820716ca19ac375930107c217365838b5522ae2a22062c2070a8e0314447930116ca1bac2e6880d0d02134c9fb81e50cba5a6a406c66b0f8f2c1c5b18b3d1512162c8568b2e8b9b151c66a86a28a8f2d9c10386992186151a2d0c3230b41151e1038b650cd633542e687c712b6081c5b2869919aa17343e386eb07c24c044178b07206243642a3816f0aca2034ab9495b8d863fcc2b28b7c8f8f1a64a7583e10d0219acb4a84d312aa411486a91b90642059c2ac86c3105e40c41c88b068b9b081c34c8cd516ca19ac3e386eb26020f842e68812916f05bc2b2858d0bda150a409cb830d851f1e33582070d32) (q (ReplayFast.packedGroup 6 0x124456645bfa33e211c37c88450f5e15a480090f90a5229a2266cb2d14c21ecc5ac416d840e01ec5528b410d1219bc2df8b3b099a2c0494a816c899b0ce4103807b0b7e2cec5528b410cde13341fe86ed222e2cfc594858b0bfa0c8c56745bf899a14ae2468338899b01ec5528207168a1a3c2668b3b0abe13245a0866f0a5247d440e91610d4d133603d8207099a15a459444cd840e01ec5a08529067219e42b786d509a614ac8b08a5d1652155405795dd17fe1332295cb4507a6579219cc339154e0ce455982070b7e15ac19c85d7155e1a4c215852b155232842948ab08a570ce4295807b040e223c1ec8a9f07823ec482488a5088e11147f28fb50106021c957820f0bd73ecc2bc8eea8baf081c2df856b067214ac2eb8aa9156246c455145d78d32223c98094eb153e2a6453b83e107820a442c186210bd61e3c4308aa28b7f01ec19c8aa489d3434c3a8881f0bda3bd2263c16f1d324464af5433980f614ac19c8b39040e2d442b58673078e2d3c9688835105e1fbc86c84e9168e1fcc8a08e9902ce131c58183fd1d8619445688bf10a4a15c427744e986722d445a783c70a56223c1ec85bf15a10ce619c82070bae14ac27483d91e722ddc56e85bf87020ddc7c644e9911e2d742d887d70f821fbc5bb866f0f124c548698b73084e171c2df43398a56175c1039151105e0ce41ec9031078e19cc1c08f8d09d214a41bb91ff159913a61e38b0d15b62ccc2c184e9151656ec5b843398bae081c8a8882f21b231941e3856b0a56223c5ad85290671175e03d8b4300f6081c8a888350fde19cc5a091610f9914ae2958aa70a562acc03d82070a5615ac55a8aa51546467c30888451082211c3d786f70df2409c96181ad2045172e23d8d8a8b73059c3f942238ad22132036c06d0dfe1e7437882230bad16c62af8fa08a5701ec10396d10a562ce45a88b4f0ad62a54406452bada201ec103852b16862ddc8cf866f0a52210c3f78bf115b914ae2b5867324da20d441787ef1fda467c5a0852917e22b3a274c7b523650cd68248ae886270fe414e8181156e5632090cb0b02da2d6203dc20700f60c4c3ab8aa90abe048403d8313154e1d5c554833509c629da19aca99056a2a7c1f1829102de33541cb43138242081c03d833506261d5c6a84335969e0cd454284e38dda4d1a19acad1066a0ad4581433586ee0ee42c183e311321e342d08b4c8627048403d82a909c6048403d83130cde1a241c082070d6e0ff41eb92f10eae19e41b48fbd0f920ddc19a86e318be4d548bc95712635138e090807b0626048403d81f90cde081c34483810eae0da41bb86ed1f490da65698ac1077205b219ac52907020ddc7ce431395b60c8c1898a6907860ad4586828f066a0e3c1ca83e102ce05bc3758b5b0cae4c82189cadb03f22c341dc83350b062a2c1ff80d5268e568414992a529d611fc24094e906262d6c81e825902de4fcc3bb86cd1d6d0cd63c887db0eae508c5ad41f987fa430c32c95a480f7081c03d81f9066a2a9a0fcc55926e207e219ac121040e01ec27183df250e2ac45598a9914960cd496886890cd60da43098a9f0cae0ca414785f70fd6597455444e38d6e2ac45598a990d1219ac1b486590caa138c54f83c106524b442fb882f155240c423f8583254629da271c3fd111e48b45548bd915450da654c90c326022a7c53b833b8782160c88692d0864f132443e407b864e081c943807b169e297c5a88ad10cde15ac936832306ee20d444387730fde2d2c1a296630442171c5b7407b864e4a1c1ef8207067604841038327250e0f7c19a847f09a64c848078b9502ce15647de84e329d60da403d80d521be18a462d8085041e418a03dc07b16ee2b74546915f16e501ee1928673231601ea271c47f16f623cc0bf86b707fe1b8c0f2969b27c2117c304862318e6363219ac121040e223c19d43278242081c19383d91e720cd45a78b5115a22c0c2b5926d06ee20d441787730fde40c444e96630b0608842e38a8516de0ffca7e4335864e3ce41ec8121040e0cd419dc2610ae23eda19ac47f1e720f641c082a70d6e341c9fb816702f605fc9508fbd21d24a8c5bd8b9505120a54538954314920cd419d94eb06d20c941ca878d22261fbc41d926d16ee2b74248c52907ef19bc5f84369961a2c3c294866f1ffa4774936433b851205fc0b386b707c21b8c0f281d903c61784b4d93e10cd219f427484390c52188c8cb8ccb197e40ac65d8ccf044e409442c8d75224a2dcc2e58b6c864f04841c082070d6e0ff444790c3052e53ac13086590caa15c458f922d0c120ed41938b4f16a22b445428b4d06ee19ec1248b4b1e82421412d43278ae2098419385291fae4d548bc954322e90ce63378b5d15a646143ac432796ee2d6c5e88b3282db157c0b641f98ad6157c55d416d89920c940b785f88243081c19386370dfa1ad46a896d102422cac5a38b4f154e297c05783c302da07e42d88bff26aa02f419d83391a750cee55386cd1a6e0ce61bb8ad083f31a140fc416d954e2d3c1c08ad102da0ddc62f959883f319e40fc80af0d9a578c6b241f98a4a07e426384ee83f31494057861508ee47d43d5968d092905b65538b4f0702573c5684121840e0c9c31b86fd2da2354434786790242292c5548ab1154648cc29484770c2a280c05787d90fae1f6c2f886170f5e) (ReplayFast.packedGroup 6 0x20f67b08af5085120b69b184029037063c58986ee8a571b8429548139f763c9c7d68857188d2046272968e901b39ac9868da8900f0c0444b92d48fd709a413782631e211f46991809d225d17ae2f58fb48f9b4c74081862e8073348c70081a71d8d000601b8039000237cc6fc8b8d1ad51ed635d95b0829b30a40a647b389ba0ccc08f479f8062237493b479da2b63904258478b8a36014c46f4789886e0344a2582950e091de61d68d151b291d46325864f0a39126e6a1849b1d45192653d864915150ede1c08739076e1d42346c68d15f51d9634292d88eb32df4b688ab90af91d467298a7a8e733dcc6d38f911cd242247a6472d9d02067c6f243a189a20e82285c50f0a151c5e3658ee907ad143609d94c10a1a0e8477247159c963b4476e8ec9211236120a6c7151bd205346dd45f783e207bc09d8ee486d30da42fb471384ba096c013808101b51c1646e88e3100e00c22ebc5d71c8d1bf634e89e88de30ebc7988d948da72c045a082b7159d1b4661f82d28d5f41f403446a999d6069c72146698cee1ddc201908a8c7b3b8c74f81931c2918de56e8ad3159e405c56f45fda82653ea1dccaab07722c1a2fcca9907722b022fbcd051dcd17d65b28abd153a005c55045f197de37822ebcdc5034e33b22e9cdcd032e3782266c3cd09991736140823a8a57345c69e436986d2065c0d48dd286d33a0c0ce8de6831f01b435b869b2b3a56b437686eb07b20e0476d818f09b25a748ae8369221625347818607090a059c0ec81e303ca14ac2918461037217d42aa954327e653d418e80691cb219a475f86eb07c216fc2c683250722444c41d883d16ce2a342b4944686d301b4376818f0b9a0da4036959d2b5a3b6c75f45cdad3a457434d86eb0d6e403423f81e302f605fc3ca84e709ca174a1b4c06d0dda063c26c95ad1db60f6434d86eb2b3a1adc1b485cd03c651543ca846109ce404c2eb45cd80da0e047fb85470f4a1214991857d0b1a173438e8b648b9b12dc7d9436980da1a6c26c969d22ba0e040df8c2503b2077c0ee8f3506723fc47fb87950c0e1c649df87210c5e0da416a95af28924e2c74583411b8a35b48448e00831f15c403695ad1db61a6c375959d031e01b4268838107b206fc2e681b103c607943bb853104ba25a47a381b90bea3684731935321123dc22e6c1bf27e2077c0ee851d0a6225a49df825b1959063e03684d10d361bac1f0838107b2567435b85f103b2078c33b877728aa14742308441012e063c62b8e490cd24f4c2e68a9f155229dc8ab8ab28beb3e2c76a81ab1c15173679c85cd04c23e2c7928e1a8b9b17345b345f180da13441ec869b0dd606c40ee8dcb0a39175e2eb84408ba7174c5fe45e19dba069c69c45d78b2252d408e85e112921bcc60045bf961a0ddc56045b989a22c948338efc8b1b2ccc1bb8acc808b01240228d868afb45845a045479d2e382c0c98ed48a571a6c28e87950ef1063e1ec818f013206e2275d11525b62f12266c29724c61822265c4d309dd131e7528e1d0336351224fc15b03e5126e0cd8e1a88e7384c74e819b1a7510a66cd8e5b001e3cf21b4ce071a56066c749434985aa0b6410a88c90f3e13c21a3cae3096e2b9a19cd273225109b65ca81d722f2499c259422380de5bfa0b6d56520c904862018fc88033060400c40e58ade030677886d280f747d4633406d818a01ec0368b390672039437680c1111e0ff48838b47193a204452f855f169a196430c8b2b096e185405790f920d61eac14490d90b720eca060c07b00da2ce4553833901ca1bb435a867920e248e45a383d701820f3454294a70d3214aa072c06d169e0ce4072806d16a601ec59c969710861dcc42287af154e19bc30e8b2b0ad211cc87c8a5f07a6551c9d0838115a208845a383770646362c1a48f8c81cb01b45a9895b1605030696286d116060ed419284c680db081c0b68339044601b42758aa90b621f5c3ee87c122262ac43c48aaf0d3220441fe8a9f0dda48e4a538a99076a41a2036c4eb0446081c0b683390cf201b41fe86ed193a4b1426684c90b621f5c3e080c10f12202c59940c19662299c25b8cfe80db13ac111820702da0ce46a886b50dda48e41da83d7079a16342df85290d1219bc09083690d32445c1bb8323294e0f8403686b1099216c42a387d724b22204584406d8cde1a242948d51122e2c1448d8b2d150e1acc23984b70c4220b43c7878d0f221ee43b987ef09961be424d849f068a0d1c9fa86a90afa10a407280c104da048c03645bf961a2d6c5b88325099205bc88b83e10fa116362d685d70a5618f44058547166514ae1ff84f889d714ac111c20702da13ac55a8ab10a52088c55144eb867216fc33c85f10ade1b54b68833907ae15bc1da84d3040e05b427585690be913ae347861d0db2211c37c84eb0b1a1c1458685f715fd1636347861d0db2211c37c8a830bee2a2a275c68f0c3a1b6418a84eb161a19bc2c644eb8d1e187436c88470df2210480388450f5e19e42759001102513ae292852909d62ccc56d8419096e41d42f794a28bef14a480045f5abe22cca2f8c5bf02da17c45af8b790a8e2c422f8c5bf040e05b430e868f0db2210485185b12399175e8478b048b7f0ce40b682070b7e5b448cf884310821fbc85185b116b6124456945bf830215bc97196d1233e210c3f785bf1666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c9b481ee828f063c00081470d7608c4a22849884630404aa141478002063c201831507ae4f5c24c86ef0d6a518a028c691068d011ea6e8c9b2335004e35a810118c654f2007c6b52cd90006009806d0692003c808910b1e065784303848502f6000411193f1184a0ce44a68feb0c5e1b2c1eb8e1728e208c494585e68003011c0368013001e0d2488585ff2bc21ad40c79533129a00047f5917107ae5b4449387528003011c0368013001e0d2478195e1202213641c0818f0aaa4da4a5e82a722464e8433c924f059e44fc000805104cd011e007806d00263c0c0bd910b0c0e57841a4818f07c207640f281e3080635a417e9189048a25341298213008e5bd47f54047870232fc0b384850bfe542c80884d90aaa02e4a5e82a7267a020c31783b50d9611042e39575008e1a0c0a3826304cf38440d58edc84c75b442be8cf90c3a2c2c8438841200e0e445b19261064a15a454d41478702099cb688cf912561042007c3490702004c0368263085213ec2868feb0d96003c2298c92801f07547f581d727e20e0427b81bf001e0f5c0a38f951c1e367472f8f6b1a6e20ac1718770828f075c0ea8feb07460bfc9f88223037e0edc12d869d0741003e1c091230d560edc39c8e0f1b3a397c7b58cbd1e82051c80f800e8a1b098c009917489f710a413183490d6a004c0c7806d03b207940f18feb0d9645141eb8403079a594c14995711e3e0b4a214c263002631ea131c349002601b4214960301fe083c09c93410a36088c35a84fb03e644ac4ac878904c6504c40385af254513ee07f820f02724d043a886d50a36309427d92e307361f240598029013a2e8c22044fb8d6a318c1eb44298692004c0c7806d08521b2c63e84fb2a6614ac1eb92d5228a1434865452b87a61ddc33b91d289f702640f2839d0eee0f5c38b86690d3a594ca158258898f5b443b285be88a72df42af836a88530d240098fea800357840df88b104ce00042148573227e36b420844298bea2a5c64544119e123dfc7e98fcd089a50c2206cedb2c924a1a1d3c751249d06be0d781ab196909b628e87510cca2382131cca32cd9038609c820e80271044009405188065b442be875322dd004e028806d0ae21b3436484d100260384131817902fa2c4c11181d927a200c4465826c86d72d9438e8aaa84c701b402885710d9a1b2400980e109a21ad40c781bf0eee59fc58993f103b2075412c95cb03ae0e04131836b1cb6382c7b08d9b15ea051c073842886d721842fc81b306d5098eb688753101a3dd2070c4d10d6a52f4a8f941f26d218bc1e68d770962103459284fb0a1e22b44fb401380da15c426886c90d9a1ad402880131502075407085910d3a04743338c57296a0cc437e40e18ae2063c3668013150201b419c805103aa21f48bc80e103ae07649f8838102ce15640df84c704c64f4412c83a7008b011469c42638eee09641808263074f396c70581471079098e430804583663842009c06d0ae2134436486cd0d6a01440c794bd2a3e4cc41e680810a56540c009869d2b5e1c42009c5710d9a0144a8f806d031e14aca8183cd054e4da4b0194bd1b260e040b38559098e40f402280132b4a16e42728edd1c2206a401b814f1f0e3e2479e8f611f0a114c16e82630ed9004e6c984d10d921b3435a84f7037e078c1d388110cce2c9428780131c2206a4988452b879a580c9b486770bee22e444b403f98aa55042f840139dae37847228d7f007e3bdc00944c7ada21d6434286910d19014602884118ade0d2210bc4d90a36085c28e4349831e1bba10bc69d1fe1014636f8623042e063c028915b0bfa15c435a86cd069212bc303926308210d2633c806d09a203e40ef80d501a245e41a48b250ef214aa208cbc704871b8426340518dbe188c10b818f00da174c11193f1184a15c426886790d6a1b34ac182430276076c0ee841109ca37d4a6080510cce1bc4678852a88231ad433c84d108222c941d686670d3a5854a4682d90a55090e10b86df0ba615c4311806d10fa45e407c82170dbe174c03686230ae221f427285250d9a19e49de93f10ab2063c0f983e10e4216ac12186488b5716ac9e689b5105921f6268851b23322c92430cd171a69215e25b8afe8e43326c93188968dbf063c03685fd0ae21b7c39080cb0c5e076c8bc94d28e434adc35a867909a230949f8862f29722404a168b250a3607cc4bd918f0b4e225c84c46df867218ba324c6490e4234e40d08e9a8c93131c42b886114c517f610b85d3a63615c22dfcb7d0eb2151e0b785bf153d085e0c79445042d104626886511dfa46642784217a83e063c036887d042e24145ab8ff722ba4034241933d0e3217f4ae2947706c1085e43e85710d6a085c16fd3f1184a03fcac19542842f15c41c0806d0d921ad443e86230b8e4da4a0f818f2c7e04ec24c954328c656640f78897267a0b7ca8a91d9042e4f7a16fc60703de0f842b8838100da13443648559031e121caac841109e20d8429282fd0ba6151c16f86488ba70e042e9886116fa5b442be8b6515221b7c8528685273d225ead092fe910f37147008d6d2112381a43ec7cd0d6a21f4440d3412906018ca31487d8f9a0e0435a84992cda18ba1b5cdc31bfe0dac70645d38ba606a4aaa486196fa5b442be86410fb61be49b993ec8f9b1f342b845e18bc238422f8c5f11da9) (ReplayFast.packedGroup 6 0x3b62364c58f0b224d44041946686a7180416880670832163c1a945fd8cc6163c2ca85fd0481196e1e6865a811b307460f808c8d5f30949f895828c8b180433186448cb7198c2c785952cca0d7c4ff40a98506195433086630cb6193498492ef015117f62fe9058811b30745eb8c03011a2efa355c2210d1b163c2c889d113aa273c8b189d28cd30efc394465f80ce30dc2cd8c7885570aac1578ba08c93053c0a48bc88c8b0d744b14155829e05545ea4353982a50dcb628a6480d7019c20c86550cc2196c2c7864d04fe0d4c035463780ce163c5d48c371e3231e2076c061183203b45cf45fd80ce10642ca827f251117e675080670832163c6388c3713ba265c11289828bef1ef44bb45f5980e15c22f8c2cf2cc9164e4b286ea830b17fc2ca8593030a23e22e9cbd3034e2e922dfd327140e2fe40ce8bcc8a8b0ef42a245b9a9264ab22dbc11512e516be16593988b570ab43a6458d80ea01ccac14547985e2fa40c981a718261b6c5da453380d233cc12a452b89a648bc265450d8ac6289227dc16b02d22c12263ca39146614a451744ad959e12dc5664499a5b64452239c8c909dd11960b290c488a7197c08d96048853287c2948a1a8823285451c83771431074ea018b9f183a06cc5e641af835e45c40e581d319ca44420d7ccc1035e32e2206c0270042009414c894a876f05bc51843a1aa86040c81742ff82de289a131d31f05fe098c6f8439f9e2650c21a0c3410e990e4667a8cd30346373a1bec62f0b6e12b216fc59121d109861308a26857f192c44f426d83163472130c16f148108c664c93d8842f23541d940e59b2a05f4018406d8d0a4bec35340519c4a069c779400187020002022c7652da1000610b800100da011424b80e509ee06fc11881d503ae526471c8db91cf62e4c6b24045800201b410b823103b21b9c0b3804520e20ce47d2845306d65b443ac8fd50d0a0142118c217000203949708d82842f0e4407280010217547c8ed40e580da000402280e5220e1b9c35a84d10cf241c491c821727e2042cb3f823103aa075c3bb8259037e2e047e482bf29d2345a118c223184a4fc4036826126d2514c09c81f2842f0114000907101ca441c10b86770eee474c8ed421783de4da4130410b81ca0004022910701821564838806d0dce042a072c045000203941e9923881cb085c022800101c9085e1f08045000201b487384032b4211c4000806d21ce011406085592da247343b28fa50a8e48a2085c4c71f49023e2c68aa2808b042c02283df059a01b4000808f027241948ed410b80da0004022808f027241940858001042d042e53e8f0e811f01b40228231277e023c1ec810b04c2099e0c08571074d09860008d82811f08c41118045277e4fc4082806d04c22c8c047826c84c3000476d8fbc84630004022823107be0b348ed42318002099c787421784ce3bba0efce151d3e067c7d3413f96ee2acc1bb8adc811f07640be93d1075619643c54045800201b4873808f076a04fc1ec83df052e0df411193f1008a07540eb818112ce0e848b487ad0c621824251851a808b0df461293f10446023c1ef83d9052e01b409f83b50002439c02289190766598432c86630cca0e7c1308473268257cca29404586fa309404783d9000201b40ee804509b24e7410b946b0c61011604783d907f20df40ef81dd07be04fc00081bf0c5a15c44b482df046201121bec08f07b201b409f83b50002439c1be96e7030254cc4b383a122d2550c2b890b2874309847d2437d80da000468e8ca70fa218c2130d6d10afa114c5be901716ee59c431b408f80da000427b81bf04c20df40ea81d903ae0e849439499011e3eaa1d0c26106fa075c0ec81d500da0004873912307423b6c68b8faa874306fca8186af1c690df6000837d00da000413084d11f7a01b476d840d052e4b949a083b103ba59e2130c00104c20df69438fbc84c301b400090e706fa3b6c7428aeb2a061d941d092e5245a54cc48c8167115a09843ac8fa487433b6c00081bf07f201a41c881e303ca2e021c8c00118c10df60008fbc869352f417242ff9aa6067474442e58e120b8e71b8d11036637c2133ce3903523ef2071c4d108be119428c864b0efd023e7c78da51cce352471080e3011e0d9441587330e621e1c38d837d28ba3ca49ec8f4a84c7065c6ec424397763062118c27b0d55063e4f58f771e760b946cc4147877a1912070c1a71ab9025687a84c508ca2c92023cf671eca3a446c880951ec5011673b8f5d1f463e048448db480030e04000806d008e03849df81d5074e01b400080e1277e011c0ea851b03b2075c0828629031e511461293f1041e1bbc29981470ade01120a3c05302f205f44b393d116461e74490918d0c1101160008629008e03840ea806d277e146c6128105041e14cc13186250ea2063c37794450ab207640b387770cee13440318b250a3a1094341869d210652cc83394cd057a4c5c2388147008a3e320a3d6d116fa345c91440e19036011c000818f297e1bbc35a83cd0461011e0008147020a01b4070806d0002011c0a393bf074d051e63e804780da00040a38105277e4fc41118c25011604e40c786ef0d9a09b431485330a36098c13381f30486326c3c4804684db2c8c9c0826c84cf100c18a824284c708c42c9859112b25c0c2204147831e051c98d86ee828f)) (q (ReplayFast.packedGroup 6 0x103602a840c88a7015422943a180aa0e823acc055112d1d4e02a87b48a170154285475180aa331a321c0550c851d3e02a8a748e7301544c344f980aa13e2160c05505811cce02a92d68b7301542dc473180aa3322394c0552bfd0bae02a82ea8e430154728471d80aa30c238dc05522b1064602a81908e330154acc471780aa4db2388c0551e291c2602a8e188e03015461146f180aa55c2373c0551e451b7e02a89088dbb01543e546cb80aa3242364c0552c091abe02a966c8d57015438c468d80aa1f8a333c0550f350af602a82bc8cc70154457466180aa550a32fc0551295196e02a90e28cab0154a5a464d80aa56f2324c05521d1191602a94f88c6f01548cd460980aa222a300c05528c517fe02a9450823b015408e45fd80aa512a1aac05506a917e602a93de8beb015495d45f180aa4daa2e9c0552545101e02a84068b7f015446d459d80aa40da2cac05520a5164e02a86088b230154333458f87822c322c6cc4b1349085e340832b042d151e3428691136114260a28143004a01fc06c448b82de122a27dc42104791186014802f0906082a031c64700c50ede27d83b71441112e4e98449936e0adc4d243f583fa1b72072d3d101c90f360b5924286a7283c1e48a3a8617297c1e48b5085db0fd454542b1852e0192155c12f219e392a135ccc31bd903ee857805501f60bb2134c0d901d5090e91e8f06845b09ec64241d1845a2dfc74381d11b0908b65bf8ef283fb25dc1f989a483a7239c48683d880a301446a6418d9a26270a0c2ca3b078e28520abd36901d6050c404814482ab0eec958415183264af20a7c69b1e69019e191806681db58cc43940e388d6038a05ac09d2ab102c60ab8d2c815359dc7954097aa623252046d08b03dd01ae82e91ce80cf0fc46ac40658d762f1a031c6930a11018641f81b080ab025c02a858d00a6013c32a86610b1e1644a988e7927f625844ae943512bd015602a8061277e018a030c0550b1e019403583cd00c2019c2fe8c330c6e0aac33183cd015101861e694c900c101ae03280550c02163c03582d5011a17f461986370556198c054c5fd06be05540008208811b5aec02a864d0ae2018c603820c80d709ac317805500ca198c3649059284e1912032c0650d9a019c316406580aa195403280670c5a51142c9820880cf1abc02a406584d60186357862e80ab0154030806500ce074c04683cd2d5a45fc0358ff90b1e16444cd899d133e25f432f85c90d9501ae1e6917f00d50236030806703a6015403285590cc6163c2c8808d13be41647fc8ea1133626744cf897d1342197c2e482b10f61023602a806100ce074c2ac86630506018ca1986ab06bd019e02a96af0cc602341ae806728320f7a046c05500ce0184032808d0d9a02c4315408d80ca1954054907b0dd61bbc657406780aa5abc331808d06ba019c20c858f00ca02d43148547188631bc4cd40b5879a19542ff86610c5615c437785572dce1baa046c05500ca5abc0358337011a02c60c68062811b0f34153806100aa019c01d84190caa17fc33086010c9a11243158571062a0c74b5a86ef180e155c03190b1259e2ef4375858911da03a423080b50c921c043a7808d10e22f8a046c06723ce16742cd822c80d74284031406180aa163c2ca92f700d60194331835f00ce10642c880b1297e532496a85bf089202347fc899b133a267c42a85c900c102362df86010cc60ec414194331aaa0232058c0550b1e165497b806b0cc60d7c2ac83cd07023fe436f805500d64d4c2df406b80aa04042c7859525ee195433182cd2992019431586cd0dde0f7c1ed835d253e557a032d6cb00c50156033803b0c02163c0c2806b02a20b540e980ed0bfa0d4c61986370556299402a845503fa166c5d08bcf0622053c3b380b1286101561558c4117ce2ecc97a826900aa053c032844a82ab163c532859112fa262c4c485c925e90546035818502a217f41e687cc82a301ac0c2860105a25324317406b830a17c41108caf0d9a18bc13585590caa1bbc375806b20f617e2035c65b066e32bc36681850be201ac317826b0ab2193415382350dce17d4110868d01da18bc033803b0b1e16440aa8c191da62f346168c1b0486054422a9139061624bc2e4892882ab019c01d81550ba6479c22a86f103fa4492378c92303ee220a121c59105b655f487e82428dcf32bc36681850be20884317826b0ab217e232dc655195e1b3437786eb030a17c4110862f04d61564b7385f997361a322f8ccaf0d9a0614317826b0c020b4c32a86610cc6193437783db0dd60e74373426b820609aa0c2c5f1195e188c2c786010cc6165437882d503a659941af85f9030a196c93541858cc616542c7966506be074c03384190bfe19842c8864d0ae2018c2ab8e6d030a3fe44c946f18b1e164437882810bce11bc03146f18be25aec300866305a20d7c82183b10b7e355463b46458c025aec16880bc8be332bc36685ff0cc2163c2c885f10ae2155c031818508de560ca3382810c8917c6378858f0b2a17c2378c6630f2e0d7432a8caf0d9a1bbc37586610cc61934b7386e7ab2615c2135d31d0ae1018663c8c2d18da31045f38c1100c2055413587a68dbf163c2c889a1133e266c4ce89910cf60c544c646cb98820ac61588bb2831b0424235818c8153019c20c86010cc60f7c6ef8f430152) (q (ReplayFast.packedGroup 6 0x164c9fc8b9105491c3634c8d6e86034fc4831411182220c049a341558a5246ec2ad87d721b21f043f08c6926290446088869b02aa1bb42fd86e907c20ff41da8757158229ec56889a5159a2b4c1488c3c822304449f48adc86b3249c91b43018dda055656e81118d7a044453d8adb10be081c35e83ff268e4c0434c86830cb2055442f80a90d6e2b4406a912315820c041df8a4e860314a433580d522461a0435e892d106a20bc41c87c10fde436437c90d30d4e0dd41ac83010aba257a180c5c7224624b441b875b14a62bc43d8828f0b922bbc2d39019207a18a4180435981aa448c23f90df27ee18a42c983db0e1a4a0c1ac415590be1af40548001116e4c041ff80d50cae1a0c891913d13622b044968a4f15aa0a3c309866b12b60c940aa816715a24c841938ad292b700044c8492d8cd620b47f98a50916f000435e8111131d217e35e81112b3a29ea36fd59d131e049400041118152044491f83e10dbe22dc496800115a64dc42ac885f132124b656981258d6e1a6c2fa832d09a254c491f9371125a049427284da916f1a6c2689531247e1adc56393f702fe05ec0f189a30f3e00043fec32d0be91b7e560923f07c20a4456d866b0ff90446054895d15aa1b7c2ae80a912b62b6c568866b25a21a24294882f1072436445b811092bf14a498a88170af6109c23884b50955256e5628d0115851b7e56a80a90d6e1b7c569847f26e24fdc2ac817f12ba2b6c70f895b0b8e353c2948ad092bb2b041e089a492b719ac16d92d1106a1fbc56c8ad1134a434c00085c90d022b5c2d3927d2c3e164a36fc2db15a60866a7592150d321adc23f93f703ca05ec257969b0c46164c21c85c104321b7a3f4c7e90d8525661df854e92971a0447d8590901f4ddc4a5854e8ffb2eac4d2478181522c3c2ac856b0f010c9e2ae83268f0315749b889bc8df702a458746a3800226da248c32907c60a443fb87fd200e1bec3c0880f05d21a8c1b9430b933a26bc24889ee815302a44478b8281530c2c05483810002223c2b889a11366282c1bb8f9e861702a400095ad111e257a16ecaa715a20ddc5a740a987fa430c32594eb2b5a223c91089590f92081c2b88b8312ba256c4b0896312ca02a416e830b159a2cc41248f5a861702bc53091b114d10b766a58d2f05ba3492054c30b165629cc308883701522d341458ba7168d25965458a85150646c4543496192ba0ff4910956520ca25824aed08101aa25724b1c88f2b5a257c4ac4961911e0ff437485712b5a081c910862912ba15cc065810d063d257e4e289c9139646c44e9495992b227524aec3fd0dd253acad6888f0c52081c2b8900b189230942b9495987fa488444787c90ae22e0c4ac8d6092b701a412e825b2c1200bc9f8810d0b4e13b4a0d857292b32cd40578a6a929f3b6c457c9d51db622bc4a5494d9b8e10dc87e969a92973b6c4ca492f820a45a2495cb7d1dc124a61c08edc909f275c4e589b7109e2712493c4211021245e4be89991fea265a484c57d096e271247cd67f216e4adc19691f68ea71d4c39448f39cca070477547d5960e1f545b447bb8d6a197a179c3d10f7506667438ea50352375a0abc19911ce28cc10488f3031623e41ea890902ae03b40e780eb08020bcc95349098d6a21cc19787a526d203ac09e807f0cc1240633c95da91f323cc4738a6312f2062c35a8b2f015e1c6467d48f3acae0662476c3d127350e661e895012442554c8b685be83331bb40cc836b070217ec374820914660e741cc887302ae1d72415d23b25be1a6c2f843b99056144c92e41998772239c4bc818b1d4a239c0c58979033223b41048a330d360dac1c0815719a239f2476c6cd0dc90666473818b04120dac1c0819891cf28cc33c86b50ade23cc5ef8feb0b460ed44e691b928ea239c23f894f023a23e44769579217523e63418b69160e2cf482b8aaa91e727342b784d30aaa23b6104856f22e9153e2a786c08917158c24548e78cf215bc26545498a920622471c5d30801238633e803108424f3224ec0fd094e127246fc4f7040d1cde39b94ba91b71c8c3a08f1a91770cdc00048b982b651fa0eac11503aa48ea458c11d1dc922be1dd89b6914b4c8ca64840d280d228e2bc8f9c8f2710447d24691800226522fdd1e127350e5e1f386910c821f6c5e185fb0be61e4c1cb489f8002275a44ecfe113a916be08085ae855f0abc0d99392912f19ac33446bf8aba0ca414890030c7215740b88ffb216a20bc3c886bf0fb617b4884482b8be2418224cc4991055222e027918290fb343467d81c51a9921ce26886790cc5218600089cc8d671acc810484b8aba212a42ac1d92aa51e76911879d01bd1f162ee94ee82231f6c37c87c5284215fc2bd811121e120fe3329058907b174c201482d8c261b0240dc9ab13ea1a2450643a782b60e9a408c299218d20366f68d710386375a404c66b2761201e5828b0323622bfa3f1c61314f11dc63b890fa8fa310ac65047cd919654a401847cb95a62a1c8b38b588f6b4c942e9919122451ec6309861114dd1eb6890845f294244dcadf47a78d164afa3cec0a30b250e861d095e28f370f4ca80829725ce54fc4518797810209f49ba42ff82d60bfa1a4c34904c51e2604f94b68f0f03ac4bb47799a8225da3b8d1df1a8108a634982288edb4a74230405581fa46fa007c055001d) (ReplayFast.packedGroup 6 0x22a0a3d34702de02a4088814b028e2c345458b710e8e160c182878f13b618b20a5c11102de02a49a382b50dd20f8437286570cb2439c00286b70296081c1708577066e0a9c1749247127a2d44546861b0492086c294847f0aae05ec32485b306b22db2174d2d1105e40c41748a7f12ca597493042e9a5a220dc3fd866b0fd22c2c8b394ff0b8e1972170c2b5076a0ba482c414b822205bc0549347056a1ba41f086e50cb2001487386b7131e052c1ba89c513aa26dc308866b06520a4464b9631076a41620a5c98f07c2052c4c782b5076a0b8419482e92152273c43c89d085d3505c985835f2496522c11c9467040e18b42ba82bd08fe15c2170c3b513722c2c1af822104720de44e742b580020e041ec8041115e3e3a0b7c111000a1bb42fd81f90eea48549a383b50002263c020814b936e22644e8414793a6163c5bb41258bba55aa020c9d306ee265201ec52909920fdc6358706800b00f402086fb0082001409282b515fd0496271875702220ad452b8b0514fe1bb430a86b108ee0a2c90a86e916160f844024041807a0014088812508fe010498086570aae059c3ab8b3514d6051c4ea4041824a00f40028757166a04445358a8d00822752092c125277604942718125000a04440b7814b14c22a1c02089ca82df2a0c37685fb242a0ed43a38b30829711dc08886ed27d217ec90a86e90c960ed436783e10ab2052c3c887db102e2d343a38a8482970ca42c19329071d049601e800514d62cd45ae854513a9031e0869355063d00f608886bd01521f8c0638329029605bc335817f060e1bac1f082e9024a2e0c3348a4714b6298401e829105c1049608883290d7a02a436f8125101d0ba635e80c702220ca40b7866b060e1bac1f0817f0fc602a417484d306020c22174c3070dd60f840bf8111018e05bc335814b06521af43f180a9170625943348291101e0ba452d430782fe0444063816f0cd60ca435e87e30152195c34d830907c60c0678b854e85d30b84530417fa60256741ff934701aa0c0434c86292016021c612906282df001406386bd166629a499783bf051e29cc41b875b2ace274a0a5cb65018e1f8c335814b2b3a081a0a5c11106522a2453183e312b1031e35e80a914ae2c3457f800502221adc583878124ca20dc3b0816f160648fcace83e114fe0a2c0638b0b0c3649ea063c69b2b3a48fc05486b7018e052c685416f95fe499441c86f9105e436441a87c1106e1d6c35e895f160a11fc52b8aff1e2e26dcab382890b25001635b830502de02a4002923f0dd653ac32586570d060c1c3f182e915fe2c345838b030f022c2c9328529106a20bc41c88090f82436437c85c70b92257c5848b050602169c23f85570b2605fcb0f42e9860e00143758657247e05bc08882e9166629a45a7932f16ca0efc1478d0114e62d6c417847f0aae40c4b3442e9860e0014182866b0602044419483070fc600143758657247e05bc054830905d20f8c2a743098fc644ec5238965051e11fc50b8556860348fc1804307800a1bac341864b29d648fc0b780a9060a04445878b6716ee2d445b98529060e0c04546430785b60f8c30d82490b6612445b691670b8e169c0348f4e860303548028085060100160b780a91e2e00120a5c68102950ba60b780a91e2d0b8633581110d161a0435b9265106e0c9c5d38a5f14ce1a6c0a5c5f509a223e2002c3ff07c205bc0548111000a2a345458a7f1506291c3f1866b06520a3cb18855926e243aa002c3ff07c205bc054800505c21f8c0a5847f27ee46e40b389cd0ab22d947388b0685c305bc054811114d62cd410c83db0f9227545b98001015e09240e68d22829700140b781110296160c889883b05c2296c9328a6885c304442c1911310761e3c3fd832908fe0ffc1f0821927ee46e40f285592d3619a423684270c6a1a920a5c7e3000a05bc0548a5706120a2c183814b16060494351414b81522bfc5869265106a1fbc41b8761105e19ac088868b11ea23c435683ff07c206fc24b852921a61a9c1bd814b04322c2a0a5c58b0c3609242e7880305d21c0c23c948e800b05bc0548111000a052c57b821b14e620bc86c90310f61086e5878b3516ba160c88c91ba8297237c002c16f015204440028b6716ca052c41790310b062c1a0a5c7e3289d00161ff83e102de02a40888af7000a1a640638a7314d62c3c5bb8b510516134434590b7087a148c122812d0ef5031e34c83ff07c202a408886b7106a20bc818858316062c349e790b70b42086c2fa8ebe800b2bdc8c381bf05c200145878aff161a2c2c52b8b050fc611dc932858b0c360a2c8554005860a125c194858305221e3c3c6879122261d843fd877d0df220ec23686950c36459c124889906e6171c13985b505d2052c22880e7000a18bc3d1848b0f0a12d4063833706fe1a842c2448b8b06444c41d8a73027d11b65b992d116e10b8657b80010ae20f6c0e68f4704920b845858a6716b2122c598416f860a044435e86ed0bf6224490a86e921ce4d1c31883b50b8e0ff425a820707ae0cdc23686b30f962a145a68b47160605bcb0b47cb8f9629fc5418a47150e0ca452247cb90be1fdc3e5916709922cc467f924690bf428c80387b18b064932359c98f13a226044db89cb138a162c30d861508ee1aca236c6e907fa11b49a390e7242a1adc23f954902fe)))) (q (q (ReplayFast.packedGroup 6 0x8fc12080890102133405c8029084a2c942928995134a0fdc4e947bba6c60cacaa98093047a1e8e13f90588f3f19e49cd96d08f2f522c592474986560ec415183890842197498486a28dbf0ff44eb45d1852e54fca808797047d173e78490d71dd516168bd88608ac305ac90b44bb8ad244720e0d3ab24ba3c1a056c0ad03822c3a056c6ed0159070658386b70382567434d86eb07c22c3493288350efa2b0425d8b0509b21b7c2b085250f2a04b43d38a9f12ae19543a34561838256744db874909762c1436f84d915822c3493288390df220d43f7866b0d36159c35b91ff0b0a0fdc58084b5153e4f84069874689772c34932882f21b212ec2b384770a8605ac4db41c183822c0a25dc1c11606567451041c1961a2c1c93285670f6220e458086f902fe288490889b6815b4d1c0568b0f0d6e24041d086e90bf607042b79240888b101c38e86308383082468e89b6815b2c3435e844503821e8c27b9347015a2c545648a332a9204bc86789bf04121d2472640ada42a2c2c9a387a30d12184427b85290ace49943cf8809107255242e785d10df2433c2bd857f1cf612ec3a480ad1c7111163d1849709ee1b9434c8b0b08563f3c2229049269e4c2c7ef41c18f4615840e08b1d09ee201a3d8c66b0a5247fa2b0cb0f0f4646c40e0c7a3159607049a38a27025e2c6c5938561162e3e843ed883909ee062c4e082ff0f7507060e08b27163615843d847bb8ac25a249618e3d0ce60ed40768ab08f632c6c0bf818b13820bfc2b88eb883831ec40e08b208f632c148d887a283831e8c3d8817f03162e0c2b8852909ee3f6475c925324ba3c2c73b81c1145246c451147b18f4613dc9a38571041215d49aa90f51b551e8e8738b028f3f19ac29491ff16011e467438ded0f1f0674775478d836e4402396cc8721ee1cb2168ce81033a379213bc2952ab907360e6903d05260b4413b835e881715e420547859f824824779406f80de3b7238ec0fd0e391d861e4882c868b545c1958681053a1aec2ca831529ba540c90c820b068a03dc2c88f1f05f90b9e3fd87610c2e0a2c1f8824922ce0b9c2e383050c5d1936238864c87331a0491092ab07fa0e62066c43d01991e0607e859c8ef7263c30f94808edb10248e5438f86520e3a3aed2212aa61a0435b86550b1e1c42274c55d0cd613a21acc38126060f5433082d480eb01d4515402180420d623a3c02112951c1e01088e08e0b00843dd47038042204237dc0210f991b7e010876c83a700840e942b180420ac2230c02108c1039601080e4842f008410b4473804211ca359c0210e091ac6010879e8d4b008448246a38042378a34ac0212581178e01085e280ef008403b465f8042455232ec0211c7d18d6010909c80cb008403245cb804222b22dfc0210ff10a1601082848b6b00844aa45b38042254a2d0c0212535163e010909e8aef008432f456d804225022a7c021127114c601089328a43008429044e380422432248c0211205123e01088fe8917008447d44798042514a236c021117d114601088ea87130084474437f804223921bcc02111b90dce01085be86e3008446a43458042234219dc021119d088e01088208417008446541af804223220c3c021041500c601080308117008404540759466499441a87ef07ee131c26881871466499441a87ef2cc6171c1bb8567146a475451b869d00ea49e20c3ca3324ca20d43f796630b8e1dcc19183770cde19f42d38221068a0f1c4bb4075848a19bc03a852507ee207c37b91b5145501d61918a3314561a2c93288350efa0dc4096851c80e71adc2fa40719afa3dea037c8a31f35014e7e185791f81013e76e83651c9501364d9855d1359008e35b869b0be900861118073004600840d7833b009a0624492953307c22474879890a809b2194039804d009e15b42b58946809b014c026969a809f01d4037804f098a0cec0d7807100e61af4029804d030e1bbcb4f418782ce21944448951030254cc33588fd07c2229c42c404f835e01bc98e8865004600840df8187009a013c5c2826b1502069c1ce93c8867701c44a240e19e0e038471741af809a013c1bc837280e301c4037820f035e221443280732d32222c0d780c50ad601340278f991bde24dc47b88d9067622d2062c0c5146506be02696991116013c1218937124a14a448a4073927a008c0d7802100e6061c0378071040a0134027837381d62212039c0730ade01cc0378053009a01d41b99011098a24941bf96a112210dfe432856912150dce432822300e601c403a8539018a15cc1b98fe286f3013c02681ea80e70134037807100e606bc03a8c3b009e088c0f541af90ca01c403981af00020f441c3888c835f06bc1e8868127364e84011802103120bca0d7d41f06f201c4037820506fe2214432804d009e2be40d7437f86fe41c48b6437f86f201c4432806f040a00848e5904123510dee1e983b086f301cc038838910ca01bc102804d009e0de40758411283e1d721bcc6b522da0ea41ce85930a963faa1b9c06f00ea11fc2624309a26a15ea183d02d0db10bae17584088603106424791b685d318742e542e18d2614a43e842b592ea071a10dc6950d49052e76e8e6103823a6a066d2b708de42dc13d869d2b021344298815f0116052c2589515019a21aa0a5c4d10a62057c95b869d2b0211bc85b827b0986) (ReplayFast.packedGroup 6 0x44c9b88a2d147228ac22b8a2f0f6228ca22bc05f1472044c8dc848d1476134c34d85b500e9044e02f811300be15bc51d8a2b0c2228cc4bb855909a628b451c866b24ca1ec441b8a2f0f5e1a6c91f90f9204e0f8450780ab08ae288422c87c71421116635c85d329ba16d41ec445794761d7403aca1900ea28520ffc97702a618245ce405f80be28ec3ab8a2b00be28ec5198a3d147228b4b4b88450f5e1fc433c856f1a0625dc87c8a0e80bf28ac51c866b0d7a28f435c805f08fe28cc37785670bb628bc1468bb9146e42f44bb8d65015e283c32285d303fd017e51c8a3d145a017c51942738d162862102c2b1146d04c60b08204822711fc7f18a39147619ac23f937127ee28ac1048977146615640b392650c2220d44179031022628bc5dc923f0d360f8409882731442115c2488381007d115e1ba888d082109ce40c91ab141e537450841318d7241ec1ce88e2822728ac51c866b14661fbc869868909ee131c35382730f82220c43f926523fe20e451686f908fe4fdc2bf857b041225dc41384b501e6116437f86f5095e12ac391872b26d2109c28085070226115c098837706ce4454717935523be014417c8e028bb713dc2638a33147219ac35e86890dae1bbc907857b096a176c3f78fe921a5176e41a88432419166e2cd85da8933126445d8df685db0bb45bc41a38346067c6714797854e4f62102c00104091e3e8ef91c721fa020c6844781a9160d5a3b6c1ef03a228ca363c6b70b2517b60cc880d03261e3a029c0531de506363de818c8bd307440f789768243345c09043bf851e0efc0b8903910960e543ed863b10721b1a122c68f099247d441786c50bd217b4a91421ba1fe21143fd90930436091433a898e847f025411f41478dca1a640a341578646055a3a4c6810d9d0f062cb83c08e53075c1044711986a390a31ec94d20190e8635b83a085a30b4431e41b997e606e2211c39b0845084635b82108dbf230c39446d18dba335a1dbc3b71a310e4633e8390806719bc01943a78cda41ba0c2c6b71055058e0b183a682a700040c2412982a604a2266c6bb09990c8e19182068d4718143c042418d760902259c1e1238107e60fc80a8819b4adc85b827b087a033425982f904aa1a74890807f2885178e16c881289370a54368409786f2025a1bec60706f9108e1d486a28723108c2f185a485ff19443f242618722126a0b4c26105fe05a458d4663827a050c26e81170cc51b2e3a892d48bbf122c2fa45cd9d523e9c0ce8e228b8b4d4482c45c1a6d231ea298c2f1215d147e268866289f71bbc375869b028108166138204824f236c09344ed840e28ca233cf591b6239cc7be90891f39110608a81e123ad0fe601784fa87ef28cc518855d14750f064e683c104122c621e0c20914664da40e842d185a2065c0d48dd0873334744e6436d96d20cf61f98ad486472734000959d0d361adc5448ad527d256b45b28b67160e19ac1e084d10bea1fa4197832d0ab214c44b4431b8146155a18cc0950ed904d632a8710818704d42764063818604bc2158062862f23344db430b8b1e0e62072c7df01c90c1e1e8917a860b271c21589d085f7047c01842b1819a4e9211fd33b070208fc4e6906d1aa23e7a11fc20918f903de92e934c812b011c1e983d10002273411f8095131e272c4e2855b01ed0a160f981ed01f2036a120c4d70666164204ac3d107a619e414e83f908ce5494b308659012a1c1c3e294b304810256a9283f90d2a196c33c80950d9a13d4a348832812b0fe4b30829d08ce1c1434a82850c56564404a4285853a196c1fc86952cc2119c38295250cb21ad415885df28d22c9414285c50606118c99980cf0df90a161fc82fb20fe0c646c0828502be07b217dd20b0d9618c2158d6e105f60c0c18b80cf194a55645924241819e0c0a11fc3d100021b7c1e88001139a0f4c4eb800513962714ad68c9d138e272440589d0808f19e4ac4939b1fd6156402391cb24ea00044c796d101ef151c4e289a5139626046258ff4808f3fac2ac86792b124d8c1f0879f008e2fac07b8305047e263c4e6854725a6211c37c82410bba56bc93c84b5001e15ecb2489c507ee2612120c3e10f3e08fc2a39589131e4b4c421877d1fd6156412089a513a6271403383f7132a554c4c0424193a208fe0238389047d03de023838901ee08fe11f800081ef19e49b19589008e2fac3cf8389131e03dc11fc32b012608dc3a4879720b103de1f09239139a3fac33c9363071203dc31285a723865334211842109ca0a5c15883b1064219642e08441134a151c96988430fde1df4020836d06de09240968a090a3e0c2a07bc54725a6210c3be89cd1fd64d8c33c86b501ee0a5c15884cd0762003c19095af138a0e044d2804106da3d9c12484b713cd03de1c0854725a6210c3be8559279a245c272833d04761734040825f27e202f411f80f7134d08fe020832306de3da47658f6d1a523c7470240f7935a3fd44bf40478f3e56240df82410f7600041f0898f0c3e151c4e68feb0ab24d8c1c486b507021f2c14b82b12a8e0ec411f80690cb20224040808506360a042e084c5099a03dc05c8029084a110459285250a720c1c27b8909008d09063cf83e11fd61564ac483050f7600044c7854725a6210c3f78241212a1f2e4e2898107ef3fd44e54241860a1eec9b183890d6a)) (q (ReplayFast.packedGroup 6 0x1aec35780a906920a8402a86ef0c4618a419b8c8f04ae32ec589804304e225da12bd1910cb643f209ac1070b89044e133803081530cacad186812736015409a80a9111e163c07682a104ae1b8c15a90fd1a82044a12bc1350152163c19583491dfe49d42df905906be0afc13f83f881530cac1ad813505de1b8c77f82a30c0e4f4493a92210c460cacad186990cae1a049cd805501521a8c12b84c10e16426c2214257a4e60bf40188257070e416217ed2af098a0204133835e815302a43ef878924e6106a177d5b305420cacad18681273601541a480ed056a43f42b8857514662e0c6c742b580aa03b4150832b2b461a049cd83490762181c35180eb146643942ba42a186560d6a09ac32b0d021aec2c882a10712114477f8681026909c60a6826b1b6e365c121827108b621c2150c4df0ada16fc2a686c680ab0cac340851f00a90a1e790808a8227044c7de42578f46095a133c3f92511015602a888c847b273c4ea89d113a619ec4d2405580aa50741c382870c5a09fc04986ee81cb5b444e789d125fa274a02ac32b0d02021403f82b500aa0a8c150829d06e20de434e823d027203941d4835f164618b4a46888d02c2108c26d94b703d50396195868106e20a7414b80e5111a04e434e807f0d0205849ff955f0c5a523426d95c2847b015415a888d02c2057414e86a30625015611e832b07620ad479f834904ce01548ca423d86560ec477f85891119015619583b1056a02141a486bb22f60d7c11e805520b20574333851a80ab42dc93c80550c4e0bf211ec32b07623bfc34086bb05de084c81e95f70d3a08f408e8344856b01fc1a4832b0d021aec3148623111a05741af82b506de0ec42c9865506a645ec06c82fd042640f41bc928c86a701a493c835286df0574042829705420a74753928924f25a3a15ac681111a1bbc195835f0c464adc81e815d02c218a404283490d761abc266917d09a20fe4a0d823306de1ecc0bc82b51dfe17fcb6742b5853a108c351800d15020ad21b7c6bb0aee0a8c0184353a31e146a017c02f004e0854243859286930cac767431787f2105a189c3490ef10c061418bb084e73134103420d87b63ef2102c31713ad07fe2c689d683234b8c1e988510ba105560b5819882031584964920680eb00345b2807502020c8c8f1410182022d540a9c56f2bc2081a080c53b012a059c4e6832300022da41e8933b008a2b542c28559165e2a2423b83f1245101d60068b6516ce19ac1918b690d0a478c03a8a8906262d540808167139a15947ff4101801a2d9419191e316ce01d4544958710c101d65b4866b15aa430442086f700ea2d540c08b2f10a63fcc2ac83b52a9901d65b4866b15aa430442086f7139a00042b29687244a298c4b88b60801b018451c868512ee01d4006805f1462040451784c92d4e348451d8a2d1466131c8d1807b1fae1b345158fb502aa06b49b48d5c8203018451c868500ea1b5c02f8a31020228ec3358fff02ce0edc0c886ef02a5064651d897700c2017c51887b72aa628dc1a9853e8203040403086d70fe23cfc0a9c3810f2504064bb8209146601d403086d7001a017c51887f102020bcc3db8167146e28ac8f9921682031ad44bb838108223e7c76e806f0d9a1abcaa08f8c80eb25dc02f8a310abe28ca030ca3d00be01840808a3a80c301841c88a2e80c30184516805f146228cc35e83f70d36134403a8a15001a25dc8a88835105e1df486c91410c7e191c28e86eb025a0f8450c841106dd01d651c820d145e134434d86090dd628841f0805f14621a0428f832124be25da030c6bd0d6e003402f83f7072228bc268869b247e14641f08437147219ac03086090bea1d1c5108321081a19a4507406180ea28e2006ca3300be00341fb8a3b1462018451e897702a609148a69077145e28b487f84d10409054e4bb8b9d06a6054caa9922102ce0f84848400d83fe25dc1048b130cf2018413986d5147a28ac292805f1462156c51c884d145a1ad4006800f26d21efc3a787c9096218bc04093550b465134167850f087a179c0c883b7142a517c640427383fe08244bb8061147a28ac292805f1462156c51c884d145a19e435a86cd1502003c9b4874f0f9212c49aa850b0b961fc20ffc6b5001a48e44bb820923b622943df863080c3017c03081018cf21bb49cd897704120e8468e92410dd1018651d8a3900c208345174061820228d40308a3b147219ac33e84b500be28c4873862314560c042d2410180c212d402f83f714761494518919d166d018602f8a3b020228d430580610b8e0fdc2928a3904e62022080c0610b8e017c1fb8a3b0a4a28c42ee8a39146e13a43438a2f1a9e134434d81fe80c31adc0068457145e134429b869b020228d433e85a516de18bc27286d10cbe33840308976820328ec22b8a2f147219ac29b805f07ee00342928a31110621fc3058b37106a20bc41c87ef21b21be41d38a37256e49e4516847b276a150c2bf857b0c7e059c0fa88270972202431785d51b02040479b926888af28ec1c8ca39041b017c51891b11455003602f8a310106021c29a846b08de0e445178a33147228d410691fb001a28dc51d85c909d108364bb8535145e017c5188a331472021c0418391146a19b451e928114760834237846b0abe3484516862b0e9e2c4a089c35312ed017e02f848d1476) (q (ReplayFast.packedGroup 6 0x25600c8b6513a60cdc000800d041207dc599907116b60b7c3cd809514d1019e246806704121b5c03080190dda2d6c4e9816b0bf61ba492082e316c902561e1810080cf006419b800113a501960fc800480330cdc0328001139a019c19b8065003200044e486890a52123448086ed02de272c2ac89c7194248541824067a7760066060868500320cdc03280010cde273483689cb0892269404a816702f203d442187ef0d4e14942948067138e0ba42ac844280cf0cdc0328001139a0304342906d0cde006422489a5012a05e407a88430fde1a9c29489c92cc6171c3be92b713a21724033821b139e263c213908306c219d207ac6b52d2e430487f89c7131e274433a829d04a60dfa060c337113e0192036c3d3052e54fa00cc33700ca000400c838120da11240c095e10ada1b347d24019866e0194000844b01820cdc0328001139214a44eb866f0eae271c30e906d134a0064625806c81830cdc430806580ca239c1bb83b50386019406086cd01ea08fc9208209139a28cc5aa8b69067a0f347e281ab1c4903d61bb83b50386019451987d516a9030603289cd00ca0ddc1da8a3307ae05ac1fb80c107a62cbc5318923123e2d842b18477015e185411285430fb21f748a487af0eb61cf495a84930a5e0acc0de812301e9030603283d7066e070c060855907250fde03283d7038647a42ac83f7072728cc5978b69160e0db423b839287ef47a42ac806514660f5c0b5833706ee19e435a83d3165e298c23b80af0c2a150c3ec87af259610649e694f70e320fe21ebc209066e0ea4495437780ca19e436a856f16aa01940e189cd0cf21b542ac8a3302d62cbc5b484770d0a0cf491443758412273435a87191501070e21e806586ea0cdc836833700ca08243769239091a0ddc35a83810dd2111492081c31d350dde4bb837580ca1b5c030837503ee082419b80651e120ddc2b782de86ef07dc104856f0bf61b34211886d073a1ba21bac55912020196032824c825b15bc7844065801a0194096833704121b841eb82cf130240244db42cf83ee3baa096c06506ee0dd40068209025a07dc8f582df162645cc16793a080cb0ddc19b806507ee0f4c9d08b7c87ef0ddc00682090b0e07dc8f58209067e31f4a8f8b1286ef003419b8209025a07dc49442df83160edc743412d801a04b44db85f7064a4b1c4209007109e15bcb2183f7272d04b619b906d00ca1a14337812d0db2210c3f786a70a4a14a44e5856f088504b603286170c3e18744c7829d1396274416f89c680cb0034342833704120ddc09685f30c3e18740a5806508a2210c95989a480cb15644c7829d070207f47d292290d9a059c03289c682971ad40a5412d86ee003410483370d6a04b40a5c1f723d63b746138661162504b61bb8b7510861df4006853b04120cdc6a889c508ee0e040fe89a51b161e9c0b3812d0295114634283770cde1fbc35385290a4a110e33c924f13910dde1048377134a00340fb91eb24aa0cfe3668eeb067e37b221ec1571399108e1c08b7d1db908a623d8228883724fc2a243f982d633ea1fbc3b51fd500ce3f787732cc654ec01943ada89a0dba1d4c00d03ee2d521cac02b004a04740c343898d261f421b8c56502d64714a10420d9e2e08321b7c001089508b60f5901d0c6d01e636186c50c7218ec2f780790729058e257848108fe181c329800127e20dc41b784b1087a08b41c480050dde511499d83a9075a59640b19064875b56a49f88c84875300043408653080607cc1c8d34d0de10e261ea86ef02fe1a6c12d95050f1508b6329800106e20dbcad484810c0e4c14258843d086e4fc46128001125e18c431585e7045a0d741648233063e1acc0ec830286e312c434085f9091e12ba1b7c001095e123c1ad40ad815a29fa1a9c1cf00190d26000906c868b01fc89641c39b3e070c76e40b5816a1d42059c60101650c06075830086274b54686430183d625da054c0a900190bf6340834d0b2101c60388ed085df04742a4860881cf17ac1b480e70352067474342b58dbe0ea4058c6551812164a022c6832cb615640b386b50d3e01143828ba308e2154c2e18625099a364c1ac86610e2a4d54b6880b124520ad4a4a8b3a85cb08241508000811b19dc04642e383ee3a1a15ac7150af2351a13fc0d10d6109c65b28a55002e2962133ceab21923ea212bc46121aa090e2428030842b06fc104904682b320c490840f1951e4b1c54540e7896a133a054ceb31e0901de022863080ab0114318832b20b20c0402a955307620a7403b40558656416418080552442545c03bd565070d01560228077065641642c484fd189a015403b8045189a0cac1af917b139a16bc172407786564164180948a80ab35045194045805e3cfc195805500ee01141d881810ae1011603b855900aa45ec0178f3f01520cac14b835b1f7a532417180452da2274c4ea898103fe19acaf64055801a00bc150805501da039c6a04047a742011a017c02f1119039600694e1048636dc6cb86a1126a24c40ac80f101c9039e35d919101fa196c2ce4077854202a41a4807681cb039c6c2402f81520a8437783750c4618a419586bb06be09fc35784cd04ae1a9404a865502f2044c10a93d1005e08cc109859307c2128c2e18a8101c9095e195835f0d761abc13f80a90dde0a8412b83ad26361c74984878684af) (ReplayFast.packedGroup 6 0xb4212931281cf02c404b83d501f60b640738239005a4aa498940fb984a0f5435a96d720b2091c1ab873128d20bfa073c09707aa537495586ed008a052c2368677041502c604b83d501ce19941ad809707aa039c332867f008a4aac07d80b1263503ee04b80e709ae00a41ea883f2c26011404e93691dd9039e022814b012e0f5434086b501f61964197811b020622c40734103a89a4aac98d86f30205046e04b83d527e2492c1238c25008a4aac592946902071ad4376883c81f7011404b83d50d021ad433f859106b60f5495586e3016203ec073c00f01cd03ee1ea94dd080502c60a583d50d6a19dc364931324ae2a02022c09d037e025c1ea965b02965134955802906160cac91082972aa60c1c0bc817d05ca0f840f281e32cce06bc0228608813b025ca2686810d6a0274aa985950caa040c17740a7a916223204ec14b0316025c04e820907aa066204ec14b076d025e000808d012e00040de820900520f4c7838eeb26aa37b4540819d26623a1a04bc001037a082404b83810002052c2118edd02d6104204bc0010296025c0c88559013a029c05883e10052052c0de82090702433c21187591dba392c23882dd2da213fc91440b1837a08240fc8ef2814f052c376879a813b06f41048e86812f0004046c1bd0412052c16f40298052025c01481ff011a19440a586b5013a062c08d82970162340a04ec029037a02741048790813b00a40de809d04123c3a04ec3d3041200a436686ed02461014396408d90e600a40ff8029000206f4104808d09ba052c35a86790b221a740538b7d08225b4482381ab03163bcc1e9809d00d9029e1c081bd04123b7204ec409207a5712046c029011a025e0338690811b02340498029041210140de914702960edc7404093852e0dea046c14b0d6a062c0c480a707a648b404c82eb117900a6046820925560f540a586ed012653740148135065e0cac12584090312025a014c3d501264aac376808d0d6a00a4012840d08da03ec32a809c826b0f5404994dd04ee4aac376808d0d02052c35a83790b221024910818b02a604d426186230982167493e8ecf12f60afa0a9c0df013904d604683d50126537495586ed04ee1024910814b03160f048a382090d6a0de434086fb00a60ee408f409389a202349b492ab0dda0f540a58093013a0cac0c54093811a4da495586ed07aa1a040a586b50b221a740e6809d0316488414b809305965b3a04ec20905e610148a382d10bd1025e8a382d0811b4aac1ea814b0d6a025c04e85932b420a6414a86ed011a16e4357835f065e114c37d941329f64fc40a9408d812e1ad42c9829505320de495583d50d0202345ca81350c52188c26082d924fa08d4045853702722fb428d4135812e023495586b50b260a5414c95a1013a1bb42018d1707aa1a0425586fb065e04d4285805302dd04d61ea835a811b1ad404b8593052a0a64ad0809d25561bb420183d50296086ca5b81c30cb204d404681ee84371ad404b85930532568404e92ab0dda100c1ea814b0386196410d86c902760d6c82c93032b85086e2018d17050a144c28b821b139a26ec02981db22dd086e201820b9a2e099a0e1c6b5012e164c14a829906f2568404e92ab0dda100c68b83d50d02052c378859104ce092a0a9cc25268211e41ad815b260902762ca809787aa027418392212aa6596c0bc817d03c6082c4a48103012d027604e810387aa196433f86070d6a41641ac930b0506522ca3482be813b181c95583d50d02052c35a86f10206027493182d7047213442fa8d1b263630949df946909e1040e0a586810d6a1bc41ea87fd0c0e4aac2ef837908fa103c2c8923727e60d3c68d877f046a0bfc29b808b02a6040c931833b2635040e1ea81031cba18ba0a9c14b0d021ad43788607037e4aac1ea86250c461bb416a86ab06d201d48e696d1095a1b4c1cb88568297019c0a5838b04361b5c0e1875709a615bc9d083b502a6442c34887650da60eb42da861d143a1a7436c962115b22114566858b2ac1054e0a581530716474410d41538eae086c36b81530ade134c0e1800117be3f8c2aa85b50d06089430e86d9108a211c3d786f9047e2ccc15b8acc847f15a487c900114d214a452f422594ba2ca405785691ac1052e0a9875700ce052c580821b161a5a5c42287af153e26dc5ef8a5721f22bfa0a5c14b0385054e0a98b07044a070c4e6800102a6086c5ef8270844b273410d914b02a61b5c3ab83bd051e2d9415b8a252bb22b920a9c1530385086e24696d0838700340e1820911ce19e42b7848d2c861b5411281f704350896246856f00ce265499d844a843748c47794187872a164c36f829f0536061a091c067024507fe03389948247048c50941c3a7423f8c1f081c30c961a0437581f883870f840e183d10b66152c36786ed03f300340d596d083870f841549146837b019c67b41238246019c55a41ab87e6019c54c416f97ee27320afc15f0e2d052e34883d10d4904b61ca870282470fb454f410183fe561c10240f58d6e0ffca7584f881831a0491083732aa50256187876f0bb1019e00c833700ce2d945bc89d30002003404a8b410c3a03045ad816b0fe61f6c423903515b5030600c8b65066e274c000800d03ee08240968569166502563ab809500322d944e983370002003410481f716b6157c784833f0295))))) (q (q (q (ReplayFast.packedGroup 6 0xdd200cc00f005200ec00681f714c600640a583a902d606f400b8c7d02aa0db42ac86cd07a242345978b070f5602bc30a84772b2e106a01dc0170052003c006804523d600ec7438c7d0ab21b342e785ed03420c4a01dc017008a00ec007814b14c200a4a8f91ed1659011600680170052003c0a58b5514c60854a8f91ed165d00ee01480171e1e003c2af8f090d9a547c540402f801e1ad438c4017802e0066126802e802f00a41048017000201140fa802f001e052c00c8a57160a157c0238b0309a22b0401d852500da2c2c87f8845108e1be42c084b500ce2c040b182e701aa29fa033c029029608240008045160a157c0fa806680db00bc0148209002e0064000804503ea052c582855f008e2c0c26882b10da6019e6158afe807700a40a5820900020114582855f03ea20a48f2861700762c02023c685099214a403d403b85622c2a00cc209037e01d200bc02f005208240008045003200ec00792e1002e00a40078a1d159a0ef45c7403b8052157c2864019805e005c00c402f807600bc3768b78808b019c014402f80762de40228f3f001e4eec374802f00da011c00283ff02da09cc3138109063e0224a57406d808a48549dd8f3f001e224431885c7096a011c002814b16b62dc45a782291681011e014814b031605a475e402f8052011437493bb1e7e003c0a5934b26aa02f4017863121ea0014136402f80524d2c0a5802f07fe09b201dcb6502962d6c36b8045007600a402383b5077a2c340368209001a07dc04183e10c821f6c2b08b328107545c1768ef280db0114014803b008e0ef458683071516187c1da8b6502962d6c2af806d24ea3bfc0b39607169e168456d902b219a2dc2036c029008a00ec02383bd161a0c1c5458b6502962d6c2af808c808f2d940a58b5b0052157c022803b00da173c0fb800d008e2c341e883071516020c046c3e10eca3fd459940839f520fc456d406d8052011c586806787a20b92023cb6502962d6c014839715b501160338ab08077003c53440298052003c4c04029807600a403389c9132a275c12588728077019c36b802902961ad44e589c9132a092c9db844b13a64cec4e883d10ab2162c30b90ff138a211423b861514864ae46c5402993a62734294803b13ae1a3c0a589cb0992019c4ca8029139a13dc4e28d51109211dc03d87d72a461f0430f8503131e07244bb8307040900ee376814b1396019c4ca802907c2273400787491e7e15644db803b222e274434989d30a521f444e38005199900ee033899500523cfc10240298296272c4e68029008a00ec03389950d021f743ed91130c82275c9cd83b507a226dc1c789a48077003c4c08067132a0a3c14589b71966263c1e891c880532734014803b0c821f6c022d1bb138900ee0a589ca8053052c01489ca805f003c06340298052275c03389950d0223b403389950d02003c264814b136e0edc00283ff138e263c4d2802f0ab245043ee91130b060ed49cd402f80ce265434095da805300a42ac890113ad00a601484c90a821f74889800f136e260462889a48053275c0339657132900660a58ad2802707b41a9400f811a01144e680470026156c014800f03ea27248dd90d90fc24a3c2bf4013801e01140a589fb2b5200644ca83d52205003e02289cd0052052c35a802f26d20234023803b13fa27ec4f680190a522654340944d07aa596c2ac800f109a092c4f2867f081a02e40d780130c5e020c04093550b22179c07d837d06fd00ee02289cd011a011c2ad8477005e4da4014803b132a00644f88a0d2376548c3ed861f0c82004c4c783e1254900ee022808d008e00a440d802f015627244e983d5049619fc4e6855b08ee13248dd85290fb21f5c86c87af0f821f8498a85050a0615fc2bd844d029203cc25b89cf0fde18342cf8475074e12542ea842f00765242023c029008a206c0a589cd1656278443489e310ce276400c852909922654a2683d50ab234848fa807b0612092c40e867f097a19b44ee402f811a01144e9844b008a00644ca824b07aa53740a5944d0ab24aac014881b139a011c0b382a70d7a1ad41c584cd00da5694017827d063a0af41f09457014e11c407485eb07961e6438780930a5227b491489f4812736c4b798d5c811b011403387751329011e022804707aa07fa023c029008a023402389cd029648e44db89c510921f6c37694dd108e1dec4eb404787a6011a046c0450052023404b82972c92024c1d79633080e0c0204bc04512ee27340a589d3003226543ba884e811b0f541e9808c808b00a40a58045040e082404b8c7d0162025c04e802902960114103815704120664a6e831912f1025e04e8029029601141038209012d027604e8029029601141038b65003208249b480c50316426c03687ff26624d4c8938b25010201fc234838701c903160148207041203140a58c7d0bda02c61e986cd147d02760148045040e08240629355013a4da499880b901d60094a9b409d8052052c022820704123cdc04bc18b07a62a02022c0290296025c1ea92ab008a02c49a5809d263619dc073802508ca1972073c14b0d6a1b2204ec097016200a49aa934b013a1ad49b493310172009434081eb1baa057a058c045013a052c05880e702064da40f78dfd03e1040e073809707aa2a02073c0b1013a30949f880e726d2580c24f847881f7) (ReplayFast.packedGroup 6 0x2d5456a847f264204bc4e68183219e2cbc32287c914c60624057875319d901060198ad5007a00cc0178683025e2cf4031842b1512141c1fd829d0f861934250403d80661a6c2764033805e1a64019803d0082011c0278977135e223c032804d135a0e244d4404f807a0104027888f253200647eb404f806600f4020804e808f06fc027404180660104527802f0d3614a44d880c5079215ac023882f1072436437c873b00be2bcc4478429223e0d1c06283c90cae4c840b381bb15c5017e29480c50ad616c4a108ae702d604442144041806600bc020852915b50106019803d0082013e4d2820924a22862020c02f0d32223c03280bd009a26b44d489af05c226c201ec033005e1a642928041007a223c03280bd009a26b44d48389135d00f632c80410d364d548bc803d08ca0a5c2928033005e49742ca804f0dc648841d98a19134a15ac0fb8f091dba152c3e98b7c809f1ba41fd8771143101060198a4f005e00f40208a1915b626942b5815925d50106019803d0a4a00bc34c888f00ca469456c8ad307122b3a01ec0fb0067013c356802f0d321a6c019852900c2017c03a888f07fa019491083810082265401e8f9d13f22794824965080eb017c01780330a5201d202fc061005e00cc294869b017a082402f800c80c300bc0198529009e1a6c36b80c70ad6018444783fd00ca07a400c8fd7003211949aa917921ea1e1479b8f9f20660d9473a40c7805e00cc294804f0d321a6c03a888f00ca469400c8fd720920c147e640758d321a6c4bb8185025e1194086925d1cf63984371906d1cd60d8c6428e5480c314a4104806100bf07dc0e04033818e274c02f8559009e00bc53492eb105e4364019888f00ca2d6c6328b408067031c4e9804f14d20f243098075005e1a6c1048a39006607dc1b88f0f16b61b8c2d940c7805e1a6c32c829713a602f41048a39006607dc78786e30765017e03a804f005e274c02f8b5b235e2cca02fc02f0d36195c447855100be08240194075809e19ac4e9802f0d361b5c07680750412031a03ac0e9009e01d4076856b0dc6039401786990d36195c32580651f8a0cd40b68e75039a0d942328f9e82db40cc27740ed81d2039435b871918f501d607480e5009e19ac3398ab10d3643bc37483fd041215d46d5805526aa4974a64839d00ce01d2074c04f0cd619cc558867112e22daa072c04f0cd6195c3258019111e0824072856d0b661b9caf18d1d13a50396027866b0032223c104802f0d361b5c4e980c780660182027c02f0d321a6c0fa86e3009e223c03280c70a5200640af8fd7209205b47e640c780ca223c0178699018e0394074880b01d9013e10481231de601ec2948f0708ca497402741f58dd20ff410481231e1d061634d864b12ee04bc7ed8e730dc606148678dc91d6902f61fe9221000100ce0fb82aa805f00bc34d8b48805f02f434d8b4f0066297c3358659005e2a14ad183b5105a20e439d88370f5e4b340b389c9165643e40dd8b3902fe0032017c0bd0d3600cc52f8613169e19ac34c8b4d15a2192c145802f076a20b441b875b0ff6459ca7f85c71696169c11082b9165602bc4e4402f8d3600cc05e81f90d362b4434c8b4d04920b6c0198a5f017a196437183ab205607d4006888f00ca00bc5a38801167107d61f781f51e8907e652f8fbd03eb0f244e44033817a1a6c5a78699169a2b4432c864b052e07d45428249006648b43718ef91ebd00ce1da83cf154e27248a8856b106a19ec0198b4a83eb0fec8919369152502f634d80bc83a70cbc08f40638492186c03141cf8d361adc002840d0c92403491f829502f6078c35841cd9cea49247eb41c990aa48820e1c11b1f79019e0338d62837b079c09e41b5858218ba0d7c8f31d49003e007823c8357003c27d404d801e01320d1c00f21c90686007889c833b003c4a7413f801e04fa0ccc00f03a506460078eda831b003c66f4189801e49c20bec00f248905be007928682db003c8284169801e42fa0b1c00f1bbd057e0078b8282af003c9134153801e41ea0a5c00f12d105260078ec2826b003cb734123801e45aa08dc00f0ddd042e0078b6c8213003c1ed4103801e24ea07dc00f15b903ce0078a8c81db003c5c340e9801e2e22073c00f13a903960078b9681bf003c5b940c7801e2e62062c00f15f9030e0078b42817b003c5a840b7801e0f72058c00f07b1029e00780c2813b02740e781bf014e02c491f80ec8163003c0e8936910fa02740539275066e1e940c68ef31d56389444987270e1e42e41538f168157205406f84d90635029e0e893690f4a003c44e928725ca26da04ecfa91d4a07147754097801e02dc166809b1bbd024e20a84e1048502360078f168107003c5b3407b801e2dda03ac77112ed01b600783de80cf068c6ec81b519f9011e97492c314a101169109553079e076402a403b8d6e03ac0e886e30e6500be00796fd171615744f94029801e083200cc00f0ae1005e75a8e2f03363572007c029002e1bb400786b50032082437480b303b2360a00cc0170dda0e8400b86ed23b600a200bc029002e006401d802f150100ee01d801700521b34630403b8052005c63e4019803200a40008017008a1d2401d8b12808b005c014800f008a1b3408540458052005c540803b801e547a00cc029001e052c01d81bd001a07dc00c818b07a2)) (q (ReplayFast.packedGroup 6 0x1040484033804e01a4024801b2826010c0f381db03c206fc02c804b1f7e3aac63f8d4d1e5a5a4c0198f75055a2fec24e80528123012c7588fbf1aae06540aa838b01f50126021801b004e076c0258f0103ce3bcc020c1e7116625ac46b94eb07e2250a019d44102e5009e00d8043004e00cc0ed92dc8067012476480410092010c00d802701223a3c8d38033102902460f091c680670124764801b004e504c69381950086012c7aa85111eb213dc7ab8579006606fc032403380923b2400d80272826349c0ca8167008602fc05590970092313c02c88b30206243c101891b0c4211ec01940418092006c01394131a4e012c7aa804300ae01640df81e103ce3a3c7a78195008207ec1c58741226203eca758bad20ce3d5c0488f5280cb015c02e840a804f01240258f55003601949008f530086009c0f38f4f03b63b240f08e8f037e02bc000805700b2017402d8103122623040aa81fb071a19cc39f87430e6a05dc8c9841c815f009c02181e1066e01240ed8ec91d1e06fc02b81511c0501960248043004e079c7a781db1d920784747804b1eaa145cace88d712860f9c47a821700020552020c19502a9009e024801b2656349c0138ec90092380c0d38862804f006c02181592bd1007e288925c8037012400d801f008201940578e8f01aa035a00fc0490036010c00f80e91d91007e024801b004e3d2400f8f4f00963d5425480af1d1e01940e280cb02aa034407d811107c622ca068c87707c621ea065cc53032a1b2c69340278092006c00f8f4f015e3a3c021838d01d23b240cb8154803f010c0f380650801006e021801b05f2009a00dc0d301aa01a400d86b729d640ac81d96090bfe18ba00dc0ed00ca034c06a80cb003e034402181db037e125c02580fb1f7e3bcc2538fc1028a006c1008fc2828b10e4245835c803f010c025827924b6007c07d84331f7d03b6021936101a6035402181db037e019405780fb00ae3aac712921f02a23bca06bc8f5123605c400640d380ca012c0698fbf015e3ac406b923f228d035e02580431c56002402b805925be3c040c981c5024d034e0328043094e034c0a192df24ba021c042904b29d60332069c4a70086019491f851101da03368a38053124501960578043019a0354069829d00ca0be4b3083b3066658cc018843711410196066829d01a6035405780430092012c7aa84a700ca59841d983330df658ca066c04302d605b4013c1e702ea035c013802509020974066814482eb020403f8255005606f20b6c16b00cb01941cd86bb0092012c2fe8f5482d7010c07480af00ca05ac35d886309521b2c79b416b815e0e2c021804b1d623efc0748f0102aa064c71540e981f2076c0744159804a48ea0aac05700b2071439b8174825f0be4aa74065815e0104021891b020603b409781e701aa019493a92e51166235c4a188c1112a0fc41e28fa8825f220c0aa886281db22e402140e9a476009406b40af8082010c0f080ae8083010c024804b01da010491f900d051a4da407480fd094e226c7158d571e02069c43a909310dd03a623f84ab0082403435c80e9086e16fc2fe410f92ee21d41f9885a81d3010480684b30085010607686b90a76010c0038059009203a40df81e103b6035448c93210082193c32b864301f638947558f4f1de601a40c9921f021d03ee45580fb11a60fac477412d9c4a3aac6108ef281f722ac1f883e3120d03de02b805900ba343476891730b563b02076c04303ce03a40218049009640343f6960b03aa0be47ac8ec91eaa129c7ab8579124503a686788a92641039601790c2818f04e40f6404f809e179c31740bd805e1baa057c09f21a1020e000800e80fb00bc1ce86ea801f003c4e4407988aa166a03ac02701461c0411d40619b663c22027d23704724dfc21082990c69003e00789b701ce275c027898f00c21ea44c04061809e263c4db80e7001e275c3478bb71082401c29e89950dee210c3f78061244a273c93e85c7139a01d486989d280eb039c031c66b13a5018664b80e6809f003c0278315139a003c03089cb13ae039c4db8d5125020914338806280c3003c4e6804f00f2274a007c9cd001e25dc03a806101ce26dc4e9866b00f2260488789a480f3039c14989c50c921ec44e3407580c2039c0078977136e272c1db89cd1aa250841df87db130220e418a922500f2018e4e783b52c1e0682030c00f131e01844e689cb12ee26dc1f480e70d7e2692030c00f139a25dc4e984d3138a26dc4c780e712da49944e3882f264240c4b1789a4801f039c4e689d3001e271c3d889c4801f27344e985290d12039c33589b7022205fc0028329131e271403e85670c2249940d08809064e171c4e5927d0432003a02fc6b7025a1b1a027c9d7011a26dc4d287cf130101361038919003235447ee40478d020ee2020d5b7264100f6017929e80670a2c1c1875e805f1a6c01984ed037e00cc34d86590c96082401e802f0cc60514867807f004a4b3406b876c805f00cc01e802f15aa04bc0df8209139a39ac72583ef03962a246bc9369152633bc53180af165d00f6017803315aa04bc34c8b63037e082401e869b0dc60fec544806304922cf402096910ee2395c8268e6e8083393c07b93f7003100f60198b65005e00f404191b1165d00f6019869916c600f40df8033005e1a6c32b86b70082) (q (ReplayFast.packedGroup 6 0x1647d2408384120034024838100b21aec7d28edd023600f4041879d2c8e263a041c9c703ee2cf203bc78d1b1d012603b83cf00924864060811a809301dc14b83cf1dfe0c5402483fd0235012614b83cf1dfe01242044077879e020c0e48077207e223203bc3cf00ed020e1e7805480ff026414b82c5003a4a7431a407d838e01e6412921c802b1da43b3874b002a377497c8dda80eb003c0d185c08037003400d806fa6d22a02032c00d014a0bdc8de9100803b02c4037819d1dd601d400e800d03ee048c583815700ea00740068065016208247758033165e0c94308962307ca2b5203ac9b7132a039c1dd80b1070201647c6406f841200760008691136e003c1b7959d131e2694073801d0c222712035c6af091101760568afe80b7522483991c280b30174836836b027e019402c857d011e46dc25b88390df212ea02cc36b037e082409f806b00ea0164269932100de0b3c03e80b080b306fc104836b00d62df4436805900b6062a03ac36b03ee06fc104813f0ad601d400c8f0880eb13440df806b027e0194990847f02ce023c8db88390e7601bc0dd8c890d6e174c2ca963880df0644322842c80d70d24208906d06d6046c10491ea80cb19ac570405d8692104202dc41106d600bc83682090dd60b3c1ce886c80b304fc16e805915622a641a4841106d61574294869720d9016609f83c720d9011602280e5151d011602286d707c2246408d805900323f72022c045131e03cc36b8a8b148e19ac3b0876301e1011636b898f0002046c0224059931e2a1c2b280f280af052434a860880a700bc26986088097135418b4049805e1d72021c6db012d01060e7863c80671a4467b402d89ae074a013c1bf0931001e0038d7a804b139c1dc401b9dd6368c0e58fa8802f005c0f686eb0cb2006c0ae930307024c2c143401b8dd6196400b923f017a41640414017813a0032005c69b021900263d2800e800f006c013800901ba009c17c82db0066006c00485312656010c003805b009614240058fbf18fe3e4c7ba8d4d1c4a145428b82af002e3ea4796903d0dba16ec11891910c5d002e0048043004e0be400d85312656002c91d813d010a01fca6280d91e6e01aca75810e80170024021802705f20bd416d80330016149400d85312656001c016802b004a045408b811901b257a41d9808101fa3cdc12c80a929d61a742cb80710af201bc3298d0d01ee38ec3a387968067002c292802700360024021844123ae03740158025022e0bd417c93db01b257a41d994eb01fa033200bc05700b2017415683408017002c013801b001214c49958043000e016c02580dd05b600ccb498f7d1aba010479982ad27260384a4e80168083010c00d804b00b6001c0138009265614c400580dd05b600ccb498e2f1efa35741578fb5193e09d49ec8075054e57a4070939280673de47e58e2b1aae4d0c758819b27260a9c15693d91e5d002e013801b001214c4995804300961a0406e82db05f2002c64683b91f95002e34083370086001c02b805b2d263df47178d5d055e3ed40208033065e0d441a6923b01ee3ccc156800a8083433c96f8eb51e0e37240a840338a22327c2fc40098036010c02b804b037e0784020800900660cdc02496931d62054471540499d6a0544717403380120124013804303ce00cc02082db03c206fc00d805700b2016c00081fb0e8a0a9c9ec80532d263f0c75a8f331c5e05440aa8343071602dc7da4053809638ac797812b07023e5a004c0270086079c01982f1019e0bd40f0804b00122f947158e2500a61a0403c903d0426305c2de85f10062104c36e806480f30cdc024803305b6015c02c805d1bf61d3415392d51815014e02181e7001238940f08dd7009200cc02082db037e016402d80010e8a0554153838b071a02dc70e40098092010c0f3803300820b6c0f081bf00ae016402d804b00123ac47df81510326055419b87450716429c6224009804e010c0ed81e70066010406781e1037e006c02b80532402417c09680790122022c0a08087010a412c21f94eb0b7a104c0328009066e1a0436e81510b523aec7578e9b12de3a32004c057037e002402c80888117006c01380430066033c0298057037e07840208079001201640168119088e16f40454091808609e40ae9613005a046422385bd0e8e0e12029c027008600cc02080c9019e07840df800900ae016428a81390a2e01e402988c70862022e3a380898002049a029c057037e010c0f08041004e076c0f380330036032403c812d2b3a014c03240799842303a032c12f11ea235c1f3894280a7010c09c84f7037e002402b805900a6022c22f8435207a3214000910500ca320a029c08904a246343908f37024d0126013804300660bc402081e1037e015c74a8c211c11010602181db0036012c78096931e0e009c01982f11da20b6c004805700b6010418787690e4a4d8419b81291bd9010602181db0036012c78096931e0e009c01982f11da20b6c0f381e100ae017402d8edd0082021c04280c72096417c2d68f0d0d420252020c04303b6006c0258f012d263c1c013803305e2032402b805d00b63b4416d804104a209ec13a90671e1a3b0477d86a1061e1dbc03c40419da2231422e8f0d1df61a8418787690f42176403c85ad207a3b02019c0490036504c02181e703c2009c38994eb0066) (ReplayFast.packedGroup 6 0x440f886e92dd61adc3a880510d6e1ba4b7587010ea2126c12e871b054e001c1ae8c5926064c2c23294672b820534070811118ba14a42968027073e36ba013cded004e392a00fc02f0d36003c34c800d237a4a74104878f0055001600a86e90a96000c017869b001e004434c86590d6e19543638005001a46f494e820900b6007cb75875109f20244015c07900a1007e33f808d0035001600a854b0d8e1adc32a801100061a6434d802f0cb205ec0108109000a0d7c11b82330062044c9a7804a802b004400186990d3600bc32c864b0d6e542c00a801f0a9e56e411986070b4e087c1af85e504b603d4084401f8caa003c80d84730a564d543309174802b000c32584cb0006542c55f88228023000c017801c80071bac35b84d3000619f42c88011003a16d4196832f0d8e008400a82a52602061a00ac00309a61adc008801d0b6a1b1c33e8591014a138a008c4d30cfa1644304804904820cc41d28707090a164a001c0030dd60074447801f009204d41c0805902de3e32001c4d30b6a155c012802b00061adc26986810b220cbc19683210b6a182419b84f309e2156429286eb0dca0f84b058035006e4d54086933100760a9c2e9805f0d8e0ad4a2b8255082e06fc01c82c30e3617840088015022241242d684eb1bf6093c7014015837e00441b38e03037e4454393876b002a5ae438a40159d8a347a008c03f0d5200fc65d8cbf0fd600443888015061900460d396b9196e339c0088ce8807f37046df8d671b7630e46de40398ba60a9c65f833706ae00fc15e8ccf197609bc01c831102fa1da43c18725209e010438881a9035a3312020d11506ce2fd201cc5d70072221c1b384ea80775bac60240378d6e134c30485b50d021644190832d065e000c279855909e2149437583e10dca00d4b0581670056148c21380372dd6547c602808d06ae00fc2eb8d3f17ba0a04ab58039044e0d9c5278ad70c1e166401d85c915b100ee56591fd018900de35b8321065a0cbc37583e1006a059c34085d300be1b1c32a894900820a2401b8a8b16d62ccc5a08b0d0fea01ea01bc03702162c243358858806f00dc06f80c30c321c7a01bc66d10b22b04585867b00b900d600789b713a6269407389cf0d1619acb3a8669101226042e485d313a219544a4402b80061adc26986810b6a182417e835509e205942ab8d730f024c0ca0e9331179602342f1400389a616d42ab86b709a616d40018592804b08240ec86ea800712fc01286e500561adc26986810b220cbc19680a50062107c2da86090dbe1bac8dc81bf2602079419181d903c6139412e82a52632003c00194bd0369000e38586b7007618a4262930319760994153814d1b121c5400181a7006a149c2334035806e50c4698400384ca382418887690e5e011c66e80350006336c66c8a051989011e71485271c6100ee31784cf0e3617ac0d481b31a19009635b84d30d02164425f802b065e0cb40528031083e16d430496e1004a0a9415386e50c4a188ca4694670bce0204042825f041e198436f86eb237203bc0f2832303c6139465f8c591b12133c0389319001e449476f81a7089d009626986b70d0216441978609004900b608685e680571adc26986810b220cbc196860929c6009698086de8027009400980230346006448c84850906007401680310076021c0b0802a8077008c0f9970900250096012923f007500967558fc5004a067c712403b82363f22012c025001a003c072811b009900960df80238046006400f801d0d02009401d84ef249e22a201ed3691e6d00ee00f801d0d02009401d83b8803f00ec012804700a6018404a83b9003e015c01e82f70121018601d804726d2082404b8489139a014c86e806100ad025e011801880a7008c01280530032192c9a684f50a2632c204ac6510771018638e857280a7014c012404780460064023405389a222a201ec6510d0200f41d8404780460824006815f00c100ee35d8023076e303a012c023001a082400c815f1a1d008e86a80470412008c01d80250f2a046a012c03b0412008c012801d12ae046a01dc209004611fc0068053004a142400e81d100761012029c209004611fc23086b9001a004c07593691d9a1e7417c805303320254966811a812b121400e81092a0a024c17d4053835e15b4953808c808f121423f804700a600349aa925304d1014e04e89570412046c01140478d72011a011c6b90046014c023c025008e0072029d0fb0019008e00690fb004631344e682630146009408b8023090a014c05c930302d1014e6268398804711fc8c88022804b1ae405181190aa2009423f856d012e0f3c0298209288a1c6468e89cd012a008c62640a388c2121401891d7027a4184043802b013b007404bc56d007b0124036402b890a1a04245835d1402029a011c00d24e64684075813d24e600348d080eb02861ae407184c501023c0c0158117004a025c311811b0d36008c3d6801d24f200f412a4097801a49cc8d08e2c812b16cc76690d5232218c2048c60724461a8c255408b87fe4a92041c0a3094a52da024c049010600041048049010600ce1c080590002003476e8123006607dc1e38f8d01163e4c09a8e9b03263842045cad507de0fcc544803d2da1020e02482970106192402c83810032057c7cf40838106022c047c0e50235022e02480898702)))) (q (q (ReplayFast.packedGroup 6 0x6400184031a2e001c83293bf02b6004a003c01b004e006400b86490672001c318402798f6006c32988808047006c10480010d02005c0158315184a194c2e9888105a608e4a34802322f2029a011c02b062a006c10480f9020e022c016401b80361ae430181a302962f8200dc02700460004340802b002e164c00d82d505a612241a8822f04720064049825708c2047c09b813b25521ce48c085388037006c01386af005b046c318401b8056008c00095530036000c35b8681003206c4244806b0b8219842b9946d26aa084405a84f2804f00ac01180012aa60c7418a80270d6e000c00c86610911009e01593fd004e345c02182d0805700ac0168109007200ac08480370236360a01bc0e5004500b601581090046039408d8c608057005c016927f011a00dc0d8802b038500de00b802d24fe02340e186b7000602cc01b40398d7602ca016c001004500ae0018018804f100c68b8b18802f181c302802b004e005c0168049052a0a642e9801d1a2e1a04001923f269600d600c8472805b005c0168039021200d401180e50236019a01dcf43063d00e601180170056000493a808d00020d6c32c86eb038500b607f921a802f00ac00b802d0f4a4b540f78022805b005c08482a30176008c072811b1a39005e01580270c0e181402485d31a2e000c01181ef002e1b2c01d402b8056000c0168039007a00640d8403d80060b1c01dc019091100e60168299052a008c00086810056000c30386052b5200e4380835d0032199419790db269637ac0a740398c0a181c0118001005a56a40ee8299052a1a04015800306b60d5c332832f057a006427793f1184a4d2ca5c86fd009d00b6015802301ca0ffc000800302120234016803780320982016c1092436026c981821c8057046c044802b005a098c1508028805b181c3028049107900ae1cd840305260422013c02d0c0e181408d802b00461bac07280010cb204241638701004e2c62015c02d000e0064015402d805a00d630381a2805b389c7e3402b83be17340d281b71ba100860c78044803f01dc135401b8646008c001818a801f039c00f800f009200b400f800f0036008410483b50dae10b408d8054804300b400d89cd0056184c01083f510821bdc36096b70cd62782016c02b0c26018c4e6801b005a007c00786d70236022419589ab2502272cae4898f0c3e4ee41da86a4805b007c4e4402b803e003c0248980803f274c00f89cb139a006c36b866b0236022422587b713a2271485e83e10a4207f200fc01b0dae007c01589cd0aba274c342866b0092046c7ff89810112059c3098101252100ae00d94cb00420fd43f38167004500862a3801a803f474400dc9c50036274c4eb80031396057c00e8681001e26dc4e6861108ee499441b882f0f724364884800d2b3a263c1488ba709a22744158870d138e109c31081328037006c4eb8003139a271400f89d7005e0e2c6598072803f21243ed883924ca274a00dc9d70006057c024806d003205bc7db40159f7a01540b7400b9e862f6c31940098f6a012420240078006046a002c00501ca000c35b801d0d02001c34c94eb26020024084818d29c61c240f5800b06ba0cbc00a82d30eaa0284490807480171a041a880690e021a34285846280130074340800320b20d5c332832f065a01a4386956b024a1894b32845308da10ec004400781ca0074340832300061adc003905906ae0c8432c86eb26020f84005801b0de21e9200dc9b71aa2039c4c0889713a5002e00e832d065e199432c823908a61e9400481eb0a4609fc6a880e7139e0aec116834a800f039400e800500061adc084818d000e453c1ae86590cca0cbc22981eb002a0b4c3aa800b0142188c00d80db01020084652401b81ca1bec03a40158e36123c31b400b83d6453c07287550c5e0aec2918074800f0394084801d0d02000c35b82350e020b2411c8ca50c5e001c37183ff0e12020c0f5400783e22a4c041400581ca439c37292150cb2007482c835d02120b2411c862d22ee00b2001c003005e1a6c34c80050dc6001c1ff8147003a081c00a800b26aa4d2c87a86311b560c7c2729237194a18aa00ac0030d36001c103802f003a0014371814707fe196400a808724e618c4626835b044608ac1ae4015800600bc34d8007001e00143718147002a0e8468e833920ca18c200ac00500061b8c003869b005e003c0ec8273002352f48ed4007800e000c017800508021adc00880230412152c2e98153011a019436340118006192c2654007801a000c00286e30d321a6c01786590c96134c35b925324ba4d54232800726e2154427990f5237e18aca4694e106ba0162003c01d004641641ae854b0e02054a002c00509a64c84001802f0d36003c00886990cb2192c35b80230aae181c242800702c613e41428015007a07ba00ad34b184a56a419c815b09e2197c1ae948d0c5d001e1ad8016800b000c017869b001e1a6435b80150a96001400382090036023427c86550d8e01fc00f4007800a1ba400880030cb205ec00381ab02ba4162003c0030cb200bc34d8011000a0d6c007806f03e1001600a86e90a9600440018699005e196435b96eb0ea213e43808655003e05ec0038005004f56a41ae4007835605741ae4005802a152c35b86e9000600bcb75869909f219643a88655003e0c8c002869b001e) (ReplayFast.packedGroup 3 0x36104808f000b00743408007000a003435b8003004a1ddc34d934b0caa00d2006c11b000e00143948209005207648918d171f910016002811b001a0044003400d80524c9409040058006006400380030cee1adc00e86810d92195422986f1022a1a6c0068465000a1972006c01d0d02000c35b8391000d00160038003031611940b480048013002420280150012003403e9369002d005600380090b6e005400bd14700a10056202800982360022009c007073a0f8400681b9003e02641a290408013001c46180130012001c009839d0029004e006885d26d2476a004c0090811001e015801b041200040e48023004e)) (q (ReplayFast.packedGroup 2 0x1ca410493f100020724591831f06560d74181903d271a416a00ac00d002218c2005c011001a0014098832b0016492a008c10726a2001435d8007002a189c32a8010802b003400280070e5208249f8907d000214cc0104011841204140028007000207240bc81d70656223401d835d1e860e8c18182130225) (q (ReplayFast.packedGroup 1 0x14003818102be3f72001c6810002001435d80070012000c01794f72136047400c8031013e004c3754001800e5be40028007001a00440058015020a) (ReplayFast.packedGroup 0 0x3c000800300660012001c0050092001400180e50236001400381810032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33504 : (runProg 6 (evenMask 217) (s33504,get4 s33504 0) p33504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h102 h106 h111 h112 h118 h119 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33504 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u32 32),(R (R Z4884 u78 78) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6250,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2748 117),(R Z7097 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4070 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R Z5228 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z6606,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7298,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4390,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1180 u119 119),(R (R Z5510 u32 32) u96 96),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R Z2210 u47 47),Z6781,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3352,(R (R Z7471 u47 47) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z641,(R (R (R Z4755 u32 32) u78 78) u96 96),Z641,Z641⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5687 u102 102) u112 112),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6940,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3579,(R Z7684 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R (R Z4966 u32 32) u96 96),Z864,Z864⟩,⟨(R u106 Z1746 106),Z6322,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2822 53),(R (R Z7136 u64 64) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4166,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R Z5333 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2003 u47 47),Z6682,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3072,Z7356,Z3072,Z3072⟩⟩,⟨⟨Z446,(R (R (R Z4442 u32 32) u96 96) u112 112),Z446,Z446⟩,⟨Z1235,(R Z5570 u112 112),Z1235,Z1235⟩,⟨(R Z2240 u111 111),Z6807,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3412,Z7518,Z3412,Z3412⟩⟩,⟨⟨Z660,(R Z4797 u78 78),Z660,Z660⟩,⟨Z1479,Z5974,Z1479,Z1479⟩,⟨Z2585,Z6997,Z2585,Z2585⟩,⟨Z3635,Z7728,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,(R Z5033 u124 124),Z915,Z915⟩,⟨Z1814,Z6394,Z1814,Z1814⟩,⟨(R u57 Z2922 57),Z7189,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z297,(R (R Z4263 u32 32) u96 96),Z297,Z297⟩,⟨Z1105,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1105,Z1105⟩,⟨(R u120 Z2062 120),Z6727,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3180 u64 64),(R (R Z7408 u47 47) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4466 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1302,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1302,Z1302⟩,⟨(R Z2318 u47 47),Z6843,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3470,Z7584,Z3470,Z3470⟩⟩,⟨⟨Z706,(R (R Z4823 u78 78) u124 124),Z706,Z706⟩,⟨Z1510,Z6078,Z1510,Z1510⟩,⟨(R Z2661 u119 119),(R Z7041 u74 74),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3719,(R (R Z7784 u47 47) u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z973 4),(R (R Z5119 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6506,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2942 121),(R (R Z7245 u47 47) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,(R Z4338 u91 91),Z334,Z334⟩,⟨Z1136,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1136,Z1136⟩,⟨(R u121 Z2128 121),(R Z6746 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3237 u47 47),(R Z7443 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4612 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1340 u74 74),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2356,(R (R Z6878 u47 47) u111 111),Z2356,Z2356⟩,⟨Z3540,Z7633,Z3540,Z3540⟩⟩,⟨⟨Z742,(R (R (R Z4846 u78 78) u102 102) u124 124),Z742,Z742⟩,⟨Z1553,(R Z6156 u74 74),Z1553,Z1553⟩,⟨(R u120 Z2699 120),(R Z7071 u74 74),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4895 u78 78) u124 124),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6274,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R Z7115 u47 47) u74 74) u111 111),(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩⟩,⟨⟨(R u68 Z173 68),Z4080,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1023,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1023,Z1023⟩,⟨Z1925,Z6634,Z1925,Z1925⟩,⟨(R u57 Z3002 57),(R Z7306 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1185,(R (R Z5515 u32 32) u96 96),Z1185,Z1185⟩,⟨(R Z2215 u47 47),Z6787,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3359,(R (R Z7483 u47 47) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R Z647 u78 78),(R Z4763 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5750 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6964,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3589,Z7691,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,Z4977,Z887,Z887⟩,⟨Z1770,Z6336,Z1770,Z1770⟩,⟨(R u120 Z2905 120),(R Z7153 u74 74),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z225,(R Z4194 u91 91),Z225,Z225⟩,⟨Z1077,(R (R Z5344 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2016,(R Z6698 u64 64),Z2016,Z2016⟩,⟨Z3076,Z7366,Z3076,Z3076⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4447 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1248 57),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z6818,Z2248,Z2248⟩,⟨Z3418,(R Z7530 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z664,(R (R Z4802 u78 78) u91 91),Z664,Z664⟩,⟨Z1487,Z5990,Z1487,Z1487⟩,⟨Z2610,(R (R Z7006 u47 47) u111 111),Z2610,Z2610⟩,⟨Z3651,(R (R Z7738 u47 47) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z935,(R Z5066 u112 112),Z935,Z935⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨(R u57 Z2929 57),Z7197,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z315,(R Z4286 u112 112),Z315,Z315⟩,⟨Z1113,(R (R Z5424 u91 91) u112 112),Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R Z6733 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3196,(R (R Z7420 u47 47) u111 111),Z3196,Z3196⟩⟩,⟨⟨(R u4 Z551 4),Z4518,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1312,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1312,Z1312⟩,⟨Z2328,(R Z6847 u64 64),Z2328,Z2328⟩,⟨Z3489,(R (R Z7594 u47 47) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z711,(R (R (R Z4829 u32 32) u78 78) u96 96),Z711,Z711⟩,⟨Z1520,(R Z6102 u74 74),Z1520,Z1520⟩,⟨Z2668,(R (R (R Z7050 u47 47) u74 74) u111 111),Z2668,Z2668⟩,⟨Z3726,(R (R (R Z7795 u47 47) u64 64) u111 111),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4003 u78 78) u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z982 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6517,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2946,Z7261,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4358 u91 91) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1155,(R (R Z5474 u91 91) u112 112),Z1155,Z1155⟩,⟨(R u106 Z2179 106),Z6751,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3261 u111 111) u119 119),Z7449,(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z602,(R Z4654 u112 112),Z602,Z602⟩,⟨Z1353,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1353,Z1353⟩,⟨Z2363,(R Z6886 u74 74),Z2363,Z2363⟩,⟨Z3547,Z7638,Z3547,Z3547⟩⟩,⟨⟨Z752,(R (R Z4856 u78 78) u124 124),Z752,Z752⟩,⟨Z1567,(R (R Z6166 u64 64) u74 74),Z1567,Z1567⟩,⟨(R u53 Z2721 53),(R Z7077 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R Z4924 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z6286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2761 53),(R (R (R Z7125 u47 47) u74 74) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4134,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R Z5261 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1946,Z6654,Z1946,Z1946⟩,⟨(R u57 Z3012 57),Z7332,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4428 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5520 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2224,(R Z6792 u64 64),Z2224,Z2224⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩,⟨⟨Z651,(R (R Z4784 u78 78) u91 91),Z651,Z651⟩,⟨Z1470,(R Z5818 u112 112),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6971,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3595,Z7701,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R (R Z4983 u32 32) u96 96),Z897,Z897⟩,⟨Z1793,Z6350,Z1793,Z1793⟩,⟨(R u120 (R (R Z2909 u118 118) u119 119) 120),(R Z7165 u74 74),(R u120 (R (R Z2909 u118 118) u119 119) 120),(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩⟩,⟨⟨Z249,(R (R Z4202 u32 32) u96 96),Z249,Z249⟩,⟨Z1093,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1093,Z1093⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R (R Z6708 u47 47) u64 64) u111 111),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7380 u47 47) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z514,(R (R (R Z4457 u32 32) u96 96) u124 124),Z514,Z514⟩,⟨(R u121 Z1279 121),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u42 42),(R (R Z6826 u47 47) u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3427,(R (R Z7554 u47 47) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z668,(R (R (R Z4810 u78 78) u91 91) u124 124),Z668,Z668⟩,⟨Z1498,(R (R Z6018 u47 47) u111 111),Z1498,Z1498⟩,⟨Z2634,(R (R Z7028 u47 47) u111 111),Z2634,Z2634⟩,⟨Z3677,(R (R Z7751 u47 47) u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z950,(R (R Z5090 u91 91) u102 102),Z950,Z950⟩,⟨(R u4 Z1828 4),(R (R Z6438 u47 47) u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2934 121),Z7220,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z322,(R Z4314 u91 91),Z322,Z322⟩,⟨(R Z1124 u118 118),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6737 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3206 u118 118),(R (R Z7431 u47 47) u111 111),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4544 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R (R Z5623 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2344 u111 111),Z6858,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3498,(R Z7604 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z719,(R (R (R Z4833 u32 32) u78 78) u96 96),Z719,Z719⟩,⟨Z1533,(R Z6118 u74 74),Z1533,Z1533⟩,⟨Z2675,(R Z7059 u74 74),Z2675,Z2675⟩,⟨Z3732,(R (R Z7834 u47 47) u111 111),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4039 u78 78) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),(R (R Z5131 u102 102) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6538,Z1871,Z1871⟩,⟨(R u57 Z2951 57),(R (R Z7280 u47 47) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4369 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1161,(R Z5483 u91 91),Z1161,Z1161⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6764,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3319,Z7457,Z3319,Z3319⟩⟩,⟨⟨Z615,Z4702,Z615,Z615⟩,⟨Z1365,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1365,Z1365⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z6898 u47 47) u74 74) u111 111),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3563,(R (R Z7649 u47 47) u111 111),Z3563,Z3563⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4873 u78 78) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1571,Z6214,Z1571,Z1571⟩,⟨(R u53 Z2726 53),(R (R Z7081 u64 64) u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6302,Z1712,Z1712⟩,⟨(R u53 Z2818 53),(R Z7131 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4146,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,(R Z6670 u64 64),Z1984,Z1984⟩,⟨(R u121 Z3036 121),Z7349,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4438 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1218 120),(R Z5559 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2236 u111 111),Z6801,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3385,Z7504,Z3385,Z3385⟩⟩,⟨⟨Z656,(R Z4791 u78 78),Z656,Z656⟩,⟨Z1474,(R Z5866 u124 124),Z1474,Z1474⟩,⟨Z2574,(R Z6981 u64 64),Z2574,Z2574⟩,⟨Z3602,Z7719,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z908,(R (R (R Z4988 u32 32) u96 96) u124 124),Z908,Z908⟩,⟨Z1803,Z6366,Z1803,Z1803⟩,⟨(R u57 Z2917 57),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4230,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1101,(R Z5394 u124 124),Z1101,Z1101⟩,⟨Z2035,Z6716,Z2035,Z2035⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7394 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z526,(R (R Z4462 u32 32) u96 96),Z526,Z526⟩,⟨Z1289,(R (R Z5599 u32 32) u96 96),Z1289,Z1289⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z6836 u47 47) u111 111),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3451,Z7576,Z3451,Z3451⟩⟩,⟨⟨Z672,(R (R Z4814 u78 78) u102 102),Z672,Z672⟩,⟨Z1506,Z6038,Z1506,Z1506⟩,⟨Z2648,(R (R (R Z7035 u47 47) u64 64) u111 111),Z2648,Z2648⟩,⟨Z3684,(R Z7765 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3990 u78 78) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z967 u91 91),(R Z5108 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z6454,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2938 121),(R (R Z7235 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z329,(R (R (R Z4320 u32 32) u91 91) u96 96),Z329,Z329⟩,⟨(R Z1128 u118 118),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2121 121),(R Z6741 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7438,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4594 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1336,(R (R Z5627 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2348,Z6869,Z2348,Z2348⟩,⟨Z3527,(R (R Z7624 u47 47) u111 111),Z3527,Z3527⟩⟩,⟨⟨Z734,(R (R Z4841 u78 78) u102 102),Z734,Z734⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6142 u74 74),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2691 u56 56),(R (R Z7067 u64 64) u74 74),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3738,(R Z7845 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4062 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),(R Z5201 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1881 53),Z6562,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7290 u47 47) u111 111),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4378,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1172,(R (R Z5493 u91 91) u112 112),Z1172,Z1172⟩,⟨Z2191,Z6775,Z2191,Z2191⟩,⟨Z3337,Z7462,Z3337,Z3337⟩⟩,⟨⟨Z637,(R (R Z4744 u78 78) u112 112),Z637,Z637⟩,⟨Z1403,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1403,Z1403⟩,⟨Z2472,(R (R Z6914 u47 47) u111 111),Z2472,Z2472⟩,⟨Z3570,(R (R Z7670 u47 47) u111 111),Z3570,Z3570⟩⟩,⟨⟨Z771,(R Z4878 u78 78),Z771,Z771⟩,⟨Z1593,Z6234,Z1593,Z1593⟩,⟨(R u53 Z2732 53),(R Z7086 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u32 32),(R (R (R Z4886 u78 78) u112 112) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6254,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2749 117),(R (R (R Z7104 u47 47) u74 74) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4071 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),(R (R Z6618 u47 47) u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2999,Z7301,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z373 68),(R Z4394 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1181 u119 119),(R (R Z5512 u32 32) u96 96),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R Z2212 u47 47),Z6782,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3353,Z7474,Z3353,Z3353⟩⟩,⟨⟨Z644,(R (R Z4756 u78 78) u102 102),Z644,Z644⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5691 u102 102) u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6942,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3583,(R (R (R Z7686 u47 47) u64 64) u111 111),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z4971,Z873,Z873⟩,⟨(R u106 Z1752 106),Z6326,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2902 120),(R Z7141 u74 74),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4170,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R Z6686 u64 64),Z2004,Z2004⟩,⟨(R Z3073 u64 64),Z7358,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z452,(R (R (R Z4443 u32 32) u96 96) u112 112),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z5571 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u111 111),Z6808,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3413,(R Z7521 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z661,(R (R Z4799 u78 78) u91 91),Z661,Z661⟩,⟨Z1481,Z5978,Z1481,Z1481⟩,⟨Z2602,(R (R Z6998 u47 47) u111 111),Z2602,Z2602⟩,⟨Z3642,(R Z7729 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z916,(R Z5041 u112 112),Z916,Z916⟩,⟨Z1815,(R Z6398 u64 64),Z1815,Z1815⟩,⟨(R u57 Z2926 57),Z7190,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z301,Z4270,Z301,Z301⟩,⟨Z1107,(R (R Z5419 u91 91) u102 102),Z1107,Z1107⟩,⟨(R u120 Z2066 120),(R (R Z6728 u47 47) u111 111),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3181 u64 64),(R Z7410 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4467 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1305,(R (R Z5606 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2319 u47 47),Z6844,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩,⟨⟨Z707,(R Z4825 u78 78),Z707,Z707⟩,⟨Z1517,Z6082,Z1517,Z1517⟩,⟨(R Z2662 u119 119),(R Z7042 u74 74),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3721,(R (R Z7788 u47 47) u111 111),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z6510,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2943 121),Z7253,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4342 u91 91) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1137,(R (R (R Z5451 u91 91) u102 102) u124 124),Z1137,Z1137⟩,⟨(R u106 Z2163 106),(R (R Z6747 u64 64) u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3244,Z7444,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z590 68),(R Z4624 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1346,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1346,Z1346⟩,⟨Z2357,(R Z6880 u64 64),Z2357,Z2357⟩,⟨Z3543,Z7635,Z3543,Z3543⟩⟩,⟨⟨Z743,(R (R Z4848 u78 78) u102 102),Z743,Z743⟩,⟨Z1564,(R (R (R Z6158 u47 47) u74 74) u111 111),Z1564,Z1564⟩,⟨(R u120 Z2704 120),(R Z7072 u74 74),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3809,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4901 u78 78) u124 124),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u1 Z1663 1),Z6280,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2758 53),(R Z7118 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4122,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R (R Z6642 u47 47) u111 111),Z1931,Z1931⟩,⟨(R u57 Z3003 57),Z7310,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z387,(R (R (R Z4424 u32 32) u96 96) u102 102),Z387,Z387⟩,⟨(R Z1203 u32 32),(R (R Z5516 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2217,Z6789,Z2217,Z2217⟩,⟨Z3373,(R Z7485 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4765 u78 78) u124 124),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1447,(R Z5789 u112 112),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6967,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3591,Z7693,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z888,(R (R (R Z4979 u32 32) u96 96) u102 102),Z888,Z888⟩,⟨Z1782,(R (R Z6338 u47 47) u111 111),Z1782,Z1782⟩,⟨(R u120 (R (R Z2906 u118 118) u119 119) 120),(R (R (R Z7155 u47 47) u74 74) u111 111),(R u120 (R (R Z2906 u118 118) u119 119) 120),(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩⟩,⟨⟨Z228,(R Z4195 u91 91),Z228,Z228⟩,⟨Z1087,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1087,Z1087⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6700 u64 64),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R Z3077 u64 64),(R (R Z7367 u47 47) u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4449 u32 32) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1268 121),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,Z6819,Z2249,Z2249⟩,⟨Z3422,Z7535,Z3422,Z3422⟩⟩,⟨⟨Z665,(R (R Z4804 u78 78) u91 91),Z665,Z665⟩,⟨Z1495,Z6006,Z1495,Z1495⟩,⟨(R Z2611 u118 118),(R Z7008 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3671,(R Z7740 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3931,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z938,(R (R Z5075 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1822 4),Z6426,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2930 121),(R (R Z7199 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z316,Z4290,Z316,Z316⟩,⟨Z1114,(R (R Z5428 u91 91) u124 124),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z6734 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3197,Z7423,Z3197,Z3197⟩⟩,⟨⟨(R u4 Z554 4),Z4522,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R (R Z5619 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2330,Z6852,Z2330,Z2330⟩,⟨Z3491,(R Z7596 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z713,(R (R (R Z4830 u32 32) u78 78) u96 96),Z713,Z713⟩,⟨Z1525,(R Z6106 u74 74),Z1525,Z1525⟩,⟨Z2669,(R Z7053 u74 74),Z2669,Z2669⟩,⟨Z3727,(R (R Z7824 u47 47) u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4006 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z984 4),(R (R Z5125 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z6521 u47 47) u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2947 57),(R (R Z7262 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4359 u91 91) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1157,(R (R Z5478 u91 91) u124 124),Z1157,Z1157⟩,⟨(R u106 Z2183 106),Z6752,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3263 u111 111) u119 119),(R (R Z7450 u47 47) u111 111),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z603,(R Z4666 u112 112),Z603,Z603⟩,⟨Z1358,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1358,Z1358⟩,⟨Z2364,(R Z6887 u74 74),Z2364,Z2364⟩,⟨Z3548,Z7639,Z3548,Z3548⟩⟩,⟨⟨(R Z753 u111 111),(R Z4858 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1568,Z6170,Z1568,Z1568⟩,⟨(R u53 Z2722 53),(R Z7078 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4938,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z6290 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2762 53),(R (R Z7127 u64 64) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4138 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1053 117),(R Z5278 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1948,Z6658,Z1948,Z1948⟩,⟨(R u57 Z3013 57),Z7333,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4435 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1209,(R (R Z5525 u102 102) u112 112),Z1209,Z1209⟩,⟨Z2225,Z6794,Z2225,Z2225⟩,⟨Z3380,Z7499,Z3380,Z3380⟩⟩,⟨⟨Z653,(R Z4785 u78 78),Z653,Z653⟩,⟨Z1471,(R Z5821 u112 112),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3596,(R (R Z7702 u47 47) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z899,(R (R (R Z4984 u32 32) u96 96) u112 112),Z899,Z899⟩,⟨Z1797,Z6354,Z1797,Z1797⟩,⟨(R u120 (R Z2910 u119 119) 120),(R (R Z7166 u64 64) u74 74),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨Z250,(R (R Z4203 u32 32) u96 96),Z250,Z250⟩,⟨Z1097,(R (R Z5350 u32 32) u96 96),Z1097,Z1097⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6710 u64 64),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7385 u47 47) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z515,(R (R (R Z4458 u32 32) u96 96) u124 124),Z515,Z515⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5595 u32 32) u96 96) u102 102) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u42 42),Z6829,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3428,(R (R Z7558 u47 47) u111 111),Z3428,Z3428⟩⟩,⟨⟨Z669,(R (R Z4811 u78 78) u91 91),Z669,Z669⟩,⟨Z1499,Z6022,Z1499,Z1499⟩,⟨Z2635,(R (R Z7031 u47 47) u111 111),Z2635,Z2635⟩,⟨Z3680,(R (R Z7756 u47 47) u111 111),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z956,(R Z5094 u91 91),Z956,Z956⟩,⟨(R u4 Z1831 4),(R (R Z6440 u47 47) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2935 121),Z7223,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z323,(R Z4315 u91 91),Z323,Z323⟩,⟨(R Z1125 u118 118),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6738 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3207,Z7432,Z3207,Z3207⟩⟩,⟨⟨(R u4 Z561 4),Z4546,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1325,(R (R Z5624 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2345 u111 111),Z6863,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3501,(R (R Z7609 u47 47) u111 111),Z3501,Z3501⟩⟩,⟨⟨Z722,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),Z722,Z722⟩,⟨Z1535,(R Z6122 u74 74),Z1535,Z1535⟩,⟨Z2680,(R Z7062 u74 74),Z2680,Z2680⟩,⟨Z3733,(R (R Z7837 u47 47) u111 111),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4042 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),(R (R Z5135 u102 102) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z6546,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2953 57),(R (R Z7284 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4370 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1163,(R (R Z5485 u91 91) u124 124),Z1163,Z1163⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6768,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3321,(R (R Z7458 u47 47) u111 111),Z3321,Z3321⟩⟩,⟨⟨Z619,(R Z4722 u124 124),Z619,Z619⟩,⟨Z1367,(R (R Z5645 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2465,Z6902,Z2465,Z2465⟩,⟨Z3566,Z7656,Z3566,Z3566⟩⟩,⟨⟨(R Z757 u111 111),(R Z4874 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1572,(R (R Z6222 u47 47) u111 111),Z1572,Z1572⟩,⟨(R u53 Z2728 53),(R Z7083 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4957 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z6306,Z1718,Z1718⟩,⟨(R u53 Z2819 53),(R Z7133 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4154,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R Z5315 u91 91) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1998 u47 47),Z6674,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z3037 121),(R (R Z7350 u47 47) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4439 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1221 120),(R Z5563 u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2237 u111 111),(R (R Z6803 u47 47) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3386,Z7508,Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4793 u78 78),Z657,Z657⟩,⟨Z1475,(R Z5958 u74 74),Z1475,Z1475⟩,⟨Z2576,Z6982,Z2576,Z2576⟩,⟨Z3611,(R (R Z7720 u47 47) u111 111),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z911,(R (R Z4989 u32 32) u96 96),Z911,Z911⟩,⟨Z1805,Z6374,Z1805,Z1805⟩,⟨(R u57 Z2918 57),(R (R Z7185 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4251,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1102,Z5395,Z1102,Z1102⟩,⟨Z2045,Z6719,Z2045,Z2045⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7395 u47 47) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z532,(R (R Z4463 u32 32) u96 96),Z532,Z532⟩,⟨Z1291,(R (R Z5600 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2295,(R Z6838 u64 64),Z2295,Z2295⟩,⟨Z3456,(R Z7577 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z676,(R Z4815 u78 78),Z676,Z676⟩,⟨Z1507,Z6042,Z1507,Z1507⟩,⟨Z2649,(R Z7038 u74 74),Z2649,Z2649⟩,⟨Z3691,(R (R Z7766 u47 47) u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3991 u78 78) u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z968 u91 91),(R (R (R Z5115 u32 32) u96 96) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z6482 u47 47) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2939 121),Z7238,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z330,(R Z4326 u91 91),Z330,Z330⟩,⟨Z1129,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z6743 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3233 u64 64),Z7440,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4596 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1337 u74 74),(R (R (R Z5629 u32 32) u96 96) u124 124),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2350,Z6874,Z2350,Z2350⟩,⟨Z3531,(R (R Z7627 u47 47) u111 111),Z3531,Z3531⟩⟩,⟨⟨Z736,(R (R (R Z4842 u78 78) u102 102) u112 112),Z736,Z736⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6146 u74 74),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2692 u56 56),(R Z7068 u74 74),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3739,(R (R (R Z7847 u47 47) u64 64) u111 111),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4063 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6578,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2979 121),(R (R (R Z7291 u47 47) u64 64) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4379,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1177 u119 119),(R (R Z5500 u91 91) u124 124),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2193,(R (R Z6776 u47 47) u111 111),Z2193,Z2193⟩,⟨Z3339,(R (R Z7465 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z638,(R Z4750 u78 78),Z638,Z638⟩,⟨Z1404,(R (R Z5652 u32 32) u96 96),Z1404,Z1404⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6929 u47 47) u111 111),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3574,(R (R Z7675 u47 47) u111 111),Z3574,Z3574⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4880 u78 78) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1594,Z6238,Z1594,Z1594⟩,⟨(R u53 Z2735 53),(R (R (R Z7092 u47 47) u74 74) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4889 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6266,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2750 117),(R Z7107 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4072 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z6622,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z3000 57),Z7303,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1182,(R (R Z5513 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2213,Z6783,Z2213,Z2213⟩,⟨Z3355,(R (R Z7476 u47 47) u111 111),Z3355,Z3355⟩⟩,⟨⟨Z645,(R Z4759 u78 78),Z645,Z645⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5692 u102 102) u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2480 u64 64),(R (R Z6943 u47 47) u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3585,Z7688,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R Z4972 u112 112),Z882,Z882⟩,⟨(R Z1761 u102 102),Z6330,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2903 120),(R (R (R Z7142 u47 47) u74 74) u111 111),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4182,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1070,(R (R Z5341 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2007,(R (R Z6690 u47 47) u111 111),Z2007,Z2007⟩,⟨(R Z3074 u64 64),(R (R Z7359 u47 47) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z461,(R (R (R Z4444 u32 32) u96 96) u112 112),Z461,Z461⟩,⟨(R u57 Z1242 57),Z5572,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3415,Z7527,Z3415,Z3415⟩⟩,⟨⟨Z662,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z662,Z662⟩,⟨Z1484,Z5982,Z1484,Z1484⟩,⟨(R Z2607 u118 118),(R Z7000 u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3644,(R (R (R Z7731 u47 47) u64 64) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,Z5042,Z917,Z917⟩,⟨Z1816,Z6402,Z1816,Z1816⟩,⟨(R u57 Z2927 57),Z7191,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z302,Z4278,Z302,Z302⟩,⟨Z1108,(R Z5422 u91 91),Z1108,Z1108⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6731 u74 74),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R Z3182 u64 64),Z7411,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4468 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1310,(R (R Z5607 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2320,(R (R Z6845 u47 47) u111 111),Z2320,Z2320⟩,⟨Z3472,Z7588,Z3472,Z3472⟩⟩,⟨⟨Z708,(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),Z708,Z708⟩,⟨Z1518,Z6094,Z1518,Z1518⟩,⟨(R Z2665 u119 119),(R Z7043 u74 74),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3722,(R (R Z7791 u47 47) u111 111),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z978 4),(R (R Z5121 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z6513,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2944 121),(R (R Z7254 u47 47) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4346 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1146,(R (R Z5457 u91 91) u112 112),Z1146,Z1146⟩,⟨(R u106 Z2173 106),Z6749,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3258 u111 111) u119 119),Z7445,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R u68 Z592 68),Z4630,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1347,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1347,Z1347⟩,⟨Z2358,(R (R (R Z6882 u47 47) u64 64) u111 111),Z2358,Z2358⟩,⟨Z3545,Z7636,Z3545,Z3545⟩⟩,⟨⟨Z745,(R Z4851 u78 78),Z745,Z745⟩,⟨Z1565,(R (R (R Z6160 u47 47) u74 74) u111 111),Z1565,Z1565⟩,⟨(R u120 Z2705 120),(R Z7073 u74 74),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4902 u78 78) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1689 65),(R (R Z6282 u47 47) u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2759 53),(R Z7119 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z175,Z4126,Z175,Z175⟩,⟨(R u53 Z1030 53),(R (R Z5245 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,(R (R Z6644 u47 47) u111 111),Z1937,Z1937⟩,⟨(R u57 Z3010 57),(R (R Z7317 u47 47) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4426 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u56 56),(R (R (R Z5518 u32 32) u96 96) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2219,(R (R Z6790 u47 47) u111 111),Z2219,Z2219⟩,⟨Z3375,(R (R Z7486 u47 47) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u78 78),(R Z4768 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1450,Z5794,Z1450,Z1450⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6968 u47 47) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3593,(R (R Z7694 u47 47) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z890,(R (R Z4980 u32 32) u96 96),Z890,Z890⟩,⟨Z1787,Z6342,Z1787,Z1787⟩,⟨(R u120 (R (R Z2907 u118 118) u119 119) 120),(R (R (R Z7160 u47 47) u74 74) u111 111),(R u120 (R (R Z2907 u118 118) u119 119) 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩⟩,⟨⟨Z244,Z4198,Z244,Z244⟩,⟨Z1088,(R (R Z5346 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2026 u119 119),(R (R Z6702 u47 47) u111 111),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,(R (R Z4450 u32 32) u96 96),Z493,Z493⟩,⟨(R u121 Z1270 121),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z6823,Z2259,Z2259⟩,⟨Z3424,(R (R Z7536 u47 47) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z666,(R (R Z4805 u78 78) u91 91),Z666,Z666⟩,⟨Z1496,Z6010,Z1496,Z1496⟩,⟨Z2613,Z7018,Z2613,Z2613⟩,⟨Z3674,(R (R Z7745 u47 47) u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3971,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,(R Z5081 u112 112),Z940,Z940⟩,⟨(R u4 Z1825 4),Z6430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2932 121),(R Z7201 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z317,Z4294,Z317,Z317⟩,⟨Z1116,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1116,Z1116⟩,⟨(R u57 Z2100 57),(R Z6735 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3200,Z7424,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z555 4),(R Z4526 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1315,(R (R Z5620 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2339,(R (R Z6853 u47 47) u111 111),Z2339,Z2339⟩,⟨Z3493,Z7601,Z3493,Z3493⟩⟩,⟨⟨Z716,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z716,Z716⟩,⟨(R Z1526 u32 32),(R Z6110 u74 74),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2670,(R Z7057 u74 74),Z2670,Z2670⟩,⟨Z3729,(R (R Z7827 u47 47) u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4027 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z986 4),(R (R Z5126 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6526,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2948 57),(R (R Z7275 u47 47) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4362 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1158,(R (R Z5481 u91 91) u112 112),Z1158,Z1158⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6754,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u120 Z3292 120),Z7451,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z606,(R Z4671 u112 112),Z606,Z606⟩,⟨Z1363,(R (R Z5641 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2368,(R Z6891 u74 74),Z2368,Z2368⟩,⟨Z3550,Z7641,Z3550,Z3550⟩⟩,⟨⟨(R Z754 u111 111),(R Z4868 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1569,Z6190,Z1569,Z1569⟩,⟨(R u53 Z2724 53),(R (R (R Z7079 u47 47) u74 74) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z4939 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6294,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2763 53),(R Z7128 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4139 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z5285 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1949,(R (R Z6662 u47 47) u111 111),Z1949,Z1949⟩,⟨(R u57 Z3014 57),(R (R Z7340 u47 47) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4436 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),(R Z5535 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2230,Z6795,Z2230,Z2230⟩,⟨Z3382,Z7501,Z3382,Z3382⟩⟩,⟨⟨Z654,(R (R (R Z4786 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1472,Z5823,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3599,(R Z7704 u64 64),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,(R (R Z4985 u32 32) u96 96),Z901,Z901⟩,⟨Z1799,Z6358,Z1799,Z1799⟩,⟨(R u57 Z2914 57),(R (R (R Z7167 u47 47) u74 74) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z251,(R (R Z4204 u32 32) u96 96),Z251,Z251⟩,⟨Z1098,(R (R Z5351 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2030,(R Z6713 u74 74),Z2030,Z2030⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7389 u47 47) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z517,(R (R (R Z4459 u32 32) u96 96) u124 124),Z517,Z517⟩,⟨(R Z1282 u91 91),(R (R (R Z5596 u32 32) u96 96) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2270 106),Z6830,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3441,Z7567,Z3441,Z3441⟩⟩,⟨⟨Z670,(R (R Z4812 u78 78) u91 91),Z670,Z670⟩,⟨Z1500,(R Z6026 u64 64),Z1500,Z1500⟩,⟨Z2639,(R Z7033 u64 64),Z2639,Z2639⟩,⟨Z3682,(R (R Z7760 u47 47) u111 111),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z3987 u78 78),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R Z964 u91 91),(R (R Z5095 u91 91) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z6442,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2936 121),(R (R Z7224 u47 47) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z327,(R (R (R Z4318 u32 32) u91 91) u96 96),Z327,Z327⟩,⟨(R Z1126 u118 118),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6739 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3209 u118 118),Z7434,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u4 Z563 4),Z4551,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1329,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1329,Z1329⟩,⟨Z2346,Z6864,Z2346,Z2346⟩,⟨Z3503,(R (R Z7615 u47 47) u111 111),Z3503,Z3503⟩⟩,⟨⟨Z732,(R (R (R Z4836 u32 32) u78 78) u96 96),Z732,Z732⟩,⟨Z1544,(R Z6126 u74 74),Z1544,Z1544⟩,⟨Z2681,(R Z7064 u74 74),Z2681,Z2681⟩,⟨Z3735,(R (R (R Z7841 u47 47) u64 64) u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4047 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R Z5176 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1877 53),Z6550,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2955 57),(R (R Z7287 u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4371 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1167,(R (R Z5488 u91 91) u112 112),Z1167,Z1167⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6769,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨Z3323,(R Z7460 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z620,(R (R Z4736 u78 78) u91 91),Z620,Z620⟩,⟨Z1394,(R (R Z5646 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2467,Z6904,Z2467,Z2467⟩,⟨Z3568,(R (R Z7657 u47 47) u111 111),Z3568,Z3568⟩⟩,⟨⟨Z758,(R Z4875 u78 78),Z758,Z758⟩,⟨Z1573,(R (R Z6224 u47 47) u111 111),Z1573,Z1573⟩,⟨(R u53 Z2729 53),(R Z7084 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4959 u91 91) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),Z6310,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2820 53),(R (R (R Z7134 u47 47) u74 74) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4158,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R (R Z5320 u91 91) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1999 u47 47),(R (R Z6678 u47 47) u111 111),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z3039 121),(R Z7352 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4440 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),Z5564,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2238 u111 111),(R Z6805 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3388,(R (R Z7509 u47 47) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z658,(R Z4794 u78 78),Z658,Z658⟩,⟨Z1476,Z5966,Z1476,Z1476⟩,⟨Z2581,Z6988,Z2581,Z2581⟩,⟨Z3613,(R (R Z7724 u47 47) u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z913,(R (R Z4990 u32 32) u96 96),Z913,Z913⟩,⟨Z1808,Z6378,Z1808,Z1808⟩,⟨(R u57 Z2920 57),(R Z7187 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4254 u91 91),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1103,(R Z5402 u112 112),Z1103,Z1103⟩,⟨(R Z2053 u56 56),Z6720,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3158,(R (R (R Z7396 u47 47) u64 64) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4464 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1299,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1299,Z1299⟩,⟨Z2313,Z6839,Z2313,Z2313⟩,⟨Z3458,Z7578,Z3458,Z3458⟩⟩,⟨⟨Z677,(R Z4818 u78 78),Z677,Z677⟩,⟨Z1508,Z6050,Z1508,Z1508⟩,⟨Z2659,(R Z7039 u74 74),Z2659,Z2659⟩,⟨Z3692,(R (R (R Z7767 u47 47) u64 64) u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3994 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z969 u91 91),(R (R Z5116 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),Z6486,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2940 121),Z7243,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z332,(R Z4327 u91 91),Z332,Z332⟩,⟨Z1134,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1134,Z1134⟩,⟨(R u121 Z2125 121),(R Z6744 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7441 u47 47) u111 111),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4600,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1338 u74 74),(R (R Z5630 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2351,(R (R Z6875 u47 47) u111 111),Z2351,Z2351⟩,⟨Z3534,(R Z7629 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z737,(R (R Z4843 u78 78) u102 102),Z737,Z737⟩,⟨(R Z1551 u78 78),(R Z6150 u74 74),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u120 Z2693 120),(R Z7069 u74 74),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3741,(R (R (R Z7850 u47 47) u64 64) u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4066,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),(R (R Z5215 u91 91) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R (R Z6590 u47 47) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7296,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4380,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1178 u119 119),(R (R Z5506 u91 91) u124 124),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2198,(R Z6778 u64 64),Z2198,Z2198⟩,⟨Z3341,Z7468,Z3341,Z3341⟩⟩,⟨⟨Z639,(R Z4752 u78 78),Z639,Z639⟩,⟨(R Z1415 u32 32),(R (R Z5680 u102 102) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2476 u47 47),Z6934,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3575,(R (R Z7679 u47 47) u111 111),Z3575,Z3575⟩⟩,⟨⟨Z780,(R Z4882 u78 78),Z780,Z780⟩,⟨Z1595,Z6242,Z1595,Z1595⟩,⟨(R u53 Z2736 53),(R (R Z7094 u64 64) u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z4891 u78 78) u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1603 u96 96),Z6270,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2751 117),(R Z7108 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4078,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1919 u102 102),(R Z6626 u64 64),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3001 57),(R (R Z7304 u47 47) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4419,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1183,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1183,Z1183⟩,⟨(R Z2214 u47 47),Z6784,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3357,(R (R Z7480 u47 47) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4761 u78 78) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5705 u102 102) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2507,Z6960,Z2507,Z2507⟩,⟨Z3586,Z7689,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R Z4976 u124 124),Z885,Z885⟩,⟨Z1765,Z6334,Z1765,Z1765⟩,⟨(R u120 Z2904 120),(R (R Z7144 u64 64) u74 74),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4190,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1076,(R (R Z5343 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2010,Z6694,Z2010,Z2010⟩,⟨(R Z3075 u64 64),(R Z7361 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4446 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1245 57),(R Z5584 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2247,(R (R Z6815 u47 47) u111 111),Z2247,Z2247⟩,⟨Z3417,(R (R Z7528 u47 47) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R (R Z4801 u78 78) u91 91) u102 102),Z663,Z663⟩,⟨Z1485,Z5986,Z1485,Z1485⟩,⟨(R Z2608 u118 118),Z7005,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3647,Z7737,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z928,(R (R Z5060 u32 32) u96 96),Z928,Z928⟩,⟨Z1817,Z6406,Z1817,Z1817⟩,⟨(R u57 Z2928 57),Z7192,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z303,Z4282,Z303,Z303⟩,⟨Z1110,(R Z5423 u91 91),Z1110,Z1110⟩,⟨Z2083,(R Z6732 u74 74),Z2083,Z2083⟩,⟨Z3183,Z7413,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4488 u102 102) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1311,(R (R Z5617 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2321 u47 47),Z6846,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3488,Z7593,Z3488,Z3488⟩⟩,⟨⟨Z710,(R (R (R Z4827 u32 32) u78 78) u96 96),Z710,Z710⟩,⟨Z1519,(R Z6098 u64 64),Z1519,Z1519⟩,⟨Z2666,(R Z7048 u74 74),Z2666,Z2666⟩,⟨Z3725,(R Z7793 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4001 u78 78) u102 102),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z980 4),(R (R Z5122 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6514,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2945 121),(R Z7256 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4350 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1151,(R (R Z5461 u91 91) u124 124),Z1151,Z1151⟩,⟨(R u106 Z2174 106),Z6750,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3259 u119 119),Z7447,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z599,Z4642,Z599,Z599⟩,⟨Z1349,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1349,Z1349⟩,⟨Z2362,(R Z6884 u74 74),Z2362,Z2362⟩,⟨Z3546,Z7637,Z3546,Z3546⟩⟩,⟨⟨Z748,(R Z4854 u78 78),Z748,Z748⟩,⟨Z1566,(R Z6162 u74 74),Z1566,Z1566⟩,⟨(R Z2716 u124 124),(R Z7076 u74 74),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4908 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1692 65),(R (R Z6284 u47 47) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2760 53),(R Z7124 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4130 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),(R (R Z5246 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1945,Z6646,Z1945,Z1945⟩,⟨(R u57 Z3011 57),(R (R Z7329 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4427 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5519 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2223,Z6791,Z2223,Z2223⟩,⟨Z3376,(R (R (R Z7487 u47 47) u64 64) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1469,(R Z5797 u112 112),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3594,(R Z7696 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R (R Z4982 u32 32) u96 96),Z895,Z895⟩,⟨Z1788,(R Z6346 u64 64),Z1788,Z1788⟩,⟨(R u120 (R (R Z2908 u118 118) u119 119) 120),(R (R (R Z7164 u47 47) u74 74) u111 111),(R u120 (R (R Z2908 u118 118) u119 119) 120),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩⟩,⟨⟨Z248,Z4199,Z248,Z248⟩,⟨Z1090,(R (R Z5347 u32 32) u96 96),Z1090,Z1090⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R (R Z6706 u47 47) u64 64) u111 111),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7374 u47 47) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z512,(R (R Z4451 u32 32) u96 96),Z512,Z512⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,Z6825,Z2261,Z2261⟩,⟨Z3425,(R (R Z7549 u47 47) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z667,(R (R Z4808 u78 78) u91 91),Z667,Z667⟩,⟨Z1497,Z6014,Z1497,Z1497⟩,⟨Z2623,(R (R Z7024 u47 47) u111 111),Z2623,Z2623⟩,⟨Z3675,Z7750,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3978 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z941,(R (R (R Z5089 u32 32) u91 91) u96 96),Z941,Z941⟩,⟨(R u4 Z1827 4),(R (R Z6437 u47 47) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2933 121),Z7204,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z321,Z4306,Z321,Z321⟩,⟨Z1119,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1119,Z1119⟩,⟨(R u57 Z2102 57),(R Z6736 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3205 u118 118),Z7428,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4542 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1316,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1316,Z1316⟩,⟨(R Z2342 u111 111),(R Z6855 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3495,(R (R Z7602 u47 47) u111 111),Z3495,Z3495⟩⟩,⟨⟨Z717,(R (R (R Z4832 u32 32) u78 78) u96 96),Z717,Z717⟩,⟨Z1531,(R Z6114 u74 74),Z1531,Z1531⟩,⟨Z2674,(R Z7058 u74 74),Z2674,Z2674⟩,⟨Z3730,(R (R (R Z7831 u47 47) u64 64) u111 111),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4031 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),(R Z5130 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R Z6530 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2950 57),(R Z7277 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4367 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1160,(R Z5482 u91 91),Z1160,Z1160⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R Z6761 u47 47) u111 111),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7452 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z609,(R Z4683 u124 124),Z609,Z609⟩,⟨Z1364,(R (R Z5642 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u106 Z2380 106),(R Z6897 u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3551,Z7648,Z3551,Z3551⟩⟩,⟨⟨(R Z755 u111 111),(R Z4871 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1570,Z6210,Z1570,Z1570⟩,⟨(R u53 Z2725 53),(R Z7080 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4951,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6298,Z1706,Z1706⟩,⟨(R u53 Z2817 53),(R Z7129 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4140 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R Z5297 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z6666,Z1977,Z1977⟩,⟨(R u57 Z3015 57),Z7343,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4437 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1215 120),(R Z5539 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2235,Z6796,Z2235,Z2235⟩,⟨Z3384,Z7502,Z3384,Z3384⟩⟩,⟨⟨Z655,(R (R Z4787 u78 78) u102 102),Z655,Z655⟩,⟨Z1473,(R Z5835 u124 124),Z1473,Z1473⟩,⟨Z2560,(R (R Z6979 u47 47) u111 111),Z2560,Z2560⟩,⟨Z3601,(R (R Z7715 u47 47) u111 111),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z905,(R (R Z4986 u32 32) u96 96),Z905,Z905⟩,⟨Z1802,Z6362,Z1802,Z1802⟩,⟨(R u57 Z2916 57),(R (R Z7169 u64 64) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4228 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1100,(R (R Z5356 u102 102) u112 112),Z1100,Z1100⟩,⟨Z2032,Z6714,Z2032,Z2032⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7392 u47 47) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z520,(R (R (R Z4460 u32 32) u96 96) u124 124),Z520,Z520⟩,⟨Z1288,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1288,Z1288⟩,⟨(R u106 Z2272 106),Z6835,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3443,Z7574,Z3443,Z3443⟩⟩,⟨⟨Z671,(R (R (R Z4813 u32 32) u78 78) u96 96),Z671,Z671⟩,⟨Z1505,(R Z6030 u74 74),Z1505,Z1505⟩,⟨Z2647,(R (R Z7034 u47 47) u111 111),Z2647,Z2647⟩,⟨Z3683,(R (R Z7763 u47 47) u111 111),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3988 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z966,(R (R Z5102 u32 32) u96 96),Z966,Z966⟩,⟨(R u4 Z1836 4),Z6450,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2937 121),(R Z7226 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z328,(R (R (R Z4319 u32 32) u91 91) u96 96),Z328,Z328⟩,⟨(R Z1127 u118 118),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6740 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3211,Z7437,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z564 4),Z4590,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1335 u74 74),(R (R Z5626 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2347 u111 111),(R (R Z6866 u47 47) u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3505,(R (R Z7620 u47 47) u111 111),Z3505,Z3505⟩⟩,⟨⟨Z733,(R (R (R Z4837 u32 32) u78 78) u96 96),Z733,Z733⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6130 u74 74),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2689 u56 56),(R (R (R Z7065 u47 47) u74 74) u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3737,(R (R Z7843 u47 47) u111 111),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4055,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R (R Z6558 u47 47) u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2977 121),(R Z7289 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4372 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1169,(R (R Z5492 u91 91) u112 112),Z1169,Z1169⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨Z3331,Z7461,Z3331,Z3331⟩⟩,⟨⟨Z621,(R (R (R Z4738 u32 32) u78 78) u96 96),Z621,Z621⟩,⟨Z1398,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1398,Z1398⟩,⟨Z2469,Z6910,Z2469,Z2469⟩,⟨Z3569,(R Z7659 u64 64),Z3569,Z3569⟩⟩,⟨⟨Z762,(R (R Z4876 u78 78) u112 112),Z762,Z762⟩,⟨(R Z1574 u32 32),Z6226,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u53 Z2731 53),(R Z7085 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R Z4963 u91 91) u124 124),Z859,Z859⟩,⟨(R u106 Z1740 106),Z6318,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2821 53),(R Z7135 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4162 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2001 u47 47),(R (R Z6680 u47 47) u111 111),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7353,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1229 u96 96),(R Z5566 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2239,Z6806,Z2239,Z2239⟩,⟨Z3390,Z7516,Z3390,Z3390⟩⟩,⟨⟨Z659,(R (R Z4796 u78 78) u124 124),Z659,Z659⟩,⟨Z1478,Z5970,Z1478,Z1478⟩,⟨Z2582,(R (R Z6989 u47 47) u111 111),Z2582,Z2582⟩,⟨Z3620,(R (R Z7727 u47 47) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z5029 u112 112),Z914,Z914⟩,⟨Z1813,(R (R Z6390 u47 47) u111 111),Z1813,Z1813⟩,⟨(R u57 Z2921 57),Z7188,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,(R (R Z4262 u32 32) u96 96),Z281,Z281⟩,⟨Z1104,(R Z5409 u124 124),Z1104,Z1104⟩,⟨(R Z2055 u56 56),Z6725,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3179 u64 64),Z7401,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4465 u32 32) u96 96),Z541,Z541⟩,⟨Z1300,(R (R Z5603 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2316 u47 47),Z6840,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3469,Z7580,Z3469,Z3469⟩⟩,⟨⟨Z705,(R (R Z4819 u78 78) u112 112),Z705,Z705⟩,⟨Z1509,Z6062,Z1509,Z1509⟩,⟨(R Z2660 u119 119),(R Z7040 u74 74),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3696,(R (R Z7779 u47 47) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z970,(R (R Z5118 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1851 68),Z6494,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2941 121),Z7244,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z333,(R Z4334 u91 91),Z333,Z333⟩,⟨Z1135,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1135,Z1135⟩,⟨(R u121 Z2126 121),(R (R (R Z6745 u47 47) u74 74) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7442,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1339 u74 74),(R (R Z5631 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2352,(R Z6877 u64 64),Z2352,Z2352⟩,⟨Z3538,(R (R (R Z7631 u47 47) u64 64) u111 111),Z3538,Z3538⟩⟩,⟨⟨Z739,(R (R Z4844 u78 78) u102 102),Z739,Z739⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6154 u74 74),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u120 Z2698 120),(R Z7070 u74 74),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3756,(R (R (R Z7852 u47 47) u64 64) u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4069 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1911 117),(R (R Z6592 u47 47) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2981 121),Z7297,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4386,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1179 u119 119),(R (R (R Z5509 u32 32) u96 96) u102 102),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2199,Z6780,Z2199,Z2199⟩,⟨Z3351,Z7469,Z3351,Z3351⟩⟩,⟨⟨Z640,(R (R Z4753 u78 78) u91 91),Z640,Z640⟩,⟨(R Z1420 u32 32),(R Z5685 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6935,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3577,(R (R Z7682 u47 47) u111 111),Z3577,Z3577⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4883 u78 78) u112 112),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1599,Z6246,Z1599,Z1599⟩,⟨(R u117 Z2747 117),(R Z7096 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33504 ok33504)
