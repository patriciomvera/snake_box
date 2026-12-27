import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s34139 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 7084324435803647606824) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165191) (lf 8265096213702441074752) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 103363488743436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812293645844612) (lf 3309933) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477615) (lf 7527091331768779194412) (lf 4362477615) (lf 4362477615)) (node (lf 1504262753983479822) (lf 950349690724188172) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 62129856929871) (lf 8707628896098669903892) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408773) (lf 1080971124496269356) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 1116994970222805038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 1062977069569114216) (lf 2023623) (lf 2023623)) (node (lf 1117027414004498644) (lf 107763145932836) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956079) (lf 9150512902146787754038) (lf 69823350956079) (lf 69823350956079)) (node (lf 843877) (lf 8707908112678497615880) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 7231970450385677025328) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 6863008542915004121128) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012101) (lf 8265096218100487585864) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 7010501416418004992014) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564863656) (lf 7379562415175108132908) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16174932169) (lf 14966423564) (lf 16174932169) (lf 16174932169)) (node (lf 140203773452495) (lf 103364025614356) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1532059) (lf 123158389325870) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 927853678659469358) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 76974940848136) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 12349390886) (lf 17114800375) (lf 17114800375))) (node (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 139650863194298) (lf 8265006138411358617658) (lf 139650863194298) (lf 139650863194298)) (node (lf 1990819) (lf 6272631652368769122316) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 846777896961278002) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 7527172394363048755240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 9371954907919625748556) (lf 15772246155) (lf 15772246155)) (node (lf 16846266603) (lf 8560090969007209201678) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 9150503889449974857772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 14161313828) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 7010528450110397169700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832607373) (lf 1116999922186387510) (lf 14832607373) (lf 14832607373)) (node (lf 105015911211163) (lf 1117015860944044078) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 6125057697579801018376) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 9002803834970951778346) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128104984289445) (lf 1117004865827602499) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953559225) (lf 9371864826031473524794) (lf 12953559225) (lf 12953559225)) (node (lf 15638241477) (lf 828755799320117260) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 1098981675520393276) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 34637770743847) (lf 9371954888128416448552) (lf 34637770743847) (lf 34637770743847)) (node (lf 112713566560397) (lf 9150666047623862812768) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 6125057704176870785044) (lf 7315693645) (lf 7315693645))) (node (node (lf 149536802717704) (lf 94562496659500) (lf 149536802717704) (lf 149536802717704)) (node (lf 1396149973036711974) (lf 864791188308672558) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 974937) (lf 14966718512) (lf 974937) (lf 974937)) (node (lf 16846348531) (lf 8560090981101837107236) (lf 16846348531) (lf 16846348531))) (node (node (lf 1400995) (lf 1080971125435793466) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 7600923349557583544374) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 8560081958509419560968) (lf 15101305045) (lf 15101305045)) (node (lf 8523833459) (lf 104465013653546) (lf 8523833459) (lf 8523833459))) (node (node (lf 58827026571307) (lf 1144030862041055299) (lf 58827026571307) (lf 58827026571307)) (node (lf 125908377215173) (lf 7527172407557188288576) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 8781442889593360089100) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 134153036005436) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 8264916056523206393896) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259987013) (lf 8855446067257749012544) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 127552744914956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 4362477613) (lf 8855256905078282829868) (lf 4362477613) (lf 4362477613)) (node (lf 13893197967) (lf 950357387305697292) (lf 13893197967) (lf 13893197967)) (node (lf 62129856700463) (lf 8707655917696434176020) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100065692762246) (lf 107214866432046) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 927847081589604398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 15838576723) (lf 6510288981) (lf 6510288981)) (node (lf 134706416615636) (lf 130852890460196) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 819747502366670982) (lf 1080969471201927232) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705583) (lf 9150539923744552026166) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925349) (lf 134149546344456) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529086) (lf 103365904662576) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 7379535391378320605224) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270217) (lf 9150593976835685220424) (lf 14564270217) (lf 14564270217)) (node (lf 9150666052579048063176) (lf 6936723447322287325198) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5167489029) (lf 3219847) (lf 5167489029) (lf 5167489029)) (node (lf 1080969475564863656) (lf 8265006130714777223212) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16175079629) (lf 14161133582) (lf 16175079629) (lf 16175079629)) (node (lf 1144046262788374734) (lf 130851816718356) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1269901) (lf 139648916504622) (lf 1269901) (lf 1269901)) (node (lf 34638576115755) (lf 1117004865827602478) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 6567680476157833232392) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 103365233573926) (lf 16577880247) (lf 16577880247))) (node (node (lf 97318121824421) (lf 1117002669690388552) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702576) (lf 7527172404258653405242) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 6936714439023520940044) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 7010609522600271380530) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 8855337967672552390696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 9150539936938691559502) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 7010609502809062080526) (lf 16040943819) (lf 16040943819))) (node (node (lf 113259295359110) (lf 92369915854888) (lf 113259295359110) (lf 113259295359110)) (node (lf 3422855189) (lf 9371873825534146887724) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632852) (lf 1062965521677123622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 6567833613938326896676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 19193643034) (lf 900822190994817082) (lf 19193643034) (lf 19193643034)) (node (lf 7010609527555859234970) (lf 1144050653250650158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 6936714436824497684488) (lf 1728667) (lf 1728667)) (node (lf 136905641107641) (lf 8707664936990316838954) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101716705222793) (lf 1008919579315667022) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 9150512904345811009594) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 8560054939110678544396) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 15570763880) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 837764092583591980) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758931085) (lf 950336496316022792) (lf 13758931085) (lf 13758931085)) (node (lf 132507057873069) (lf 828752501322055700) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 864785697394393132) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 954863182198259758) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295949653000262) (lf 129757338861676) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 2007157) (lf 846777896021753892) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 1144021520219095098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187757) (lf 9150449851752004452406) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810645) (lf 6936777487219280986120) (lf 1810645) (lf 1810645)) (node (lf 17114816699) (lf 9003074050948594499626) (lf 17114816699) (lf 17114816699))) (node (node (lf 102815948431499) (lf 1144037459110920227) (lf 102815948431499) (lf 102815948431499)) (node (lf 7822338331541218279556) (lf 9150485886046581620800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 6936777489418304241676) (lf 16577847527) (lf 16577847527)) (node (lf 3309867) (lf 134153170223166) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 819747494782418984) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101460469257547055112) (lf 9372026958916594040896) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803303) (lf 134149814779916) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 7379535393577343860780) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 1004406080392364044) (lf 131405532717255) (lf 131405532717255)) (node (lf 110621361578709332567834670) (lf 8781451901190661357588) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 153937533632520) (lf 109955995164718) (lf 153937533632520) (lf 153937533632520)) (node (lf 136901614297257) (lf 1116998268757737518) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288969) (lf 15973736558) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 6567833615037838524454) (lf 8523817079) (lf 8523817079))) (node (node (lf 1035927981061849222) (lf 1144019869408149568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341879) (lf 9371954895824997842998) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 6051198665889813790732) (lf 1925351) (lf 1925351)) (node (lf 1148555360443547838) (lf 8707746005082144538672) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 8855274917277769089064) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 9372062992111659581512) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 8707628892800135020558) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13758472331) (lf 3441021) (lf 13758472331) (lf 13758472331)) (node (lf 92487031319406406267060242) (lf 7527172396562072010796) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131956429406412) (lf 1004399484933111844) (lf 131956429406412) (lf 131956429406412)) (node (lf 62129856946281) (lf 6567788577942053109796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220749) (lf 900827140072210486) (lf 1220749) (lf 1220749)) (node (lf 105016045559979) (lf 1080977167783411758) (lf 105016045559979) (lf 105016045559979)) (node (lf 614427) (lf 8559928836122088685576) (lf 614427) (lf 614427)) (node (lf 9372063017957968363702) (lf 134151559610406) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 101716705222823) (lf 1144024269602144328) (lf 101716705222823) (lf 101716705222823)) (node (lf 175926223028272) (lf 8855337977568157040698) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852630117) (lf 9002749775282748817420) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 103366038880306) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 9371864816135868874792) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124496039062568972) (lf 9372026966613175435342) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023324234301610) (lf 8781505941087655018510) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739465) (lf 878304193193394216) (lf 1006739465) (lf 1006739465)) (node (lf 7852236837) (lf 9371900847131911159852) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771093) (lf 122607895969840) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175177905) (lf 8560081973902582349860) (lf 16175177905) (lf 16175177905))) (node (node (lf 1843393) (lf 918841538850160698) (lf 1843393) (lf 1843393)) (node (lf 9224218816401005428890) (lf 7600896327959819272246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 90169080578056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521802424) (lf 12349423658) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8560118009301034123428) (lf 1117005970372755534) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 9150539925943575281722) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 93467883945996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178789) (lf 16376070260) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335881) (lf 3178857) (lf 335881) (lf 335881)) (node (lf 61026049777679) (lf 954857684640055340) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 1004399483054063624) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 8781388850795878055956) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 927836086473351212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1144014369366392878) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023641) (lf 1062965523153518652) (lf 2023641) (lf 2023641)) (node (lf 7852679253) (lf 12349374500) (lf 7852679253) (lf 7852679253))) (node (node (lf 1026915284316102818) (lf 900827140743299136) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105565801365676) (lf 9371846809433940754486) (lf 105565801365676) (lf 105565801365676)) (node (lf 2089183) (lf 1062950676256882696) (lf 2089183) (lf 2089183)) (node (lf 8255348845) (lf 7010564485504485965872) (lf 8255348845) (lf 8255348845))) (node (node (lf 1053936882281627786) (lf 1117024662070427760) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1062950676525318156) (lf 15503777959) (lf 15503777959)) (node (lf 3326257) (lf 134153572876356) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 1008898681950552104) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 9150503904843137646664) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803301) (lf 6272631653468280750094) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833321) (lf 8264979109117012951084) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893214409) (lf 1044951121422778380) (lf 13893214409) (lf 13893214409)) (node (lf 140203907735783) (lf 1062950677062189076) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 221195) (lf 113260637044782) (lf 221195) (lf 221195)) (node (lf 136352328261814) (lf 1008916274136809518) (lf 136352328261814) (lf 136352328261814)) (node (lf 729161) (lf 6936606350433440595976) (lf 729161) (lf 729161)) (node (lf 7986896951) (lf 9002803832771928522790) (lf 7986896951) (lf 7986896951))) (node (node (lf 57727112241189) (lf 927851479636181027) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117047) (lf 7379562422871689527354) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 6936642381429482881036) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9003074054247129382960) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 7527136365566029725736) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 9150539935839179931724) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 96766553096206) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 837769598262853778) (lf 9150485875051465343020) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 1004406082002976804) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171752) (lf 6494019616045590200356) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1810573) (lf 1008913531129298998) (lf 1810573) (lf 1810573)) (node (lf 103916399648923) (lf 1080980466318344238) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 6051198663690790535176) (lf 1810643) (lf 1810643)) (node (lf 1693419988264583272) (lf 7010555475006696325162) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 128105521160359) (lf 1080976068271767587) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691389105) (lf 7822338323837052616762) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 6936723446222775697420) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 129754318340146) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 9150539916047970631720) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980293) (lf 9371954912317672259668) (lf 13758980293) (lf 13758980293)) (node (lf 7584194661) (lf 127552879132686) (lf 7584194661) (lf 7584194661))) (node (node (lf 1225005487863463944) (lf 1080971124227833896) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1387172460260261908) (lf 9150666019036560490540) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 8117540287063797563540) (lf 1062965522348212272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 96768029491236) (lf 7852679219) (lf 7852679219))) (node (node (lf 352291) (lf 954865386523361338) (lf 352291) (lf 352291)) (node (lf 4362575931) (lf 9150422830154240180278) (lf 4362575931) (lf 4362575931)) (node (lf 794717) (lf 91268592222216) (lf 794717) (lf 794717)) (node (lf 2056315) (lf 8707709972986590625834) (lf 2056315) (lf 2056315))) (node (node (lf 8560118009301034107016) (lf 1080980471888609364) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115941660810297348) (lf 9371954898024021098554) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 7010555458514021908492) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 127555966140476) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261111943) (lf 3342697) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189365801) (lf 1144008871808188460) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854107422429315212) (lf 1062965519663857672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218401956012) (lf 91269397528596) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 172037) (lf 1008900885470511148) (lf 172037) (lf 172037)) (node (lf 105015642841239) (lf 927843783054671918) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 14966816828) (lf 1728663) (lf 1728663)) (node (lf 958565) (lf 9002857874867945439268) (lf 958565) (lf 958565))) (node (node (lf 1368103) (lf 927848738507571264) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 9371864823832450269238) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556802136) (lf 8707709954294892953608) (lf 193520556802136) (lf 193520556802136)) (node (lf 1711434936395464764) (lf 855785096081817648) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 26941055131685) (lf 1144050657881211000) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893181639) (lf 7822347334334842257472) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642341) (lf 8560136003903971360780) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408183) (lf 134155988795496) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7379472340983537303592) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503777927) (lf 8855392024062220468288) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 104463000387596) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900812293645844612) (lf 3342701) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446959) (lf 7600878308063751618604) (lf 62126769446959) (lf 62126769446959)) (node (lf 1504262753983447054) (lf 1004392886252634124) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 62129856897103) (lf 93468420816916) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 116558232961156) (lf 100066497314862) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 1144016568389681198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023575) (lf 15570985064) (lf 2023575) (lf 2023575)) (node (lf 136355885498596) (lf 127554355527716) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 100616656707719) (lf 1008913531800387648) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523358271) (lf 9371873831031705026614) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 127552476479496) (lf 876647) (lf 876647)) (node (lf 1720444884832141422) (lf 8560136023695180660784) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 103915728511147) (lf 8264961092519480180776) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490495625) (lf 8855392028460266979400) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803241) (lf 7231862345302922264590) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953275011240) (lf 7527136367765052981292) (lf 131953275011240) (lf 131953275011240)) (node (lf 16175079631) (lf 950349690858405902) (lf 16175079631) (lf 16175079631)) (node (lf 9372026984762366017742) (lf 104463537258516) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12550627475) (lf 131952334995502) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399027) (lf 954875276826345518) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272265) (lf 5460875831733246869512) (lf 15101272265) (lf 15101272265)) (node (lf 16712130791) (lf 7010609516003201613862) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727649128485) (lf 1080973869248479267) (lf 57727649128485) (lf 57727649128485)) (node (lf 139650863194294) (lf 8855301948771138011194) (lf 139650863194294) (lf 139650863194294)) (node (lf 1597603) (lf 6493992581253686394892) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 1062950679075455026) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 7600959370658021179432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634004080183119200394) (lf 9372026965513663807564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 8707664921597154050062) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 3539327) (lf 5301985295) (lf 5301985295)) (node (lf 4094058533) (lf 9371864818334892130348) (lf 4094058533) (lf 4094058533)) (node (lf 64327135043605) (lf 14966620196) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 8707628904894762926116) (lf 16175194349) (lf 16175194349))) (node (node (lf 990895282450497676) (lf 1144021519950659638) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 138001528610987) (lf 1144037459110920238) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 6493992579054663139336) (lf 1826971) (lf 1826971)) (node (lf 136905775554745) (lf 96768432144426) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101716168319113) (lf 1117004870861127756) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559217) (lf 7822347331036307374138) (lf 12953559217) (lf 12953559217)) (node (lf 15638241445) (lf 6936741460621285212172) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 12617973820) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 9372026945722454507560) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 9372026976508780085344) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 6272631656766815633428) (lf 7315497005) (lf 7315497005))) (node (node (lf 149536802701320) (lf 107213926809644) (lf 149536802701320) (lf 149536802701320)) (node (lf 1396180759832092722) (lf 900819985864507438) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 680007) (lf 950362887414054962) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 8707664933691781955620) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 1116994973108994106) (lf 1466531) (lf 1466531)) (node (lf 532541) (lf 7822284278442500816950) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 8707655911099364409352) (lf 15101305037) (lf 15101305037)) (node (lf 8523833403) (lf 8707746001783609655338) (lf 8523833403) (lf 8523833403))) (node (node (lf 90068884532267570048622626) (lf 1080987068958376032) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117111478853765) (lf 7600959383852160712768) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 9002803818478277361676) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 127556100358206) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 8855211866882985787432) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 9150593972437638709312) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 9003074034455920082956) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 9150404810258172526636) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 116010825908236) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 96766955749396) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18790645768) (lf 105564055535662) (lf 18790645768) (lf 18790645768)) (node (lf 9076653868811560468630) (lf 954868679756480558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 15839420524) (lf 5973385289) (lf 5973385289)) (node (lf 136355885383892) (lf 134151425392676) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1035927981128999074) (lf 1080971125838446656) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8523341883) (lf 9371900852629469298742) (lf 8523341883) (lf 8523341883)) (node (lf 1990885) (lf 6936615359831718608908) (lf 1990885) (lf 1990885)) (node (lf 140204578889919) (lf 8707718983484380266544) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 7527109343968265453608) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 9371954905720602493000) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063144) (lf 7010510423617259749390) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167751181) (lf 3375485) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 8855301941074556616748) (lf 1466419) (lf 1466419)) (node (lf 16175079625) (lf 950362885400789012) (lf 16175079625) (lf 16175079625)) (node (lf 1144046262788341966) (lf 134150351650836) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1548443) (lf 139651063988270) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665754) (lf 1144026463994478638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007709) (lf 828740405888663560) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 104464745218086) (lf 17114783975) (lf 17114783975))) (node (node (lf 101716168335525) (lf 1117002671837872200) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702576) (lf 7600959380553625829434) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 7010501415318493364236) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 8707709977384637136946) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 9150485872852442087464) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 9371900865823608832078) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 7231970431693979353102) (lf 16040943787) (lf 16040943787))) (node (node (lf 13825597578) (lf 107213658374184) (lf 13825597578) (lf 13825597578)) (node (lf 7852154917) (lf 8265096202707324796972) (lf 7852154917) (lf 7852154917)) (node (lf 134705007239381) (lf 950362886877184042) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194289) (lf 828759099465662500) (lf 16175194289) (lf 16175194289))) (node (node (lf 157234323734542) (lf 900827140340645946) (lf 157234323734542) (lf 157234323734542)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 7231862342004387381256) (lf 2056395) (lf 2056395)) (node (lf 136904835801273) (lf 97867943788586) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 128105521225897) (lf 1080977167783411747) (lf 128105521225897) (lf 128105521225897)) (node (lf 581699) (lf 9371873833230728282170) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 8707628891700623392780) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 1099008063799459948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 900814488306303020) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906611405) (lf 1004379691844468744) (lf 15906611405) (lf 15906611405)) (node (lf 130307900154029) (lf 6936714443421567451156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 1008906378532012078) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 134154580066420) (lf 1777875) (lf 1777875)) (node (lf 8121131123) (lf 855785095276511268) (lf 8121131123) (lf 8121131123))) (node (node (lf 95119098552453) (lf 900825483422728227) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559227) (lf 9371810780636921724982) (lf 12953559227) (lf 12953559227)) (node (lf 1810637) (lf 8560090965708674318344) (lf 1810637) (lf 1810637)) (node (lf 16846315707) (lf 129753781469226) (lf 16846315707) (lf 16846315707))) (node (node (lf 129205167038635) (lf 1144037461594194016) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 8707664920497642422284) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 9003056050843736145988) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 837761893560336424) (lf 33538393350157) (lf 33538393350157)) (node (lf 12101532535098123534344) (lf 9372062987713613070400) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835915977) (lf 6936642382528994508814) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 7583834161) (lf 7527109346167288709164) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717199) (lf 950363984375562252) (lf 131405532717199) (lf 131405532717199)) (node (lf 110620845065368920025317422) (lf 9002812830075578630164) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18791202824) (lf 109964249595950) (lf 18791202824) (lf 18791202824)) (node (lf 136902151184553) (lf 1144019866924613678) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120967257) (lf 16375513171) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 7010555472807673069606) (lf 8121147495) (lf 8121147495))) (node (node (lf 1384489) (lf 1144021520621748288) (lf 1384489) (lf 1384489)) (node (lf 8523341871) (lf 9150666024534118629430) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 6272559594774731063308) (lf 1990887) (lf 1990887)) (node (lf 1148555359906676926) (lf 107763951239216) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 9150422822457658785832) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 8265069198701746569292) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 6936768483318561112078) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11610988677) (lf 3506557) (lf 11610988677) (lf 11610988677)) (node (lf 102816619585683) (lf 7822320301741961707564) (lf 102816619585683) (lf 102816619585683)) (node (lf 131956429406408) (lf 116010826104868) (lf 131956429406408) (lf 131956429406408)) (node (lf 62129856946225) (lf 828753601907441700) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1548437) (lf 918841538581725238) (lf 1548437) (lf 1548437)) (node (lf 105016045559963) (lf 1117005965339246638) (lf 105016045559963) (lf 105016045559963)) (node (lf 1007643) (lf 8707502788712033533960) (lf 1007643) (lf 1007643)) (node (lf 2039929) (lf 6567833617236861780010) (lf 2039929) (lf 2039929))) (node (node (lf 97318121824393) (lf 927853686511222860) (lf 97318121824393) (lf 97318121824393)) (node (lf 175926223011888) (lf 9150485882748046737466) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315693637) (lf 90169349013516) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 104465550524466) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060971) (lf 9150512894450206359592) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124504285601153036) (lf 9372062995410194464846) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941613) (lf 9002866869972572291086) (lf 1941613) (lf 1941613))) (node (node (lf 3288457229) (lf 900827139132686376) (lf 3288457229) (lf 3288457229)) (node (lf 7852236821) (lf 8855446056262632734764) (lf 7852236821) (lf 7852236821)) (node (lf 134705007206549) (lf 950362887279837232) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175145137) (lf 8707655926492527198244) (lf 16175145137) (lf 16175145137))) (node (node (lf 1835200) (lf 927843783054671907) (lf 1835200) (lf 1835200)) (node (lf 9224227823600260169882) (lf 7822257256844736544822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 6494001586253917896712) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 7010609518202224869418) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8560081976655523119240) (lf 1144027568137027662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 9371900854828492554298) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6567833600744187363340) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8707718990081450033212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598025) (lf 3211625) (lf 598025) (lf 598025)) (node (lf 61027123585039) (lf 1008900880973807660) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793800333) (lf 950357387037261832) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 9002749779680795328532) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220629) (lf 927848737165393964) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 864793387331960878) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777815) (lf 1062972120223285308) (lf 1777815) (lf 1777815)) (node (lf 8121131093) (lf 7010609514903689986084) (lf 8121131093) (lf 8121131093))) (node (node (lf 8412490009117514285188) (lf 918839888039215168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1098979473275912200) (lf 1843297) (lf 1843297)) (node (lf 7852630077) (lf 8560090987698906873904) (lf 7852630077) (lf 7852630077))) (node (node (lf 8633913990596238000266) (lf 1144046257687216240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 8855355995265201438784) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 1098979473544347660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326259) (lf 9003074085033454960744) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 1080956277062221864) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512009) (lf 9371864833728054919240) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 6493992582353198022670) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 8855274919476792344620) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101190349) (lf 1062972117002059788) (lf 15101190349) (lf 15101190349)) (node (lf 132507192058063) (lf 1098979474081218580) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 483355) (lf 113254932701230) (lf 483355) (lf 483355)) (node (lf 136351858475176) (lf 1080973869248479278) (lf 136351858475176) (lf 136351858475176)) (node (lf 991321) (lf 7010393326728413020168) (lf 991321) (lf 991321)) (node (lf 8523800679) (lf 96768163708966) (lf 8523800679) (lf 8523800679))) (node (node (lf 26940786663433) (lf 927851479636181059) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551866551) (lf 7527136375461634375738) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925315) (lf 8707529812508821061644) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 129754184122416) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 7600923341861002149928) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 9371900864724097204300) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 6936777490517815869454) (lf 7449960491) (lf 7449960491))) (node (node (lf 122887) (lf 3408255) (lf 122887) (lf 122887)) (node (lf 1089973376620322978) (lf 9371846803936382615596) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728707) (lf 1044957720103157796) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171696) (lf 6567806592340562624548) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1810621) (lf 1080963977066709046) (lf 1810621) (lf 1810621)) (node (lf 138001394393259) (lf 1117009263874179118) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810635) (lf 6567707497755597504520) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583256) (lf 7231916403891613597738) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 128104447402121) (lf 1080976068271767619) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575609) (lf 8265060181606887161914) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 134152364916786) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994319) (lf 9371900844932887904296) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480331) (lf 9150666041026793046100) (lf 15906480331) (lf 15906480331)) (node (lf 7584194637) (lf 129751902421006) (lf 7584194637) (lf 7584194637))) (node (node (lf 149534520999944) (lf 1144021519011135528) (lf 149534520999944) (lf 149534520999944)) (node (lf 1387172460931350548) (lf 9372026947921477763116) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 9003002018649834406036) (lf 1062972119417978928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 828760198977306660) (lf 16577896691) (lf 16577896691))) (node (node (lf 417827) (lf 1008908582051905594) (lf 417827) (lf 417827)) (node (lf 4094124077) (lf 9371783759039157452854) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 93467615510536) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 9002857878166480322602) (lf 1040507) (lf 1040507))) (node (node (lf 1400875) (lf 1117009268907638868) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 9150666026733141884986) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 7231916387398939181068) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 9003074060844199149628) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261111941) (lf 3178861) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719405) (lf 6863008545114027376684) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 14161084424) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 6494019607249497178132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704425477) (lf 1008913530458210348) (lf 5704425477) (lf 5704425477)) (node (lf 135802505322675) (lf 954865381221548078) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 1062965523690389572) (lf 1827015) (lf 1827015)) (node (lf 958549) (lf 103365099356196) (lf 958549) (lf 958549))) (node (node (lf 30239724216359) (lf 954868685058244672) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 7822347328837284118582) (lf 4362592311) (lf 4362592311)) (node (lf 23623114840) (lf 103363220307976) (lf 23623114840) (lf 23623114840)) (node (lf 1711434935858593852) (lf 1062950678941237296) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 33538393350187) (lf 774711497971826728) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503794375) (lf 8855365002464456196160) (lf 15503794375) (lf 15503794375)) (node (lf 62129454227529) (lf 8707709956493916209164) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424567) (lf 130857722298476) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 7600833269868454576168) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 9150539929242110165056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 8707745985290935238668) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 109962438189190) (lf 3162479) (lf 109962438189190) (lf 109962438189190)) (node (lf 7583703087) (lf 7822239236948668891180) (lf 7583703087) (lf 7583703087)) (node (lf 13893198023) (lf 950350790235832332) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574799) (lf 828759098391920660) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159251) (lf 107214597963822) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 900825483422728238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002143725928598) (lf 15571083368) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136355885498580) (lf 9003074047650059616292) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 127005875314855) (lf 1080969471201902627) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228341815) (lf 8265096208204882935862) (lf 4228341815) (lf 4228341815)) (node (lf 106994141370981130044981282) (lf 129751499767816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1720444884832141374) (lf 8707709976285125509168) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 9371765736944066543656) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 9150539933640156676168) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 8707601871202370748430) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 131954281685164) (lf 7600923344060025405484) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101173961) (lf 950357387439915022) (lf 15101173961) (lf 15101173961)) (node (lf 1144046262788374758) (lf 127553281785876) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12550627467) (lf 131954482479150) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399019) (lf 1008918473160097838) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711950553) (lf 6051171642093026263048) (lf 16711950553) (lf 16711950553)) (node (lf 16712130743) (lf 8560136018197622521894) (lf 16712130743) (lf 16712130743))) (node (node (lf 57727112224777) (lf 1080973869248479299) (lf 57727112224777) (lf 57727112224777)) (node (lf 139650796044470) (lf 9150449853951027707962) (lf 139650796044470) (lf 139650796044470)) (node (lf 8929278100447367282850) (lf 6567779557548658819084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 1098979476094484530) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 7822320299542938452008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1098979473678565390) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597698182) (lf 774711505823563816) (lf 9597698182) (lf 9597698182)) (node (lf 4094058517) (lf 8265069181109560524844) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726248130400632900) (lf 122607895887910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 9002776810074652622884) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4228079631) (lf 864793393975787578) (lf 4228079631) (lf 4228079631)) (node (lf 102816351084699) (lf 1117024657037197358) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 6567779555349635563528) (lf 1728715) (lf 1728715)) (node (lf 136905641238745) (lf 828760199379959850) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128105521160357) (lf 1144026468625399884) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953526449) (lf 8265069188806141919290) (lf 12953526449) (lf 12953526449)) (node (lf 16443613413) (lf 7010528436916257636364) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1062953978012991550) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 9372062974519473537064) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738501) (lf 9372063005305799114848) (lf 14832738501) (lf 14832738501)) (node (lf 110016382146554406048989228) (lf 6493992585651732906004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1204243) (lf 837764099630121004) (lf 1204243) (lf 1204243)) (node (lf 1396180759832092710) (lf 918834384642424878) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 974931) (lf 1062965522482430002) (lf 974931) (lf 974931)) (node (lf 16846315699) (lf 9002812838871671652388) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 8265006136212335362102) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 96766150443016) (lf 1843421) (lf 1843421)) (node (lf 17114816755) (lf 107763548586026) (lf 17114816755) (lf 17114816755))) (node (node (lf 90068884478223274941366282) (lf 1117015863829921888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377247941) (lf 7822320312737077985344) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 96766418878476) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 129755123646526) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 9150359772062875484200) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 9371954901322555981888) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 129751768203276) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 7583703085) (lf 9371765739143089799212) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 122607895674892) (lf 13893165199) (lf 13893165199)) (node (lf 69826438094895) (lf 828760197903564820) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 153937533632520) (lf 107215269134382) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115288719529) (lf 1008911876090232878) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901717) (lf 15839518828) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 6567806593440074252326) (lf 2023543) (lf 2023543))) (node (node (lf 1035920284480454790) (lf 1116998271643877440) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228309039) (lf 8855446061760190873654) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 7010402336126691033100) (lf 1876163) (lf 1876163)) (node (lf 140204578824383) (lf 8781505959779352690736) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 7600896320263237877800) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 9150666034429723279432) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855486620552901755048) (lf 6936741461720796839950) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959873587) (lf 9150449846254446313516) (lf 3959873587) (lf 3959873587)) (node (lf 123159128408264) (lf 1062965520469164052) (lf 123159128408264) (lf 123159128408264)) (node (lf 1144045712696983758) (lf 6272640672762163413028) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12684845205) (lf 878304194132918326) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550600218) (lf 954876376337989678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761883) (lf 6936615357632695353352) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 107763280150566) (lf 17114783927) (lf 17114783927))) (node (node (lf 92919941079177) (lf 1144024264971190307) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223028284) (lf 7822320309438543102010) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 7231862344203410636812) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 8781496953679609561138) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 9371846801737359360040) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601153092) (lf 9150593980134220103758) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846250155) (lf 8707709957593427836942) (lf 16846250155) (lf 16846250155))) (node (node (lf 13825597574) (lf 819747502097350696) (lf 13825597574) (lf 13825597574)) (node (lf 7852154901) (lf 8855392013067104190508) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771141) (lf 14161362986) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177961) (lf 6936768495413189017636) (lf 16175177961) (lf 16175177961))) (node (node (lf 19193643022) (lf 918836583665713187) (lf 19193643022) (lf 19193643022)) (node (lf 9224227824150620029082) (lf 7379535399074901999670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 8560027915313891016712) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 1062950678538584106) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 128104984289417) (lf 1080977167783411779) (lf 128104984289417) (lf 128104984289417)) (node (lf 1614019) (lf 8265096210403906191418) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8781415867995595816972) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 15839199340) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73735) (lf 3309923) (lf 73735) (lf 73735)) (node (lf 34637770711055) (lf 918828887084220460) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738445) (lf 950349690455752712) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 8560027921910960783380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 1080963973643681838) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 134155385372788) (lf 1827033) (lf 1827033)) (node (lf 66528306159701) (lf 1062950678135930916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 125905692598437) (lf 900825489529700416) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685107373) (lf 8265042165009354391606) (lf 12685107373) (lf 12685107373)) (node (lf 1843423) (lf 97865662087176) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 134151828045866) (lf 16846250171) (lf 16846250171))) (node (node (lf 837764100167843978) (lf 1144037459110920259) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670170696942895236) (lf 7600977398250670227520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 97865930522636) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 129755526299716) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 59927477755949) (lf 900812289283047464) (lf 59927477755949) (lf 59927477755949)) (node (lf 12101532535098123517960) (lf 7600977402648716738632) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835915945) (lf 8707529813608332689422) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 91882494649641645491191848) (lf 7600896322462261133356) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 131405532684431) (lf 1004407179904008204) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 97866467393556) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 112163272884270) (lf 1269787) (lf 1269787)) (node (lf 105565532897448) (lf 918844280247222318) (lf 105565532897448) (lf 105565532897448)) (node (lf 794713) (lf 5239505895649074839560) (lf 794713) (lf 794713)) (node (lf 8121147447) (lf 8560081975002093977638) (lf 8121147447) (lf 8121147447))) (node (node (lf 26940786663461) (lf 918844280247222307) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405495) (lf 9372026953419035902006) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 6493920523659648335884) (lf 1892547) (lf 1892547)) (node (lf 1148553160883421374) (lf 8707908134668730171440) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 9371783751342576058408) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 9150512914241415659596) (lf 5167996939) (lf 5167996939)) (node (lf 1925227) (lf 7010555459613533536270) (lf 1925227) (lf 1925227))) (node (node (lf 13758734477) (lf 3539325) (lf 13758734477) (lf 13758734477)) (node (lf 133603213631667) (lf 8265042159511796252716) (lf 133603213631667) (lf 133603213631667)) (node (lf 131956429390024) (lf 122607895871524) (lf 131956429390024) (lf 131956429390024)) (node (lf 62129856913457) (lf 8560036937906308562980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1810581) (lf 927848737836482614) (lf 1810581) (lf 1810581)) (node (lf 138001528627387) (lf 1144027563506122798) (lf 138001528627387) (lf 138001528627387)) (node (lf 12765696388744587329562) (lf 9002650693891923230728) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 66528440393833) (lf 828759099868315690) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 128104984289447) (lf 1008918477656555596) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421881) (lf 9371846811632964010042) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693605) (lf 6272640659568023879692) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 8781695112063214223410) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 34637904994343) (lf 8265096200508301541416) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 8855446078252865290324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194667) (lf 104463134605326) (lf 7584194667) (lf 7584194667))) (node (node (lf 3288457225) (lf 1008898686447255592) (lf 3288457225) (lf 3288457225)) (node (lf 7852040213) (lf 9150593961442522431532) (lf 7852040213) (lf 7852040213)) (node (lf 134704470204565) (lf 1004406082808283184) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 8781442902787499622436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 303139) (lf 927843783054745658) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 8264979114614571089974) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 6936723444023752441864) (lf 6510321749) (lf 6510321749)) (node (lf 1121531562716496056) (lf 7231970447087142141994) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8560118005452542083208) (lf 1008922875703066708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 8855446063959214129210) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 828759097855049740) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 104466221613116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899282953) (lf 3228009) (lf 4899282953) (lf 4899282953)) (node (lf 91277957880799342247591950) (lf 1080958476085477420) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886822541) (lf 950362884595482632) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152620) (lf 90169885884436) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5704425491) (lf 954857689941966892) (lf 5704425491) (lf 5704425491)) (node (lf 101717107859607) (lf 900822184887795758) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 12617146428) (lf 1728711) (lf 1728711)) (node (lf 991349) (lf 8707709969688055742500) (lf 991349) (lf 991349))) (node (node (lf 1026913085091496068) (lf 918841539252813888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356244535) (lf 8855355989767643299894) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556802136) (lf 12349145096) (lf 193520556802136) (lf 193520556802136)) (node (lf 1711434936395595868) (lf 8707664940288851722288) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1053944578863022218) (lf 1144046259834699888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6912811079) (lf 9150503900445091135552) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 12349177868) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 129757942218856) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1116985074618056744) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 7822347338732888768584) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 6567779558648170446862) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607913) (lf 9150422824656682041388) (lf 132504104607913) (lf 132504104607913)) (node (lf 16174932173) (lf 1098994316951322636) (lf 16174932173) (lf 16174932173)) (node (lf 140203907735759) (lf 12349243412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269907) (lf 113262784528430) (lf 1269907) (lf 1269907)) (node (lf 1116998273120780456) (lf 1117002666804314158) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101272277) (lf 7231754255613330292744) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 6936777503711955402790) (lf 8523800631) (lf 8523800631))) (node (node (lf 57727649128487) (lf 954873085252239432) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565935583414) (lf 7600923351756606799930) (lf 105565935583414) (lf 105565935583414)) (node (lf 1925283) (lf 81373255860236) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 130853695766576) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 7822284270745919422504) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772278987) (lf 8855446073854818779212) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 7010564466812788293646) (lf 7181262891) (lf 7181262891))) (node (node (lf 385039) (lf 3441023) (lf 385039) (lf 385039)) (node (lf 1089971177395601554) (lf 8265060173910305767468) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 1062965521542905892) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138928) (lf 828755800930730020) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12684796045) (lf 1080971125167358006) (lf 12684796045) (lf 12684796045)) (node (lf 105015911276715) (lf 1144030862041055278) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 6936642379230459625480) (lf 2056413) (lf 2056413)) (node (lf 1693419988264484952) (lf 8560081977201117233194) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 101716705222821) (lf 1080976073842098252) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575601) (lf 8855355991966666555450) (lf 12953575601) (lf 12953575601)) (node (lf 15906709733) (lf 6494019602851450667020) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 855787295641944124) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 61027123601455) (lf 8855446054063609479208) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758980237) (lf 9372026969911710318676) (lf 13758980237) (lf 13758980237)) (node (lf 7584194605) (lf 130851414065166) (lf 7584194605) (lf 7584194605))) (node (node (lf 1225005487863463944) (lf 94561087356963) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1499191) (lf 9372062976718496792620) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 11811840048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 6936777502612443775012) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351843) (lf 1008913531397734458) (lf 1351843) (lf 1351843)) (node (lf 499771) (lf 7379562420672666271798) (lf 499771) (lf 499771)) (node (lf 761941) (lf 6936768480020026228744) (lf 761941) (lf 761941)) (node (lf 1007723) (lf 103365502009386) (lf 1007723) (lf 1007723))) (node (node (lf 32438747504683) (lf 1144030862041055267) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111747322053) (lf 9372026955618059157562) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 8560081960708442816524) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 129754989428796) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92368171745412) (lf 3195245) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416622121) (lf 7084369473998944649260) (lf 35737416622121) (lf 35737416622121)) (node (lf 1504262753983479878) (lf 14966390792) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1080994217999302828) (lf 828755799856988180) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 696341) (lf 1080958476085461027) (lf 696341) (lf 696341)) (node (lf 105015642742935) (lf 1008908577555300398) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 14161576004) (lf 2023647) (lf 2023647)) (node (lf 136905641320661) (lf 8707718976887310499876) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88859811120685952419553314) (lf 954868679756505152) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956087) (lf 8265069186607118663734) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 104462731952136) (lf 1843421) (lf 1843421)) (node (lf 14020074998952721350716) (lf 1098979475960266800) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 26941055131661) (lf 6715389554328785485864) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 9150512907644345892928) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 8781496932788888633356) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506487) (lf 134156257230956) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 7822194198753371848744) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646665) (lf 9371900858127027437632) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 107761535320076) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 109962438189188) (lf 3342703) (lf 109962438189188) (lf 109962438189188)) (node (lf 3288703017) (lf 8264961094718503436332) (lf 3288703017) (lf 3288703017)) (node (lf 16040714443) (lf 950356287794053132) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574767) (lf 6936768486617095995412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282159239) (lf 102265520603182) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 918839882200645678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1099008065611399276) (lf 1777753) (lf 1777753)) (node (lf 1117027414004498644) (lf 129753378816036) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 127005875298439) (lf 1080969474624847936) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228341807) (lf 8855392018564662329398) (lf 4228341807) (lf 4228341807)) (node (lf 1892581) (lf 130851011411976) (lf 1892581) (lf 1892581)) (node (lf 1720444884832075838) (lf 9002857881465015205936) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1409359877) (lf 3539273) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 7084387486198430908456) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638143177) (lf 9371900862525073948744) (lf 15638143177) (lf 15638143177)) (node (lf 136904835670185) (lf 90169483231246) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5167489035) (lf 3187075) (lf 5167489035) (lf 5167489035)) (node (lf 131954281685160) (lf 7822284272944942678060) (lf 131954281685160) (lf 131954281685160)) (node (lf 16174915785) (lf 950362884998135822) (lf 16174915785) (lf 16174915785)) (node (lf 1080995317913796814) (lf 129752305074196) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269909) (lf 136352529055790) (lf 1269909) (lf 1269909)) (node (lf 33539064487979) (lf 1080976068271767598) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885001) (lf 6124958618387998687240) (lf 16711885001) (lf 16711885001)) (node (lf 17114783987) (lf 8781496947082539794470) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727649128457) (lf 1080973874818842696) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 828752500785184780) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 12349489202) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 8265042157312772997160) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 8855392031758801862734) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 12349194254) (lf 16846282987) (lf 16846282987))) (node (node (lf 113259295359110) (lf 878296496611885096) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852236851) (lf 9150512896649229615148) (lf 7852236851) (lf 7852236851)) (node (lf 102762089264516544363790356) (lf 950362886608748582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194345) (lf 93469494558756) (lf 16175194345) (lf 16175194345))) (node (node (lf 19193348110) (lf 878307492936286266) (lf 19193348110) (lf 19193348110)) (node (lf 138001260109995) (lf 1144046255204073518) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 828752500516749320) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 7010564482205951082538) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 128104447385737) (lf 954876383787122766) (lf 128104447385737) (lf 128104447385737)) (node (lf 869299194305118384) (lf 8855364999165921312826) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 7231889365801174908940) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 12752191550) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743823) (lf 819749693805674540) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906480325) (lf 9372063014101892137072) (lf 15906480325) (lf 15906480325)) (node (lf 132507057873101) (lf 6567779561946705330196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 878304193461829676) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091763) (lf 927841584031383598) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 129756533555308) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 97867541135396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020234789) (lf 1144016570873266234) (lf 3020234789) (lf 3020234789)) (node (lf 499757) (lf 8855301946572114755638) (lf 499757) (lf 499757)) (node (lf 14832804045) (lf 828760197098258440) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 127554758180906) (lf 17114816747) (lf 17114816747))) (node (node (lf 90068884532266470469812234) (lf 1117015865977405536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172896167502018) (lf 8855337980866691924032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 828760197366693900) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 130854635290686) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 9371720700947792756776) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532535098123534404) (lf 9150666030031676768320) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 108807751488355205353373736) (lf 130851279847436) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 4362477609) (lf 7084387488397454164012) (lf 4362477609) (lf 4362477609)) (node (lf 16040714383) (lf 950362884863918092) (lf 16040714383) (lf 16040714383)) (node (lf 110621361578709332567834702) (lf 6936777493816350752788) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18791202836) (lf 109955994992675) (lf 18791202836) (lf 18791202836)) (node (lf 136902151184567) (lf 1080969471201902638) (lf 136902151184567) (lf 136902151184567)) (node (lf 729173) (lf 15973638254) (lf 729173) (lf 729173)) (node (lf 8121147507) (lf 6936741474914936373286) (lf 8121147507) (lf 8121147507))) (node (node (lf 8486322021408760414342) (lf 1116999922857476160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672815) (lf 9150593966940080570422) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876131) (lf 78074720927756) (lf 1876131) (lf 1876131)) (node (lf 1148555360443678942) (lf 104465416306736) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884139) (lf 8264979106917989695528) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262138234951729288) (lf 9372026963314640552008) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 7010528438015769264142) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 7717969971) (lf 9371810775139363586092) (lf 7717969971) (lf 7717969971)) (node (lf 131955221430472) (lf 950356289404665892) (lf 131955221430472) (lf 131955221430472)) (node (lf 1974385) (lf 6494001601647080685604) (lf 1974385) (lf 1974385))) (node (node (lf 12684845197) (lf 864791194952532022) (lf 12684845197) (lf 12684845197)) (node (lf 105016045559987) (lf 1008919572671741998) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007691) (lf 7010402333927667777544) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 127554489745446) (lf 16577781943) (lf 16577781943))) (node (node (lf 128104447402149) (lf 1144024267454660680) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187619047702576) (lf 8265042167208377647162) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 8707601870102859120652) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 9002857882564526833714) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994347) (lf 8265060171711282511912) (lf 34637904994347) (lf 34637904994347)) (node (lf 12249052438445024641036) (lf 9371954909019137376334) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15772246187) (lf 103363622961166) (lf 15772246187) (lf 15772246187))) (node (node (lf 113259295359110) (lf 837761900606865448) (lf 113259295359110) (lf 113259295359110)) (node (lf 4093943829) (lf 9150539918246993887276) (lf 4093943829) (lf 4093943829)) (node (lf 119311307415701) (lf 116010826203184) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 7010555471708161441828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 157234323734542) (lf 918836583665786938) (lf 157234323734542) (lf 157234323734542)) (node (lf 9224227824150619963546) (lf 7527109351664846848054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 8707601867903835865096) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933496) (lf 1098979475557613610) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 128105521160329) (lf 1080977173353726030) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630403) (lf 8855392020763685584954) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 9002776796880513089548) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 15973417070) (lf 3522847) (lf 3522847)))) (node (node (node (lf 73733) (lf 3342691) (lf 73733) (lf 73733)) (node (lf 61027123585063) (lf 927836086473179180) (lf 61027123585063) (lf 61027123585063)) (node (lf 15906480269) (lf 1004392885984198664) (lf 15906480269) (lf 15906480269)) (node (lf 132507057627309) (lf 8707601874500905631764) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013756563) (lf 927836086473162787) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 1116992771199516718) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 1728696) (lf 1777863) (lf 1777863)) (node (lf 958579) (lf 1098979475154960420) (lf 958579) (lf 958579))) (node (node (lf 774711505958748292) (lf 900825483422752832) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953559213) (lf 9150485880549023481910) (lf 12953559213) (lf 12953559213)) (node (lf 1827023) (lf 846777894142705672) (lf 1827023) (lf 1827023)) (node (lf 1144052310303654074) (lf 828760199782613040) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1053944578930204834) (lf 1144037463741677664) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 846777894411141132) (lf 16577781927) (lf 16577781927)) (node (lf 3178801) (lf 130855037943876) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 918826688060964904) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512069) (lf 8855355999663247949896) (lf 13490512069) (lf 13490512069)) (node (lf 128108608430249) (lf 81373390077966) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766697) (lf 7822257251347178405932) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092016033906830) (lf 950367282910494732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 846777894948012052) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 221203) (lf 113254932529187) (lf 221203) (lf 221203)) (node (lf 1116998273120780456) (lf 927851479636181038) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120901705) (lf 6493884492663606050824) (lf 8120901705) (lf 8120901705)) (node (lf 8523800691) (lf 8707655927592038826022) (lf 8523800691) (lf 8523800691))) (node (node (lf 22542605918217) (lf 918844288233209928) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117051) (lf 9372062982216054931510) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892515) (lf 828743704692031500) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 127555160834096) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 7379562412976084877352) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 8265096220299510841420) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 8707655914397899292686) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133603213598867) (lf 8855337969871575646252) (lf 133603213598867) (lf 133603213598867)) (node (lf 696403) (lf 950362886474530852) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 91270471270436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1548429) (lf 1008906383028650038) (lf 1548429) (lf 1548429)) (node (lf 103916399648939) (lf 1008922871206674478) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827037) (lf 78074452492296) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 6936768498711723900970) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101716168335497) (lf 1008918479804039244) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575613) (lf 7600977394952135344186) (lf 12953575613) (lf 12953575613)) (node (lf 7852564549) (lf 6494001588452941152268) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 127555295051826) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 8855392010868080934952) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601103884) (lf 9150593983432754987092) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742797) (lf 107761669537806) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288440841) (lf 1008913530189774888) (lf 3288440841) (lf 3288440841)) (node (lf 1387172460931465236) (lf 9371954890327439704108) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 9003002018649834406084) (lf 1044957720908464176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 9002803831672416895012) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 927848738104918074) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 8855274924974350483510) (lf 4362575931) (lf 4362575931)) (node (lf 6510321741) (lf 8560036922513145774088) (lf 6510321741) (lf 6510321741)) (node (lf 1121530463204868280) (lf 8560136020396645777450) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8560118009301034123400) (lf 1008922877850550356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681079912863791333380) (lf 9150593969139103825978) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 6936768482219049484300) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 107764756545596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899282953) (lf 3309929) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 1116987273641312300) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 1044957718224109576) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 6567788569145960087572) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704425491) (lf 954870334929666092) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669479) (lf 918836583665713198) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 14161510460) (lf 2023635) (lf 2023635)) (node (lf 8121131093) (lf 8781496945983028166692) (lf 8121131093) (lf 8121131093))) (node (node (lf 1026915284114751620) (lf 927847087293972544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592315) (lf 9150503894947532996662) (lf 4362592315) (lf 4362592315)) (node (lf 193520556802136) (lf 8560136001704948105224) (lf 193520556802136) (lf 193520556802136)) (node (lf 1711434936395595836) (lf 846777896827060272) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1417261) (lf 1144050655733727352) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 9371864829330008408128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 7231970430594467725324) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359031) (lf 130857453863016) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 1144006672784932904) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564270277) (lf 9371873840927309676616) (lf 14564270277) (lf 14564270277)) (node (lf 128108474212521) (lf 6936714440123032567822) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 105564995944616) (lf 9371783753541599313964) (lf 105564995944616) (lf 105564995944616)) (node (lf 15101190345) (lf 14161117196) (lf 15101190345) (lf 15101190345)) (node (lf 140203773485263) (lf 9002857866071852417044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269899) (lf 123156241842222) (lf 1269899) (lf 1269899)) (node (lf 136352328261800) (lf 1144024264971190318) (lf 136352328261800) (lf 136352328261800)) (node (lf 14564368585) (lf 9002641686692668473352) (lf 14564368585) (lf 14564368585)) (node (lf 16712130803) (lf 7010564480006927826982) (lf 16712130803) (lf 16712130803))) (node (node (lf 57727112241161) (lf 1008916278633300040) (lf 57727112241161) (lf 57727112241161)) (node (lf 1144019871287689398) (lf 7822284280641524072506) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990851) (lf 6125057699778824273932) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 134152230699056) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 8855301938875533361192) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 9150593979034708475980) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 7231925395697705566222) (lf 16040960235) (lf 16040960235))) (node (node (lf 647183) (lf 3473791) (lf 647183) (lf 647183)) (node (lf 1089973376418857106) (lf 8855355984270085161004) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728659) (lf 1062972118612672548) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921200) (lf 6936741473815424745508) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14832607381) (lf 1116992774085738550) (lf 14832607381) (lf 14832607381)) (node (lf 138001528610995) (lf 1080987063388209198) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810587) (lf 81372987424776) (lf 1810587) (lf 1810587)) (node (lf 1693419988130267224) (lf 8707655929791062081578) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 97318121808009) (lf 1117004865827602467) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 9150503897146556252218) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443580645) (lf 6567806579146423091212) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 1071960077756121148) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 9150593959243499175976) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 9372062998708729348180) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 134149948997646) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 149536802717708) (lf 94568939110444) (lf 149536802717708) (lf 149536802717708)) (node (lf 34638307680295) (lf 837769590141796398) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 14161412144) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 7231925407792333471780) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368227) (lf 1080966176089964602) (lf 1368227) (lf 1368227)) (node (lf 4094124077) (lf 7527136373262611120182) (lf 4094124077) (lf 4094124077)) (node (lf 761933) (lf 7010555456314998652936) (lf 761933) (lf 761933)) (node (lf 1007675) (lf 8707718980185845383210) (lf 1007675) (lf 1007675))) (node (node (lf 25841543503883) (lf 1144030864524427348) (lf 25841543503883) (lf 25841543503883)) (node (lf 125907840344261) (lf 9372062984415078187066) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 8707655913298387664908) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 130854501072956) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109960357789828) (lf 3244397) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719401) (lf 7379517379178834346028) (lf 3288719401) (lf 3288719401)) (node (lf 1504245711217672206) (lf 950340894631034892) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1957999) (lf 6936741465019331723284) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 1080958476085649452) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 1080966172666970158) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 14966882372) (lf 1826967) (lf 1826967)) (node (lf 136905641205973) (lf 104464611000356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88859811084653856798556166) (lf 954870336271843392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 8855364996966898057270) (lf 4362592303) (lf 4362592303)) (node (lf 1843417) (lf 107761266884616) (lf 1843417) (lf 1843417)) (node (lf 1711431637323710524) (lf 12349472816) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 59926672416811) (lf 6862963506918730334248) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503843527) (lf 9371873836529263165504) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 9002857861673805905932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 134156391448686) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28228a3c5270c421d528a2c75b201644d48a1c859228322e445b513f8dd2443a89dc71d06fa1e12894c38f13f5448e2b48121224644b450485590eb61bfc37e912b0a2a15e442c885d1172227c3e28831116e1ef489a89fd022601cc501913b0a6244a289ac71d07221e12894d1350ade281405f9129090144d61ca84b9118a231c89a830f0e4a148489ec6130ea944ee0a4839313f544e62ac8779226f22b4457885b012d448e8968a090dd228041b19122a26b40d42d285510c9e0d3a899c38113f544b68968151140144b63748363226144ae37488c5118e0d5488e8a0722562824095815114020dc48968a0f22631d6c1c183ad225f201c40488b9115e1f1445681490a5a1de2896c5610ada1bf429087210ed21e3c3c890fd0736178418a8754a25714542ac83550dd215e442d8861115e218c456880f0ef21d643ad875f141e27fc2b8872106d628041d683730f2144a634689faa24f1e14892c8b71172201c1d65123870644362ac90ef221a22b427088af10b615e2890c11b0ebe0ab41c2832b100222bc3e38148a23f22bc456511d8dd2446e28784b70aba03f4885510f8a1e12dc2aa910ea2330ddc88bc11b0291443e07e910ea22b211443188b30ef1444e3bc90292015210644f8840a22312dc284910f899240ac805510d8eb643bc3c288ad115e22ea885c4c9021e442641f88af0f75441e3b487210ae20e5c3c851058bc21e3a881c7790af240a681488aca2031c842b886110b4a1d9c34a878ea1ff02fc07050fd89721bfc32385a4a1f714cc3bc50f990c61f3287bc86110c6228a87ac3ad21e71f14878c8b9100d43be3ad8778a1db14843a84169806a05a2875c51f0ad21362874c56707ba1362873c51b022517c604a90588bdf17c42f78504a19b192c35250338ed21cb43c8489782be17c4819431782be0c5c17b85050be2433218bc15f03160c5c3918896a1cb16642ce80ef057d438e2ce859100b60632870c8a321bf218c3e050dd813e154286dc5e103a941d62f6864b20ea064286cc64503dd220e0b18882a1af18fc12450d58c7609ac04781e4a1a7179c0da9098a1a3017c28250cf811e098c0f250cd80ce0632865c09b03e143260b186df0579431e0b186e50579206e42b881a88ef1f6c3e8446388c611dc2a850c58bb2182a861c225012a07b2860c5e30b4942fe1dc82a6a17b023405650bb82c6004415e50b98d5e19ca85bc747063d18ae357862aa16b147c28250b38b7e18b2360c6c10c5940ce033818e912f17c42824757808e40ca3a7c74f09e21d5a43ac89710e942c631f8674824704940918020a15f22e444c50ad8fce1e7482b47998f32000a3cdc79b000542ae2e48674a153175435a8606a00319342a843ef879a11d41f745b7879216dc26183da88e30574800445f88e2117c2a850a782261e9e3d387c282eb05742e18174a14b1724851c15d02e942860318504a13f0f341f7509d80ce141284dc5e10c594266030818ca12f06240c5800f0b2207d284ac5cd02e305740b8505d82ba4172441c0eb20cd1e8e3d188828fb7229c3ed467d811a112c33e81e68fbf057402485cf02e91e763ce87de90df16143d1886e892b0f3c03184950bd61012849c63903c54246339908f8c82190c2a8413f827e15420c3c5a50042061c2d280210e5e4236083830882ef05742e686df02ee002415e508b8dbe1c0a844c7dd0fcb22a43f250778352057484481730b0e162483b5089800a001c0c6859103e1421e32281f0a10b05740038176a10704841a6508182ba05da83fc7e30f5141f61e680490b9e0faa83dc3cd0092173c1f6507982ba170c0b847e3914e1f8a83bc18d20eb003c0f8507389e60c22838c011020541be81681428f5b215c3d6506d8a3e41ae2b484daa0d31eac40cc8971031419e36f82bea0cb023410580ac82df05740b7506382ba01242e78172a0c321fc3eac8970fa9417e32780a103e541762e686df057e00240bb505b8f5202b2435c79d10d6161282cc64b03e119f633287e3114e21ea33cc6790b1219f282bc15900a6098c0bf50558f62033645c87c48197032c00780cca0a7058c08e8121057d413e8278ff8a0a301442ec817ea09f3ff43588ffea09b18a40e085bd0491412e27684eb2093047c823c0a10aa1411636f85bf0e01410e04d864503e9410631f86ac8f4b03f4538411191461e943e0811091432284319c891104918c631985870c6140fe2b684b90a3a141281ec19d032a353264ac64b0d4d324e6498c950a0940ee32681f0a073191c35147318a0a154437085a50ece1cc281bc351206b1db43b585a4a0670f3426a85cb07dd40c60ae85cf02ed191e32486470aa140be21e85510c8e125a816c11d023e0082815c85b0c1f22bc41f460d8c1e16043065029915e216a813c15d02be07523c5c5710a0a1e2c2a848398f4a20e2812c7690f25408e3b486e5057d1aae32581f48d531aac2c886a8a043044c80fc7c511721ee280ec72d0741406e3c290198f9a218c460501783da07c4090864d0697193c2a843498696153c1a450158baa18ec34950138b7e18a2808c3570759403e15682e2a01b146c39d500b8a1240262aa8578a00f155c22750058a2a15ea801c557012f14542ba40938126025c2a85001808a05da6d6c0eb0579352e0aa81689a3b352c01680291a39352e6d680251a95) (ReplayFast.packedGroup 6 0x1f0e3e184111026209a8e0c763238122de45c88b70f0944fe89f84e12391131e25b84c6a3d31bdc88551e7a3a61ec242bc7210ea11e7e00188570f3d41660b09058a3cb01c408951e3872205228f0c38d0291477e31987be908b218c42247b790261eda8eec2a1010a01c46b251d3917220c2843c161210d27ee1c789faa3871d348bc8618a37f4654405517589c20b9226bc4b909ad43a625c90e8a2c3180c28b807507e6104a505c8110765223e448888e94031c8c308874c93ff09fc78949fb82f60b92456c73b06070c0c45642a193f6054450082a114151f161bb911913fe1f12819c377075a43cc88c4a0f850202f48ba83ae863b447c40442a1863a0a8450789fb0ada470a150c9fb02a20a82506c38b2391282628d91be85430a845068a01140b1c441c191d313ff22e44038a0493f728241508a0d0a2615642bc885911721f144fd916113fd4046079810c93f727ec507831d0ae240441cc903293f728241508a0d0a261c444fd87cd872602f48e9814d11721f3442c88630af223042958784a3b715c48e15133886e1542808c2a1141a2824500901113fe0d643af86f513f9404618e91330ae2404481951d988621542899ca0f1412280489982a1141a1c4428991d4a3af46d439d501194020c741b991d7141e0e6c4ff89fb023602f40a590110f89475e50482a1141a144c1b9871123ab15643ad91aaa3a71f1445b814923a314cc3c251cf8a361bd48df51cda1c21cea181c8af11350c0618085030605472e3af86f522a1468e8d18736a393406c0a451c78a7a14fc1a651c5896e1bcc26451c3873640ca808c8b9100e40428e0c71106f2449a8dcd11d0291440e24780caa1e343c41d74a078d621dd2501c60f113527f628988618ab2440a18ec31d054228344fe871502a228242898559237215e4430885d10c6227c45187bd0e76044c37486f300e6281c501906d897241b28dcc9fd0542283428d871501e646e48dfc10f21c240328dec2e306561fe4400c8af100146ee01b80b6a15f42bc17147f791721fda8dcc2a10dea2832857d0af0fed46de8a08898909322e442484e8a33b1c9c39585a4863b0a8418e919ca36b0b4c087506b897241aa8d9c533226920464098810a3631bdc39d4837912220da8d7c073022546768ce8a00a35b1bd439d500f8e2a403a8d5c7852353450c2bc51a78a2e17f439e51a5872645522bac5110ae944a625e8550a247179c316510180e6104a462c4bf0972040a150d12905421d3c2fa912302a2282428a88c513fa1c943a885210a4e44045038a03010a2174039889f1b12208c3de8415231f130c08648c5a246054450488c5231e283a8d1c4e7082546863928750a33f1d6c89a47cf90261f3a8cec9fb053e0a047bf5129918a283c891830f13fa1c740a88a090eb6156404b8859117222dc8948784a31f0e448c7519b85a23b9a3fdc89f0ff54666087919790ba465644f87bca327196c7fe51918e461c7c2d2518f918a283c8c19135116e230445c886310b21f348c6c0970a5a0522891ca01118a283c1c182a10eb60d8c1d688071012202c40788b9115e227c43188b7224622b43de88610f0a14b43bc84e1012e1bec0878a09140e03cc292918b8aca45da87ad0f50291462645788ad0ef5461e155834ca30b201c40788b910c61f1443081490a5a15e28c1c5330a5646060a4917fa2a6025a892c37d224a44ea878d0f1116d0eae40383aa940b0d8c1d648c585421c845028a01220e27fc46287510a4214945038a090aaa025c42c88b90f8a45828adc11b0aee216445c8387224523165028a01220e1c8418789fd13fe15c446283c107761e443b2915aa2a7454c3e2517d891e1a9a8bdc7670eca16928bcc4bd0eca1b9a8a5c7cd22960eba26dc4b90ace136a887c6fb221d45de25c84da89af0f7426b5175901e43e40a551738b7a19d28b8c0f3021d45be25c84d6a2db218c430516981d60ae28b3d01f021d021e1fe8504810b02140028086a2571da41b851018a421494503900b141128165028769141727fc1ac837722321f1445c880714160eba30cc6192201281639085710f220dcc5058a05223b1f1445c910d900e0ec2360c5e10b7a1b02502ca050299282e14089fa940b02f44fd48c7855a3ec2150d16714024434507912b118a231c5028a09223a281c37e86ff06c645a450589fb05420a0c7c451698e4215c48ab910109521e3c3b3867b053e1b52502c5590a2a15e442c885b10c222e445788630f8a22b44078a050dd244345079167140245a42b8872114161e441b989fb22d70a0c1d84a05a2ce28048868a0f0e4215c437491690f221e3c1b9869d13f62814061814ca2d31d643b4877906b227fa8b3d10d141e441c4ff8151141245848b2c7c51172458e42c9004a2c3046c0a4838713f5457e3aa85bf0e11456e16e838522b545763af83590ef1456e15d835d22b30ab47d451578d2a1a642d2511386c6444a8aac6870f0d454e45c8858a2a30d743bc513f8af244b642c88b922471f140a4510da24627fc374835d227e28041bc910d225a282289fd12313fe0d743b186e902a244e45045123a246281c89f8a0107061ba441f510b8a1e12dc885514fa01645361d688612297218c407514986c643ba41fc4b70a1e03f408787b90f7622e445787c5107e052429684c8a27f448c5038151227e)) (q (ReplayFast.packedGroup 6 0x29f455685fd1a122a9424d8aa30cf2196c7fa8d85039a49447d58f9b1c1a2a9c06990971cb649de02b807ea4bf0fcc209882124bb03348e9923b817e4822914c7690f2129f604e81530afe15f42b68aab1a122a9424d8aa30cf2196c53e4aaf82421da491d4a7d95462a8428c80731a1636147d58aa7212e01fc20080590a0a1c943908a7d155e1d6c92e4fab89820f549248fec9a1302745508a8f8a3223a603983f3017e124e8f68834813b054c252867911d22ab45558153094a2a8c32d8d09093e2a94219855f0afe15f42b680bf0dea497c8068a7d092602743ac87751156474c425848102361a1454791db155d124e08a8121028e2a3c3e3875f103d027655280bf1cb6342c2a8809d018e124c0438ffb0e5a48a2474c2a90c4e054c24f8aa5094a2a8c2af8aab0cb619e42bf857d0ada02fc93b87550e9a49d41888aa709721bf437f8fab024223a293dc76924f13eae53e8a8f06e20aec156835d1f5549e63c8878f06e619fc0a6848111d720dc3e548e994fa2a9405f88e911d6396c04380c7002e027408490c90aa214147dc83fb055a40d4547408780be021a93bc7250e4229f4557875b24a549d63a686e924e703f4885522f8a2a03f4917527185a23c1a937c5010ea94426884810aa4db024c05b526b819a45048d9d1b323c549a637b80fd141121a631b85a90c1219944348872a4cf1d6c932c7110f05498e1a38550a03702f41c9901b029946de89a91b72019498601c807ea4bf226444d80cd223e051c2998774a4bb44d408987a71185496e04d9058a4b31e8441ac7c9106a482292bc11324ab438480652538722491489a5251806e02dc007807ea49f1c443c251eb8dd247aa249c6470926110a926c3f308fd492e303884f909e21ca924c03d07d1468e2fe91a2a48f171433a504d820e4132922c8c1248743e40a65241819a21642bc502ba056131291fc859247b03340a3523b8f1e121c2a848399072224a91cc711246f1d6c3c252358cb61aea385c5cb07d51c16385858b0e0948ce379855d221548c63b18385239148be2aa86f30aee40ac264522d8bda0642915c6470d4d48a63428aaea44f18dc912c79f10a1488e3968790a44317041f5521fa2120432846c1832119103e20787368e7b219c39e921b07a61ba426e521d8de640328fdd1fb022540c60249030a3f746548fd440f89ce103a90dc5fd0e7d47ee42e857aa227033442c857a8e7b208c43385fd081e139c39e5111886611f287ec45b0aa143663ad91a4a19f1c943a940838106425e01c803d09b1424e083907580ba1412828c3e522dd41360828020a07b1bf487e502fa09a18c233ec5b30cf9405e2ac91128223146408849fb82c2405a45cc71d13f522be28a915a9153155488848a78ade40ba44fc0412061227616991fa82d316ec0b4489182c2425a443c16121b122160ab90ce90fb058483a4879833640f2436c19f20a1218e0ac90928563056c158417f82ae05fa0bec15702f907960ac81e483cf05640f341e382b2078a1ebc3c907ad0f661e483d887b70f241ed44c9896e1322262c4b709892136431884c909f22a4427479b91521e6a40bc8a9102d1f4e45487d290d322a443e47b591221ed23d0c89f0f41219e44f889c903f22bc40f482b915e20aa3fac8af0fe9212e45c884a8fff22e43ff47ed91721fb2402c805110d21564028878903b201440e4585914e16121fbc8a707ed1e66453879890a7229c442458590ce1612428c86d0b09213e43485848a6b215429a484d90a614d2425c84f0a69207e428853489d3213427447a1909613a21fbc81f07ed000e3d08002a4331c44506c7630236283290bc5d90303055c0c05215802e0afa909c6df01da0bac15e44d78a3e159c26b500d8e2a4032882c571220945a60b19168a1d712e487545b7806616da86ac15921a9432e0b090caa133057c84c45f182c217c2821c1612085419e0b19066a2f317b464a503b82c240ea812c5712049408e0b190228d57058435543e7879a0f9a1f6c3cd07d91b9e25e86e681e312fc078417382ba05ca0c7c15f031d06460af819083db05840f6418d82be06320c5c15f031506260af818889bb12e426e44d989721362221c3d108850fa61e683e887d70f341f54405879e10120fac16103e907be0b081ee83e705840f941f182c207c224bc56f092d1e5e2b887968f1f15c43c747938ae21e4a15fc163057d0b060b182c0857b058c15e42b982c60ae215dc163057536b60b18dac8f2315c43c847958ae21e52869c72722f141de0af90d2a0bf058482f47bd844241da154c2a90f7920c62ff80710a3620c43e0c8a310c61f0408948318dea1cfa154c2a1055212a42558aa31542128c0388519154a0fcc21980bf08fe20c445c91dd8f72044a154caab05420aa4038829123ba359424f8aa5017e38e4908c05700fa483e00380c6a41b03f4087520b87f614123decaa90a2a15642bc885d113e1ef48f282a0a413051c298847ea40f14540899205a32e025a853d0a710c9480e038810aa40346dc39d51ff806e01f2882c72b220947a607e91e8a3fb15bc1fc8504a3f70b5477451f990021f1a20ec41d0a0947de14886bc905b218c41651f5908a22ca8f9c5c30c59209644884e7104a104a8f8c11321c21cf28f7c89b0e6d47b68ca8112a3d703cc8bb4823913e208a409d1bf0225) (q (ReplayFast.packedGroup 6 0x274970827514fe1cb404e8399228a2b4c8ed879515321a745628a73019602fc1c38e54a28b2a942ac91db26122a5a550c30d15170a741e34a7fa5c229fc5658ad5151315748f44a7f954a2a14566855914fe2a5c545857894ff0dac09083970ed240943c8834f069a1a5439381f1002e0af23d2c27525c22a845448a7f013a45145658ad1159a15643d2913f152d45169708a89263d1e96187836b072a0f1c13b829d054201c404b885d10ca46543db810d01c202f43d2512d90ca1edc0704a7fa28a4ca404e855514fe01cc04b912d10b2219406687b725b646cc5469305a27e29ea96dc09d06d64c8496d9305078d4b6e13b92db01c14c86976932095132a8404e827515120c3c3929147159a2b4c392830f0aaa4cac8a38adb227e2a6a995c725061e149c1b583950eaa451c1e386270545457e1c9926895132a849708a89228b2b2c5428ad120131c741c891d495132a84970827515122b4c5438ad7072212842538ac5157a02fc219814d0f9620dc240868d14e52a2613a8a890c4202742aa8527225a40248a3874f10b61404374860f098a0f4c217806b240d2a2656d914515112a8604e92e11542457c883931f15962a5c2ac9308a63f2a94994515f8e420e643c887650a4e457a550d2e1013a441c5508acb150a2a5c98ec55922fe4a72550c09d220e2a845438a7b0aaa4c7a550c09d220e4c7494e8aa10f8d4c7654c855d20162164066931ca3db216404b4ab38f9201c48f64275813a054455992e1159609d4994cab500e6487a8afc30f0e5a457c42b5327a03629ca992c285017a0382991c6fb22a14c868a28a7894ff29fc8a28abaa63b4c7453d931f915e299a98ed2ed26374a7453453198bc245ea559c27525c22aca98bc2b300414c5618793138f221e5442b87550ece1d942f085bf0b492ace5529259156546ce8a080cd23664a7454f52ed871a49a605e814ca34345ec3c7512d86264b7c1504a8b870a046c89647cd95a21c443e647ed8c9e02840f84275a342149c970809d24d209d45658ad50de61c147e84275a5c2468404e926904ea149c802885910b621748a0860f223e219c3f6922f15a2156437a92fc8fdb0aa45674275813a13cc2788a8b07320c240bc8aa50ab2401442c87ed14e222bc05e8285152e0dac0908769069e1e5c0ed867f04e92a2e2938a8b150a2b3c8f1d00510ba412e43392e29517149c825900b10b203349178a8b253a2a72825c09d0a4e48bc3b484f1072e1e5c33f836b02420d3c805885f111e412c2b58ac10cb64bb435d504b8c96412c0f8510b81fa043c88587b90a5a03348f153118ffa1fec87c930f917a46ca89fc11b07161d8c89f530d80824202985c7110e751f363e68a708c3f185c30f85a4a60b0dcc0a692db817a299a8d0c09d25c249a488d8acb0ab2401442c885b10ba450488f88672342454496d9305152d468637486f5159e215c568919f23422a12982d1db26154b6e54292db233e40341508ad1260a2b3a985cad121b229c2984c8af14e145463af9150a60f1bec93953058c4e4aaa981c85110360f5a97fc00725fd4c063b4834c8f8301c43e092faa5ff15ac058906ea5fb1d6c38887750e6e1ac43c152fb8bfe1cfa97cc08b01594bde05f9298a5eb189c3aa52f381b6051c052811502854bc605f80daa5df02fc0a352ed850a29da975c56b0aa14ba61cc917b0f214b9e08d928ca5cb06847bf52e18a1e14545655269a5c249a4565900510ba219c8ca811300e20a841868a8525c71bd48065269a5c20f1439987050dee3e7c14882a1061a48bc543871524d14b869708ad5159e2a96552900aa5c30c4c15092db22371bec88d52df80e2481a96ec81d0fb14b6e56592d980e24b5e2ac9206a5ab188c3a752d38d421a7c2d252d18b8e0faa967c4050a094b3605f924ca5971d7c42552c980ae03223d0c7a11179404e2df9013258f164c38152c58b960f9a961c0bd1c714b0621d8478a57f45b42bc52bd8dba1c0a95dc7690f2d4ae62978452954f196c553844ca56f45b404b40758c0201d420a52b58e3e1b9a959c04307d14ac605f814aa55f01840c852ad87e648ea955c7210ea94aa600187130e1e21ba953c7210f1d4a9615a86e6a5471c7491b52a18c3a169294fc5cf213d4a761c29116a5371a1494cc4810a62051a94bd14123a64a563ad86850f06139c241500f870a403a949c63f0ced4a462808496a51f1784353528d87160522945c04307d54a0e3728daca4eb13148fad1f50ee920d605f810d232a20d2918c7a71169487e07e921f05512aa62298aa78a5e1dd2552c85b1543183c154c55d246102769418aa10a3201cc04e82a9154e15a493a8aa90afe128c55283f3017e20d44119195082204341e9928981e6136293ad2831542496603985190ab215dc42e8d09a32a2ab628c8112954701cc90342a98aba0aa455686f3154648bc5544aa3a5062a8428c809d0952128c5518aa507aa0fcc05f84c5108220d2154c55d0552342455442a9813a0aa431184b725062a8428c857f094649d4552870d07e602fc92c4d098aba4a0c55085190aee342442e52878a9611e2942c1850e5e17ca941c09d0956054a940c7250ea9342607e8d08a4ff00f403f527d8a3e1bfc1f0916ea46303f437d84c89a13143c555d195021d29f608d9230813b054c2bf857d15560aa404e8aa100e6) (ReplayFast.packedGroup 6 0x31ba66bc42b010131c66588c71034a335a662c38b169532d66688cc5032a32d2a25c5e700b6063aa24c63903c931be0d38c6ea88f17b40c5544580c20622a21c393174d510605f8b30a87f02fc584543d8c6e1992a1dc38307222b82a1cc05b031950de02d8188a86b016c2f3818ca8670e4c1c68a2494fb1c7453e54318ab244faa0bc051282d50be1c28ba6a85b16240fa542b836650a602d85ed0319509e133808f03c906060288180a84b11bc9c254238ade15c435454218c760792a0fc6b5283b1754304541b80a609c4a0b5419870628d2a0bc5db02fd505605f8b34a8271abc9f854118cd61692a07d05721124352a06c4e70f09502e304940990aa1f82a03c56f0ae2501635786a8a80700a46a554018c8a089c86550618b6a4ffc8308664a72f17542d7939727fd45f631f85ed0d8645f29ffc02d1a954ff683e83eb007a07629fdc42320f94fe62c085830cc94fde046824d03c93a369fb8e8d059e3b6a9fbc2c5058639a29fac68d0f0d4fce281878f0f2217b417e8190a7e318fc33953ef8cfe125a9f6c5bd0b8a1d329f5c5110af54fa62b580b502854f9e6eb8ecd043a3e129f2c1ef03ea02541254425807a170421283ea9e8f19142e4822d0ced093e0b0815f02c6093c7a38f0d04aa3cca788c4070c51354e09884d89a83354c0d1819d034e35026a9cf11034a06646a953e1a7c24f947c44f119e22350a9f2ced9043237929f1ced70432378a9f0d3e11df6083c70053e1841a084c6d953df8d3a12b29e9d3d31d8e374410c8f5ca7a74f4c10382011b654f4e9e98efaa7a34f7c9e88dc3040a36a29e8c20b27a14f7e6fd8ef504063d629eed3dd040e086476153dd9b9608046d753db84c2078a04cc09901894f664f385fd13413d862e48172864f0c9c7b053d796a60f1a9eac2c91cfd4f4e70082031eb94f4610e8ebea79f2d4c18d4f0583f207fc0fe8edb1f464d446f34ec59d8a3c140ff8ed6a79b36c478282171dad3dc676c8db3042e3c1a78fc64b03dd3c460cf8eae9dc706fc0b74ec99e223b247ba81f91dc53b260ff82051d913c467a48f3304223aea127cf1f049e09847884f1f9ee2093478f53cb8b9211c29e4cfa51d1a0b5476d4da5a79236940fc8dd2a793080c0fe8ec8a78f36fc799820f1d754f162e48170a55f17b495753c389024f062948576a77f03cc9d053bd8f261e54395917aa777155c2bb51fb80e647ea9dcd3b70959000e00183d8a76f123c36a53b5808a13729d9c045009213629d8c5950b361a9a9d7c5890d4d49562b4916ea28b45142bc51eb90ce46548f550e98a3e135c87486e901e649528efc51b0bfa01cc08991df08294eb628d810ea3d7146c80691eb021d4eae2e28702a7531d6c80d534785761b949a353a78e06172c26c53a58a7a14fc1a753a3850a3e3a9d0c51f21d103c60788020a73f00fc02184d8a5070d3c9418348a73b46743ca535180824d429cdc09101914e663ba80ab25714b6e96d83d8a72f18249cac8550fb14d3e2d78d4b08ee05fa5a9d395269e48bc5a9534b8b321c1a5a9c3bb06261c149ca851b269e0c341e08b52a3af15e442e8867232a475a5a9c6f50ab215e47f0885d06ba219c39d870d0e2a4d2c3c8876916a54e569a7815106260c3488d8b890ab24d5459d9393a4824bb29c8c71d23a944861ae9120a71f47e4195538d858e0b8a9a7c15106264d3c9c5d11b18ad4e2696e83d6a69f0544186934f15122e148078bcca69f0544186831315121c149a783970dea2e147f4838d166d495628d9255021d4e1e107821d1d114e1624784b0a70710cc24053818dd22822807d00f0ffa4a729bfc54b0f254df64108410a6f7196c3af877aa6f3047422185509f530ab41c2835d1f511ff687c87fca3ff47fc0a753778dea1d7c1ae89fc906b0fcc41a5115a22a13229bac7670f2d4dce3ea87aaa6e3143c2ae86fb055221044589150a6df198c3bd48ad8dea22b29b4d36926e24dbc79b82191b794dc60fc820f041a370a9b7c2010406375a9b4d3691d9a368c1038eb8a6d34da46d082131d7d4db60fc8211041a3d629b5c201040a3e129b4c1fd03f636a29b3c1f9041e373a9b2c0e902114d8e7c38de3040e3d02838c00520e14d86022935f8b9a42029aec39307162b7a9adc007002e040a8b3d16702914d66023909e906b01cc41a5357884e106428245e38bca178c28253558a2a315a9a9c15903f205a299dc201041a3d0a8cdd33b26a6466c7d85353858e0b2c77d533b9e164cec7f053518b9208fc84044c787aa131a9a7cc59170a46de3ad86f5236d4d3637a92018eb648043c2534b8e221c545c550f78e7643dc2bb53498e221c545c853478dc61e429a2c51b15554d0e3718daca6831b7c6d6533f869a40ec1a4533d8462421a99dc2c31f754ce60f585a4a66f01cc5da48ad915a472a8c2c37b230a0eb299ac12126010f8e1f1810121d54cce0428d20a6631e8c332532f8fc60792996c30f0e4a451a995d11f0f8d4ca615a8708a64f001c03f4003903a000a35ec2850d0e1af2990c395078d4c7e14280e0a61321bc0368002a5c3189c25a52db8b0a2052855c645215509d604e815104e947fe4758482a36702540f85145a4d62162552c2e30fee1ee23e6c05b23fd1e961e8855084eb4b843d282750f9a2b5c53fcad50e221d6c99347cd954a1f3456742758f4a)))) (q (q (ReplayFast.packedGroup 6 0x2f413d80dea9c302f458154df8cc602ac22954dd872e0f1a49ec513240924ee49d893d004130269768b0e83b30764604900310ba219c42d911f0a26155c8f18b670dea472c39d8ba30e22476c60854d7a22e0e1c58754d3a23e183c2af850d0de61314a6984b6a0570f548158576a99f4bb457f49f38b9a1c0a0ecc1d90a3627cc6318711269a0e4c59f49f3a99e2e344f991db17a927ce2af91cb13e622aaa67c6f50e2a403c8068bd511320dac09087f72282467c6318769072e0d3415582e3071a2cfa4f9c0cd13e6445a9bad3f126ea19ca4f9c387167d0766a6785130abe15e442e919522e20762248c5710ed2411c1a741d98abe144c2bc885b223e124442e886703b227cc2af86f523961cec3888bdc93e7157c289857910b6447c248885d232a219c42c91d3019a0484a6b94dd0ad2050c05980af0dea12e428981130e761c34273871113e627d4039904d247630bc628851f23f95376289855f0e661c1437a8fe123d2475c3888c5ca9af157c289857910ba219c222867929ae2b6ca6dc6f52615535e33183671fb912461aa836b06de124454d86f51463198c3bb44918abe472a0ecc55f0a2615e442d911f2396157c289857910ba4654a6b81d9061a476ca468a3083b315a425c872d073215c42af85130af221748ca886710b2474c066885b088a12444b0895f0dea523439d873902264e6451884e70bea01ac0398a9b211a0a5c91d81d903ae2ec45e3816d02d6061428f906f22f647f4049904c892315a425c872d0ae204843b493352576050c1a7855102c60acc325809507a2110c24881f101660084826908d216a044ca4694d980e62922a6bd1db23d22f3aa6ac3931671534e2238774a99f157c289857910ba219ca6794d18e2a46b2a67c55f0a2615e442e886710b6447c37a91cb0e762d5c3868711172a53361cb9228a733447c415855f0cc64e62a65d2bd0e060ad41a654c9a0fa13720eec1dd06594816902810ea98f223c40651c186ae4702a62c37b06ee2d6aa3bc11b06b251daa61c363075a43d44048533223e0d8c37a877890731a24a6088390d7553063449382a97f0c741d754bd800a001c06254bb817a0dfc88ed11d029952e61478289054152de21980bf028e52d6475847ea9670c741d954b186c20a241d954af870643d42999126a95b043c8b387b90a66450489a54ab82360ddc8dc52b98abe0d941d988091056447c3bd852b8a564ae28f4c55b23d152a607f8101004122de3888383076246e44038533116d529e37a94a58cb61ddaa51d24f294314cc0a451f18a3647c2a4fc3030ee95276769935d1e7d393638a871116d538c67268e25040238c2a4dc1f30b124202a4cc3cf097614129bcc017097e4de27a0cf970d9a3e6a025c1c50842012a762cec51e8208440fc8f689e833e641028f40a92f378c2618d949ec7525c10b81fd1ec5525e7c8820b1e75525608f843f014536466cd8d91042236527c0c4f7097a0afc1834e879f023e1c2618e86a927015ca48c037010146c628691b0896f12dc2ad881e8e731ce4270873ea597046c96553d98a1a4f629a5c5892695523e39687270579131e2ad84c6a0c30874830537b8abe4dea90fc50f243d523628d91e4a4af146c92b52fb8a364bea90dc5112435405e37d9016a8ef0dfc5075465862651daa1dc64528c94fde1c9943aa6d707f49fb535d83f24daa9aac51b26a90fde1c8935c87970f2c1fb53138b964c4a89dc75b2275522e0d987cca89b0f14a2653f380ca4fca771c03b1dc5522604d81eca90f149442b42a98a1e0aa20b4c15502d1430e0b090c2a90b1b8c2cc85930d4e1b943cb545d8a3a517224ad03f091a12542f5880389561a9a195c32b100643e497345758aea217c44786bea9071cac393917b22ae1e4a85ac4b921694c7e039931ea8fb0f342cf858d0ad251f288ac35926f526f637d91149203148492a48ed91da196c331890091db26f432e88eca6030dac090839726013fce3148d411fe5520688f8774a8ff14742b0916e9c0b0f543318e04a8fb1c0c8b7547b8ede1542a3cc50b0a2e276a9ecc6f323e93b4635284969d6b06fc0b94d578d121a144954d41a7b2278a43ccd411da221e475a81a11aad51de14e862303ad51d60b293d104364f721a0c3410aa151cea388f4d04223cd2a38c1f9040a3deaa37d3e504854ac61c592b09e2b37546f881ff1b813b466a08d611da2065c78a546d83825162a35c52128d315a426c54678a421362a32c2270ced518e0848504a8c325d41ea897ea8bf4fc433986410f1d47d62ae91f5099151762b084d8a62713541f652a18c2a4a8266dc5250e424c4a3bfc28d19b51dde3bb852b0efd336e32e86ba997f15bc65cc0bf017a29ba658ccb91962083410d8cda996332c410a8cbe87df010c2e383ee993702fc5974c9183da07bc003945c98ef31dc6488c830436326a686cd0d19f2086c661533d82c605841a84c71812a4cf2373c6e70b4921b60ab886c98df31bc6384cf3a72a181a66ac16103e6166c0104cb999e633541088cb89ec301047b0545d8b1205caa2dc09503d951662e1804102e5515e668821719d151562f3818aa8a70e8c1a654518bce0bbc0c5544f843a3432a26c56d02a5512e2e181c7007605ca65dc1bb289531de63b821d043233ca63bccb9043e32fa637cc6f18ee068465d4c6f8346) (ReplayFast.packedGroup 6 0x19caa94c64503e9549e0228102aa4b1dcc7fa55238cc62b6aa90c6dd0edd1fce1d387f2aa3f0ff403c842eaa3b16242cc8702aa3702fc23f5515a9ce4eaaa56c6dd0ede162495e549f80ae01f29d2c151295a527c1d384450e66051432d95152a362d4c1e083bb0dea3ff4a7386791fd23f84755831b059e0b147858fbb26a208b42e4905305da050ca2f93a529c9546ea8a94f6aa3308dc33c55179f820b3c777410586020c2408282beaa2b1ccca568704aa27089442555118b96010c84f54fba9ce53eaa87c7330e0952b60a894acaa0f1d7c3ad8bdc85f30bec17c8504a95b0e9c0a2865b295a1114a4f95071fba196c75384450e660b147dc950f0dea3ff2a87d08b0b9643ac25a550d8e5a1e52a85c8ab019a445aa84c23b0cf1541e2b484b90e66539ca8186730e06190c320906b20da1374276907d0aa2414c8cd55058dbe27caa81c5c50b8e1372a73c58b0b3219caa56c3a7028a196ca4f844506de19e41e08fcca93f0e9c35787f382a205120b2c715115905160a287f302c94f7e1c8934c82cb4f7c0b252318b9242028ccc391295927b638a91ce82cb05143f9816493d3527c39d484b812a02da3f9c51301e6466480142d983d20d3a0b2c14503b21114425836b02420594a6684f7026a539a0b2c1d902ca0512158c66306ce1dda0b2c0f32462212c2af836b0642146c07989ed13d22d0c37a80bd021e28243dc87bb0e261c3c06687f5223e051c29981170eea194c33086630cae2b5c437829b0fe60ac416c81650262092aa80c5cd214553be9198c58909703cc099884b0abe146ca77884d16aa2bf4186810f017a28bc3df807104fe1ed4070484d8a362132a77d4ef29eb3f0c1ae8b54909703cc42592318e22473a425c55f17b2212c91854e5a9ca0e2c1c98afca9cb53945ec534d8e224d32426d1cb1166437c0874145909a05149efc1d929ea4f7aa7fc569299341b4a6454fd819a4bb2a7dc5c50e0153e61c68b42a9eb04841b582dd088a1ccca7a94cd09ee539c2b493cf0e0a53de37a8fd0a9eb46dc37a900d113203349768b42a61f1f2498754f39eba3d0c1068ec6a9e31f248ca948ca9d3100424b53dfa01e1bd48068899019a4bb457e53378ad21542803cee31df521360a281d9109a157c803933706aa0dac91883990e5a1e443ac855f0a361bd43bc88ab1166033486f811300e62ebc98b8b18a463146c9188711243253a45d752318a362f646158073239648c40895337888a401c99b93df0eb61c4428d901b163253a603986f5239b473408954d38ad24e9e9d3906aa7bf146c61594e900e615a408987b90f7e03343da92f3017a2d0a99bc3990e5a4f7c3ca50078e66534c99b9219109653c480387330e0a1bd41e08fd090971d7c08d855f0a36472c45688ab09ca212c21984a1189d53c639994f1200f147c83690eb07c251f480354f18e661c1437a835d1fc14cde399895d23d22f3483690eb07c2401c99b54d38e66476ca6994e90e66534c37a87110a361cec44c914124720e4c8f48b36a9d347a462c54d3a0da43ac1f094d2909b1bd42af851b088a47a45c284b90ad221345b6807302261eec3d3911f273222948e58a870e762d541b793490242539a426d1e9170a157c28d873320da43ac1f092bd0e061b7ca78836b16aa046c8e588ad0ebe53a445984e5109953c68f48b850abe146c22294f316aa046c1ae91cb0ebe53c445954f38ad212e409094e7069a2e449a48373269953c6a748cf5109953be1cc872d29da3f1c3ca8fc305363c7c3628f511f9a0c941048a98a9d310cc2508b7ca9cb0e1c5a1533797b21c443ad901b15f92d4680d8aea828b478c0a249af872e40920a2c1d929ca2d440a28569135d4c5e1c39116935f144c801885d232a044c433885b223e155c22286f522a21cec39c870d0e2217d4a74933700e60e541b5900310ba465442d89b1135e52349cc8a4d15760c3498b54e98dea0e643ca87910d3a1d6406589fd0eea0d9c32994e905360f1465c8e46828b400c42e91950a26044c8f488670e661bd4382873b028a1c440398c26a9cb2d44a7785690972400c42e886710b6447c2898557088a481c37a91510e761c44974836b0242539c0398b70a5d301cc5a651fda0524542803d2e90e05344e82691fc96a31ccc5a88d1320da43ac1e683e129a6400c42e886710b6447c42c91d3019a1ba428985570e661c0c974900722a21cec273923b09422f2a803d00720054ba639485a10b264ba2a69c36b02420e54a654d1396a253c437a87330e0a400c0a290070aae48bca724145a006216c88f88590aae0e643968d131fd21e443ca87590d3a1dd406586631cbe09d40a2829b29a6212c7cf843304b62cb2a78c6f52006401c8ed900310ba219c42d860f10b2474c066851305521cec273923b0942312a98bc121028602cc057904d29e21c348469317060953c6801885d10ce144c39d500790ba219c289930a96a353bc87583e107a641b42b486e90aae144c2bc885b223e20ac42c80cd0e661c0c95e86df22a22d441b5900696a3155c289857910ba219c42c91d3019a1cec27384a124762d42803c12102860d340528373029214c480354ef8dea1ccc38293cf1fa153b61cc83c6a9d719a42d254e9a7be1b52a73c571072e1da481284910aa21a5434e8442a9c3445ca70814ca9cb2f4c4578b3ca9c7)) (q (ReplayFast.packedGroup 6 0x113422987750e7e1c4c38780a90eba17e496d52e3a39a0ac40b292e302ca4734ab6c7330e0a1bd48ed956786323f42971c1210a36111491e80f3021e1e9c452956725c655caab3c51b021e1ee48e980cd00e61bd495692572ace476c5b355678946476c5b0523d8aca55b28e6c2b102ca47a4090851b088a157c37a9567247a2f9460380730e22473291ec565088a48f45f58711141203ccab6d56b028548f628d807302261efc3d386330f6a229439d84e70e221044225923d01b5559e37a81210a361594ab38113275a01cc079814317ca55ae28e939f2a75559e3dc87bb019a447c3ba85330eb6051c91ec0bd162547660558e0c8563059415886af06da111433c809d0cbe115605581371c190ac60b2836d013a04842b2856d247a11543b484ab2ace157c37a82b1097222cc2a8882d0862537a22ac36d024204cc37a873323d2027428d80ab08aa1c44ab644558aca15b4603855f0cc60ac425c945d20da22cc1e983e1105a115495e91d8a47b0594ab5851b06da0274ab78715247a55ce8ed8b5caad705941b6809d2ad61c44ab7c6f52add55c6099906aaadf146cab6c73b2732226aab5c51b17d648f637a8073273248f29c1c711295d49963429383107620dc3e788bf028e14cc9325569a3d22fe2ab2c80b0761480628d871107064802873c0af209920ce32d883282cb05948739564a94f0d8ca535565a69a1f148f48afaa1cf059487384ab06c6520414994a7a966529a873c1650f8a439ca40934d23be2bd2a40c7c5269a2bfa873c1650f8a128c9a68af5269a1f1403990e70f7203348e992ad15f147c61bf8afe904b47c441287bea5972f945b28c02a47b1eec08948e9851a038a456d1570f1d207e396878e89c710cc05f94b7028e138c330c81f0f8d195e1c38b1282cb05942af851b23d22e7c8e588ad115622cc27290df2596044c219807317f2127c5f241658abe146c47481650cb6195c33089851746262437a91cb2aca22b28efd1df16ca27a61e986e928fd059647486f502ca2e8c5b28b991066127c5ce48338abe146c05f883309ce27a439d8533247a2262419c0bf0866157ca5b847f0a6652044194b658a3601cc2fe811321c21ce20b2c5650e661474a3e84b90abe146c2b6811b02ca472c45688ab11661c3427280cd2596437c0a484310866043c089838701e651748c585cb257a1c0c2a885a12ad20f8c24f902d16ca2d82ab4c073160923a628d84ab094655a45cc88e9173955a62af851b239622b445588b309ca4b2c86f8433022601cc5f15567a3d2300aab2c8b311621c4c38790df10ce1614089948d0e7e21c40398608937b03f44de555d83f23bea9ecc0fd27b1553e3ad875f174d411e82389faa97714f4aae51e18de61de287dc3ad21ea42d6404853323112e86475938296cb041c85a4aa586f6558455283ac961b2e845864aa58e2a2d9416982c7154a4eb25b2c715201a553c5044b0d961a558c1bf837b15d52c3628d825516ca1c542af86f50e76226444d80cd0fee447c586838d05c628248f082c521f54d3614094ba97434d345028ba123b6558c1bf8b42aac7157ca61534da69a2e82a51c0cd2282528a9a6c51b04aa558c9a691db1819558e12a91db181a0e4c58655618e2a146c403880b0fee219c8ca82e3201a0b3408754c181865302995c6ab2a66047c2a84ba184aa4cac12a8ba0aabf163c2d087029f773c2c75582c91f7555762a7814297432e841bf837715f92e86aae8ba0a657157c995555d870e2c32995c6f529862e8488b932b22a1556e0209500a58f161c9635559a09a42d2689cd1308853a367468ee91f420b2474b55578b1a167c381552b8b0e54aaa3dc59f0b360f44a3d4ed18b2a0f3c2cd83d11da13ede1628fb6aaab02440629553800a02daa7cd4f9172155461138678aa9f0b14857554d846a3b8aaa5c05701894a7e024929eaa931b0c3c75547808a428aaa2d31107220b8aaa1c5890b161dbaaa0c0eb057d54fe9b0907d28fd54f60c4818b00ca17baa9dc51d23161c2ca2e5539831a019418255378846425c1f555358cbe0a340558ddeaa6702840fa50b587fa42d2a87c20d1e0d53de0ae8161048153be1618eee88af0e4c1c88aea8567058c159818688a311442948456a74b4e941c5838517214e965ec839116a948861628fa6a38b02f41428e3484ab1bd412a484d909a171c2a8876d0ce5280e21092208fe7034c0a3425582a209549d287f30cb603cc2af8733238a54cc3af875b140653dc9e791db29dd53dea878fd0a38b0954a878b5329ed280e28d8bcd145e471450192faaa674f643ba8a551162219c97d552f82421da41a7425582a209524f6c0bd050a037a426c5c70c8619ca12ad3a501fe040426087f30cb61abc2af84450e6654cc426831b026627b409083952a5e3ff47f483c51f3e42948cd82e91e6209547cf8f0b032a2862a97c6af0e661d5ca8a950129963fb47ee8f070b7e3fd42fe85ff2a5d27b6357873313da1abc7fe94e7057e42948cd49edaa2a54044418fdd1f720b0c783484d81fe03cc399830d109a27b41b581212a6a0e5c9a48a08aa6b4a0ca9a8ffd0cf2539c11682bd233554d6a8a90c91fba3ee41a682c3257a173478349ed93da2d52a99c733088a1fcc35795318cb63f34a8a8fd0aa5f00d42dd83d910361f5c1b38168aa5b1914339552b8b22) (q (ReplayFast.packedGroup 6 0x216406685130e7a043c0798aaca7034e8426b80f327011cf6289857b10ba4d1439e52a9ab0e2de290dc3d3154d468e595931717812dfe51a9317143d2ab69d08bb5262e2c7a4a7c373019a253a4fec56b0a9a04a423c494fa94653824a6c50100d1196640b887280db1bd403685130ed20e5ca29885d10ce1cec386879080db4ddc2b989fd00da0e9c556406d8a26514c42e9195074e15cc03680bd0dea2bdcac380d1022501b6289945310ba465442d911f10b203342ac81470a66046408b86f50eea196c32a8659129e2534087811321ee03e403692a8955b05145de49fd96fe4ddc4fe4a0780e6468a4feca070932144c2bd885d232a27f405e8af5152301cc55649fd8ab2144c2bd885d10ce216c88f8859019a051c08a85330dea27f43ba83550cba486c54893e901e624f2adccaf525da2d32adbc36f27d2416e0799204940f144c2bd88650f6e2174433885b223e21648e980cd0ab2416c5038bab15f2533e05e931ea0b7144c2bd88650f6e2174433885b223e21648e980cd088a1564503895512a62be4a678285017a037c0708147004a01b42998119022e1dd43cc865d20b5533e37486f309ae2f0a503c0bf24764bdc0a384e70a661bd450354418ad602d4338824b0b9e11e2503ca070e6d48761c3918096ff2dfc9bb855909322a8c5d84b7f8a2615ec42c91d3019a2dfc3968399243a2f1c97b867f0f294876289857b10b2033408d9117028e0e1ca204b7f90ba219c42c80cd16fe2d5c90e9259179e43a45d84b7f82364a749778b7ea7834f04a678b56a783445c94e838715d94036806814d017a2b7a23fc7cb019a20dc42c93c108fd56d660f93a1189556ae2a7854b2b56050a894c5a5206a44a2ad9c72d07321e52ad8c11b028d4f0e3e580cd106e21649e145758bfa15d2ad7c68d161d520ea418790ab5b046c4a2533d82424cf2ad5c4792627011c9894183830601a2ad4c28b075d20fe37b883eab4f20143f0541986ee5062ad2c4d90e1645daad1c255149d5686022816eaaeb0decaba54c587065312acfc37707062ed2acec6e90bf1566e0cd9416ab331cb41f1559782c605841a45595808a5402ac9c277076545ae1bf916aab2301840c7558f8b8e17148b7558d90761f3c0a3558b97d60e4c58255898b2219d2ac3c5590a26051432d85770562216a181c3670cba0c0aac2c6531e2a082c10b8f34ab070e1c5925581a042051aaacc3672ab155fe1af877a937b15744de50d180c643428c0c559230148162ac9204a3f347e4196557d870e2c1a207c6f3081d2a9e2af8aa6aaf70dec8dc5579a0aa03828aec55d0de64572abbc28101c155d61bf8adea68b03cc9a255238cb6548aab9c293075d55be0f48350a563046c958556d86ca0a241d75569a37e0ecaab1c0930885556632e8776a313462440454db80c203128a5d14b0291530e2899452a96b180c39c430386061ddaa53c1210aa10f8e1f195592951514e2ac8578a6df20143ec52e3a2362cda87bc51321ed282e50588a4a5b7474c97b52cd86c6530c965c52d21e93316273923a8a5f157c3bd852f0899311e6048c468ab70e44662440f8ab60f542fe840ea573473c2a85265967e1a74597523d9bca35940688e38908702fc2198842a3d708ac42551e983ee49b28efc36d0285145e396839b2575103e28b840e9d4717c41a74b0d8abe0d949b7489b9f663a8c1648efe84ab09540548b0c905f20444174843a96a0532207c4c51086183c319889b081d473e3b48491069e462e3278442a30f0a4c1d94d13a06a1542604c55f02361d7c271483386c61dda16bc0bf01bd059621992cc81530b5c05481650e66476c18c88330526529a419d34d10662a945764833a69a128c0658e47017e2a94573473f85d614122fcc51d23150b5e0548a050152059441982d7269a17e216bc73302421114604873f01e61bd416b4c098e6612e409085650ada04cc836945d2a3a0f8495e87030aa21b7c222849f088602841a983732ac50d86145836107652d8640594b0955301cc58f483382ca02a44198aa9269a28142fc4aa98dea1114090923d01e60b5e9d687bb223e1fd416b4a3186ca28c216bc55f06c61de4ab182d70eb20dcc8c34833815205941aa836d27064d3453c80ab0cc60a2495c45f9a3d22cf2158c82b223e2aa2054c0a902ca55b42fc40a982ca0ac405485230bf212ac2228d1318121594291849f16c247ac3e492ed10662c225b0c83316c130262b28b6723d61f246044d138aca04843b4856d09721544396839b093e1e5c248834f0c96110a4b7c7b101c120e614288388bf3344c2fc896f015139361e9845092df127cab48e4d12dd344e05485f90562344c0b251cd871a2c4a689c51b088a1ccc24f91cd021e03cc39fc73f1a25473628d87a7114a536c4b74e4d817e49924b7cbff10671bd441945f992de47a460387110bf125be05482b102ca1ccc4b78e4d1a2603cc8e74d138242517483683e1257a1c0c36f945292df1bd439984450e7e03cc5048711095630424b5c1e9048d1cfe291947d07c612e409085650ada050ca2e906d07c2547495e8703267a024c2a886db1a2517e63ad901b161502a697186af02ca47343b482b1024202a437a91e9259502a62b2856d097215442188445247a03cc260851b23be043c4b7896b0f761e9c2af86f50cb620ac88f88a51412) (ReplayFast.packedGroup 6 0x2ecab02cb5920122f7ab01c3832c031a14a5055f9817e02f4599551b8bda4332475c0bf2bf215ec296852909be052c475951aabff14b404b558d817e563424055fd86f60dfc57752c385264b0aafdc66f08f12a3654692ed14f157e604b95d910b157de090836d27d157d61bd837f15e147369fb91cd16d54f0e2b5814308d21362904c51507261a3406193c288ff02fc288809707e6216423f91d324115216a428dacabe70ad495053358c461d5216bc2d70ae6054c1cb91db24521c9c99a42d78ae60b5caf8c3a702a55286066914129421e1aaf7c5cd0e1144963ad8363224957b612390a50481577e1b395deabd703348af55e987a62402af3c2171b5156d63918754a9c71becaac517fa2fe4bb2a6ac0bf0196393a8cfc0eb2a4d465e0398a44a0b7170c2384b87a32e04325c1c5c50e110b5e28a905b05ad2a0e0688e00949b01cc52642d78ae6054c1b5851528a6216c30782a910ca1edc88f855905ae04842b58a8b02864fa40528b8304ea0d9c5418b8729c62cf25c3c51528a6216c88f885922821564804875b170e1dec1ca830f0cba53547de4b838ad604842b9815306d6050c54593a1170611a4a334b838a2a514c42c80cd23f62e0a5c0c3d1079a11e2159c2b505652a0e62d8c5f0cba136e3ad877a85af15cc0a9836b0a2a0484a29885910b6033430782a909b60e545c0830f0e4a0f1c24e827705ae2a0c29086d30ea92a0e596915f18950b5e28a945310ca1edc2b58a83014a0b5a5c0c51528a621648e980cd15162e0495684a717072c748af8c3097031274599915f18a5136e28a857302a60dac090856b09b62a0e82d814289b70dac05a80a50a2a514c42d860f055221943db885d232a447c42c91410ab22a2c541849d09b52a0e8e980cd08f64bdc06580bf05ae57649568e4f04ba0d9c2538a6a949701cc52544db826202d426d919f022601ccada44db97062dec5c08a8309b60d9c37490eeabcb12fc25e82bcab530d94ad455e3a07a136a5c3cae921b22e1aaf0c72110ae1d343118314ab93030cae45243a7ea23040619242a31b1ee48ca80cd10ba463299ac36b072e4cd4090856b2bc236b40a153c3a7860532af0c39706d615ac05a92baa013145480455df8cba1dea26dc52109b5481628a9204abbb02fc42c80cd25be14b40a355db87264fd2934c0cd2bb249a457355d9819a575e05f814cabab4bb45a455d3a69a2caaae8c37f06ee2bdaae7d3171219573602091eaab9703446be55c986fe0532ae3d4bb2a9157161c38b4aa5771da40908571069e411c2f884f72575456e2ab915aab870dfc14080bd1c6957061c99238a87f02f4a1f521b8dd2486aadfc43b014556f62b580b50ce211e41ef84b2ab770a4c1408afe8f4b12ec3d25587840e3d0aabfd34d163d55d607991deaa6302f458254a38bd61a9a9dfc479086e12ca954c55921dd3a8e0908137016a3a8a917c1210285477e09091dea2670d7c32e875f0ab24036a2990290ef533b62aa84c499d70ddcaba4b7f854a3e7a550c75f0cba55fa545c06d14b715cc0a9406d80da281e388851328a6217443391ac929f15bc8994145819a14cc0a3406d940e15cc1d3806d0d5e05144a78a5b23c62de252dd1e31515253e5038573074e01b435781450a261ccc4a7922f0dea1564a2991fb240a30ec42d8c1b01e6447c28f906d22a2534c5e0876b0dbe04841b583950699253e289945310ba46544a783c1078604dc0898f7f01ae37d24a7c513140e514c42e9195291a01b44a7812114b62a8407993e9274247ec5268abb163e0a74186836704f63dda550c5132409296e0368a07129e0484289945310ba4654a46856b074e1ccc38286f5021e296c079829d061a050c9f480b104ea33ac6768fc11efa27ec0fd8f4e94b748bc52d494f8a26514c42e9195291a2164066894f15422dfa5b8d2ed16b52a2e28991fb094e2dc2503ca0700da144c3998a8b02420dac3b48397299a26bc99a834f09e21c9c34a82bd2552005ca6e829b03e12a2e289806d0ae60e9c3578145140e4ddca29885d10ce2164066900d06e62a2c97ed1e3169d403637a900c951701b450393770a26514c42c80cd10ba4654a4691d7053a2a2c1e0836f23c62b7c53d827b1efd2a2e2ac85130e662a2c9e791e3127a47ec9df8b4ca5534f3c90280f329a54a6e14d94dca3af28849768a12940f01b428991db0e5a0e643ca867f0d3a032c9bb8a07017a514c42c885d019a474c8ca92f7291a28b41868e46940f144c57c855928a602fc37a885921ee4f0c8e98cc480db15cc1d38a07028a01b4289855928a6216c88f929b0e221bd48eb90eea537144c2ac8c43245e24f48fd8c5d01e64e846174b8b87fe17ca556c0bf2535281e03683a70a2615cc2ac945310b2216c42e91410c1e447c4338823155a478c37a82a922a224f497e8a0717162d6c0798b710ad204841b58143274202949544aad8ab201b4399857325be144ca2988650f6e2174411886710b6447c307885922820e9c37a82a922a224f497e8a0701e656f42b48aad02420dac1ca8143014a27b4ac394a32b76306a556c5590a26514c42e886710b2450442d911f25fa4b7c3998a35155a0c34a988bc0ab7b1c1452d830d1fa156ee090873320da43ac2e594caa9470dac090856901e6050c9d08b1f0e221cec374846909b92ab6802885d232a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5ab0dc3fb085d586600d800d016d585e00c800b016d58562e5928aac23149c29284b48e8316fc3a08702ac1f10f424b560b851e0a4458756098d6a1adc7fd560784aa30daaffc95d1272403c4f355e78fbe428c2e1842ea14b4294123816e9e573e3c795819d033606547f18d7d2b563bfaaf1c6df057557762d6886d07ae205c3ee55bd839201f2955c5bb102e4aaaa77c4b502a22f9aa67c09b03e94f9e9f394ce9f831da42b892b89f4b3e94a778fc0ab731bcc900531587321cb42909314ab6f1c24a338702a93708a419b9299057e005ca4d55ab807605d2a9cc1a327fd54ce029825702fd39a673482cd1ddd4f9ea9993e7041a083c6fd53e7aa66377c10c93e6aa67086c10e82111bad533ea6795331b46087c9f35533842a579aa67ced31b5e084c77a52cf8bde4b3a172c71d05c94f3e32681eea783033497753bf897212f438447978e5a1e5a97bd1db0e5a07d4326878ea0e7442c42c95ff20e54bce3b4878ea5b71d1c2df92c70c5d4aae07e83d8a54b0f243ee88170f36029c1eb52998012001c19b822903e6166415f5269804a16a42259241881a0f5a91dc33d0d55489e11692309d2f3a5c74d82d11cd123861b18383075923763ad88dd11c2054404e836307060eb489390f5100e202440584e10e2e1c6c296811702320334a50911f232a044c0a690ef0ef6043c013804f0df2489a865c645219547ee18085930e5254e28b2c121016202d499f51158c36184c8bd510ba3a6033497b5073812e14a4ac65011817e03348e995d906e61e5433f9298923351dc59948eb870e2c42474c37f16011cc6aec885911d515ee009801901890f7e39884990a2a23a41ef837320e50f7e28a857b15521cc41ef87210ae6054c3ca86a10f2223a424e8437074e14542b5885910b62174066911f232a4c5c94e891922164044828911506de459288ac56b20a2216c88f83a7222a459613a8aa18ab22a8288ac56b016a510433883c508f256ac2e0874ea0a31bfc82850118a9e14542ac8aa122f6238c1b79010a217058c0af8903061e0c02808c91311c601cc80893e892331c843ca86a10f22153c2b8856b163624944918073021a03ccaf1921f167123a62b9815315521cc424e851505ae15ac48c837307320edc2ac857710b2217443280cd232a1edc0a495b92782045403994cf021a03cc0a193e9014a23a453449198ae6054c55483df0e62127439087910f2a1d943b386a10ab22462828c52120a141ce88991169f574f3c18c4ced8a1233b2573c7292549131e28584c68c9f193ca9947c18a361f02557c56f155d2a8e2038faa952b143c885467d82b219f24a4c55f2229246604b88650f6e0b5c2b5857312322a544a485a5154616f495085c1277e04dc05a82a3078d2a8e43287b710b6183c2b587550e9e14842e285cb2c224efc03980a5026e038c13b83c69293257c4a494cf120d2a561898aa325be28a248cc9611296533c4844731a2ca246455483df0e4215cc0a982d715ce1c843988559012e216442f888f152a0dcc1cc926925da2be254acbc70e4214543ca87910cfe153c3bf95b715292b9e08d9317253a445c0a38373017e1e543c8876715ce1a9c18785e10bda41cc3aa49198a2a444c2b9815315520f7c253872105ae47ec08d9317253a445c0a38373017e1e4458b8ae7123224743b28073061e1864955921f0a422cb28fdc5150e6247ec5d54731817e051c0a6852d06e6025c3ca88590cfe4b6a1efd23b09320f7c5458730a4770f7c554857302a62a2c398849d22ca10dc08d8515262e4a7488b814706e602e458e8073252219fc5a28aef0ab21cb43c8854f012e217442f9195111e0434079877f14ee0dbc9f4473182364594afc814687bf145455482d7151615649798499248225944b185150ae215ac2b98bc9017e051c0a68577022a0dcc42c886523a61edc91d92f707e219fc3c987950a8e152c3b2876709e2140c396872b0e620f7c96f8a330c3e129c2178bdb2b7a01ac54e828d01c14bce2b9815305ae15ac5458bb32c0e025c23f885910ba21945e480cd232a1edcb0480f3093a2f6caee92f301c20dbc1468a9ca5234a443ca55dd817a2c02974c75f0ef9429e27387889553429c55494310236401442c80cd028e02fc24c931716694b5e37491fd8ab247f4a294aa9a14e50c428a857b10b2033496b93171551429eb07960b05ae429c974900510b6183caee82a917a5577642e919510b2474c06685150a4e0b5c24c83dd27422f2c079923b2bba04341f88a3500d6189c21756138dbe1c22974c2d7093214542bd8859019a474caf58aff155a2be2853c51505ae4014974885b0c1e584403990a6a5d30b5cb0592e924b22ed2974c2d7200a216493580cd0ae6054c8af92e90e4a0c3c28a885d232a208c29082d70ad61d542fa8af500e6105408683d301e6519a8dac5590a2a21748ca885b223e1dd48da877aa5d3145442e919525d2044ab07d60f22c549be277926eac230aa45d6560f894e583c802849d019a4a3442e9195023614540a380bf235e307ab07c2d72c22583c9f55611819a2ed48af8af4ac1f21748ca85152c1e46bc5da560f90ba4654066915f235e2bd2b06c52d21dd4a3608d80cd2519582e16b8a8b0ab247b68f680cd2c164c5c89f8b48ac172f7caf58b00ac13581c28a810cab6302fcad8560780e6) (ReplayFast.packedGroup 6 0x7e46e256df9b4e37041028df0adbb0dac1a44b1397fe1a2458956db86ee2f72b6cc233212953ae33694eaadaf14943a656138b9a584ab6ac2211d695b4e0e19500a6d718e49b556d181a6393ab67c2372c815b361ae937aad9754043a656c99baa369c0fc8dc0aaa70244aa9939aad8f01c40398a14ad8b45b4802533fa67e07c42cc82bcad873ca4a238fdead831a1488854c7a98e1aea5c6c0730a322e340895311a4d64c42b5fd34d0861424e849909700f95af68d388a32d77437c54856b980e6131a936c55108ba49b2b5bc72506224cd2b5ac7250c460c443aa56b382a20272988c7b915210b9698882e4a21b0df4935910ca66b149499a56b1a51a0eaab57c52120d55ab61c196aba52a575ab54c2810861503e2ea940eacb743c43c3447788ee500a41ac51910694c7e1f9965a829f02f498f814ea59f4ecc9af525f8a3201cc92f509da13a4b3ab53c42b09690d2e1a58352a86b06eca1a44c98aba1322308c7230c221d52b52c2bf06095a8e01c949ea63f415498f53938aae4e4a442c02b11095a8600a801f02125262b4fc5210ea946fe8df8a90ab031c8429391150ea9132628584c8a6331c8477293190f2146f62b894472a7a151c95351598072040a263c0fd098d22e6156811b06ba46f23fec8b90ffa457a5abc07108c7046cac0437586ea456219ac50f16ad0cce199833508c55a762348a02a0af176482b569b8baa182443887db04ca21b2a04c5d9033e415e304940920ad5a660ac808f009e1e62a05c8530d25197e0cf85d9081a00ac2d995dd10da197ca05569780825a560fb816ead2707dc81853b58ace4ed2b48c5c326195a3e0fb803b02dd5a360fb8ee2ad17016403e5123836a448ab44c04307d641b484f52aba55621ca75ac03b1d695a1e01e92d08a0314043a656858e9a1c9438f82bcad0716643845681aa3a19eab3fc1bd0e9d53fe2e4847129fd59f62cc867aacf711c49af87092b6e13349d95679880e01fab3bc6e5057d209628d85fd00e62094548567583920212b39c50f137946fe8df83a896af0ddc08d8b56a9430e0ca5052958f9e230c3e58837017e4a520a5c14b20324692b38c5270e4a0c4497a566f8b760f6496ed2dd02d159b62708112acd70184064530980de4c229dac049276959a608d83592295599eaf587b1264959961f98482a9bf10cca6f51c38e42470ab31c281075d59863909228a4c70d1493155658e9a1d449508314a6ff46fc0855291a6fe4a420a5c0bd0726052a5cac5e30c592e4e1b9922896cf52149f44b5781fa459a576cb5716ce4d3457646498c92110a5c6d1952ac92dd608d918096af2dd45ca8151171a1454a298859019a59845c9910716ae4c5c576566182a22a2c5c64b7582a22e341ef8b7520062164af58aecacbf17043a6565d8b0e1784384874ca483123c354430182c6057c18048858b5a4902000c5db0c76099400045838fb61f8c82b85831109596e1c18842acb3361c7fb840d1fdd595e5458254acab16f433956539fbe3d741328f28aca357946d686e50aa1593e31c8faea2c312f415f48a191424582b26cc0f050a2c42b25c281168952e65f98255181d0a1ea5c809d050e0a3451f56498df630e29aec6f526b941a683480acac8f558c2a8564584163ae2ac4c5872b11491e9a59246a9471bd437d8c04a6bb1bec4ed4cb98dea1bec62d4a7395e60e145704a6f8a0a191ca514a6b8c8e121c2214431886229ca46ec1210686411a218c56d14d629dc0a8809d0aca237453391252236448453c8a7114d21c843b484b902421544557843114de32e493c48dd82a2027446e8a7923b61f145344a758a32043a535c15114d602a42548a6c94d729ac0548a6c94d7027453a8733094a29ac2fe82a500e60a4c7bf8f971aca073c3184ef5a3b64f3c78f878e9d9b3b349b6935d1e6d3b367668ef503fe3afaa92c35d1f85545e1ae88c69d2f54947fc489d9d2e2274a8b564385a23b6a7d0c2c71f493ba677482cb1f4159060e09078ac7f008409182d8a3ff0fcc05f91feaa071b1ca8141818052060423b8d4a82e306f40b8563d84663b8ab1dc0390392527a18bc3172a7958e619b82beac6f16d410e93feac6b096434956338d0a1d6c91a88892223474c8a0911109ce1e0ab18c30f0e4a0c12b17c6630cb62b32b16c51523a958ae81493ba86571d8c08d838b065507763af835f03b945563ad9154a29b156428a914d0af158a69f6867680cf019c0c6562783760202a81c6190eca4a9a8e8c4e123a1509e7ee8efb040a3d72074c0e902054c0e2b090972a75465e2de874ea15b0f249814fafa15a2212772c7210f293b76a8184dd22ee11d428f928a9d3f179c84c4e9380e2465a216c639284d063e27982f5031d0c5e17a831682e308cc0b841e78c72079a20ec42d0839063e44b818f00ca1412739c497095d39ae7358faf1d1e0b441618e929cd739ac7398ef9059a3b72739c2c505a63b92735ce671cd60b1c7394e8f9f5e3a3c1658e9e9f5f0b5416782c91f5d4f76007800700f94f469e893dd043e08246d056258d6650f2b11c2f71975109e3a584270c6144263f087eb000305fc00081e4898f44242635621870657ac140910caa8b1c74aa2561f9d3a0b247d34ee7832e068478d4e95ac3e3a5473a82c51dcd3a5616782c31d29587e77d8ea105923ec2b0ecd7b081a)) (q (ReplayFast.packedGroup 6 0x30c03b84928e631c9405f829320221ec4070807100e62344b38894a871f064423f80cf118e166c00d858d002a1cc4357838f018e02fc46b89c50ce6196c72d48d7801a005425289b100fe271a398d1db13ea12ac54789b083231d6c1c1847f118e02fc921814d0f9e230c91b878709ce210c46b84a91229033e23f81dd118e003400f801b002a033c496819112760e3cb568942871f0b042cd85950e421a9c9794191832226f44a14191895224cc255931f1261033e1bd88c7019e0644495913b118243e4aeb419183ba24244de847e819f00542ca81910036033c1bd83a7058211fc292856d118e166c061838f073a07d47158e2f04ca394435687212d410e3e46380c306f60e9c23f89bd002a16540c8801b019e11fc463859b0d5a0e8c1c78e511c56355c12c826502f625e44fa8e351c5e236c14c903a88ff11fc16081dd118e257439889ef1242030c3b48721096e26dc21992788e63394c23f8731130607744ae875b118e458c1b98395124224e4061871d248a1e228b1c47f1ca61e04463859b0036165400a80c7017e248435683931ca1394e23f88c70d1a2482398c47f0582231c1c183cd06c61cc44eb856928ce03cc47094af1557202c2708aaa8e631d6c2ae86fb229222ac8a093f5124111fe1ef82c103ba231c729847f0cfe41ca23fd2090ab2458c92e892b25d61cc41c68943265a11fc4d852eb93260dfc398525d8e424bca8b1c9690e4240448b15209817e1d6c398900524a648241c1885923a649740b2890d120a4cb4489525da4122452729c573096127e62d6924a9283149c21748d991121dfa46bc68d0d0a2492469c56728cd12de3b4857107a212ec09092ea85830b040a882c103ba259477789db12f21d644d9898e871f1a341c78e508583231c0ee896513ce41cc16081210ae21da43d28553012e216488595d90cfe145c4a0838d124d0b064fc868d124d07760ee82c1096e279c08d9181070e249a301c6f313ad077646b81511516046c301925d02921f1c4008255136e34ac47d81dd1241180e08d84b70c06278c8c083871249180e54584b711ae0b04463801b002a48644f786030bea350405f95b1018e1f2c3da88d3201e24e2469c3cd0b3e0f3c2c6839911a601ac217851f12421c041c386f51ca5234e99289208c0712dc30193171241180e3e488670dea1ce22ffc5ff0bfa180c46c45ff934e17fc46952f58de6276292ec3871241487614983b0a3ff22ac0669118a3ef09544db51ef9e0e38341018f6a91af1f1446b50a79eba3e240ff8fdc96af146c5ab4e698de625fa69ad45d26c251fa46bc2c1118e235c4c58d35131e1d7c777897f1cd217f44b884a512ea196c9ec4e69931e3bbc4bf86f30aba1d7c1ae851b0ef239a445584e724b93bbe28e947c9cd31de488f91ee9a6b235c4c588c71a6a1a244864d35918e41cc4c14d2b8ad60f341e880b52bf5235e695898311ae12a44ba48d7918e12ac4b883f3023652da160c7c511ae0b04695c559115e2432160c321096e39a446b8eef214e0b04006801500fe1654695819128ca12ca695c3130e42167c00f83992d490b0639085712932003400a807f118e167c00f801b0b1a48740648d2b061e1d2416091f7214603046928d29059634d2695d1f7018234aa8fbd2d91195429e7778e690e4216542c684f3214e47dc3aa91ff0d8e18b290ec07300e2234a8ffce690e42429c8fb84f30eaa166c2ca86230d4d47de00a801f061e0422777ce690e4215c429394991dde429e00f80152b660422777ce690e4215c429394991dde4ec2815c5272055235e73484b70f8a231c46b8982a0570c4c97a4eef8a4e0f3400683cf228e1884189968b085d235e3908571001a165400a811b017e051c3e491951dde19fcad987952d420dcc2838527124206448f2807f1342053c46b946513c53bbe08d80bf028e1f2c44788371dde0c3cb3289a10a4e4cb4b38875513c6235c2fa91f69ddf046c49c96a1070a149c8ff89a09d3714248154483817e1d8c2414e69918e12dc7349431096e1d8c463838b24862482734c9ef0ab2025c42c80cd2b61371674d93c9059639a26d5d47527a1274e6e28ecf1d8207f46d549cf9f4a590c774413f825a04fa4e4cedb1ede07e47a244b78f8a231c4e48151023610cc25b87c72b9d12de2af875f079a447c25b897f28fe1ba48a849c98f8a231c006801b002a02fc06389cf02a2129403f89c8939f05444ba49c992e2271e0398d3689071f3c46187cb106e1a141c590a7090524760688d7a918f231c48e89d2937b1da44bcc56d0aca23ce09087a4918f23cc4e3875b118e25e44d9c50f06c626f2479c75b1392231c4bc83cd0ac251fc37483631dde1de43bb855f0ca626cc5c080b5095223ccaac89ce9ddf231c4bc895792ae22d24e4c91d13a6231c4bc89c90a2a514c43289579022238248eceef12ae1da42b881210f4a15a448e4eef918e1f144bc49d18eb6405a463c1511392231c03689d09d374f2474d82c91ddd24d60e395aa918f231c48ed11b138d231e463895702a2272488389d30ab2025c42c80cd22be2472463c1511392231ca1889d2918f007c2cf8321057e0d7490e85212dc2231c49a56e18e42166c2ca830f073256cc1e387550d921a9a90ec15113920dac4ab811b243a24722a0c5470a8214126e2cdc5041e080c79c4dc59bb2) (q (ReplayFast.packedGroup 6 0x4ec2a887670eca15fc3c5849f018a123400c801b05f24a848098dc4867f0ef41d080cb0a7615142a6843f1f4203120f1c3bd054e07040e582a520ee032c19f81312206078c1ce8343049216f41d0839d024e04d40a98ccb0a8e207a1a1c127026a15bc04d81f50c9e19344a8855083c70cfc093813503c60ef415381cb054a41dc065856f086e0e8c7df816101360d0c19e81eb018a1e9402f83071d1e1ca27dfc3bd067e52f40658153024e04d409888c5077a0a9c0e082a5049216f4665c56f0936424221bc33f024e04c41de82a703820a94065839b0ed2332c12483511f7e10dc21e96549f7f049c09a856f2ca1332e04d80c5077a032c19f8135024e440c66585451f431e2c0a94e8f8382072c2df89cf9f42273a3c5c05f00c615fc3c54ccb8ade1da42a884f725e5331e35290cd21ad0cfe1de8cc70a8e332c1ce833f0741332e1de8cc709ee332c1d1910325e5332e66385470a920ef41528539028608941a882a7039612e40e08ccb0c3a4ca444e4ccb8972332a663c3bd02a615fc6634ccba08a2272663d4bd0aca25bc062805f00c6005400983bd054e070415280cb0ade14142f1901d0242477c112878b07460be481b85bf1cd51e2e244878a92df003c00c801b012241ba48ac547067f440c40f41e3867e0ef40f18321073a0a9c0e5907712a1078e90483bd054e07340c982a503ee41dc7df833f198e332c0f18c74867f3efc33f833f24120ef415381c1054a09242de80cb12de24542b790c12121245606583bd122925be1de854f0242422219fd24312de0ef415382a5019615bc04880c500260054031805f016a04a409c85510262491419f876b0eda4a8430f90131d1d499e2ed8180a48b0e741d0872d0f164d5c2bf84b49f7f0ef415381cb22063efa921c489019542261ce881f0741078e31d826503c64224a0b41e384ca078a904d2090136031402f8063077a032c2b7848902a615fc67b83410a0a407680e839ca4130ef4860c57d02a525be1de82a703823bea495c3bd02a5249e2b193f0924318ec1328920924b1c9439083a29243505c84481e4922b126c0a9434186860d02394c7292181244ea4b8dda921b5b244868ecb03fa3af2486c20f04063cd21f3c3e7258a597a482c2812bd602f44b748cb9196249c4928a8b1241232e465806d07a20f3c00d8015120a24ac34e80c5092d2416492892100da232c24e89150942244c28883d10b3e0f3c00d858d002a4eec42c9209121a03149358497120a1b1c392830f0eaa1d3c2908708a413249449088cb00da12844898511093a24549dd885900da0f441e7801b002a528406293eea353156428991a924cd38be251806c924b01b425188cb80da232c492849b12292496492865b0b1a166c22286731196003400a8e2f122601fc7dcc0731b0938be24f806c9213005400d80c51c5d23ce29988e38cb646d2465c8cb096a0f7c49048cb8b1a249403683d1079e006c00a80c5092e38bc24c891527e2196c036867f12421564904885f111e1dfc471885b223e1a747dc86bb04ee480414888cb12120da41cb857111e615a49eb490992421564484875f06ba1dea904c09712413ee62cf801f00361e343b48fe50d5624247b58329057e3ee2900d20113160a14486520185260a0449251cf881a0f628d6c091091e59aa8c5c6cb2709063e281818e94e733ac5395163805657728aaca8b0861236e01a88da992308a4648513b8abe537a855c09b2a9541462ab92de9f0300d4b374f618a3a4c0a77ac72d1de93b5610795389d37155c74d4951897e25424a3c01b128d19f6105867c87b716ec1ed433983fe0ce2768c22d2155394e39096d69ca306e4a2847418db61d02717ced100d938ae01d96d29c3708d4a364d57847e3d82050c0a123152b9e2b390509547126c03649c7850209ec04e49b18a124afa0c3c301030d267629d91ce9327192c995404b839e012a4bcc445154525a628d91ac9073030441c4491824a12424a8c4f91f01251e00c92fe8cfb18e433e49438aba4c8a49dc5612ad5156e1c1855a87b700d41ed49398b0e164c39186152d3e1c22499c2932af60ec429692b7101d24c63b58ae6925b15ac2b4909e91b716ec9c4816891af16d46a5433984a2023ca2440ef867203bc83348d19dda085c6d348c785be3b6a398c5892d05124e37a964888ff16d4a0143f39d5e3b541388e1a871f101c20241dd87024552067c393248501b61c781dd019e05441f984b700da27bc388875b203624821f9c0cf00da05448fb80ce871f033c39988c70b3e006c2c68015071e0fcc4c18eef0e0225fc37980c7017e397a1f9c38f03ba033c1f98255136e12dc50289ee87e70e3c067825503ba25e43b480cf0e663bbc1f980cf118e2a3c23f89c5094a26c223fc8b72b720a2447b43f386da0484006801f0dea040c9f49201138907760ee838f019e231c4ae825512a21294547894a871f2a2c06742c1897651ea0c8c6f31339033e23f80cf03220e3c16089bd13250e3e16083f3118e033c05f80150036031c23f83cd071e12a4255897128c2395a1f9c0cf08fe231c1e6801b002a517407980c7017e0e3c255883512e10e3e3c088c70b3616544c586a30d0a3972160c15108fd0646067847f03ba05444a340cf88fe0b040ee88c7019e06441c789690e62258425596b71296242446883f30a32) (ReplayFast.packedGroup 6 0xbfc84e513585ee0bd484e48bb8eb61c741c89135117622f488f87fb0eea4e343bd53638142154296ed2dd07b54cee234945ca5cb0af47354f83808205d27a6cd7b1df606947ec4ef99c023f741058f5c9ddb05740b18e6a9d0b3a147be82cd1edd3b5ea5b8f4d2dbe080c7764db19b623b5c106820f1bfd3b5e9f18f869b633be476b82131b613d6e7d38ef105963f426d2cda5278d3d666e18f892b0e379279ecf3d1bba081c7c14f5783fa084c7ab4dc39b863d741098dd09da73bc49728d749d9b53cc766955d1f113b3699d81fb1db13b0e7668f591da607ec10a8ec29da73b4c1048eb89eb33b349b6821b29393d3e0e2945883e702540f9450189de1402732c6d510fa07426e7c0072a01372e9b18dcb1bfe07f47ad4dcb842607ec6e74dc383fa273e0fd8e00925724ac6e18dcb03fa273a6e5cdc31eb2084c6e54dc3842a085c0ff8dc299a333447324f358b8617249db4e6f9cde3cd276dcf6f1db608447d14f359e6a3b2a6d1c5411b453d1601d944b26be1d3a744c1fd1d0939f673e8f4f059a3d126cdcd9b03fa082c7444d9b9b2a07fc6cd508583de07b42c49084a59f48c43c5481fa42a4a64840478b903e1e2a8b7d2cf22dd52fe0fc81ff1e0d51ce0fc820f1ba13af6aee8ed89b4752fc6d1821d2c89368e6d182051b7939bea398ebd03fe3bb2668d59b03fe39ba641d45719a2320a674d61f1de13346668821119d157ee7658e8505923dbaaeecf4304063792aebcdb31db207f47634ccf842e333aae7c8d11d95571610b8eeca53b3f4474e82d51de148562c4858b242a07ca8fcc11b23f24a72adcc5cd261956ae7bf8f5103f207fc0fe8ef11f9a4d446fa5471840a3a2279ad4711e69566e7408e7b0422398a7b8c2771ee208441078e0cab0b04841a7512da25a4012ab5d01922bd55a6af5868711121aea863c349218e0d3a528ca510cb6298a911ca1907262982082c105244550ce3908790a57f50cc95f8a10a26f152c3c6849699db156489b89488acf159c960473790ba219c42d860f0a2233b42068736aa732164801523fa47e400aa6fc76906a552fe2a08ed31e7e080c6ef50f1a1e248e2675c1f10fda07bc092855094e733ac539838d2b8952deb6f820b043a3af2a57c1ef092207c2a53cf7d1d960b2c7b7549989ee191c8c85497aad2044aa3dc057091e0322a1ec6b1287951d62d9802f07ad21a635888688193026c064546d87060dfc58f4c1f817e307aa32c48f095d51862d781a51a95514631d826503c9248604681970406248291dd3bf0e991b9e0b0923b0dcd50c62b3894ea843148428253f585e21412316c5c3038218b29f7c05f01894f662e4823d08e14d562879354820b1d943b4872d020a56cc2f6818d0022041cb5253d78bb23eba9e8c89d2a820cfa9cecfd51eba098479443299faa0ca47d851578eca1d9c8ab939c86530ca47ae53c9ac564dea975d59525d50c260c28308a763563c339430b8bde0c2a2e0c5210b814e261e7806d1f421a7424b45c18b821bfc3a653578e0a3f82814d0290ee917062e085bf22dd4cde1c3814ea65752fc3bd53298e421494a4385bf0ea94c8e51182ad145d4c0e28e93a6a5ff1bfc2fc52afa55e3ca2975c7df0b9a56da793c26304d63c9a8b0c4bf22c14b161c98387153d08be1178886a57f0e4450f524384b2490a95bccad1a0e130c67d50458d6618dc22586649e3f0674822433184520cc478f52858d864fc2922c1ad2871490e2ed817c8fd718ec90486b50baa1fac4028690a413094ca1051f5897a12e4af751638076070c03e50d79036220443b93f90c1143060e28174a08b1764a9950138b5e06642ec86089f7f101c0424fa58d8e4e127c2c2592b353cde20396749e2b10348b14707897a12e42df87470e0d37ee2a48539028536be31f86a69b43176ca0d95a70d25273e0fd8dfa925724ac4e78dbd0412375a4e7c21f04163cda495cddf1e7e081c7c2481fab0a3c540fe8f4c8f1756147bd45418a82083c10b81fd1d8515062a08daf03f2372a2a0c1ff042236821a1d5d317ed078e28791f48133161c2c486a480c7415499240618686032c2b783bd2206122403083a3073a1da497984f70e4e018c04c80c50aa2026c09d881e80c70ef40a983bd00c20e8c881839d25e613dc065857d02421e2a030c061018a024400c83bd019615bc244854122064224495857d09460a947d28fa1297a0db44e7906e80c31504065856f091224ac2be83bd03c6440c84484a3054a0a9c090855109ee13e47d2857f00c2015c1b689cf0286018c11a82e703a93e9625c94a692df12e499b454181960ef42a0896f054d15062a0815d03c6440c065848d250a3e841de8fbf07423e948bd4fbf8a8205740f19103019612349428fa1077a40d47d2c16d12de0a927d0c015003603122a0c0cb091a078c7d08fa51996075417e82ff0a813e961de857f02a53e86a5e83bd0196015c0a98ee9893e01fa747d2f30739332e17882f30a81273e1a194bd020525be251815292a301cc90f491582660cfa40fc2bd06a11e960ea82a680c70db4afb8121297a477c4b79513018a0d4403185408e534d3458e41e38da6078a21bc13111390cfe4e78ee91f49078e1de82a503c60db419f43438022005c062433f877a0e741d0891501960ef415381cb03c60cfc0a983a1073a07042b7812b0266)))) (q (q (ReplayFast.packedGroup 6 0x9341288253255d23a686e81f4888f43942a841d994e6582a0bec44702fa05441d388e9187a2f540ec8c610e422cfc1c391812dee40ac25a48e991d22eec12a865b17ae23ac7ee48e991d2095432d937b1fba22ac06688eb262e2d02475c72128be58449f648e991d21fce3f98b7291d30e64ac18fd48fe70e14b7a4661a3fe2522223c17d02a6111c33082550fe623a41bb91f091d340cc1d68807101657648ca8bc71522127c5d847f38cc2196c7ee87f311d60ddc47448eb8abe196c1499573216a452a330c661177a51dc5934661aba23f549e382931f12018472780bd15ed111e0a9844704aa19845d1811b0ebe157c2718bfb093e2f9c28c80732042535a330c66106e6196c7ee8a4f11d62e92527c5250e424fb49ba46618cb63f743308ba50fe71c8429294b68cc3542c9bd4447973655f408d8bf302a6111c5f0814f160d111e24f94d517d905f6330844702fa3e24a839543052605f47c495871fba541caa18a4f1c0233dc67c85651da60954aa7855f0ef622ac0669419174e046c3f954198ab60e2c5d280d30a4a1c940a393ed022a4242970c55f09b5331e042858181ae35ea0bed5871fba19e4a95823b2a3255447ae8e01011a3bec01681f707420a9c9708cc71faa064c16e8fdf04d218ec0f287e70faa1e746a585810b5e05f47ec81b51e5101deb75941900ee567aac3d5872a0e550eaa196db1821561e1d08fd50cb63b4e7698bf706ee2f02aa1c38307162e8aa83c3a11fa94b861d08a731fa93b4e1c1838b173519860a88447ab36111c32996fd1f1219847698a4f1c013b4e06980d71c9e35ec25a938508563f7c35a8fd8949f19e467b8cf9015e04e409490912a8616f42a88fd90d6a29ac7ef466198c630f45ea855f251a561a223d59b19ea3f74b788ed32dfa3e24b83813902525c2cb79929f1fae111c35b82910cb63f649708a4e888f318c61e8bd52a0e4b9c2af844702361982b79ccf719f2090ca37864f20013b4e2b48fdd2de233e4b7e8f892e0e04c4059970b0a4241acad286ff29ca3f54b7983a50e4a59c484990a32dee3b4c50c570bae1631045dd9219187d5c2e32d825518c15bf613b96fcae0f38041238f8901a6035c72790ab1af541fe83f9208ade35c1c569865b1579566e1d096f0a8e319343b74cd199a2566c0fc9470ae1307dc15257078cba198c61e5705ab1e5a0ab81c75b2ce55c060cd8eb6ab8b083cae2567d8b1659f2b7fc65d0cc62fca6d4cda9059637a2b7ed4e523015bee3318e0cadf344845ec56f7850a09fc52e56f59f865bce1dd8fd485b3048c010903505b1505605e9414a52b4a5497756f1a9ca3f52b77cc61050a2d02b76c28523015bae0398071146d56bead786870d0a2c22ad7d5af17f55a6e81a969aa6430da499054b58eb61d7c5ef48a1914252d2b74c29b078d4936060924cadcf24d46bd43098e5e0c22957cfdf255e393ab72c16d0495061e0f481eb030d569e24c8b18a4cb02f405f92649c6735740688e3284cb18ec02885db04ca05fcad38690ad63112c7ee560b873a3f52505c29305022d1a39dca0b0e7509f613e960aad3b5b943e5569ba6720d3a45cc38511710b961c882e4ac9b5774b2656358bb658d20c0c197030129ae2a28a6a933b15344ce543d8b5250f28e7c5ad239d063e27c818ea8c300a4a305475889651d276ac5af1da9251e0078946ad03010cb4e46998d321a5434e806d0b494a9601292a4a55702bc33c49b18aaa26c2018c031255559ee0cf969a91731d7c45c4a6b8a7629aa795c1931e5526762a2899c9f5b1734b3d4f1d8b8a5a02434c5d510d109c678e8e3b04e23eb2185d6b10e5e0c2ab72c83724995b8e0698d369a6b40c469a56e18e721adc3bb56df900e461ab6bcf8f01a63952b62d6c5101d4936219924c97730f3c1e88bb8ada7253c91556c986ee452a4f4c9e929492e561788b94ad6340d41a585a4924f1c8429293ed124d24ce1bd8932ad5b0a4c1408b38a12712e484956a58d3a4a9a555d12715560eb2b4fcbdd16061a245e5568b8972563c8485683a11e19d2b3ac32d04a61e1ab37c3832d6159ae1028e0cacc70e04b3156699252232c0105665972229840bd8b42acbf451456f53f7874e4fdab28c5eb2071019e28285ef00cd592e4049186ac934d0c28250b38ea242cc3aa556f820e4134091956ea82319c4a0855dd8526592a8f3d66523ce5772b22c2431f06091ab21c2432ab6091a9c4c3d12711587e2c9961eac5745ec95345e3a20a151c2f1561f8b321a9a995c2830cb64caaaeec07301c1561e45584daaad3196c45d555d850a55a2a79c721296f4fb4a2f54a18a9615341a652b18e9e1c7c384448389064ac2a41c5e10ea94f8e1e28fc2a2af455ca4151819f120ef47ea500d8ab21d7c1ae900ca2870d648a651138716460261dc6f5167530e68a19004986f170c2e6875297df31c47664bb9892e01b2591c4690495013e0278c3b27c630dc28a8b232226457a027d3e3186e013c5f794a11772441c61c538f82360e1c9c79316a9434f8c61b811b23020e1c591549d9f2610346b253e3809e05445f74c39951630e29e3c2932cd1013e9a68b22804f0e0c3ad88e10dde1be440388091016449c87a80cd2942447c8ca84e10e36045c08c814d09b6044c0878637009e009c912538d84960904ac7952ca6db02841a042ff85fa) (ReplayFast.packedGroup 6 0x8841128efb1c02050c2da847f0fae1f6440d88550da63f649348fd70eae3f843658fdf0baa1bd4303427d82623a8212ec25d05463e240a8828684bb1594090843d1f1209747ae8a0b04fa28140428d7b19ee33e48479655109a3f64b0e81a7142a0a14524427d84fa237424f80cb1c9e094421f48dd84fa021446e8d7a9417097421e8f89141628140428d7b198e069cb228fd8998f282c50280851af65b1c1428151147d282e13e8281087f0a4c50d427d874e09f212ec43d1f12159421f8a0504b923ae6638e0084bb23ac12e8fd4940b0544acd425d810a35ec06a96c71c9e0974a328fde91d733dc67c936d0682127c0428d7b01aa522a21fc43d1f1210fc04288eb1af63bec115899d81ae380221fc565024233dc67c849f26da3f5421f8383141523ae0428d7b0342237614994d8887b054415342ff84e605f417f843c8617024472742ff86160bfc50285650956048467b8cf911d623744fd8fd5012a40840a193e12a7e4d6a475c2ff140a3e24b5490a71b864d4476642ff85fe0c2e0a884a32af90bfe5028f890aca048467b8cf905fe3f547e188eb27ee5adc185866d29963f8414083830dea2d22185cfd51f1215941908cf719f23f742bf84a30196393c12d899d00da565c09081e9014215443b583471b4205ac0b6904d061536861258c3b82623a52475c4a3087d0bfe1d381f70956064c67b8cf911d619b43348c3b1eba36841d1857f09461b0c36682ff01963f7c7ec8f29281e393a6d0d3890ed24cf48ce95489877159467b8cf91b4123ae7c484ab064233dc67c8fdd239a091c121813120fa3a8449d8fd711d65adc3828fe109860a0461d48eb9eba0e9c7c488eb29ae26744929334a39b15946d0c4a326d928162b284ab0d5e0c8414c829d1b42344c04e91cd1eba28141058e4f2aaa38028e6c09d19ee33e44fd809501363804727821d239a54c26d0c2990aca12ac6d08d131faa04848f88f5d069e1da4a369021040a47328f8cfd519ee33e44fd8491012a51b47009021043a473677d907d296d40861bf84309b430a642b284ab0d5e0c8467b8cf900c223747278f5d140a344e3688fdc940b28141028efb037e07040d4907d1af63f64794961d0b525022502c08f032610c40f382630fce3ca43ea81b5035206cc7ec8efb1af616a4a01499d9eba07dc329886304861f9c0d581c503861e747948fd910da35ea2bdcf290c6e368221fc769257110f61398151133a3e240be8273087a127c0658e4f287e10fc8ed967126f6577221fc565093e032c727943f024233dc67c93f70ed2154405083512b0e4c8a21ec99d1f1248040be82730aca048467b8cf9095e4734502843f2b2e4084292872506221d443aa85bf0c2a40d42a8834d087a57ca21fd1db095e48042b2812119ee33e481085250e4a0c443a887550b7e185421f8e4f0af61224689443f8b7e048467b8cf9087e15441a0876d206a3d74352815f1e4e242a21fc12119f210f421f8a6b1fbe595412f8fdd0d662c3a502d1db1f12282c5028fc3062259328e6c4af133a3e240be82730aca048467b8cf92a0e47343b485512a1647c4810d4b9050a4082a83c4af02fa09cc2b2812119ee33e49fb87690aa2542ca6b91f18aca541a4cec27302a226740a882a503ee47c2a5bc1bf03821fca8f8c2dd296e3f0a4cec17d04e626748e691f12b37127cabec0cb287e393a8e6c3a3239a3f528f8c4af02fa09cc2b2812119ee33e43b4855123e2542e3b4957ca3e3541c8f8499d8aca048467b8cf927ee1da42a8950b093e26749b6835129ae561e95386271ca6192400b90c8aa17159467b8cf902424fdc3b48551095e542cabec4870f25542e25793f7074e159467b950aa7ef0e9c1d18fd527ee57d2a85d4d72a0f249455754d7874e47c289dc8bd10ce25a2417d4b1105e44eaa6ac407095952de0e481bd039606c46bd8efb1fb23ca42d785df8bb2060202ac5df00aa05fa9f1cf1f1e5146f62af8957804e255c8774457a802393a139c17d08ae054c9f1827323b60e547ea83c7061e293c1c993c684e74f8c8de8fd5078e52dc1898272a96f20041c693c7964a09545a04273a78e09cc72784a10195522e2448e4ea7c74f8c0a9545f8726293a4a4c48f1929115e0be815327c63e244a4845706263f0a22bd1071f1209cc72794bd293e35ec8de8fd5078e488c187819b288a3ca2139d107237a3f541e3830f08ae09cc13696c288af115c5a1541983ee02da9e3c0851af6291e0388a46a707522c79447f3ac3a3f620eccfd72d6238020bec17d0fe607629bdc2552706574a0ecc1d902a612ac25180cb1c9e4c8cb5b80851af602f4b635323817a02fcafc8255164147e60698e009f63568c52f4a4f98820954632480196e609545c747f38fe620040a894e51faa0e941878fc2900305443f994e51da6046c8c08a4f222e31945a087c70f9e1d8c40088c32ce91fce0a8817d0fe63ec4256869d1dca46f61b996f4948f01cc5234fb18e42451c99686210a4e40ac1dd83c51fb246f49a38f891e523ec40ce93228fe705440be8ed326f61fcc5c7875f070a47e48c088eb16814dee35795b30d3a032c9328e4e8fe709543f952af8f8a2f6a8ffc11b2d9147c618c8fc2a0432c1c12a8b109da72eec12a8bd6964f50ac7944a4facae310490c8bba9293252412a96ee929330f41428b2491d7)) (q (ReplayFast.packedGroup 6 0x35ec2b9818f080e544c01f80431d423f5c0f38fd9006218120f3d513012a4164369841909621fb4a5e8496831f3f742da85732a2612d401f80430da63a847eb8fd905ee103401840f59df616d46bd857319ee33e40c7847f01ea1f443ec968100861f8c42988551fb2544c7ae81e7080e105c3028fdf0d96462c2588e4f090e160c2168f291faa17b409c8129114e154489b86a483cf18e42b9870b096a12b47f086af0d9611ec7ef85590ee2175430290150c0e1a3c28882690e6a46aa0c7cefb1af633dc67c81931e9a065c3698f291f8612c425a85e7084e063c1fc81e70a0903d67eb83c90b6a35ec014857302d21f443ec885505ee12d42038f8104fa001c05982a108363f643028fdf2316416472780f51eb91816358941c8837072c7e1427d9fae15cc6bd85b502d21f6442a82f7096a101c7c087d1079200a4a898f5d201621943db8277014a037c07ad69901ea09f217bc6af0da61b2c7ec8fdf081a50720f3c2f72a79029e053841b1fae108c7008d7b11d6106c7eb81e70c0a08dc81841e79c0235ec30288eb1df638046bd81e71df635ec1018f5d28021bb60688e4e8c0b106c7eb80a708463f747008d7b11d6106c7eb8e01014e18142e78049125a35ec20380670ae633dc67c84211fb216a45418e4f23163f7c35886771eba59ec79481a90fbd19de110809b13f518166bd88eb1df608746bd840700ce15cc2108fd91e9a0344727918b1fbe1ac49cb441b814e380433b841b00761ebc7c482731fba2ac40538677080e106c3d78e011f1209cc7ee842b1fb216b401783c900ce15cc43b8f5d02b2023440e855701a6393c2f78fdf0d6a094c31d85d524121fac3f38875103221ac30283d90e2e1bb487b48778076489a139c40704e616cca3a8217103620740698881011a393c43b8f5c8f5f106c33b87af1fba22a62e482371d691ebe20d8677014e101c700827308563f64b469475103622042d980670ae62074a1e808b1fbe462c727441b8cee3804053840700ce15cc77d85bb0f5e3f7420d8f8908563f6476a81a30fb2215406986f1a83e393c7ef85ef8d864e1220dce01014e19dc3d78fdd1df6106c1018f5d0da2554220dce01014e19dc3d78fdd08ae3bec20380670ae61b4420d842b085212c47ec95511eba28547ef85d50de233dc67c80571152064c0cc8fc31e5242640c482f50bdd22a631d8cf719f205a43e887db0fc600040f28f2904d206cc84c94451faa0bf42f746f19fbe18ec2dd81551c0200bc1e48e4f092e435429d854d0fce050c40c886b01e60f6437888a8942b462ca158e4f1e5206642c187d102d12076017906907ad1ebe77d802f080e09cca3a821d103a1ebc05680890116552c7274877885651ec7ec943d1fbd19de7008d7b0cee23aa375d0991c9d19de33b86eb0da25462375c6771af6380401780a7080e3f742d9844b28ea206c40e88770f5e1bac0fb820b1eba1ef479496411fb2067c2ec80d10c12393c358925b1fbd1bae033857301a202b4727808d1eba462c03087bd04423f7c7ea8f2904de29b233bcd7b1c02029c2038efb0cee3f7436888dd03cf115c033857303ce3f64a3087d10fc60344727918b28023f7c7ae80610c763f5413481e483cf1b4403385730b7a50ec7ae80d10962393c247907703cd19de77d8d7b0896087446d8f4d032e3ca42c0c0d120ee393a053ce010dd63e242c080a71fae00f433b40a78b021bac7c48e01142a029a558c1f72461285601d867781a60fd693b8e4e814f19dc1fa8e010b021bac7c493e10c5e1f443eb87e30f5a1b0c7ef80d31c9e2ac4053920914292ac60178a4981a6393c056808d142b42ac7ae462f9df605a476a8193032a3f647e18f290b7a32ec2f3862f05d21d1c8cd43f59c021604375867707ea3e240338573095a5b44505c03b00ae4edc0e3808087eb19dc70086eb0b0201ac0338efb04963f742258f89042e2ac428886af0b6615cc25680d327d611ec727885d091e4edc4118fdf0bea18dc822841320c221ec1fa827f281528160d69428932b17840e391f291d7035c7c445818dd63e242c08e008dd71bac04281c91f851bae70086771a261abc03385730da61b2c7ef86eb08f612b2375c6371fb217542d48d7b00ce1bac7eb907d1df63d3410e847f272e1f443ec93eb10a6215442c868f0d26181c8a095c08dd718dc2ea85a9004a112c2069269132a205440d90ad10a621dc34786050e22156437590f691bb07dc33c4457811a022c22b8f5c8cef19dc033467d9562197460b46778ae612d221fc5c725150bfe33b86451d9909ce225825d88463f5a0f3cfdf12423ca20cdcd7b1df63d340cb85bd22463ca20becfdf28f6393a033c27305fe15940be825d095602146bd81e703363e2403382a1087a23ac6388d571d9910f67c48cf719f23f74853821713f60254700419b82a20a7a033ccf719f206840cd81a71df63ca47e18fd928aa179c2e182f505ee18bc292806683cf05f413982ff04ba079c7c484ab010a35ec25180cb050f035472741e78da212ac04286af06423f740f3843f1eba10f4143443f84420a1e3698f4c83cf3f7425580851af61abc19082871eba079c21ec23520fa380433e8fd683cf3f747ae863903ee12ac0428d7b06423bec124847f015e1f443f181e7011e393c03094db1faa4f6c79442879fba07dc2b286af0242) (q (ReplayFast.packedGroup 6 0x24d405340678856019a07ac639049a4cc488440559fba3e2477d82110062111402a8e01049600b407a8f2902ea3f6435b81a31daa41843eb86370c721eb47ef8f5d015a022482c40f5805a3e2410885b5014e00c4222819511ae1f443ec87e30f464dac07a4175a86a029a07ac0d32c4a05f47ae40559fba3e2477d82110b6a029c018844508d23f5c01a80551fb21adc0d188d725ba1f6426087a310aa4fe430387330de64d5a02acefb006a3f747c482110b6a17d407a8f29032a235c46d92dd0fa21f6428587db0f4658947ef805504860a840e78fc280ab01ac67a947b1c9e095ca9980550bba104c424882081eb016c0dd8174814f029c6bd80f51f11068624c86a681eb03d401840a79af63e244ce8fdd014e3e240d081f7214e17c47ef9031034d094e1a09488834f3f5c2d98d7b00621114b488fd9034e0946b0e88850cb218120d0cfdd014e35ec7c48031088a11a47eb85b303423f6435b81a72c3a435c44241a19f123f740d08fdf02ba170c36385e108ba11a42368cf719f20354727848f00da27f42a8917b207106862348fd70b661114b12887b10fe1f6c3f188191f0a22147948fd90bce06bca2c822b1eba0ce437540a79af63e2401880a701eb11bc4ce40a79af63e244ce8031088a3e247ee8efb0b6a08446bd80290342235c3ec87a32c4a3f7c3eb881b0fa21f8c2348fd707ae22142038fd9014e03d41288e4f067217c47ae42519df63e24108925b091e46b47ae84b31e5215cc126843081eb02d401840a78d5e1b1c33286371fbd02468658dc2811f108483e40678d8e2652018c067014e00c417a80f5011e08fca258fd91aae06b479481931f1200dc2b991eb016e3d7404892ab049a393c3578f1f0fc22014a258fd90b924fec13e8fd71fbe16b480a905708f65352047c0f51df63e2401b8573011e212c7ae82531fbe1b0c33c408f8ae60bdc7ec81a30ca602940fb82311eba094c7ef86c3270a12d47278407084609440478fd726a63e0446d87d10aaa402c3f1885b03ca20ac31e845284a70bdc7ec85af0346094c2038423283e3f5c43987d326a5094e12982f71fb21ad40d184ad2d0e11ec7eb901526de4d4a17bc6cd2d4d03d607a82f58da2542207ad35101e909f6361929283cf0bbc7ea40f59af63e2477d857301ea3f640f3840704fa2fbca30427d8b5e06843ec885501aa1bc20f3cefb0b5e35ec7c481a1096a1b0c7ef843f1fae5874a0f88730fa605a406a81f71d9a432c72740f59df63e242de86cd01ea07dc17f40f5ad023f5c2dd85730d9a12d420381a10ca60294a018f8111b61f442aa900b0fc6216c06a882b1c9e114c2f784351fbe48246388f5c8063029c033803101ea553477d827d0ae63bec0f38fd903324e0a13ecfdd0ae609f2143d49f1c9d09f601b95131eba08142da863903ce3f6413e840708463f5c50a81691fbe1f6442a860484fb079c7ec80372a263d7425a86cb1fbe175413e94930102393c02d8faf1e5109f601b95131eba06cc14c8f29016e3ebc18541e78da65a9a07ac0a70062019c7c480f503ce24d47ec819d1e523f0c02d916283cf15cc7c480371fba4fec7eb85b323d63d7485381e7080e10ac13e8fd91c9e1adc19c90570fce3ca443a86090ba649120f3c03723d63d747c48fdd096a12b423d8a0b1c9e079c19c8fd90daa1f9c34d879d248a4f8a0f3c6af038e512c0ba86c70456016c7ef96530af503d67c48031014e33dc67c8efb01ea064c0d181951f863f64794805b1976588c17a841d292105d601b8cd681eb3f747c48efb0062029c03380f5080e08442da842308563f5c7ec81691f021adc3ec900b10aa2174304860d10ce175c8d840f5a4a215cc25a84ad1fba00dc7c48efb08f603d436a8697090e1a6c0f38cf9048651bc09081751fae0fa4385896f068e466a0bace4f1fb23f747c48efb042205a43e887db1e3e3ca4a1c81b71f8503d63578211084a1b1c7eb8fdf02d218dc3e888532c6a3ca402d96268063029c018804101ea08d40ba818f832605ba0bacd7b1fba386c7ec82350082544c05b8f5d012218e47278175031e3ca4131865f113e3f5a0c7c235008202dc00781a902e6161c0c64175854206a49eb8f2881eb029c01880411af6019c7c480f50326069c0ba8fd881eb010407a81f71096429a07ac57301ea3e246bd818f080e0a1c13ecfdd1fb216a47c486b70082024405b822b1eba18e413e8f29235a3f7c36a941f0baa094c258887108f6502a13ec24d0bb2182442a9108831f3e240c78d7a83cf4ee425a40f59fba3e246bd82870ae635ecb408fd70b660f2402080911f4a02dc7ef822b1eba03d412981590c6e1acc7c285db04ca1f743f087db10de1f943f7871710c60a541bc962c81eb3ca42f381af213100c66bd8fdd014e019c77d85b500623e240d0821108fe1f6442a80f5080e035472781e71fb21adca0f90131fbe46b479441e781aa393c04885731f4a3f7c10881a108fe035472787d10fb63e14a6d8f2881eb35ec03380a7006215cc07a8f89031f12d425693b7050d03d677d8fdd1f1208440d0847f0fa21f6c0338573096a1b1c7ef8f851e5203547278e9f03723f0a018cefb1af63f7467b8cf901ea07dc1028f5d012a00c40c98f4d032e3ca47e185e71ca2516c4fd818b05d2471a018cfdd1df603d41028f5d012a07dc82c8fdf0b6a) (ReplayFast.packedGroup 6 0x5547ae863904163eba0aac221054503962479210819302247ec803100aa00947ee80a71c021bb48818024815b02247ec802500aa3bec0568f4d03322c9a056c03100aa00947ee80891fb2029c700802d043a1114b1b87d70f5a02b404580e4814f029c77d823501923b8c6bd40c9814e3bec11a80c91e5200a47ae844508d23f5c78a826301cb440c72740c983521b2c15140a780523d7410280a71af650ac794819928563ca42ec80291eba081431c8faf1c9e015c247939a814f1114a3087d7103622142348fd68113015401286c91f8602060e583c5054d00a63258090804b01540188445004a00a44548d7b01023f640448f2908de38040688e4f2802594c78a84671fad022602a8025005208dc0d480e48103015401296cf0053009402a80311df602240148e4f28020322014cefb014e3f640148f29033205540128fdf00aa00c4222805328361f7440b846f1c02115c016891d08ce3f5c1e483db01021e6a014cefb0112009401880c91df600a401280552802393c6388e01123a06cc072c6d10545029e0448efb004a00c405380c99eba080c2378e0081133bec0128031088a03247ec85af01123d740728f29033211bc70080f781ea4dcc9ff40e5804a03946bd8fdf0c760154018844503663f0c07b8e0108ae03d43d487e321aa0794727826903ce511207bc05b006e56f2072c031088a51843eb87ad103603d444280e481133bec064802901120092072cfd708ea3802044cefb1fb216bc02a8031088a31c48438e01001e001c044802d015a1eac3ea8d4b1e9a56f47e140c99df600a4012805500621b3c05380c903260a8a064cf5d1fbe0a840e681b51af63ca4b298921282e38043ee84750fa605a47eb40a780aa00943678efb005219148b940818982039407b91591d4100a60128fdf00aa00c422281f70476089c3378e011eba115c31d80f50f561ea43ea87e303ca4354b2982691c9e3f5483b8fd90b5e4ffc0c990bf1f85009602a80311fba00940fb802901023d741029006810307dc77181f71fba33dc67c8efb043a02047004029804a07dc7ef8fdd00aa00c422280c900523d741058e010082386c7ec85a908d2063c05340299af63f7402a8031088a1ef479481751fb216a40cf80a70052380423286ed00aa33dc67c8676805333dc67c802882eb590402a40c99df63f7401282051eba087470081f7006233e467b80808053025401440a79af609447eb402988e627ea012cfdf1fba18dc02a8031088a00a47ec85d50d6250f443d887f0fc6214c40c80a7004a35ec0648f2902ea3d74b2990d528a21a4c727808d08f6015c9cd8e0082eb06fcb6a82210b9a173c7f08fd70b6e568475040c9807606fc3de8f5d21aa0a1a012c0a71fbe00c4222943d11021eb443f881910f61f6c02a8cf719f222147eb80251e52067c436941b2ca609bc727845908ca08841298fd4804b0154018844503521ef48318f5d046a380404680250159029e7ef8031088a50f444087ad10fe1f5443d87e30fb6015477d94611af6029c7ae90d51c9e03d470080c91e52066400040f5805a42f2064c1b300ae4e6c24c9492814f00c4222943d10fe1f5477d94611af622043d6887510f61f6c35880a71e520664809941b02d2101c7278fd700ae49fa053cefb28c235ec02a8031088a06cc87194370122380401680ad01163f0c72782e92c763a52048c225236500a67ee80292dce015470d8e011fbe00c4222802501220704110907881233d7404680ad0f521f8c86a94491c9e41dcb29402980aa3f740148d7b039a10ac0424081812a019e2b589fa80533bec2da8fdf0052380404080671e51020602a819728061f443ed9417283609bc72780611fa9019e2c08054805316d47ef80550062019c7ae80291e52594c02881970bb611dc0bf4029805216d42229077036a393c86a87e710323f0c2348fd707b60f5c37d840725b63f82033c055044a019c794819708360a82033c09500aa089401881b503da51547e182ef05d2459202ac055006211bc7008f892da2015403381f7006211bc0488f8880cf015404080a7007600c42378e0108ce3f5c0178f89088a03d47ef80671fb216b40648f5d011a02b440e87ab080e1e745028f291e3e0fd2064c0a701ea3f7c02a803108de38040648f8881eb015404085c9014e00ec018846f1c02119c7eb802f1f12111407a8f5d045a05cc0e18fc281eb023483f80ac81030154018846f27c23bec70084671fae00bc0538f89088a03d47ec80811da903d602a803108de4f8470084671fae00bc0538f89088a10ac31780818fae1eb452440559fba05d47ec85a91f121adc02a80a7006211140be8e01042e02047ef8a051e5206742ec80f51eba0326a3d96d081033f7401880a700aa05d40be8e0103463e2410b8fd90d6e111431b85d5287a21ec3ed87e310a60204794819d04b23c7c000963502fe393c7ae847b009a0322040c03b00b606b404041a3814e3e24139825c82fb3f747ec844508da11a40be81a303ee17c485341a38b523e2435b8445140a3ca40ce85d901ea3d7411585f082fb3f5c7ee8fd91f1233d47ef817d1e52068c0fb843c834709640ce81570baa18dc1e485a90d6e21a4a1e840b081221ec43f87a30fb6214c2c288750fe2490c34887190ec2181c14a837d0f42493a0bec03b00b606b403e417580aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd45d8479d893612a4252879d185e2a3c628479d893612a425283550f3a2f9c5478bfa8f3b0e0c2f8475d97ce2a3c24d8bfa81f72aec6138c31135a0a2407d450b8eb61d74285455ba98a156a3bdd54f0d9e1dec45588b3251a21141548b9e8df31be4608447b8aba11ea3cdd70318091e0e1b6809c8ee356c482a90fe8ec3425c9d0874500fd1816273937c8bdf0e0cab68807051618142f744b5896a20223aec7110706449a3a2c05900ba40fa39dd2cf12191ce63ac83528ddb1bd47be46c98d92301a26dc6ed17d511f626d86ce828b11f45ff8c07017e538cb39814511551cd6aa78bf7174e2ffc2af87198236138a376c8bb16b91b260278b630abe22ea26dd54f0dda1b1c3c388c121f2136c9738b9c89b71b24ad88b9e88fb1d6c32e86ed0efe222444591d32282447c3c184db09ce14a42ae847d17f11c4eab590d88e1f2834038928d09c2477237cd70318051bb634286ec8de356bc58946ef973e29f45b146edae062fe22adc55b285e2daa375c4b92e091b3e3648c068d8f1b1c364d54f2ce51b1e1c58b9e8d374f0444c87390d625632244d11f091104460398111234d1a5e8b590f32b910a2e32e828b2b52452c29690b48d27157c1bf932b0a66452a297c65b223e27a429746918de6013a347d1ff17691a0e3ad82930706452cab9852d23111a06621928d177914be415911f0a5d19f619d936286c32ecc9d08bd0863b0d8418e95588cef0a4c1d988090c1e0aa488f85730f8a19dc12a94a52b3a2f4233bc2930766202c8ca8a910f8a2024433911f100e16dc5d486f50e721ddc358849f22162eda2f3c0bf100e20240668145223e179c97740e185260ecc4038809101a183c88f87b505520384aac8ac9151e129455d40e1819a1ba437786f90bf227844ee8c4b017e442c97786810d06038408b811926111966332865b230e2024415860f223e0aa4a52852f0cb21ba4af446658f8a2f0232cc7c517a518f656d87c506da2f7231dc8ff11fa46f455f462f8eb60ecc404911f161a26e44dd85d78706175a306c36d06aa0e0c149875b075e596c40388090d0a033488f86090eb6052429695df11e223bc4ab460985260ebc4039141246e139c270880b1046202488f80cd0eb6596c0a4852d0936127c26d865b0d62440433e46058c0a0a2447f88fd0bad18163ad83af100e202440580cd2282447c8ca92370292138429684db0936127c30291af156d18165868a910cf917c626585ef819a0524296814d017e27344e589568bcf14b4aef45e18eb60e0c47090f5100e20242969603223e1de44aa8953004d1776ab9865b1012447c97045d7a596255a2d4c3832c0216a22dbd033177d16a6b378bc88b0307dc1b842f385e64fd22bdc2a51efd1446455960c8a1726cc6124503819a132e40388e0898b13143e28bd0898b1d6c4d944b5a23e2c3223dc55f009d03ee91980fb0aba1bcc28d83b308f61cec404880b0e261c3c307911f10ce13142448a310e7216b4206875d215912ce5478bb4895b1c4489d9238891b1c4412a901b160d12262ae91e088ff57ac403966288f7146ca4b44779a62349c0cc8d2488e7002401f92e481e302bc816813101e1115e2c3845688cb1354a5d44578b2219ea21ecef71c3e09ac75f44359a9234f41648d68805700ac8e7442d87b658aa213c4bd0eca1e44212c5710f1a0682076c0ed0571107601d90a28837003c9934419812a46ea205cd991bee130c6ff40ada33a02b2204c623062607421fac00b003a040a1edc5c5232d0df610e8e0086731b6c4f9418d8bda063486641ef83ee07c2053c0a703dd0c5e281894c8617101c25a430780b241d217fc53d250d06362f69447031a003c8ed86aa85ef170c84d4267881a5022131c26304ce38a41308e2c84cf09b41338f0e84c7392479182631ea50a567a98ef3040a3f4a143c5d504b909f62ec85af0c0e4e549ff427392de1c22137c4b90a420c5c3aa42699c3e0814716425d8b5e06946799460810f021c9cd4259832e3c9212bc4b92841094e325928e82eb159402080b502ea1e3466d8f4f26be394a128c1290c8e066a112d2bd12dd07be7198dd683cf1d1428241e58dfa43b20e7c0a126da23a20ddd35b0d5506ce2c985e92cb906b60fb81ee834f251cafb81f48347446c60041a18682264a0cec13102724efcadb86dd005d066e09c9563005d063e8398a5282ff387c71d82c91c2505f6098893a82eb010405a812924d90556188928081eb413418340e58e4a0c5202fc0c700be4282064c289131502b62f991a0814f029c68c80d31a59022e2b7809b091a022c9f784cb0a09029e06a80d71b15022e2b784890682533a02fc05f018d02268a9900280ab101c2574031880e0faa017c13902521542012c055004a00bc01882370d8a17248584031804a015401780311df602240c9808b1af650ac79481991fb210ac360408b8c7e1b140358f4d033617840d040899df600bc01280550062111467b8cf908ce11bc2358fd71c0202247ae820301ea4dcc0b440898c7e1b14113888719d61da404c8674805f009402a80c91af650ac79480ad02ea064c0188fdd01123f640538e01088a1b2c07281551c9e3d740458263041651243f487ad20ca00bc12e808482eb02b40188055004a3f740448fd9014e38040648d7b28563ca42ec942b1e5206fc36580e51c9e) (ReplayFast.packedGroup 6 0x12ac10287c509662f2a102c4a30aca12ac09b812b01c215b41b68205097234d433e847f15762a3c56442058956115456896b9157501de03b8145094612ac2928137026603842b68355018e0dc410284b90bf2517497f8f612a761bf483e800500120afc24096eb1a7e35441648d6c840b157c363877b0ca60814b5a97030ddd0816b758085050e112c1cf872507cd031e0a284a30aca12ac2928137026604ac070856d06da02740558c9f060619f4b5a8dd1047a34d47b0953b1b66001400381f9040a031c91e86d11c1908f604e855f0cc6136c1a186c880ef051425184ab0a4a04dc09980e10ada0d5423e8371047a12e42fc945d25fe3d84a9d86e9000a001c00480c70902157c87788ab116a20441d7828f090601dc03995d91485120eb718d20875f0e0c1d74481a0fa5ad4311829903a604249fe8743213908f61b884a3028a0d5411e839f298a380c14382991f1e034c06b8e550f4235f2143c085090235f211ec1f709461abc292873301c215b41aa87252d6e0f9c042848118f63484225823d0d9a0a1c6a887551b060a3c13e91351ab11206b818e92889735fc690844b1b090a1e0fb86af0ca608e411e86c31e8235947ce82871db111f609b836d08f911fe05582891d7a36cc6e886d12cd511f62b9835508aa11fc218445581560a2418e86d11bc90c7605596fa86075bac999422581c2051488d804f0ac2149409981370bf2517497f86fd2a6e0894a9d907d00120c741818c1b0cca01cc1b68d0916c22b0a18ec0e117c201cc6908d511a7e0b246b690672c720db46ad820301390c0e09985f90dd20d548984225826617e437480e1095608945fb866518860db418e8ac2844b127c25581330bf21ba40708355044a2fcc5f69295017e4a5c2884225828a14942b680e102561584255968b093e0d541128383075a201c34087c50bc1089609b812b0ac212e4070856d06aa0db433e860d1a6a2afc2a0862e844725445f0414582a20894111830318262e943b1814517d201cc22a851902665174973838b07a61f243e7882311865034208445584460c0c112814517d201cc0708bf5098e30120a2c4ab093e303c0a28bfc8607088c181434387aa01cc04e80ab068649449598d7e868701cc1ea8d212492381a111c223044a0d0c3e28bde86871594111822501c215b41aa8343070652d42db855f098a04ac099953b260617e400385990dd252b43bc896f116a110c40884a32ae64aba1a1c4ab093e4abc1c182932ae616a4403433b8a5e592a112c22501c20cec5fa8c1306da027405580e117ea027433183550f3604dc0998e0d1e3a17e219dc225060715cc12a80e10ae60d0c3ad848c844b03841b6822306aa0894357867906060d0c56e952308a90c0e35783030cb61a0a181c5ef1581089611182250606314c2518c66860703841b683550eb60cec23e84a306062b6223ec303158d0cee4e089bf0bad0c0e25a94b0844b0db40708223044a0d0c4178adc844b02fc1c185030299088e07083550ae64dea0a2cba50906304a070c15101c103ee80880f9907a0aa2070c56301f6149409981370936038411284a5088a0c0c03981450e422a3c90f8bf90a1651a43b087590ed244ac2338d3f1a422e746c2865501f235941428b0881f303e40fb8355044608cc6ad8d5120ca023416487a9271e4cba0a2c4a5044a038407d849b0ac61494099830300e604ac2b68355028a11f425c850b28d217e41e984672a42191c19d8bff174e497cb048770867701cc28c833b173a4a343028a0c8677497c05f86852c12479a0a2c563025604dc357856d06aa0db404e865d028a142c69a86eb067647ba181cbe3017e0c0c5f58721202222ac2bd8b992b621f2c41b894317ca17e437491510a521204347c689160915ee5f180bf0d5e0db40658b05054a0a1471c4303817e5aac3429297071622245cc877f0f0503ee0708225094a03ec039849b06061e7438294a31b12106c964943f1cbd0c0e11280e106aa0c0c23e850b026652b42fc430386aa0db404e81450ac6142c099876b260503ee2528be90a3603ec5f5849b0f3a1e8a07dc71124322e641b6809d0dea0c0c4b440e1844a15ec07d822501c21c8424d8293094a0d548ff868f17564044b6f468f85261abc1b680cb054a4b0c71c80bf162d038624d8293094a0d548ff80e10bc21a3a070c49b02660d541b680e10c1b1abc30640fb81f608942bdc3550af51e762b1850b02661d94981457b80e6146440991868a1715b428e812b026625bc22c946881f70d5411284a5230e202c433880723a6033424d829301f60db48ff8bb3175633144b440fb844a03ec14986af06e2476c18c857a81f7089414984a506aa142c1b680fa8a1747fc34788b7176503ee25285630ada0d541b8812101f61474099930328d2162c2c985a10b321164a3e912881f7142c07d475d8e2225a2112c4a509521d74254879d044a126c252835507ca1eac54787c5178d1eae3e28bb087cb59841b983ad101646545488335a69a2c6a112c56d066a1474095813328d217e422c83e504490cd63ce84a9093612943d583710e0a32e405a8fd11c220c6418f872d066a01cc6c4841b259207243d7ce5f01a63e7a3d5d1db0e0a32e4ab34335985a308c41f8b9306691e8e5f48be317ca1bdc93980fd0a5a043c80f92ee8f43106c96443359846)) (q (ReplayFast.packedGroup 6 0xc342888a8b2692095428d89691132228c8a090df0a824f7cae08aea8a8304841b48c4122e24fa2288c30d16a60c4c1b483972b2e14449c49157260215a4914858b1b5a11fa288c397052e0c3418985110a8231845c78b41071a4e8a2a0c31316a615a490280f308fe5332288c769072e0c345a983691516146c12a930102420aac2888b2516e614be38a94d1071a42ba288c47716cd0c16acb816d02d6541419c92bd2ade0c12184d04d06125a6a285c2b523f5140eacb8247049607a40f5816b0b4a413418444f1856658c226dd5972c7d131e28a8b87012d13165808bbf27262d6225acb452bd6319a259c3692dd1125e14d94ec891b15e442c80cd091a57ac5b8448dacbe2c0a240c723241511fe2788727274d11f60388291225911ee0f490c688ef12e4a184455a67e431a225c66d28dd10fe1e28f8887e31abc378427d833209f21bac4f706e90f9603b8fc28307041c0c141e58e3e07921d7c475087d009e1b180268757192c373434b8eda0d2a1bac4eb24750dc627e9498820b0e64082435786ae0dd20cbc19724cd0d0e2b09302867701dc7c4426f92724b1a122d2c514f1088e75e94732bad08161bf8a68828b15acb6940fb9f3652fc7b540e183fa3daa063c6631c1501de0a8807681170c6476b407781c20cec04580fb040a088c063835508f6091432d8077028a2f945cf811b266e2c2a0a2c2a90df6487c420807311624ba45cc40778aca01dc09b812b0e421494070856d06da051404e4245a9de2544601408b8676038406380fb095e149403b94f30aca04dc099872109721704a3485f92a762abc1e6907d0dfa002c1b892d3254e3b94b15854b0ece0ffc24b808b00c20912102c07706761c8407d852501c2031c25794f30aca04cc1aa826f040a01dc1aa911b18462a443dc80cd22320f945e742a5aaee41540a6426f81c20d0a102c2930cb63a9c6858f9b155e0dc4119826f05aa3c1a07dc077067604cc1aa80e1018e127c1d5852501f617e4390946908421d542b6841704ae484c37494f3040a157c1d7865b07e2032ca1f82a516123854721837106060b241198e24875f0d54070807706761494063849f075608142af872101f615b40999469082e095c2108bfb017e10cc152927917461d6438c420580ee0cec390835501c2031c24f83ab0a4a03ec2b6813328d2105c12b842117e62fb480882a5160e1ec45cd9325224201c410240fb8e4211ec1d7806d0e4203ec32d8455089602fc21992790eb21da488a95ad09c511563908e530dd20fc4225d11b17f10fc605f9011086622ac93c87590ef903ee60180fb17f50ebe5f680fb009d0eae24f833b026614941d794690842105c03b833b0e4215b412b81330bf21ba4063835507e209bc15283ab18120ddc08d8a0f16610eaeadd8bc715fe40441bf83aa87e301dc19d87210ada095c0708355054a40cc1f3d34d15ed0a9603b833b0e4214943aa856501c2170409994692a6e031c8ed876906da0c549f98d35054a074a1d7c49f01c2031c1aa834307ce446c1d796ad0cc21a4c57d43e781c20cec2928077018e53cc1a1836d054a446cb1796ad1f350ebe6238bce873f07243aa426f852652cca5240c78aca01dc19d81330a4a1c84070856d094612ac036826f018e12e42e094690bf254ec7b0907d0dfa0014003800b001222b402f902322561204a1f8f612dd6349469182c91a51031e2518721073e2a3c03980c6873f2f9407d8be284df01dc251806d0aca12ac19d81330a4a1c84070856d073e12e42e094690bf254ec7b083d320fa1bf400280070016002430c88ad00be455c3aa912b06e6120418a826f19960fc425584a301c20d541f38843075e146403987c315210ebe58b8a43017a0eba1f3c3e7151e46fc1408b2087cf305452080bf075f01c423b439f81c201dc25584a30e420d0c88d839f151e2a443dc80cd22322f0c8ed8b7b25da2cb21cfcc1d0866302405f927b17590d0e88d804e86770cec2b2807701c215b425c851d025604cca6985930b321c9c3b2878f0aa2121c53580071006569219dc33b0686446c6024343873e0cec03b80e1075e0d0c8ed836d06320a94b268f7e86870d0c88d8c5b0cc22f421d7c33b073e1c1403b80e106aa127c09983af23b60db418c83e70df63f421f3cc5b17123124567829306f6179c1d443af8cee4aba1cfc4a309560cec88d8c25151e31221a1cc1912a2013a19dc0e10675088e111804e867715cc12a8a89009d0c0e05e82851c6d0a1e5398e54847b531c1d9407782a201da112c285161508165af967114710516152828d0d5e02aca9a8c87211e58a2063d21f17f101de1128077028a14942b28137026604ac070856d06aa031c102836d047a3044367865b0e6a517497f968b093e54dc7dc8bea847b14942b6855f0eb608f42fc945d25fe5a2c37483d32a6e1de445588b3019a20b4143865b1c1a11346c2853101a2051a143d28d174508f62af86f90cb61dea102c09d0cf25bfc8ec40c780ee05140708355018e08140fb836d0cb218f2102c137026603841aa86792a460c74753863d01fa0cec56840c780ee04cc1aa80c70abe1d6c10285f90dd21de445a88110676550c1d64205ae060e0c3e285dd179d031e070836d0cf204dc1aa831d0706031c304863a818f0d5430685f080ef01dc25180e1040a031c39a42058946) (q (ReplayFast.packedGroup 6 0x22722abc6152b691556b7a92211d390ade9588754824b049481a812300420d3415b969a8a23423426d4503adca140a271cc6117ae2d041c396ec85b344845eb416bab2e05b40b582d888970364990436986d2112a231c7230a4e44f21c2c38515fa0e345aa418b831635d2225c0d9253509fe1c894f884d702f457e418f86d20e5c3b485dc82f7155c2aa804e81b305ec06c818f061e0c4c0a8826b04fe112c8908a228897046c98e9113144909fe13f8a2e84d7063c0a88313061e05ec135836f01b219f4186c6770a2a0c341ae91212dea0e1c508430d9442284c9c98a2a84ff28848048a34831f054406c817b04fe0c34135818f089617847d8444b8ab2112c89f937714c9112e5198a071469063e18695b302a219f433f869d1f622a2c0c7427f86de036413f815108961564545867915165812225d3a50caa0c6e5ec8b55236e2f5a13fc31b04d60a6c1b780d902a20eec33e934704fe57fc22591570a223ea449b444b8b1205b4225427f8af62a2c28a84c482f709fc135817b02a20c3c1b780d908c64b649d2865488c7054418780d925b22f645aa87fd15f905ee1dd829b06de036433e8ee50d3a0eec772867f02a20c3c0bd8463070a1952231c0710a2a41cc8288463017a2c820bdc4e315fa05ec5aa44e3a0e641445db417b871a05ea13fc1510cda09ac271865904fe4b643878c6484ff0544545827e8cb3064c2f0c36f0cde0a6c05a8247049615ac06c831b0fbe11e44fe843b0cb24fa2271c26b0cda1a0433e83bb02a21d7c0c9829b023617844f38c3f13ca157c8ab84e30b0e313434e9291094256cc79a9591010a06522f0c5e12b6619fc34e90732bf248fc61a46818cfa0eec0a886af1516595c5ab80b9017e49949488c328cfb0eec14d836f01b202d4695866f29ee091c8ab864f288117868288b770bc22ca213fc27f149d19e689f9121172d19b6135815101b24b647698bd7093a1bd45e288a1094e2eba330c65b201909ae330826b06de03641898151061e19b433bca23224228ba336c30f062615ec28a945310b203348eb466184d60f141dd8151061e0dbc06c86610af64b645aa46618af619b45ea83df0cc119b696c82911f1e0e3457e46658af62d52330d051177915ee1ae8024887f446c5e6426b82a210fc2bd830d01b209ac5198a5f0ebe14542ac9205240e4dc41ae886101e62964374906d149509ae21f836f01b209aa2f3d37106ba315c9e4804e84d7179c1b0826b25b231822f3c66101fa4dc42f34661a5b2315a32cc30d285a551a21fc1510af60364186836f1516196412a835d0cc2297461e8b57087e02d48fc466186ba1bd4186836f2dea0e1c3e08a188cb32f544188a2e8c0b4dc452a87c118a9179e9028bd68af715ec7d580d90bce2d643028151171d19561ae96f48c0b145492c920516de03cc96b906c8bcf054406c857b1f5644841b0c4c117ae2f6c902851501e6514c92c885b06c22ecc415911f177e43ac90d906c8af7054406c836f0bce2bb428d8fab0dea18141ae91fd0af518162b48b550e7a48148028b4d01e6216c87593a11056447c1e98aa725f9179e0a891e31f5603648078bd50dea09545b28bbb21d22eba2bdd6f5070b0e141c38aea8aa7590c0fa8dcf27c90c9e1938fb282f7064c0bd427fa9e24b9a135c35d0af505ee13f817b04d514464ad895d22ad09ae7898891288e511479c8f8d04d638d223dd2fb2616318a0cac19508f63b9cb8043ff87f60ffc25740d982a203620cac47b1aa206546ac447b9aca3b9c76c418988ce2c8a092c125002e11ea06cc6050a2203642a9856903120e5c1ca85e70bde18ec3fe92e2831303642b485530c0a14441b491c705560624883830f0bce17bc31d871d07220b8c3fc860f0ffa18f61548b368c774c1c62c45efa2362e120c4c0d90ad2181428881890bcf446c52a41898bde476c30280d90ad60da48e382e9278e0f14a2f8f2a81b30eec302851103120c3c8ed80d914c2488c2568a5e81b306248ed830f0c0a14441e280d916822d0ca4690e10eb9036606c839300e209fc05e8d5f1c6a062e9ee954a81b33194038948d04fe02f43df87b501b202948ef80f30bce38e20c4c6050a220c6c88381891432288c2b18a608313144418d9107078a181409083690c764a0c0f4863d031650dca2a8189112e01942c38723000a41c412b90a318dd18f607995970c7a1d6c32a88cb15d60e4488d871d24062cdc3dc94a9019a1fdc8a0814d05c61e2405c80bf055619fc59794a129d119561c98f2a8c7b2d0cb3294f913fd18ee8ef85110636441c09083690c7a5b7486382ab0022062431d463d84563a54155863b031606242c990ba8c773caca7c83932a8a2baa317d1df2bda0114120460d94a246d2304ce0d0ee63842302c605061e14443048559012e216406692d9151629948af8a1c8c13476c302c5ef220e1814288851528a621642ac920700e22844af58a248c0b17bc88385110a2a4b6495f945327222164a7e8a1e8be357aca9c45ef8a220c6a2f3cd652d463a2a2f0c51515664bb22eec01b001e001c00b84da8af70a4421f451182a214422b1c71d275111fe2b48397260248a4a4780ff08fd14462888563061a0c4c2bd85b798ca2e3c3ad871d20362d022bdc30d0626156404b88590af616a65cb95eb15dd15ee28a82d7201231149c98b488ac7) (ReplayFast.packedGroup 6 0x294154831b0ad2477c08080ff02d60a5c306416b8a420c04392938d186e428c846802102d607a4a9582468613423415d813112d652a215dc5210ad20c04090946723be41acb0a83e1016602bc37e830883d70c142ac814523da07ac14d82b3889602220f5c30d0ab2025c42d860f10b214541828145011212d496f82bb052e112c15981ea8577287415d8a64861b2aa4182c08906de041606c8399078e0a5c08242b38ab2025c42c80cd05662f6c98b8b448567156404b8859019a14541598b010cc22ca2159d31706c107ae1548c5b0bce2f420a2ca8b028a07ac3998a4f0e221d6c80d93c683d702240a28a8b06de03641cc965723b61ccc769835d2b063ef20c7d1db011105160c7814515160dbca72826b0f9e230c91c865517b1063e0c795f7020202241ca8a8b016a1ccc1b780d903d60a6c3378d2b0496129c15983051262140a159d501148e02146b88d6f0ee635ca0f5c51b2bee03cc0448395028a2a2c06c844b052e043c7e387a72446229437a847a831f1ccc38286f501b23f420a2c089031e051406c839906020dbc0f28a8b016a1ccc0f582b3061a2cfc1ae83872de90c3637a835d16ca5bd41c38b1885672f544128bae83d7135caab84b90e5a15c42b584d707ba4e841f181270876159c2a887652755063e1b78a8b011207948ed80d90dea07ac3028297031d07ae5448bcc831f1ccc37a87050cfa1bb20a2c4b906de07941cc857101b204849808769031e54bcafb8517096e07ac08081450b0e0aca0f2c0d9092d02260a8808880c7018c97641e3a03e29d20bdc15d2abe3712044c1e502f6022418640fd8df603f40f1430d97221d6c5758393017a05343e788c321b20c3216cc56905b2477a186caed017a0e4c0a687cf11861f248ca95db16fa12845488b6c85b302947269466811315640f2817b05b20dbc06c80890a2a15e442e8823232a0c3457696e906e6475438684e7228e0e145718aa900e629d4572841101e60f4c1ea946b15d10e1628a85792bd621621b8c073082627e4208430d8ab214542bc875b057644fc56f82d711c62b9215dc75b18724692044c1e502f62bc405e808905762bb2044c36f01b25ba41b98aa9029a02245bc42bb817a156480288af10b22d6c06682d7028e23cc5bc427f94ea569a0f2c37106de036416c827f2dd20c340bd83a5024207943ad871d24d60e1480d87b909422a4458c41e581b20a6c4f789eb18822d0c2af92ed0c761f242b4852103ca465430894eb152230ac8a3862124fa0aea1b8c2d904fe0c340bd849d06e20e163ad871d24a6406c64d437181b20dbcb74837306e109fe0bd830d070a0ef413f875b0e3a406c8e48b3f164a14b4ab443bd870a0c340bd82d918c63104b7c865b0abe048431d8569168612e46208c6301b24bb414287c90f96465441b87b5152253049928c2b189e01c493e856f14c2424414b8f7a870b0c340bd82d904fe0dc495188bd117e23048ca883721f2158c59f8aad165e2a44ad34371888a03645a1912125da2f643e495f7232a1fec079854102162a44901917500d630ac53081790c4e0a5c0eb431b8ab2025c02788e318b90c360bd830d0ab2145498e848c861b05ec1b780d9061a0a6cb7483730a2a514c8c68859019a053408980d51efd0c3616b85152012514c42c885b019a20ac9768b2b168e446c32d9205167a46d407985690a5602948ef42bb86e21b520bdc36f05b2441c0bd866506de0b6488380d902f60e143908571061a079429082bb2d421d5488395171f8e2bf44ad83bd0c323dfc1428bd4861b0b64883817b01b20dbca92843e82f7036416c817b220e079415d851501b20dbca29885d232a3f0c910810e82f70dbc16c8721220e0c6c28a817b01b215e442e919523ca446c7e18a91061a0d748158bac88ff48f41c6c48301aa035c6c7431b85b21c84883831b06d303cc902431b816a03641b793e9297604743c882b906e6155216cc31b05b216dc16c831b0a2a514c42c85a90a2a514c42c80cd0ab24514aea42d9863611fc5c782d9171e0dbc06c812126020da41cb952f0cb231845a08c3f050a196c1c68fc5044e3de223fc31b0bde11fc28a836f01b20f7c2628fc2863714bc54593490cda2a2c29793490cee22e418d467784aa146ca6893df1146437c2a0452f8bde2a2c297825516e60dbc06c867715da0a6ca6e94f48cef1bd41b780d916ca1f045b68a232742135c14b80f326824eb498087bb0f4e2d5488f88a506ba5b847bb452f95160dbc06c852f053653741e3837304d6412c3e4452f8bde2a2c28d87150a5e22e47698bd527025af45d7452f84aa04849808397055619642978b248cdb2e443ad8b5084d7445c135814c8bdf19b49aa867727164d543368677269225a454488670bde4c3c62c4677951615642bc885b0c1e0aa462f9145171119b633b83bd0cda036433c83851f8d19e61ef86788cfb02d46f980d301ae39146b994bd0196126493b44c586ba131233bc66d0cee19e4769938b201e17ba33cc66d26aa2a2c0bd857910b6183c154804f17a2456c59d46778cda036405a83df0cee0b645c746778dea1c147be8df301ae495c2f7466d82424c041b483970cb24d54336880127161bd438a8a0901fa581a336c17b0af2216c3078a8b05522cec8bf8b888cb357943b4856b2bee253ca4245e1872647122bdc33f22d2)))) (q (q (ReplayFast.packedGroup 6 0x14848bb80f3240a05e21b7c17915160f7c56085f106190aae0bc8a8b058e0b8c2b48131055645dc836852106dd0aae0bc8a8b0656027409883910ab244fc3ad8399153a0f7c80480971526585415591b50cb64cb454d439982f22a2c195809d02620e4416b96192c2e04a40988137058e0b8c2b484cd0b96010cb0a884b016e005c1cc86fd077a0d2481b83bb08c50ef60948137057a0c3c1ca834f08c640d21ccd3a7258e1b7c81b4391858e0b8c2b4817921d6519c1b7d25915710cae0bc85732be10b964e38a68858f0b1c04e89d102f10b1e260832a85574c140bcc1792d7e5aca0c7c0bd223905e615581791532063c56b921914fa2b541cc8a86831f05e454c83a704ea23e447d9121150e4c5456a82550dea2af40c793a1156a2a3c5b283bc831f0e9c13a88f911f605e454c9121150e4c5456a851b023603cc1b7916682f30aac0bc8ad7220e2b540c78a8905c5063e0bc8ad7220e2b5412a8abd0ad60e5c3b4857106d6048447c88fb097211dc2488ac5151e2ad487493a12b322a1a0bcc36b14fe0e64543839124d6551417296f50f7205e416282c7152246640859203152a2ad4283806b05420b8c18986270ad2063c0ea42ab855602721decac5093a2b4a155c7c515320e9c15583bd15ae476c54343bd85562b5c04e82dd06f6446c1b18aa505c60eb487a8ad50a422024405852d0a66447c8ca90fb0ef21ba4af0906b2de203cc26b8a7515690aae04e82ab224a2a1a155c75b013a0e0c25689b315aa0aac171439985560cae1d3827485570aac1b1809d061e0d7454c839508620e4c7e342ab8a420aac04e838321ea0eb4296853310122aac88f80f320d61ba48a442ab85560dac01242ab95320c3c2908569031e0cac9468a0d05561ee445584e107321ba4877855f157a0ef48b888d2877b14842b4818f09aa33a21ccc30f0a42245483543859cbe1dcc72d436f870e10c21b0d6c507650b8e1718acb2d664d34538431b85ae400c02742e38a2a0b8c568945310b203348af8a7085c709d45458acf06362a142ac837b11ee23d41b19185075a43d428384e1100e202429987f7223e0b8c3bc82ab0dd2470c4998acc8637476c54b947714e10c368aa8a768613429c0fd82151ed50c16a1383051e0e082476343058402086c7b542d982c24ce215dc5b5032d0ace661944f19410a6e1048e18852f07ec6c984c31b8d09fe10982071cf6130c79d426b843e3e6a0f5c2791d9e3ae41308eae83cb082c7a1418fa06245ba0c5c28d0ae9061e7858ffd043a38420c2d6c10d0a222435c416b8e46520a0a5cd670586351a0a2cfa11771044eabc814c8113054404441058a425ad207ec3952b0903e62b480b30262569206cc0b321cd02260a281eb01120dbc06c810501f20a6c99696e908960dcc13587c70f921f3c3079195118603f491b84e1265a0aa40a585212d6a291c089414ba35e308207eca91185503e61b78089020a07ac07c94e504d61f3c46180fd0296436432a8bd48297195457e40fd9686318c5ec828506ba460207cc36f0112051408289090e4a07ac06c8121030a03e407e85690a4205ac079814b04ee0a5c0c38b25167e286432d963300e22cbc2b7968b212635c20c3c75b203657ac27087b9021d052e1ca836f01b2052a0b5c5210ad203641ca830102420dbc15d946720d6477c28585cb016602bcb4d904d0b2213c20a5c56902d503f63ad814b164a2cfc59b865b01f9052e8af95eb0f9e20f446190d90552315207cc18501b202241ca830102420dbc0a28105121207acafb80f9052e142c0a58ae72d36118c0428a471ae9052e838935b018a4b8c05e83931ca903e6afb80b506020484392814b01e641c49ad80c5030e2cfc62a95eb01f1061e2f0863d107a211c06691d30f4e2ab413f8b2e830b0dbc044810503d62d0c05e836f0112041406c82b3052e2984038818b1c8d052e57380ff0202052c84694a909b607a421d80a30eda1dac81a80cb2542061424c926103ad052e05a856b0a16061c317414583d605145a080bd031e2f5c3af811b262e1f243e587cf10461ed40f28c652036033c0a584e109ce13946268c61093a30fc2af8535094230a403984110892036a0f2c1eb028a063c5eb808906de07941ae84e2831f07ac0a28b41031e31943ad901b22be57ac06784e10f9e1ee462688c321b231840898073094230a20b5c13101fe04040b541eb83d60c142ac808906de025c42c885b0c1e0b6455483090eb644fcaf58af7055246d496f8afb0cb6284c29096b515fd0c262ac809710b2033406c91a306125ba41b994e08613156404b885b223e0c2458196cd168d0c262ac809710b2033405e9317028e23cc5ee42d98ab2025c42d860f10b20224392836f01b20e5416b84b30602242416c875b2bd60c3415491b51672194c96f830914350c362ac809710b257ac3ad82d7221e0c342ac80d9072a0c0416b80970e4a0dbc8da92df0ca6196c1848a16861b156404b88e3009d0b661ca80d909660b5c2ac809710b6183c415872506de0c345958b470552196c59e92df236a0b6450f8759020203fc288430d8ab203641ca830109660b5c04b885b0c1e2164066872506de02f40a38533061a0aa48da8c5d0ca64b7c5318309852e0c22186c559012e216406680bd028e14cc1ca80d909660b5c43287b710b6183c1b7847d13da) (ReplayFast.packedGroup 6 0x6c044809d11da07c47ed8f69040e02dc7054145825e263c4bf8971081e262a064c06d0946007e097806d003e05cc0648145131e25fc4ba86f31d3625c4250801f028a04bc4c7897f0de603244ba859f0b1a1c042cd86732326262a0a2c1451195061e0978691138505160b98a8b019205cc09789db138614240c389f127760a0c42f888f246a19fc0a2418782e604bc4ed80c9138601b425089ab26ba3a6a064c06d093a166c2c680c90cea194c2228173025e007c2b580b50552031c0c389db131e26c44598832830f167c097858d0e021654314801f1ff238440b985590a2617fc2bb819310b6183c88f8187131627644d3915d099255d44b04187879a3fc42d681f70bfa25c440e88db052602347858f9f04423db2064c12f26ba04bc00f859f0b1a1c04155809d01922dfa0b9c12f0b3e163438089e70c0605cc0c389e303160aac7fe865d0139062e097801f1306061c4f1829313ce180c2cf858d0e023e7c0b9859b0b2a19d411d822704720aa48178d411ff1061e1638173825e275c4f386030b3e163438089b702e601b41e68ff107aa12844d04173936e04bc4f386030b3e1634380859b13c619cc8c9401f803e037409789e70c0602242cf858d0e0201b42cd859502e60b1c33a84991fe505ce00f80dd025e279c3018089013a167c2c68701001a166c00d89b7016e19ec0558e0a81bb022404e865d0cc6278c16389b6818f04bc9ae401f8112166c2c6801f0cea02740c381730b36163433a859f025e1c0403682a3014a1264063812f0cba27d44f889d9134e1c448d492f520161cdc33f885b10ca2ee488f87b701724aa410a80dc830f022400f809d025e01b40c384b70932062c32e89f113b22584805875f06be122442d418b8ab204bc0c589f113b2258497a900b0ebe40a20c5c12f0316276c13a896483171564289857710b6447c550818b1295061e00f80890b36163433a817391da167c097858d0e02031e9ae8ffc803f022404e859f025e1634380806d001a166c00f85a300360054063849d0d3202dc33d89af19aa091414e817326ba061a063c06d09420b1c0638089013a00342cd801b0b1a02dc33d819105cb04bc1e689db05ca270a0c8c0890036003405b812f28f2156404e859f0b1a1c0400a857710b6447c0c8804f138a1bcc3ad871125521cdc3ba821f00fe347a0c8c089013a04bc9ae9398818f022404e859f025e1634380800d0b36006c4d58191058e02dc33d89970156031a172c0ab1c090b8e3d78e1085830dcc3c8872d14e5081609791f713cd04be1608e2f058224240368fa1040a232c292849b06120b8c24f812f29e60b944b8897500e602f432d8d3285cb0c34172432b817a044a186c65b06190b964cb807305c90c3605e8e5a861301b4160849f134e01cc097898b11960814172c0bd06fe044a171c06d001a005477442c1825e054a155c0b505450aa624c806c854715ac5c042a184363b62097c089013a00342cd801f0036163400a812f054633541e182a1271219d4840830485430f0c044806d0ade00341e8859b0b3e12ec2c6876f055200bc0b982ab05410a8e0979107055204bc04491070582586415182c7893a01b2160c36b011200342cd858d055205cc15086d10ce904be044800d0b36006c163812f016e07c4122c089013a00342c690811b4504be0979107048904be163856b1702022404e806d0ade003400f801b0b1a005466a82e3058204bc8408ec285c715ac1e882c7002a006c5c0806d0ade12ec1e780c505c644dc01742e3802a15ac1e682c70036007c044800d19aa2e0404e858d026204dca338ec3078e2d4c0b942c7811201b42cd858d055719ec24e867485530a7448442a18b36006c0f88178848f24ac123809c84eb142489940c9851a0322124c309214e3d0c1048f9a848b01b424e8908840b232c900808904f602720bcc2491b560272082c10516060e0c579410586fe510a04ec179013a081417281790a2a514c42c80cd013a4c5c186409d840a0cac04e8179020a1564155851528a6216c307911f05520b8c2908245153e45443749570848b04140bc945310b203341aa8721048a1ba443085330eb21e441b98148848b148408283c110ad08160bc8573020a0dac0a9414792de4d6a082c10514b605e2082c17904ea15a425c82ab048a0b1c1028395024205e428a83df15162b0c56e900310b22174066919523ca0a840829523236a14cc3ac8147069e32fc8234245840a0b1c1cd85172a5e192c1b784b904890dbe0bc8275a21e0b8a122c569295d08161b781790a2a0b1c102809d048a514c42c80cd262e0c3446588df262a09d21b7c1790a2a514c42d860f06de0b1c102809d11ce23940bc8245262a0b965458a9c848b0aac54f8179048a2dd2102c2e5040a450c0bc420586ee0812172c391074e0b921c8c39110ca20441b183b2872340140bc42c782f215cc163815283af0c640eb42e182ae056c17042c7858e05e428a839114f60f7c540915b14cd0e460bc83df02f214541c8900327262164066931a872305e498e8a9286df0aa417142c782f21454a29885b0c1e0aa41718569024248140798143058e0e5c95d42c782f21454a298859019a2a34155c2ab06de05e42ac913f012e2164af58a6902f21d6c374851510c20d5416382e30ad204841b4814286df0b1c171856906de)) (q (ReplayFast.packedGroup 6 0x22c036837306aa01f204bc559012e216c88f86e90a2a47f44a2815d02c63a548ed83552552264203ed18310c10066399801d2abe1bd42ac893d01e6006200ac109002900660ae81631f7500560648355003a1f1400a801900fa0dcc1bf8907011705840b1812129bd01f68a783ad12b2203c8b6831a803345340b0816306e60e0c4ef8967202e048439c401582c600743e280c906aa058400c837307060dfc00a896702422a2c1a989f70eb2148483586e9227100563e280152cc2241a00ac01d0f8a2a2c00a8962803300740648355229900563b4857100fa16842ce80190b1e15a4090896f002a022c230968908865a94381408b82c6058409094df073603241b6809d0ed201f400e80b70b3a057400c858f05ae19ec22196a5011500562d0858f0029042609980c9803a04241b1851528a621944089593019104260ae81631d2901f600e87c506c601f44af890705060d8203ec36300fa0424097837f070624a2097c363051602741b68024821304840b0816300da537c1b683730516027203ed34d1245007600e807d269a247a06ec311054d01b63b4933c803b01dc0ae81631d2a01b400e80c904ee037207dc36304790376036876900fa52ac9a68906803b01dc07d851d0aca15c40b0815d003a049c09880c912de05e422d86d12d15007603b80fb0b420074009834328ba1c84a1992a701ba40fc09782f1021104be0ae81631d1903762cb80130916105c202407d816e2604036807d0e4204bc06e8077016e050407d40dd8956128c06e414192e601dc2ce816102ba163c4c386730cb605e405281311276517424f83d312ee11448088828825f129424d80dd92da2a3c4bb407d80ee16840ae858f02c61c0c8cd406d816e01b403e80dd025e050403b815d02c6051c74a80b700ee4cf40af80fb0a9615b40b0815d0b1e13540b3819d02df1b440bc4167930e1c4c485415f80ee05740b1919a81f716842c780fa828f01dc1d0890b02c2057400c815f02c6004c06280bd04c638841618e3c80db050409780dd00ee01f413b815d02c60ec403680f31d29050605b8991025e01f413b801d00160064009818f2cd104be06e8077016e05840b18373069204bc4c8837712cd04be0b0816301ba01dc1b98349016e04bc4a28389121504be0b0816300ee0dcc1a4838106f2241a06ec0b7130227ac06e8381123d037605b898106c627ac03e82770752202488f875b21e22794b398aab13aa03cc0a086e92292157c4da93a1171a267a03ec07d019304cc09880c880fb04bc4f5875b016e2604892836301ba05840ae81631d2a04ec09b807d0282279411191c1013a477c4ad4141ace65abc4ea407d926e0574005815f0026557c18888d500fa0652097c16102ba01dc2b280c7019204c477685a10b3a163cadb8475075e12ac33940fb8e1204ba06ec0dd00ee03ec064412f87ea3bb207dc07702ba058c0988e8c81bb05840af8f511e423dfc126891e819305840ae94f726d20272063c2431d86027205bc089013a16840b0815d02be163c0b180c901ba031c0b780b713a63694097816705be0b2c189870326ce3c6205bc0c7019202dc2d0858f028e0c4c5a9870301f6050409e8edc828f031c064814682df031c06480b7076a051a0b3c089013a0584005873a828f022404e816100161cec05b815d02be07442d0800b0b1e058c0a0813d1b8a05ecadb862708d21c2a097c16102ba057c0b189d31b4a0b7c7578ead03fa367a063c0dd016e022404e812f028e0f040634147825e037406480b71192093c156836b119d04be06e80c9016e022404e83b5025e232413d80b7076a03247bf412f8b3a05840ae815f0b1e058c0b38cb51cde24344e48ecb196619ec15682790666241a06ec0b701ba0ed40648089013a05840ae8163044604f467440dd8192022404e815d02be03740a3816f081216842c78703025e24fa0b7c089013a05840ae815f119a059c0f58902828f02dc1e08300825f05840ae86f51f3e3db40fc8f0a81f702dc044809d02c205740b18ec901f6368a06ec0c9016e022404e85a10b3a05840ae858f02c619d47648da301ba0c04187870301f73b14166813d19a103760b0815d15da197407d40c9878602da063c15d02be058c0b38eeb118e3aca05bc089013a031c1b380b702c2058c1a4890702c2057c9ce40c7811202741b38089013a05840ae8ecd07723f0a05bc089013a0d6c0b08163065101fe82f93cf028e07b2036c80b232a201c8a080cd02924744087401f8b0e4eba00dd3c502de0104123400d803600340978eef02a50056adb84dc801b007c044801b025e00342cd85950b1a0054a3e8eef01ba147c10289a1058e01fc33a86291a8201cc6c0401f803604bc2b4801f079a01b442e9557268a1372036d4c3003f04bc00d8eef13ce1564a3e851f13560f342b4955709ba03cc03984c68037031c036801f001a005424f807f0b1a1654064812f0c52006c03b859f0e020f347fc8d891fe23f842068359129626f4484401b803602dc064801f0112166c2c686751546061c04e812f00da58640b982e5093e26aa0b9c01f028b15cc12a40b7803604bc734898e8037007c03684a3016e006c2cf812f0b1a1c042cd89750ce602244768ffc816f2a8c00f401b888a032400f806d0036127c0a2401b8b1a166c339801f00ee167c0978701001a) (q (ReplayFast.packedGroup 6 0x128c25480e72c422a3c59040e78706157c2558123094601cc98f89051236245c07344978da204f2125d3e704951236050926289070e8c941445f86c6175a091c4a909460e0c09195d90995048e1c18c151332266c09141ff999a07fc0fd820919b107fe66981ff19e10e06123838126d1033e3ad80ce86a70d94727434780d20082157c077113a5174382420d8db61c0a0f0c34728e1077e0ef8caf197a085465b41df83be083410d8cd883bf33c41088cd2825735ec6c487731b09048e2af80e78eb6009e1b18027225e2382070c0e7024603846a14123842208546a440e79ac6353c1068d7881c3086c6ae40c982460d42028c391000e5a4c1b085cd025e07bc1b0969301921b7c02840c9abde51ac4f940b78cbe36ea046cc6918d61542028c12b07d603840ef80c903ca04acb4983eb03be3d8c1e4815b075a0d4c0e281ab072200ec0118361016e3cfc6b18f171f2a039c046840d00a217642d684830f3e4a94157886d03c22142070c3c7042e03821e3cdd103fe38321dbc3c106a70e4400383eb02561e2cb4983610b9a04bc0f7413b9916333c673412b825604ec1e386dd2d2617341b0845f0722001c20883b706a616041e095aa876f01dc1db815289070eb40c9839100765a4c1f581df1ac63e4478b8f9500a2485c2d6840d2549077e1c8803b1a2e0d846ca8023000e0eb4b498ddb0792377c2d9848d0b321b5c36f8dd302b6039c6ea81c5035637746db848300a217640f78dbd0c72077c912448d878e15a4af7448983865a3a241ce2b2d26345c32f8dda8903121c324447da1fe1ec406691d3255911ee35592f6853b173415b40838e6616bc35786fd053a174c24084030c0e020c43987d302d234746a544778e921344382447181121152235c57105ce0bc486985e30559118e68886b51a09118623590fc88bf1b7cadb42cb9fd23bfc1658fb288af0dac1ee426184c2197a22ac07702a5114688588d888975a4c23c40c99e6603241058dd284af0aac12b44499bda36741668e1083ef563c18441f383ee07ca06cc1f701b1111e0fb881e80ff07dc03f414183ee59f204ec1f70281006e0fb801a801b003404e44438aa6027216cc2d9013903e607c809c8313062404e443f8bba0272044c089013910ee0fb8456886307dc22a40f181e2027220cc1f70831019e0fb8066834f069c04e442d83ee34d2156c2ad0139104e0fb9682882307dc843440fac8a0272205c1f71cc910260fb921487eb07dc82d43eb83ee56e21f1c1f721090f860fb8cea87bf07dc7a243dd83ee516a14ec29d01390f460fb95a0879f07dc83c43cd83ee554a1e3c1f71f590ef60fb94fe877307dc78e43b583ee59021d6c1f721290eae0fb9246874f07dc986439983ee3bd21cbc1f7279d0e560fb87ec872307dc9af438babee02721c4d1df01390e060fb93ca86fb07dc443437983ee212a1b7d3e901390db60fb925a86d307dc9e2436183ee4d821afc1f708e10d560fb905e866707dc82e417783ee05da18dc1f720750c4e335809c847f08fc04e4237846e0272187c1f7210108ce119809c845708ac04e4235846a0272118c231013902d605a809c816702cc04e422d845a0272114c22901390886110809c844f089c04e40af815e027214fc1f7053d07b60fb81ec861b19a404e429985320272184c1f70cf5092e125809c860319c404e416d82da0272120c241013907a60f4809c83f3333418081fb03f232da180ccd3040232ba172c27f058a39ec1038d94852f0b146c9427f84fe374c0fd8dbe84ff084c1038f328373372c0dc8e87081607f473f84c31ea906e613f82971225036643e81b90da9003600680d885b3003416c40f1801a03c216fc00d085902b600680ac82eb00340ba42d7801a4ef207ac00d01e90b1e006962a855b0034a0842ab801a4642154c00d07550a8e0069156853b0034a75427b801a560213cc00d263109d6006950284c7003488a424f801a44a2126c00d29510916006904c84870034950423d801a336a091c00d024508ee006861e84730034969422f801a40f210ec00d23390866006917a840b003483741f1801a40b20f5c00d206907460069036832b00342d24021801a008203ec07d2799063e1688fd0824b04942bd889d067e36b43b584ff01d6040c090896f031e04c43f68178824b15ec44e833f01d636b43b5810309fe04844b784f324aa11640068015113a0cfc6d6858b0b2615ec0c7876b09fe03ac081812112de10dc0bc833d024a0164032824b011213cc92a83eb0142280c25087a483232bb432d8b5e831f15ec44e833f01d636b43b5810309fe04844b784f324aa16642c584f908be4b4433d94e70da210dc12084a10141062e1c5865682cf236c7f8401d9cfa00740b3418786d608ba0bdcf6d1d06130c7b24173999a337c0fe8c9e803b0b3400e41679d12365a0afd161088d051ea36958a82830034ac486750b3a18fcb15413d827a3bec6d9821f1e0d04f609e837d1fb904f610d82191c1904be2cc951d28d61c22084ce991f460b347e540c99eea37ac0fe8f48816f366c7404097a70e3642045d457191901f603e821d1f32083c03ece0b0422378a036cdc5294e04f476d95c51be60b2c6d3401d9e0a3dba00cc00d2aca005600a80b7003a00644c68369223625ec290906b0dd214542ac91fd128a025c49791451322) (ReplayFast.packedGroup 6 0xb246554177994e32941618ca28107005413a8e530a4a0a8c2b284ab02a212a403b81ff073a0b74b5a82ef05ce05dc1f1817f010604c40be9511218608c409784b4810701dc2b280150546149413a8e5302a207fc1ce96b505ba0bbc173817707c605fc0ed84ab010a0dcc25180cb0dd212a43578733010609dc36592a725ee1d6466594bb001e03cc20285d3032e067c0d783632dd506be68a8d251a4e09f4698419f86c650fa0cbc085032e067c1d488090fea0b6c0d78d55033235da0d7c25d04b1067e04280cb287e5bac6964197832e201c1d4943f147628e424c8a36832f1ffc8e98197145228ac516924d1425065e08d832c810701dc2b280150546149413a8e5302a207fc1ce96b505ba0bbc173817707c605fc255808505e2128c06584a90e4215c4125830d27da552436193bf015a1d94a5d8b830eae029c04288790196065c16180831f6a35ac7b98e4104be5b1a0cbc08501963544b6396eb05020fca0bfc22d04424bac2cc844282ef1c8403b817f02ee12dc12384a1008a571a0bbc01504ea394c29284ab09521c8403b817d02ee031c9f68b830d86164c163417f8aca12ac04284a30196005413a8e5302a212a435780770f021b2c368829f254e1d949758179026205f4a8887090b4e05fc0d78197058639847388e6d1a72398c0cf8264832f3a4469d8e67032e39da0d7c2c5059e3aec7708eb11dbe38741338d4482ff021421a817f2d8e3c9c21e93d504e105deaad8f831ca505ce32586d4811b0234677417187d608d2046c08d046a06f41e2829e82b315242a3809106a102360de84b9009641ec0ac817304665b64b1e83d1079e05dc0d781710a92151c2a284bd097e13d427b84f90a7213ac64b8213011a3264b1c832f057a0ba46668c9304c232120d7c4b9009641ec25e84bf19f607e463c92b71a020af4174840d1992067c522417182e606f41199695000e05c42c4820b03de33320bbc3d1097a12fc15f8c9103f2084c1058ccc82e712e425f95271bf505661b4823682775ab41128c028097012c09d969308e104ee02596930096012425c929f0a9212fc081836e815f02bc1478291180502be51e829314ad012e0578177009600ec0fb8ab1091204ea025c4eb09ea10bc2e181af02ee02bc0ac81f7061e0f3c025862502763d1c0b9421398fe32741668c8883f332b468382cd19c907de29c80af0a9206bc2388142835f12e425f952682ef12e425f952709ea13ac0bb842f0da60ed40e08089054d05de05785490a7258f40a140af89ea13ac0578e1b046a5a3421740af82b202bc0bb8088815f4d44020815d0a8e151425e84f509d607dc21795e70b8608ec0d783a70456194488180af052907de0ac84eb126a05dc0ae8041097e13dc05780212a3e5b2c18f8cee82ef573409b81f882b3057425f84eb02b205dc0209697074e170ca8f826882ef0564253854509ea14e42758479156200ec21783b51da205ca0acc54908e20dbc0228549118a0dba07ec1c10ea9007604488dd02b20074109808906fa0dac20880070d8a26bc32280fd0ad207dc276817681fb084c044801d06fa0dac2088017000e03f432283090b8a040c44e4213878a056600e808902b20dac1be41778c8a0c242e485c5113a0fdc081833f0972131a0acc0fd05d64f8404440fd803a19142688088803b0bac00e84db09420e040448361297603f40bb827f02b20a5c044817709b60e04175801d09420d84a5d80fd04260b920bbc159003a3d720acc01d05d602240ac89cf02b2007426d82eb09420e040448361297603f41728dd681fb022419980fd02ed056600e808909b6081c0fe8f8882af055c0ac815b1e190e0604484db05d600741c082eb09b6007404484a1077a4a7c0dc804f015602242628b530999007626d82eb01120dac0a084dd0b924f640288369061e0ef40048b53057e007473e84e303fa3df2271c01d1be5137604484db05d60f0448644db81121b4446e44d784fe37a20fdc1fb1b6910de21b8dcc899737242658df883f736dc0fd8db8886f37840fd8dfc87ef2274075833e85d70bac1e28c7126a2022409b8ecc85d74d441758137086d0bae09885c501120c2432088dd02824eac38493bf025e15a4290939f2516451c27e91e881db1d2c28282eb01d909a605880208403080413483f72829131e32281e107c1112e64a917921b50d1e1ca84c708950a6e2c483a6852b13e427a84bf068d0806100829484d338c4134821b053638c20b7c16f094113462e48308899b37046ea81fb1bdd132e0fd8ddc892f01dc24b4397841238320f6c395072e43740f644c9802e0024a0c4201899208241008efc89933b0410d8f5e898f1044003922684d73e241358de4898b006c25044c39d1e1e52151c7210a4a09d43aa41ff8e420a8c772858927da173436584b483f307e49a881fe87c707b408f83e307ba0df463b856500fe050a25dd37f0761080e1c183b12372201c405853322824654b36878481ef080c07b40f9816a03e2097c589025d11ce0208472896f429425044b5a7ca031a259c50f2419111e361942487bf12241ef41e18dca0782114c447045112b60db87cc89434da4120449d85da4d0a1b2c1630dbe06520bac15d02e9094609c825085170d9414540f1816603c2213c727084d030e0618499ad3a0532091cbb304aa2ea2073c4ab0246))))) (q (q (q (ReplayFast.packedGroup 6 0x37623788dc815b1594917409dadd6039c042c0711499020e39285250ea9020667b8cc10436342a030c74d01ca1d3a00bc1510102005c00a80830e42149403b85710aca03ec24d8085093e02b49948755047a4efc030809d0d42121c3c684250c5a00bc0bc40ad81f602b407e819c815b14943908081010603ec06e831501da005c042856500ee130c390869f2206122c1538087062204eca19839d155e57940bb8159015a034463a8c6d058631ca09dc769226e04ecaf18a730262226a07dc017010603ec0b5817502d6020c00f4175ac3e1c220b5c0fb002e1c843ca92f3254e1d943b387090b0e05d41ce40fb8aca1494040801501061c842e080fb058e06740c840fb8e4215942e080770a4a020400b8015010615c415380ed037616440b585eb04ae484c61d85250ae201dc0418015002e15943908081054e03b40dd816b0b8216442f5825724260c440c99709220612e426082770dd203ec0cb943306e606840e780f309aa11140f1943f033e0ea440487f505b64b747eb41e383c6392c71182c31c7d078e96e8e26832f1da4a5d86ab001e4d9207dc5250ae201dc0418015002e15943908081054e03b40dd816b0b8216442f5825724260c44881867f04ee05e432994f308ce116c252945d01e6049c4b787690f1a29cc07d943f032e392207dc0fb15da0d5c5e38a8f176106ee1178daf192a04a40bc41a18ae21e341ce812106a20e2c9b6419d8106020415383110e42130a0c8c557054d05d6040801501060a9c353831126520b1a09dc179037652ea07ec017002a1c842b085c10dfa08e2076c1bd01f902b66478c8105863222043c1cd073d02062b28081002e0054292807701da021c12580c7012a02b40ba81b3027612042129661003105d60ed80c704961c842b885c10dfa08e425a966126da11741a0413b815a020403b8087018e020c24d8c94815b020403b8087018e092c04a872125e64a9c3b381f4813b4a9c2a5801501061c8429293290eaa09ec16385e51ce5021e2928081002e0054041872100ee173409d8755010e4a9c163854b0a9e1d943b3870925d610b40d580ad07fe05fc26a93c2810f005c2e68081002a01dc2b880870936127c11c848720fa109c0ce8246810f005c292872102761d542e680ed0102054400a808300ee15c40ba84af0322091c1f5955b03260c440d5961f0e12021c0d0812904a208bc3b4878d0ba6578c53981e3013a0d5cadd41e39c723ce4789964f1f1506862b885250e4203b40418175095e020403b80170276064412380870a4a1c8409d8755002e020403b808301da05d42578191048e556c18880ed02a215c4128943f0ed21e3414341918e421d5471585cd0c965734050961f0d4e1094384961b08ca50ca0bac0170a4a1c8409d87551c5603b40ba817d819611fa0bac57102e904ee00b85cd01da020400a808300ee15c413c813b0c2a189c163817d048e5a040c88175095d0646243819c82fb094c24384248277005c2e680150e8e149404080830e4201dc97583ad081e164c16390b3093e094a076ccdf09720544041911b02750276576829315c20644181408181061494042808108de53ca042c5250106126ca7940818a4a020c03b808101da0904a7984a50342054404e8085062a476c821847e813b14940be8083002e027403b808101da0904a79845b094a06843a3831102a2020c0f18ee52cc245e4355841b03a5078e2b883410739068603b808101da090404e852502fa1c8400a80830eaa08f406581a1095e116c21282df0c2a021423f41a1802a08f429287210eaa15c425282630142068495340ed8a4a05f43908017002a01dc076875503c61d943b382432b2a52ea0f1c17d01da1494390875501064a9c8828dae82fb020c29e8927254d03b600b8e2b0e8e0204116809d0a4a005404180ed0dfa4ecca7992eb055a119c22d83110356234c03b8151002a1c84065817c832f065c0d7c1e30299065e1b1835d173105f62b880ff024e154405187690042100c2f9878d14e6029c0cf8d2f1b1a035c71a40ed8a4a005c040872127da005404194f317060c4c2c986a7058d027629280170e424fb49df40818a4a1c849f68083013900660ed84b4802f521c729801501061c8429280770ae205f40408019038a185430e831104f2086416381db048606bc25e90d3057203b40088017080a0aa424d819683b7192c31f80c6835f005472980190c2a18741638279290e071404080830a4a01dc12186a721a6126c19e8197a9e6031a00cc08102fa394c04187210a4a065c95381db2136441c8ed85890b1600620cbc08102fa394c04180770ed21d9c0cb85250a7a1d9c3b4854f0a8e02040be94871ca6005404180770ae20eec0d783bb0ae253cc2de841308d60e720edc08300ee4a9c84d86c105ee162425a41af896a0e742e18b94832f3b9436082f709690206a438e53010602020bfc0b508f105f6a438e53002a020c30d862704f242fc0418e530c36184c00a82c702fe149425294f300ee05f4123417f893e32520bec0831ca600541318627290e186c13c83bb054e184c1638525094a53cc39080770ae205f4063804b093e09420bec0950551020e2b281510952128c39080770ae2005413a8e5301061da4b30812123b64974aa480cb0d2a1b2c9bc90c906a24db48fa824b026205dc0cf8ce3196e) (ReplayFast.packedGroup 6 0x518a12dc1cf0676035c0dc41d18242074212cc02502a5068e01281a284af009400b815284930094a1982490ab506d600a800f000e4d6c0ff4187804a0e72048c1b503621d52044c091030e02240a84187830e543a048c1a1030e3e6a040c39500da0204048846d2001094e09681bb0d6207ea125ce0d1cb603446c241d9812a0a6c0f7401d803a07620bfc01d02fd05be00e816e80ef007403b4081803a02020edc01d03b502b600e80ac8277007409d4249803a420a095c01d0255091e00e83528483007424140c9803a032211ec01d06dd08ee00e87f284730074ac24125803a0492119c01d27a1062600e8188845f007421f422d803a3f0a115c01d1f81069e00e81a684530074a504225803a3d62111c01d0651086e00e8246842f0074b0e4215803a092a109c01d2975084600e93c2841f0074acb420b803a1242103c01d2335081600e84a0840300748e341ff803a08120e8c01d03a107f600e8fd683f700747ef4179803a05e2063c01d018d050e00e814283f300741a741f7803a0d320f9c01d1aed07b600e8f8683cb00741a841e3803a0d220efc01d1add073e00e8e00837700747ec41b9803a35ea0d6c01d1fc106ae00e8e4e834300747c4419f803a3f52044c2110259009600e808906ce00920c8c35b02ad061e10a82a080a300740288ef882ef0074250846f018d05d600e93d282e7047cadf416b8806141403285f282b716bc0cc90c482b300744fe836e82af00740124019803a092c0638019012a4bda0a8c01d1df5050637d8f80827f15cc12a84ab09522c5209ec01d0bda46b44a48178826f101c98941338b7e0d92096c01d1fb9042600e93e081df0074124402f803a01b404f809506360e54040802f003a3432053c53f0a9204840f6409f803a0c12036c01d027901460288f6b043e3742028c207072d00ae0cf801d88aa00ac05280ef0056029422a808900a20efc1db801c80a301441e1845480a300ac22a808900da07f47bf402b826e029c0288455011237d41df801d8056027c00e8368814f115409b80a7077e37d2028c13700a21154077c3c3014d014622a8089026e0eb402881bd1be903962068f6680db01b47a840e1832239e200ec01d276a2d4a053c06d044611c204fcab10055025e0e1841c805701b40158f9b03ca3792045c0a71fee3fd43598f9680ff027c0ad407da0ce226a036c47101c2056422a818708ae025c1b5835500fe0f043a780e500fa01b203fc3c100fe0dac1aa84572bc6102436f80ef073251c4045827280ff01441b5845702d6320c096807e812f115c04b836b2a3a06b204bc1330782042404b817481cb0fd408440e186d6115206cc56b068d029eb048f9b0d621adc7ce409d808a4302041cea71d521ac475240778b1e167433980e4809f18742e8403f8622020a00dc4a90a4a005c0a88077003600fc027817309461b4414f83cd02525ad41d1809d218e080204ec3dd012a10c2027c03f0036125a01fc01b00ee4f84053801b0952054403b813f007e013c2cc814103e6036404e889d12620c5204ec6df1d29013e053813f006e12ac00d801702a201dc02780d9013a0382027c0a7009e130425485250c8a2e0c18481570e4a4fb2053c04f0982006c25480770942031c0a08b8302ed013e00d84a9002a01dc05381410876013c2e381950c8a128425583ae809f12a405381410036149403b804f094205dc5c185611aa505de0b981310a4a01dc73586cd2d0905ce25484c8809f12a405381410036149403b8645061206842e293ed28fe1c941b381571b62013c24e80ad0811013e254804f00ee02ac6d4415780ee11cc09f40a7803601dc063824b027e00fc02180a6827f12a41bc40a780360364a2e80a681b301dc12580c70952149431196b50816036420c81d2814f01dc12580c70952106407084ab1d25006e292815100ee10b41ef813f079e0da4b4b81bb0daa006c1b680a6827f10b429280170c46073c0de81df140204fc2c485c90daa128c35640a786ce029a09fc5250c4610b40e781bd03be1d340d581932d2612a43998151002a01dc1af830f074e0aac00486352d0a05cc3228dcb027e06e40ab85ab009e02ac0bb81fb09ae0a2436c897d03c618fc21b41e38bb6213c854417382e6091a0efc42d095201dc39883910b9a0fac184800703de091a0e7c623056e173496a41bb853e0ed40de829d032d068625483db0611067e015826a833b3f441698e9c832f0704b3f41919d6e0b547984067812a019a0bfccb103be019a09fc4cb1eae3cf2084c051021204fc3c541779ba6378c1668d94827f0cdc114407da2c201f404b95410dca022c09f4097ab9e0b5404b415ba1ca07d2084c10902b6085c742416b82ee57ea0adc16b1b2d02de2b5817e805709dc7b8815b078e383401582151c1e38041b6833100a2363c7019693032e064412d8e07061e170c7048df5091206ac05b8d2082b7085c7e6848901ae3612015cf7104ee0f1c70686b30c6e085470080512d26384470385b10792065c0c98191061e162c2e1949b1c1237b42ea815b0db237d4925858503861bdc40a802b1a4106460228190832f5a541e88191a53211220c2c75b0cb606120bbc8d1041e08446f84175826e01f20b5cdf3059a379a0acc3c30b0104ee1d19341210503f61b9879714e503ee2dc85bb1fd503960ae8161018d)) (q (ReplayFast.packedGroup 6 0x404071400386f60a4c1d88807019a053405d87f705c2202c8ca880910565584abd8119022e14c42968115171a44341458033021e12ec287806f01a2000c1ab82b08007114c22785b30792000a019c56501e6050c052823d0562114c22785b3079200cc3cc881509660f62158cbc1002e2efa14bc2fb0dc60af2080c0a50635033e12c80cf002e04042b9830505620a5c54783568563033c00b857309360c12124c55f0561077e1b9824882ff10440bf410789f65942032c10700c9052e0a581de8033476c00c434b8c12073a100c20106950d168ed847a85830b04082417380860d3a03fc34500fd02c6058817281f716bc07d436f880e0fb21b6c40707d10dae2038630804f108401343698846009a1afc417004d01ee03d802685e3185c01342c58c36009a15ac42b004d0a8e20f802684f710a401342118a3e009a0f9c3fd004d05d61fd8026827f149c013413da84648aa080c0cf2902476c576837b259a033c00b934d1689033e88d8319027a033c3ad813f04f613848f2835f0f71033e18c813d04b2033c08082f1251a28343dc84e71522009c25282a3093e210c14b413fa03607ca067c121027e1ccc0c98319027a1d6c12c81f32bd60e4c80d80cf22be208427084e70e361c5c14b87cf11861e1c345849f058a0ad41b88026827f096418c813f0a3a04f42b98175060a1c4437a8a0901e608421afd5eb03e50d6e313802686af129401343559c06572c72a433386660d5406a80d71b190d5668d80d31a5d0d4e2a1814286a315c4395850485db0bb439f41259eb60494b24434f88d2427a1a6cff5069336142068fec81fb03f4082418b91ba01b2015c3eb005504161a4818b02090d261bb8104868f250401343378ae20cda19fcd371cae103472c433d9cb2160c7b3426384c63562017cc71005d0cee2178026866f1da40908460866b129c01343339abe37640688e34866308542e28328865f061c16f80f4865b17640cc934e86530854a968204863f127c013407980f2009a18dc0f302850c661b18156862b0fe4013430f8a46009a186c49b01950c262558026804b009485b40af804a02ba07ec02501f904ee012813a860b0094a5c4241804a09020c5c02503150b0601282c0820b00940824303804a156a17bc02507e10bc6012954285df0094a1f42eb804a5bfa174c02514e50b96012908885bf009480e42db804a2492166c02529450b26012954e858b00944c242b5804a262214fc025053d0a9e01282a6856700945fb42ad804a2fb2154c02517e90a8e0128bf2854300945f8429d804a2ff214dc02517f10a5e0128bfa852b00945ff4289804a2c22143c02514750a0e0128b9c85030094603427f804a2e7a13ec025180909ee0128a3e84f300945d24275804a289a139c025169509c60128b9a84d7009418f4265804a0e82123c02515e5082e0128b0683f3009458541f3804a2c3a0f6c025074507760128c1283af00945b44175804a303a0a9c025181504fe0128c02827b00946084123804a3032089c025174d04060128ba280cb009402c806503ad037e06f8d4c814f009418c4081804a12a40a94051810204a408080810a86029c0284101810211d433396930a8615242a7853f07c205d2040c4672d2604040bc821505660202080d69308ea00ba025c4b9009641ea07cc2d11b11037e6b582c303e502a60128b10810b086c10285c90ce500a68be813c804f009c01483350151009e12c80f9002e12a42b9802702461f14054402784b200a40548335004e128c13280cb015202fc123402784b200a40548335004e040406f801709462c7c0128027002e307c054837f0502032c089808505325adc1d195c2820302a49a6813e81bf12a401380a91862306425191db04ca57e458e95fd10860a04aec84df0f621ee408780df01e60294056402984b202a40148101269a077490e956115c50776054934d00520dec571410181f2005c39480a8805300a407cc0272afe02a2014c0a90f8a02a401482650d2e476c57a402981520d8c080820b101646549d680f301f200a45448bac8053040439987051516096412a87690a2e04841cd81f9015a07747518029092607b2105c0a903ba0eca07cca8b04b2147412a88091016447c8ca93ad01e617e437487770cba03e4056849b175107de32d812c820302a412c801702022ecc13594aa8203096400b89a90aca1cb42b886af0ed2145c090839b03ee0ad488d8c25097214741a1820b020209341228505080229ba135c2831639009e12c80270152039c4d189a508bd009e01381dd852602a2013c1dd0152243c488802683bb4d340544147aad60772013c383004e14b48dc40a984b20094054801717d6051c5f0826b04ca2c1405f915f0d1a2e82135c02504d62fac0a38be109462f9c32d955d160902a6012814701522f82135c025028e2f8400b80a981522fa20a3c49b004a09942548be7028e1a3c2284147804a051c5f5801717d209942548be704d62e6408d95b10f8e447c1ae86f523961ddc294869a84d700940a38beb002e2fa413284a917ce0e2c58280f30d12442c3dc93ac828f00942548be704ca00943c081472d55009e3ad8383004d09a6012970884cf009452d4265804a2f8c9a68b1684c3098412f42639e5e10347964061804a0182130c2d1059e3aaa12fcf0b02a20b4c73a425da6f2) (q (ReplayFast.packedGroup 6 0x3c11a823f0b9e012402c8031004a005c18f8194804b012c2e78049125a016494f8031001e08fc11a80cf00220c7c2b6808b0262094495e94c8804306ec35b81a080230164047400f84b2003c11b805902ba01242e7892d253e00c43ef804b061215b410894e727e242442a7812103e2049c07e81f300f20d0c012831f030e0462007c25900b2173c0248031041e016402485cf125a05743ef929f006202040328221037a06a400880210ada003c04f822c801f047c05184410a96525402c80490b9e24b40ae800f253e00440188211009608bc064829706be0be412e4011802203fc0ff40218ada00840f9831f0196060c18b806902420e2412087690f1e19244b7406980060ae40c380c280cb020402c85cf009200c43ef821b016207cc0a380cf04b205ac047831f011645e40348065002e1aa20b5c0590b9e0124018820e828f0c2412c40b18436020402c929f0b9e0124496815d03fe09d41264081a7f601663ef80490b9e057405a80b1001e0204067816b0716051c0df81c700f2017402c825906de40fc2fc833905560c4c04586ab0435051e23385cf009205ac05a8259028e09cc1c58081016200443ef835706de41ac83381ef001e02d4109838b02ba0b040d3821b037a06a4197835483df126ca8e801703de03b413f41ef819e0c5c3a081a9032b1aa4045416b84b207bc09380b120e2133c04080cf0b9e012449687df009605742338459093615440b581bf038e1d1404586e1032905ae008800f016a05740be8221037a07040d4830d062e05ac3b4902304e3000c19780c282d70044354816b03d6000cb3b8265018502c602482712cf2057402480b50b9e24b40ff827106de093423380b104f109fe0828265066509e60ae8049016a173c49681ff04e20dbc126821b04eb026c23f40b1844202c4139c30d04b109c61ab8258832b191c2f4819484af12a4153424785ca030a111c2a708fd083e18f80ca83a3074400142038612033a0f7c56d04b100760a881fd003a236a0cec0030187030c111414dadae380a061c14d0185065e0e5818e82eb0d740ab414d829a0c9a0b1c0d71b0d052e0b18161041e000c111814b029b0c941918f4a8297058c0b0820f00060c9c11141499f9a3f243588fce828f0c3c28e836e8233032c199411782ea0bc419d41158946033a089c6af054d04361498285051103761ac8288813f0d74001402f805e09640868113003603741f5809e8227043412c801b021a0a7c0cb802f022d0436098802f0226043408a811781ba027a08ac6d1013d0436086829e82270964098802f07d6044c1dc809e806f00dcb3c800f2831044e254933b0756027a086c1bd033a055a017c09503de16241d3802e8217022c36a80ce82030a1410540c383c6000a03ac53706a500ce1b182f6804b1c948688182800709640618033000601c40128017146a039c03a80ce8067000c019802504b2030c00b8a3501ce033c149820280eb051c509403384b2009414780750762201c0668565006604540a440758216030a012c259000609d4038810d09460c7c0678fbf0522180401282a71ac100960018275021a0c7c25180cf0a3200941e98075104e1e9c8f240258006043418f8fbf01861494080827104ea01c408983d504fe2404a35814d004a220c0a54113800609d4038810d063e3efc6bf410d8186005c089810104e2000c13a8283021a0c2406782912c65043654782828203000c13a807104b212a4067829106ae126c23e828280070964001810104e20d5c06180170226043406780732cce091a001c0c300060c441b183e4800704340678003018609cc12c801716b6051c56f410d8202020400180c3169e5adc12c410184b2030c08b810d0006005c08c8b5b01ce040208cc11701865adc00b8101863e040208bc259021a046406781170bea030c29282570622433c37480c3002e0a4c03982791606041419542798cb6157c039875b0eea342445842578186005c086807300062d6c4828ade821f0f54374810e8233043400181190185045e08682570cb6045a12bc10d0006030c067811984b25adc073801716b5045e149828a821b030c08b85f50c460d6c06780730cb6096408680c3002e0b242af85190f761efc88f86330eea105437483d307aa51fc13f410d822e17d4061835b0c46033c12c8017022614942b28073021a208c44686bd048d043628c841507a60f54086928904fd045e12c855f0186000c13983110e4a5adc00b8525019e044c16487530cb61ba43ba88ab2bd6091a001c0c304ae0b741818259022e000c25484a3061209c414180bf0931045e00180c304b2039c00b84a306122a3c5e5400384b2033c16e80c3002e0c0c00181132d560a0c18f80030186005c988811281870ac45808259022e0ac408c837f04f22efc251830901862f22158c25904f204640a283e684f309642548117822e033a08cc279022e0464067414d8fbe51a4aca9254823309642b984a904aa09c208bc2590232045c1f3857304aa0532145c6bf2d76224a0a6c117269a2c0208cc259022e0a4c1ab8073104a11f424d8bc8822f09e408b825904aa09c413c86f516ca0d5a08bca8b04f1043e2ae92748217005c0824101819e041413286a91fce5a7c342868715f1038e206833a817714e42a4814280df02d40184033901620348ca87b50216) (ReplayFast.packedGroup 6 0x2e009800b2cf1006612c857f004609641ab8fbf006207240e681bf0ad6010400280270072425c00c82ae804f09641ab80231f7e00c40e681bf032615b40208005088a59e401d8227008a021c0138745097a33343808cc1193e03ec07b4045806209dc12c83570936008c027821d00ba000c08282df1caa01140cf405d84b20aac27b80310076116c01183572cf201747df81c9037e15b42b58121049e0834397806e8077008c12c83572cf215b4020800502b202dc2a280270556083492a9070806300c42bf82588063008c01d8259093612a40678357009e01b42b68041004e1c34155821d0d5200c407980611c720444afc4061906a0432018c23d0716084c01880fd029900ee020803900760182028c0cf038e3b4472c86b71cb5013e02b920f2cf1008e12c849b0196096401184a90445011603980bd0ee20372011c04504b212a4067849b06ae010400280810196023c011804f00a202dc0bc8439011a1aa403f80b10496012c0e5818f05864b1c0998fa680975964358804a811b476c97980a708950146011808100820c4c090856b002a0c0412c856d08b6093c963808f044e126c02280cb0952033c1ab800500fe02c40cb8050809f0054040808f024201041c582590ada15ac27b804f08b60c041898227066e093c3978240809f008c02782590936032c03e80b0809f096424d80cb0952033c1ab8041000a08343a08301003e596402586b10699008e00a8081011e01140908041071609642b58005011a02dc21c802305b60aac39282292682013a011c041000a02dc21c856b25820bfc12c8017011e15fc1c581930122027c0e582430ea21b7c09d80f50046096424d80cb008a0d5c020844500fe092c46b87d70f5a391c03992f91a41027e00b803f02761d32046c017002a15b4020845b06020c4c113824f0482185401f408184b2126c00180cb06ba02c2030c1a702ed011612c8041000a01140ac838b046e000c1ae825a808b09642bf849b06ae12a42b68041000a023c11b80b705fe10e40408045011a5654030408d82ba05b415580ec808b09640478041000a08dc17f856b25820884093804502ba095c0b681bd035202348cf908b28fd02360f28270810302340e0836b0b860274022815d05561d44aca826f04860d9437e80e920e20202047c259093605f2036cc9f1952034c66f4051888a012c04785fb0c0203dc703840d1a41010602082690da20144033c02f00d90146020826900a20cd436986d1011a5a340ab834d0412087c047809f0146103467f80671c0d028e6908c7d00cd027e68280671c11023e7b280e51ab50106047809f011e0104112808f00820362047c08f08de0422047c177042a0254047409f813e076406c409f956203ba047c17f02ed022e7c98d65081a3e5a040c2ab0c2a090c1ad92b5071e079a024c1e90005011e1238002804f0c1cb3c402583c6067200cc74f0eaa1cc4155400d85da484c2828743014d001600282590612033c18f802706d2032c023800d0972342c0128d0302e61ac400f8d0e801b011c00682590aca001418f830906ae15b4013835f06d20a8c007808b0092061c16f801905e6141404082a680930964007800505460da41af80270ada0d5c184831f0aca0034023808b002e04849b6876902f2591c2a881310b121664a6980488117032c35481ed04ca042c17982f926da0a9c0ea902702f2060c17e80f0808f00340028259063e032c2b2830906ae15b41b4808b0b8e011c0189090801b001412c831f0196159418483570ada009c1af8369054600342e3808b011e0d5404f82e9020a1cb49ba409f82422132047c3ef02525a2a045c4b907de0092006c0cf001a13dc2a38d0b1a061e4435886a91a1d00360a580cb0aca033c01980a3003e027c001800d1caa022c04782ee813f0484115400d85820ba410c8351001a027c058c1b9035603440e740a380ca4094a8682e88067033c35482530066032c7fd8e5d0cb6022a047c35903ed022e05e80bf1641020617e81d480ff389c6a880d11b6501f6095834b01a20e12037c125253901a631f960e80cb3f8c7f386b11fc901262a6853b26b205cc0a140478b8e4a1201ec06104d500c62a7812105c900160028258804b327c63d80d1195100160078565004a171c233804900620014003803d008e0e241099529018a05bc03293f105ca1e4a032c213058209941aa404b9c1239640688d82804b159401285cb026e01241c48025026e172c02485650286047410980bb001e05e42b6899301fa0b9409b807c8093010c03740258aca003c012804902f206d40258389008e040c0758206809715b432781f500ca19340af804a80cb0584355834503ea061c2c482d68093010c05a836c804b003c01284590091012e082804a80b301fc0f0896e8097099416540498a3a41ac2b6812712de02d40bc851d20d603fc0249023040d01260f08206804b14748358131001e147483580470062162c0128049140603fc02582bf040d012e0bc80550a3a41ac07f8015097215942b681e9049a100410380cf057a0bb4931848104a6063c77840498a3a41ac02384b90aca15b400784a909460a64369803100c2162c13581311eb608cc246816e804b003c0c48215008600c41b685cb0a3a04c4835400f8092173c02c8031028e003a008c0d51b05003e12c8011019e)))) (q (q (ReplayFast.packedGroup 6 0x1d0c3a4804501da044a022c179019e1d1c0198053000615940da8038804f1d1c008802b006200cc398874902e200bc0298017004e01140d440278366009a022c083059e00ee7818f0902ba3c1a019c74728d615a401982130286047c0118191001e05e402280f701760192019c02f000900c600881c9022500ae00887470e9205cca26802b097e12e48ac80e280571d243a18011009e05cc3a3803b0056171437f80310392014c9ad9071002e031404c81310496002c019831e807703c4033402b802200ac01d8112808708ec00e403b8e921d0c008804f02e61d1c0e483112682014c00b816f01460c7c11d813100fe0b0c0398d6c8057004400a87430e8e00ac0a48031039206c4188934100a6005c0f68065001602fc0ef8b8b00b900c60898010805700542c882c70e9200443a3811306224d0439884d3024e010c0f680c301fe0192008c747002203c42e2817f000a00842e28149011e2e0c9df812f0ad2049c05b4021834e3382008c021011200143a487470e86008410a80c70216076c008802b007600c400b81068077085405987430e921d1c01d856f060e59e418f82588077337c68181591a1500ae07381b280230254085801101a204449f7849503650046071810b025204e4008833b00960c5400b80ac8023022c1a6833f02b20042010c02b001e1d1c71580510e92042ca3481b32c2604bc02d80210076022c0ac8fb71d4900ee3a3810b0e9200ea02dc05b2d26001202dc7471c560144085874928d204bc1a681b300770cec18a803a80a347d471587470e861d241b0810b00a2014e084804a80a315b4098847f0436026c247805e809f03b4aca40438192023c5c1402d800a010c0d7401f87b21bcc305400781e2001402880d9003e03c411382310172096423f8f1b00b6013c06e922d063e0d140039678803f00b433f80b901e200142d78231044e194c2ec819900a6352c19687d10fb209b406087db10aa485c16e806d1f26337409b814d111e007c2be81090c160f2c7c087150a1a13a200fc197031605bc00f84870161062e3c684252092062a06cc0f1000a014411882271bc9014605c80f1046205ac069838d1c0e05a43e887db1e3e36ec06c81b71be9012e0838005062a0d1a00dc051003500ce025801a8017006c005803280cb019400d41118016044400d40218042006a086c01b00160432084c00b0212006a02ac01b001601520d7c00b2831041e00d800b020d040600d800b02010416082801a8207006c005810281fb006c00580fc819f002c067801a810b002c042801a8353094c00d40298052006a041c083003501de00d800b00ed02be057801a830b061400d40ad815a006a0d3c463003503c600580f1003503be077801a80c7018c00d419fad82006a0cec00b0925037606e801a81b3036400d41138226006a068c0d10035066e005819a8197006c00580ca8193006c00580c88133026400d4197a80e006a0cacced003502de00d800b016d053e0a7801a8147028c00d418facce006a04fc00b013e006a0c6d6330035028600580a08317002c24040918036002c04841899072006a0c3cb650035023e005808f0035023600d800b0119020600580810035060e00582f482ff006c005941282fb436400d406180c2006a0bbd04f003505ce0058756809f013c00d416fa80a006a0b6c6b5003505ae148801a82cb0a3400d41618526006a0afc68500350576358801a82b31adc00d41538cba006a0a5c65b0035052600590b90035051e00582b2827b002c154403b8076006a018c031003504ee35c801a826f1aec00d41338c56006a092c5f700350486142801a823b1afc00d41158016082a079c3670259009e013801b80360962071c4f518f633f40718d0281cf04c4a35401b803603cc0738115023a005c9a68b34823b006c07380f30ae6047412a820300e60454629891900de57f4afc82a51665047600580f3003604549a68b2081e72a3c101401b8016080c08a801b151e0ab200dc203022a047400d96b90535006e08a811d0ae6095414e8017052a1494101801b0512001405e839328d203cc0d7411d84060594101883b0f9e1edc03995b1106a4bc407980a5000500de0058036816b002c150825502a501067cf81a10ee63e6a005c041016a002a08cc1f3067501463578050808f0c8402340338d5e00ca088c6af2709043635793b082131abc18540558d5e0152083c6af096104163578f1082071abc19840ff8642041207ec6af0651033e357818a810b1abc04240298d5e00a200dc01b019d01de3578076815f1abc05740f7864203f2056c6af020d000e056800281cf039c06740f58472000a078c6af11b903be357813c81d30b6400140e586420c0a06ec6af2a350366357818c81a31abc4a440cb8d5e0baa064c6af2d15030e100800281331abc04c40bf86420ba205dc32105c902de357909081630d0400140a38d5e490204fc6af2ca90246357952a811f1abca73408d8d5e5452040c6af29f501be8ed800280c31abc866405d83d6000a027c6af22f1011619086aa80771abc3534039864207d2018c6af0d45009e35786a480470484001401f86420e9200cce970375004e0e381cd0429002e020800504b20d5c011800b002600641898439016d004e12c83570936008c7df84a9019e0104180816d003e085479b81cd0291) (ReplayFast.packedGroup 6 0x1400885250f02004c0989469001225e40034013802a000c00580110a4a1e040a58fbf0026015470680211f36042c10d821501a6123c00d4021802a25e47df801302aa007c04381bf03921c8c38f82db000e05e43a78fe50dfe0394074401f802a03c406580ab006e3832005c003003e01e403d801106b6002c2b2856d004200041ed402182920dd42ce81f1016d007e00580910ca60044292800300d615942b68781063e0da4820801d003e063c144401f802a1d6c2af800300d6057c0c691111fde02bc3dc88ab0a1e463c3ba400b80060ad418f87810015004600a8025000500260a58014800700542b2800300e60084004814b005215fc0028d8507aa007c008951d0219008600a8525000601cc2b2856d0f0200240028d7f07aa052c6c28007003b51ac09380c8801303c40658d848007009c00e80a9002a0024002814b063e0c3c2b2856d0042000c2fa835b058a0a1c0b58071023a31ec6c28889016e4a34011400386761404001926e8053005400480051afd009e0a28014804b595c035818f0151008600a875b0abe052c09f8433030a067c2fa8829115611343ba83d30dd2140419d400d801a005200fc015028a09f200ac319002a051c08a801da2be40640be401982360e1c0a7401584b2005c09e86f50002061c08a80bd041e391a007c06907b60522006c319016a00340ca800d1516400c42c80cd262e02a2006d657063200340eb806f03ba400c42c95eb0151003618c855f22fe02a2004c14b01e2059418e802f1f35001e14081f900e6063a000c015000203c40794001802a0024001800d000e023c00081511e161bd437d80050022081c12f836304fa36b407585010622456400e83468003000c0048015001a00040038227011e003c002801f0032064c0e481b1004206b40a081fc8043081c2d7826105a236b47988d8905ba177a00fc1250b5e000c00e81c90362098c10b81090afe007c05382dd030203e200fc017007e1d340f68025093a098200ec109007a14941354019804e00f413584ef068d0006006801500060004003c12d24e23ff2000c00300120034007800d00020814001801d012205b400c8db31c1e001c0688d8e8033000c006801d02da0004069801905c6389c16881aa8033000c006801900020814a3d8fff03f60b4478440018006003400280011fe207f41688f008003000c00680010262097a000c00300120054006800500320074090816b0462029403580fb006a05a43e887d70fb21f6c3f1881b10aa007c1eb83d9026212b40bd80e10b06000406d87b30f6e092444a86f502b604ea00fc1690fa200d411880b3026212b4b3c804d00ae0384196833c803b06847cf82d11db1006600480050122003400180191f2e3e7c7c98d65293a3b642d58035034a500c16a87d70fb23a2c40d88550262007c10285d51f3a034423f4019800600640078091000600746c48d5105a206e200ec16d01aa00740108e271cbe04c416a8e168043111c014848f03a6410400b826a803b3ffc78482d502623aa200cc091040a003c0b6847f01a200b2007cff903760b44781400d8012000c00e800d00323e5c2e4823f012e382406b8d82801b000c0048015003a003c00693511ffa01040b08011059a140401081c3069a0d1a010c6fb015d00360018009002a007401585c902fe025c010803103423e7c66f800d05a63a2a018c16d005b058c707402b801e00ac1a481c31f7d00ae1a5801d008200b40e1802a805b0d2c02080270057035c095402784f600f200ac0090006194c00c81590082005400ec1bd022500560018009002a194c00c81590082009c01581130ca6054c00c800502b201040c981c9003a1dcc03e910302ed00ae0a98653003200140ac804102ba00f40e4823b2cb2440c03e401582a6000c3298009003200140ac8041004e005401e81c90262098411d401580060024329801902a6009c05981590082044c329801902a6001400881590082052c00a81c9022e046419d80e303e2140418a819d020e05dc2b280ee804f054c00280110296009c09f826b033a064c0b38f0a804f15fc0844011a4aa51fc08482108013000c00486530296009c0208161020100360938135016d0026001800d1ffa06b4048808f013e16f4322864100110036001800d0122023c04f85bd0c8a19040ab8009802a0d740e880f505ce36b415e826100120714851400d825a0b441698f07013a3a9a001c0030b7e004400681cb258e04ca013c1cb0225003603b80030b7e00440468705258e1d04a8e8707257a15a40998105038a084408180c7273e025412c856d014e091428283150335000e016800d019e0014001400d805a009c0088e2b037a0234963951d010a11fc068810a80070964016801100560034a2e80032696020401c8178801b00ac013802d020606c40e482590ada004423b80e3002a023438292c7014e09340bc82dd068a018401d800d02320d34b2c803102ba037a018c263069a0aecb2c400d80221c1402c800d090a0282015c027005a040c0e482590aca15b40c98011023e00ac0bc804306ba0122016c13104b200442b685650e0a0d0c25c851d09b21b74049802c8057171404084b9016d009e13580118056004401380f10b8a060c047817f044e0524320864300ea2e0c4b7802320a6011a013c027002200ac01880330e62)) (q (ReplayFast.packedGroup 2 0xc7c03780190151001e002800d063e075c03980630151001600a814b001a15cc12a829d031202a2001c259002a004429280030aca15b43c0800b0a323efc02a801f000a0024329801d001e1d6c00083db002603f40e6874f021e001a009c1c7056d003e05996790802015c000800e80130054001800b003e) (q (ReplayFast.packedGroup 1 0x42b48521000d000e00a82670046001400181230ada159429280012236052c140800781923f32002c0051516005412a8005801a001c00181dd000a) (ReplayFast.packedGroup 0 0x18c8175002a099c0118005000615c400b81a30296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34139 : (runProg 6 (evenMask 217) (s34139,get4 s34139 0) p34139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h16 h26 h28 h62 h64 h76 h78 h79 h80 h87 h90 h104 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u15 (R u12 Z519 12) 15) 43)
  have good : Claims4 f s34139 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1100,Z5317,Z1100,Z1100⟩,⟨(R u107 Z1828 107),Z5774,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R (R Z7008 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R Z190 u72 72),Z3816,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1209 8),Z5446,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2020 u40 40) u47 47),Z6042,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2790,Z7223,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z503 78),Z4356,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,(R Z5539 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2238 107),Z6674,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2993 u126 126),(R (R Z7473 u64 64) u128 128),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z960,Z4570,Z960,Z960⟩,⟨Z1581,Z5690,Z1581,Z1581⟩,⟨(R u49 Z2490 49),Z6874,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,Z7653,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,Z5352,Z1122,Z1122⟩,⟨(R u104 Z1875 104),Z5802,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2671,Z7074,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1249 u87 87),Z5464,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u104 Z2081 104),(R (R Z6100 u64 64) u128 128),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2830,(R (R Z7264 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4404 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,(R Z5559 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2271 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3031 107),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1001,Z4604,Z1001,Z1001⟩,⟨(R (R Z1622 u79 79) u87 87),Z5712,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u113 Z2519 113),Z6933,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3327,(R Z7688 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,Z5382,Z1142,Z1142⟩,⟨(R u109 Z1936 109),Z5831,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2712 113),Z7123,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3885,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1306,Z5485,Z1306,Z1306⟩,⟨Z2155,(R (R Z6346 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2867,Z7415,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z717 78),Z4504,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1506,(R Z5578 u87 87),Z1506,Z1506⟩,⟨(R u109 Z2320 109),Z6779,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,Z7576,Z3080,Z3080⟩⟩,⟨⟨Z1028,Z4639,Z1028,Z1028⟩,⟨(R u80 Z1663 80),Z5731,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2551 113),(R Z6961 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3437,(R Z7739 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1159,Z5411,Z1159,Z1159⟩,⟨Z1976,Z5863,Z1976,Z1976⟩,⟨(R u62 Z2751 62),Z7188,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4315 u87 87),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R (R Z1381 u11 11) u28 28),(R Z5522 u87 87),(R (R Z1381 u11 11) u28 28),(R (R Z1381 u11 11) u28 28)⟩,⟨(R u43 Z2213 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2930 113),Z7439,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4540,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1530 26),Z5665,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2356 109),Z6824,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3117 45),(R (R Z7611 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1046,Z4691,Z1046,Z1046⟩,⟨Z1771,Z5753,Z1771,Z1771⟩,⟨(R u113 Z2602 113),Z6979,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R (R Z7796 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,Z5322,Z1104,Z1104⟩,⟨Z1840,Z5779,Z1840,Z1840⟩,⟨Z2651,(R (R Z7030 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨(R u8 Z1215 8),Z5450,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 Z2026 104),Z6058,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2797,Z7234,Z2797,Z2797⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4380 u87 87),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1411,(R Z5544 u87 87),Z1411,Z1411⟩,⟨(R u43 Z2243 43),(R (R Z6697 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7487 u64 64) u128 128),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z983 u87 87),Z4575,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1587,Z5695,Z1587,Z1587⟩,⟨(R u113 Z2507 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3237 u47 47),(R (R Z7659 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,Z5364,Z1126,Z1126⟩,⟨(R u104 Z1881 104),Z5808,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2675,Z7086,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z260 8),Z3868,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1253 u72 72),Z5468,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u104 Z2089 104),(R (R Z6166 u64 64) u128 128),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R Z2837 u87 87),(R (R Z7291 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4418 u87 87),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1477,(R Z5563 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2299 45),Z6737,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R (R Z7538 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1016,Z4610,Z1016,Z1016⟩,⟨(R (R Z1646 u16 16) u28 28),Z5717,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2523 49),Z6937,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,Z7697,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5386,Z1146,Z1146⟩,⟨Z1950,Z5840,Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z7137,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4258 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1315 26),Z5493,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2178,Z6386,Z2178,Z2178⟩,⟨Z2873,Z7423,Z2873,Z2873⟩⟩,⟨⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),Z4518,(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47)⟩,⟨Z1513,(R Z5585 u87 87),Z1513,Z1513⟩,⟨(R u109 Z2324 109),Z6784,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3094,Z7584,Z3094,Z3094⟩⟩,⟨⟨Z1032,Z4656,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5735,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),Z6966,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R (R (R Z7762 u28 28) u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨Z1163,(R Z5420 u87 87),Z1163,Z1163⟩,⟨(R u104 Z1982 104),Z5954,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2764,(R Z7192 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4330,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5526 u87 87),Z1388,Z1388⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),(R Z6556 u28 28),(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,⟨Z2946,(R Z7444 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z906,Z4552,Z906,Z906⟩,⟨Z1547,Z5669,Z1547,Z1547⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6830,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3147 109),Z7628,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1076,Z4705,Z1076,Z1076⟩,⟨Z1779,Z5758,Z1779,Z1779⟩,⟨(R u113 Z2612 113),Z6983,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3524,(R (R Z7817 u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5328 u87 87),Z1108,Z1108⟩,⟨(R Z1859 u40 40),Z5785,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2659,(R (R Z7036 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1220 8),Z5455,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2034,Z6068,Z2034,Z2034⟩,⟨Z2809,Z7245,Z2809,Z2809⟩⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u28 28),(R Z4387 u87 87),(R (R u12 (R Z589 u11 11) 12) u28 28),(R (R u12 (R Z589 u11 11) 12) u28 28)⟩,⟨Z1448,(R Z5548 u87 87),Z1448,Z1448⟩,⟨(R u43 Z2247 43),(R (R Z6708 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),Z7501,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z988 u87 87),Z4586,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u15 Z1591 15),Z5701,(R u15 Z1591 15),(R u15 Z1591 15)⟩,⟨(R u113 Z2511 113),Z6902,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3260 u128 128),Z7669,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z5369,Z1131,Z1131⟩,⟨Z1890,Z5815,Z1890,Z1890⟩,⟨Z2679,Z7103,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z282 78),Z3876,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1280,Z5473,Z1280,Z1280⟩,⟨(R u104 (R Z2099 u72 72) 104),Z6304,(R u104 (R Z2099 u72 72) 104),(R u104 (R Z2099 u72 72) 104)⟩,⟨Z2841,Z7400,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4480,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1494,(R Z5568 u87 87),Z1494,Z1494⟩,⟨(R u45 Z2310 45),Z6743,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3047,(R (R Z7566 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z1020,Z4620,Z1020,Z1020⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5721,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),Z6944,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3392,(R (R Z7704 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1151,Z5396,Z1151,Z1151⟩,⟨(R Z1966 u40 40),Z5849,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2731,Z7149,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z354 8),Z4272,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1325 26),Z5498,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,(R Z6456 u28 28),Z2197,Z2197⟩,⟨(R u104 Z2882 104),Z7429,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4524,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1517,Z5656,Z1517,Z1517⟩,⟨(R u109 Z2328 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3101 u128 128),(R (R (R Z7596 u28 28) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1037,Z4664,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5740,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,(R (R Z6970 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3488,(R (R (R Z7768 u28 28) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3793,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1167,(R Z5425 u87 87),Z1167,Z1167⟩,⟨Z1986,Z5984,Z1986,Z1986⟩,⟨Z2779,Z7199,Z2779,Z2779⟩⟩,⟨⟨Z455,Z4343,Z455,Z455⟩,⟨Z1392,(R Z5531 u87 87),Z1392,Z1392⟩,⟨(R u107 Z2229 107),Z6586,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u26 Z2956 26),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z931 u90 90),Z4556,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5679,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6844 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u62 Z3163 62),Z7635,(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨(R Z1091 u87 87),Z4712,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1784,Z5763,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z6997 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3551,(R (R Z7832 u64 64) u128 128),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,(R Z5335 u87 87),Z1112,Z1112⟩,⟨(R u104 Z1869 104),Z5793,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2665,Z7069,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z231 65),Z3858,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1240,Z5459,Z1240,Z1240⟩,⟨(R u104 Z2076 104),Z6082,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2818,(R Z7253 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R Z4394 u87 87),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5554 u87 87),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6722,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u43 Z3015 43),Z7510,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z993,Z4593,Z993,Z993⟩,⟨Z1605,Z5708,Z1605,Z1605⟩,⟨(R u113 Z2515 113),Z6908,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z7683,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,Z5374,Z1136,Z1136⟩,⟨(R u109 Z1924 109),Z5825,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R Z1301 u90 90),Z5478,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6316,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7411,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4496,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1498,(R Z5573 u87 87),Z1498,Z1498⟩,⟨(R u109 Z2314 109),Z6749,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7570,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1024,Z4633,Z1024,Z1024⟩,⟨Z1656,Z5726,Z1656,Z1656⟩,⟨(R u49 Z2531 49),Z6950,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3432,(R (R Z7729 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z5405,Z1155,Z1155⟩,⟨(R u104 Z1970 104),Z5856,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u62 Z2745 62),(R (R Z7166 u64 64) u128 128),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4300,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5503,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2203,Z6478,Z2203,Z2203⟩,⟨(R u49 Z2902 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4530,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 Z1523 62),Z5660,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6805 u64 64) u128 128),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3105,Z7601,Z3105,Z3105⟩⟩,⟨⟨Z1041,Z4680,Z1041,Z1041⟩,⟨Z1755,Z5746,Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6974,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R (R Z7790 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z177,Z3800,Z177,Z177⟩,⟨Z1202,(R Z5430 u87 87),Z1202,Z1202⟩,⟨Z1994,Z6014,Z1994,Z1994⟩,⟨(R Z2784 u126 126),(R (R Z7214 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4350,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1398,(R Z5535 u87 87),Z1398,Z1398⟩,⟨(R u107 Z2234 107),(R (R Z6600 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7459,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z936,Z4564,Z936,Z936⟩,⟨Z1576,Z5686,Z1576,Z1576⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6852,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7644 u28 28),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z1096,Z4728,Z1096,Z1096⟩,⟨(R u107 Z1815 107),Z5768,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2639,Z7004,Z2639,Z2639⟩,⟨Z3574,(R (R Z7848 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5318,Z1101,Z1101⟩,⟨(R u107 Z1830 107),Z5775,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2648,(R (R Z7015 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R Z191 u76 76),Z3817,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1210,Z5447,Z1210,Z1210⟩,⟨(R (R Z2021 u40 40) u47 47),Z6044,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2793,(R (R Z7226 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4374 u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1408,(R Z5541 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2240 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (R Z7482 u64 64) u128 128),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z970,Z4572,Z970,Z970⟩,⟨(R u15 Z1582 15),Z5692,(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R u49 Z2495 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7655,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨Z1123,Z5358,Z1123,Z1123⟩,⟨(R u104 Z1876 104),Z5803,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2672,Z7075,Z2672,Z2672⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨(R (R Z1250 u72 72) u87 87),Z5465,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u104 Z2083 104),Z6110,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2834,(R (R Z7271 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u109 Z663 109),(R Z4406 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1467,(R Z5560 u87 87),Z1467,Z1467⟩,⟨(R u107 Z2273 107),Z6731,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3033 107),Z7531,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1002,Z4605,Z1002,Z1002⟩,⟨(R (R Z1623 u79 79) u87 87),Z5713,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u113 Z2520 113),Z6934,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3328,(R Z7693 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,Z5383,Z1143,Z1143⟩,⟨Z1939,Z5834,Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z7124,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1312 26),Z5487,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2175,(R (R Z6348 u64 64) u128 128),Z2175,Z2175⟩,⟨(R u104 Z2869 104),Z7419,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u78 Z722 78),Z4512,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1507,(R Z5580 u87 87),Z1507,Z1507⟩,⟨(R u109 Z2321 109),Z6781,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3082,(R (R Z7577 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z1029,Z4640,Z1029,Z1029⟩,⟨(R u80 Z1665 80),Z5732,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2552 113),Z6962,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,(R (R (R Z7740 u28 28) u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,Z5414,Z1160,Z1160⟩,⟨Z1979,Z5865,Z1979,Z1979⟩,⟨(R u62 Z2754 62),Z7189,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4316 u87 87),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R Z1383 u11 11) u28 28),(R Z5523 u87 87),(R (R Z1383 u11 11) u28 28),(R (R Z1383 u11 11) u28 28)⟩,⟨(R u43 Z2216 43),Z6498,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),Z7440,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4542,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5666,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2357 109),Z6825,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3121 45),Z7614,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1064,Z4696,Z1064,Z1064⟩,⟨Z1772,Z5754,Z1772,Z1772⟩,⟨(R u113 Z2603 113),Z6980,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3517,(R (R Z7811 u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5323,Z1105,Z1105⟩,⟨Z1851,Z5780,Z1851,Z1851⟩,⟨Z2652,Z7032,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,Z5451,Z1216,Z1216⟩,⟨(R u104 Z2028 104),(R Z6062 u28 28),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2802,(R (R Z7237 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R Z4382 u87 87),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨Z1412,(R Z5545 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2244 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R Z7488 u64 64) u128 128),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R Z984 u87 87),Z4576,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u15 Z1588 15),Z5697,(R u15 Z1588 15),(R u15 Z1588 15)⟩,⟨(R u113 Z2508 113),Z6892,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3250,Z7663,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,Z5365,Z1127,Z1127⟩,⟨(R u104 Z1882 104),Z5810,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2676,Z7087,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z263 8),Z3873,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1254,Z5469,Z1254,Z1254⟩,⟨(R u104 Z2092 104),Z6198,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2838 u87 87),(R (R Z7292 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4420 u87 87),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1489,(R Z5565 u87 87),Z1489,Z1489⟩,⟨(R u45 Z2300 45),(R Z6738 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1017,Z4612,Z1017,Z1017⟩,⟨(R (R Z1647 u28 28) u64 64),Z5718,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2524 49),Z6938,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z7701,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨Z1147,Z5387,Z1147,Z1147⟩,⟨Z1962,Z5842,Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z7138,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4260 u87 87),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1316 26),Z5494,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2193,Z6414,Z2193,Z2193⟩,⟨(R u104 Z2876 104),(R Z7424 u28 28),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z4520,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨Z1514,Z5653,Z1514,Z1514⟩,⟨(R u109 Z2325 109),Z6786,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3098,(R (R Z7587 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z1033,Z4657,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5737,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),Z6967,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,(R Z7764 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨Z1164,(R Z5422 u87 87),Z1164,Z1164⟩,⟨(R u104 Z1983 104),Z5956,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2770,Z7193,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5527 u87 87),Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z6562 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2947 62),(R Z7445 u28 28),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z921,Z4553,Z921,Z921⟩,⟨(R u78 Z1548 78),Z5671,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6834,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3150 109),(R (R Z7629 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1077,Z4706,Z1077,Z1077⟩,⟨Z1780,Z5760,Z1780,Z1780⟩,⟨(R u113 Z2613 113),Z6988,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3525,Z7825,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,(R Z5329 u87 87),Z1109,Z1109⟩,⟨(R Z1862 u40 40),Z5787,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2662,Z7044,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u8 Z1221 8),Z5456,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2038,Z6070,Z2038,Z2038⟩,⟨Z2810,Z7246,Z2810,Z2810⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R Z4388 u87 87),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨Z1457,(R Z5550 u87 87),Z1457,Z1457⟩,⟨(R u43 Z2248 43),(R (R Z6709 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3007 43),Z7504,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z989,Z4588,Z989,Z989⟩,⟨(R u15 Z1592 15),Z5702,(R u15 Z1592 15),(R u15 Z1592 15)⟩,⟨(R u113 Z2512 113),Z6904,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3261 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1132,Z5370,Z1132,Z1132⟩,⟨(R u45 Z1892 45),Z5818,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2680,Z7109,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z290 78),Z3878,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1292,Z5475,Z1292,Z1292⟩,⟨(R u104 (R Z2100 u72 72) 104),(R Z6310 u28 28),(R u104 (R Z2100 u72 72) 104),(R u104 (R Z2100 u72 72) 104)⟩,⟨Z2844,(R Z7401 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4484,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1495,(R Z5569 u87 87),Z1495,Z1495⟩,⟨(R u45 Z2311 45),Z6744,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3052,Z7567,Z3052,Z3052⟩⟩,⟨⟨Z1021,Z4624,Z1021,Z1021⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5722,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3393,(R (R Z7711 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1152,Z5400,Z1152,Z1152⟩,⟨(R Z1967 u40 40),Z5851,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2734,Z7150,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z356 8),Z4280,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1326 26),Z5499,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2200,Z6458,Z2200,Z2200⟩,⟨(R u104 Z2885 104),Z7430,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4525,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1518,Z5657,Z1518,Z1518⟩,⟨Z2329,Z6794,Z2329,Z2329⟩,⟨Z3102,Z7597,Z3102,Z3102⟩⟩,⟨⟨Z1038,Z4672,Z1038,Z1038⟩,⟨Z1731,Z5742,Z1731,Z1731⟩,⟨Z2575,Z6971,Z2575,Z2575⟩,⟨Z3489,Z7772,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3794,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1168,(R Z5426 u87 87),Z1168,Z1168⟩,⟨Z1987,Z5986,Z1987,Z1987⟩,⟨(R Z2781 u126 126),Z7200,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z459,Z4344,Z459,Z459⟩,⟨Z1393,(R Z5532 u87 87),Z1393,Z1393⟩,⟨(R u107 Z2230 107),Z6588,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2958 62),Z7453,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z932,Z4558,Z932,Z932⟩,⟨Z1572,Z5682,Z1572,Z1572⟩,⟨Z2435,(R Z6846 u28 28),Z2435,Z2435⟩,⟨(R u62 Z3176 62),Z7638,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z1093,Z4718,Z1093,Z1093⟩,⟨(R u43 Z1789 43),Z5764,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z6999 u28 28),Z2626,Z2626⟩,⟨Z3561,Z7844,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,(R Z5336 u87 87),Z1113,Z1113⟩,⟨(R u104 Z1870 104),Z5795,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2668,Z7070,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,Z5460,Z1242,Z1242⟩,⟨(R u104 Z2077 104),Z6088,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2819,(R Z7255 u28 28),Z2819,Z2819⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R Z4395 u87 87),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5555 u87 87),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6723,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u43 Z3016 43),(R (R Z7511 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z995,Z4595,Z995,Z995⟩,⟨Z1611,Z5709,Z1611,Z1611⟩,⟨(R u113 Z2516 113),Z6913,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,(R (R Z7684 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,Z5375,Z1137,Z1137⟩,⟨(R u109 Z1925 109),Z5827,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),Z7119,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3882,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R Z1302 u90 90),Z5480,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6332,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7412,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4498,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1501,(R Z5574 u87 87),Z1501,Z1501⟩,⟨(R u109 Z2315 109),Z6753,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7571,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1025,Z4635,Z1025,Z1025⟩,⟨(R u80 Z1657 80),Z5727,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2532 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3433,(R (R Z7732 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1156,Z5407,Z1156,Z1156⟩,⟨(R u104 Z1972 104),Z5857,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u62 Z2748 62),(R (R Z7169 u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4312,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5505,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2204,Z6480,Z2204,Z2204⟩,⟨(R u113 Z2921 113),(R Z7434 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1524 26),Z5662,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2334 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7603,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z1042,Z4684,Z1042,Z1042⟩,⟨Z1756,Z5747,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6975,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,Z7792,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z183,Z3810,Z183,Z183⟩,⟨(R u8 Z1204 8),Z5443,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1996,(R (R Z6026 u64 64) u128 128),Z1996,Z1996⟩,⟨(R Z2785 u126 126),Z7215,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u12 Z474 12),Z4352,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1399,(R Z5536 u87 87),Z1399,Z1399⟩,⟨(R u107 Z2235 107),Z6638,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7460 u64 64) u128 128),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z941,Z4566,Z941,Z941⟩,⟨(R u15 Z1578 15),Z5687,(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z6855 u64 64) u128 128),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7648 u28 28),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z1097,(R Z5313 u87 87),Z1097,Z1097⟩,⟨(R u107 Z1818 107),Z5770,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2640,Z7005,Z2640,Z2640⟩,⟨Z3575,(R (R Z7850 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,Z5320,Z1102,Z1102⟩,⟨Z1833,Z5776,Z1833,Z1833⟩,⟨Z2649,Z7018,Z2649,Z2649⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3818,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u8 Z1211 8),Z5448,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u104 Z2023 104),Z6046,(R u104 Z2023 104),(R u104 Z2023 104)⟩,⟨Z2795,(R Z7228 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z554 107),(R Z4376 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1409,(R Z5542 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2241 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z7484,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z971,Z4573,Z971,Z971⟩,⟨(R u15 Z1584 15),Z5693,(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R u49 Z2505 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7656,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,Z5362,Z1124,Z1124⟩,⟨Z1879,Z5804,Z1879,Z1879⟩,⟨Z2673,Z7078,Z2673,Z2673⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R (R Z1251 u72 72) u87 87),Z5466,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u104 Z2086 104),Z6126,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R Z2835 u87 87),(R (R Z7286 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4408 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1468,(R Z5561 u87 87),Z1468,Z1468⟩,⟨(R u107 Z2274 107),Z6733,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3035 107),Z7534,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1005,Z4607,Z1005,Z1005⟩,⟨(R (R Z1624 u79 79) u87 87),Z5714,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u113 Z2521 113),Z6935,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,(R Z7695 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,Z5384,Z1144,Z1144⟩,⟨Z1943,Z5836,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z7135 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4254,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1313 26),Z5489,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2176,(R Z6364 u28 28),Z2176,Z2176⟩,⟨Z2870,Z7421,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z738 15),Z4514,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1509,(R Z5581 u87 87),Z1509,Z1509⟩,⟨(R u109 Z2322 109),Z6782,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3092,(R Z7578 u28 28),Z3092,Z3092⟩⟩,⟨⟨Z1030,Z4648,Z1030,Z1030⟩,⟨(R u80 Z1668 80),Z5733,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2553 113),Z6963,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R Z7744 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,Z5416,Z1161,Z1161⟩,⟨(R u104 Z1980 104),Z5867,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2757,Z7190,Z2757,Z2757⟩⟩,⟨⟨Z406,Z4326,Z406,Z406⟩,⟨(R (R Z1385 u11 11) u28 28),(R Z5524 u87 87),(R (R Z1385 u11 11) u28 28),(R (R Z1385 u11 11) u28 28)⟩,⟨(R u43 Z2217 43),Z6518,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2937 113),Z7442,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,Z4544,Z883,Z883⟩,⟨(R u62 Z1534 62),Z5667,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6828 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7617 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1065,Z4698,Z1065,Z1065⟩,⟨Z1774,Z5755,Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3519,(R (R Z7814 u64 64) u128 128),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,Z5324,Z1106,Z1106⟩,⟨Z1853,Z5782,Z1853,Z1853⟩,⟨Z2653,(R (R Z7033 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1217 8),Z5453,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u104 Z2029 104),(R Z6064 u28 28),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2807,(R Z7238 u28 28),Z2807,Z2807⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R Z4384 u87 87),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1444,(R Z5546 u87 87),Z1444,Z1444⟩,⟨(R u43 Z2245 43),(R (R Z6700 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,Z7490,Z2999,Z2999⟩⟩,⟨⟨(R Z985 u87 87),Z4578,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u15 Z1589 15),Z5698,(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨(R u113 Z2509 113),Z6893,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3252,Z7664,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5366,Z1128,Z1128⟩,⟨Z1883,Z5811,Z1883,Z1883⟩,⟨Z2677,Z7098,Z2677,Z2677⟩⟩,⟨⟨(R Z272 u14 14),Z3874,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1255 26),Z5470,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u104 (R Z2097 u72 72) 104),Z6218,(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨(R Z2839 u87 87),Z7398,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z703 78),Z4472,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1490,(R Z5566 u87 87),Z1490,Z1490⟩,⟨(R u45 Z2301 45),Z6739,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R (R Z7551 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1018,Z4617,Z1018,Z1018⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5719,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z6939,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,Z7702,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨Z1149,Z5389,Z1149,Z1149⟩,⟨(R Z1964 u40 40),Z5844,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2725 113),Z7141,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4266,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1317 26),Z5495,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2195,(R (R Z6446 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u104 Z2878 104),Z7425,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),Z4521,(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47)⟩,⟨Z1515,Z5654,Z1515,Z1515⟩,⟨(R u109 Z2326 109),Z6788,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u128 128),(R Z7593 u28 28),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1034,Z4659,Z1034,Z1034⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5738,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z6968,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R (R (R Z7765 u28 28) u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3773,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1165,(R Z5423 u87 87),Z1165,Z1165⟩,⟨(R u104 Z1984 104),Z5970,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2773,Z7197,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),Z4340,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z5528 u87 87),Z1390,Z1390⟩,⟨(R u107 Z2227 107),(R Z6564 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2949,(R Z7449 u28 28),Z2949,Z2949⟩⟩,⟨⟨Z922,Z4554,Z922,Z922⟩,⟨(R u78 Z1553 78),Z5675,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6838 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),(R (R Z7632 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z1089 u87 87),Z4707,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1781,Z5761,Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3536,(R (R Z7829 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,(R Z5331 u87 87),Z1110,Z1110⟩,⟨(R Z1863 u40 40),Z5789,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2663,Z7049,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1223,Z5457,Z1223,Z1223⟩,⟨Z2041,Z6072,Z2041,Z2041⟩,⟨Z2815,(R (R Z7247 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z618,(R Z4392 u87 87),Z618,Z618⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5551 u87 87),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6713,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u43 Z3009 43),Z7507,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z990,Z4589,Z990,Z990⟩,⟨Z1599,Z5704,Z1599,Z1599⟩,⟨(R u113 Z2513 113),Z6905,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3262 u128 128),Z7678,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,Z5372,Z1133,Z1133⟩,⟨(R u45 Z1899 45),Z5820,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2681,Z7110,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z293 78),Z3879,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1293,Z5476,Z1293,Z1293⟩,⟨(R u104 (R Z2101 u72 72) 104),(R Z6312 u28 28),(R u104 (R Z2101 u72 72) 104),(R u104 (R Z2101 u72 72) 104)⟩,⟨Z2847,Z7406,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4488,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1496,(R Z5571 u87 87),Z1496,Z1496⟩,⟨(R (R u45 Z2312 45) u47 47),Z6746,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3054,(R Z7568 u28 28),Z3054,Z3054⟩⟩,⟨⟨Z1022,Z4630,Z1022,Z1022⟩,⟨Z1652,Z5724,Z1652,Z1652⟩,⟨(R u49 Z2529 49),Z6946,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,Z7724,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1153,Z5403,Z1153,Z1153⟩,⟨Z1968,Z5853,Z1968,Z1968⟩,⟨(R u62 Z2736 62),(R (R Z7151 u64 64) u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z359 8),Z4294,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1327 26),Z5500,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2201,Z6460,Z2201,Z2201⟩,⟨(R Z2888 u128 128),Z7431,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4527,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,Z5658,Z1519,Z1519⟩,⟨(R u45 Z2330 45),Z6797,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3103 u128 128),Z7598,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1039,Z4674,Z1039,Z1039⟩,⟨Z1742,Z5743,Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z6972 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R (R Z7775 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3795,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1171,(R Z5427 u87 87),Z1171,Z1171⟩,⟨Z1988,Z5994,Z1988,Z1988⟩,⟨(R Z2782 u126 126),(R (R Z7201 u64 64) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u12 Z463 12),Z4346,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1394,(R Z5533 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R (R Z6597 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7457,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R Z933 u90 90),Z4560,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1573,Z5683,Z1573,Z1573⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z6847 u28 28) u64 64) u128 128),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7639,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z1094 u87 87),Z4720,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z1792 43),Z5765,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2628,(R (R (R Z7000 u28 28) u64 64) u128 128),Z2628,Z2628⟩,⟨Z3564,(R (R Z7845 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z5337 u87 87),Z1114,Z1114⟩,⟨Z1873,Z5796,Z1873,Z1873⟩,⟨Z2669,Z7071,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1245,Z5461,Z1245,Z1245⟩,⟨(R u104 Z2078 104),Z6094,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2821,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4396 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1464 u76 76),(R Z5556 u87 87),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2269 107),Z6724,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3018 43),Z7513,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z996,Z4600,Z996,Z996⟩,⟨(R (R Z1619 u79 79) u87 87),Z5710,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2517 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3322,(R (R Z7686 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z5376,Z1139,Z1139⟩,⟨(R u109 Z1930 109),Z5828,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),Z7120,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3883,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R Z1304 u90 90),Z5483,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6334,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7413 u28 28),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),Z4500,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1503,(R Z5576 u87 87),Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z6755,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7573,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1026,Z4636,Z1026,Z1026⟩,⟨(R u80 Z1659 80),Z5728,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2549 113),Z6959,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,(R Z7733 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1157,Z5408,Z1157,Z1157⟩,⟨(R u104 Z1973 104),Z5859,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u62 Z2749 62),(R (R Z7171 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z4313 u87 87),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1360,Z5507,Z1360,Z1360⟩,⟨Z2206,(R (R Z6489 u64 64) u128 128),Z2206,Z2206⟩,⟨(R u113 Z2924 113),Z7435,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5663,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6820,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7604 u64 64) u128 128),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z1044,Z4689,Z1044,Z1044⟩,⟨Z1768,Z5749,Z1768,Z1768⟩,⟨(R u49 Z2590 49),Z6977,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3500,(R (R Z7793 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3811,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1206,Z5444,Z1206,Z1206⟩,⟨(R (R Z2017 u40 40) u47 47),(R (R Z6028 u64 64) u128 128),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R Z2786 u126 126),(R Z7217 u28 28),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4353,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1403,(R Z5537 u87 87),Z1403,Z1403⟩,⟨(R u107 Z2236 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2975,Z7464,Z2975,Z2975⟩⟩,⟨⟨Z958,Z4567,Z958,Z958⟩,⟨Z1579,Z5688,Z1579,Z1579⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z6862 u64 64) u128 128),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u62 Z3183 62),(R Z7650 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z1098,Z5315,Z1098,Z1098⟩,⟨(R u107 Z1819 107),Z5771,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,Z7006,Z2645,Z2645⟩,⟨Z3578,(R (R Z7851 u64 64) u128 128),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z5321,Z1103,Z1103⟩,⟨Z1837,Z5778,Z1837,Z1837⟩,⟨Z2650,(R (R Z7021 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3825,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u8 Z1213 8),Z5449,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u104 Z2025 104),Z6054,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2796,Z7229,Z2796,Z2796⟩⟩,⟨⟨(R u107 Z558 107),(R Z4378 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1410,(R Z5543 u87 87),Z1410,Z1410⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨(R Z2996 u90 90),(R (R Z7485 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z982,Z4574,Z982,Z982⟩,⟨(R u15 Z1586 15),Z5694,(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨(R u113 Z2506 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7658,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3660,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,Z5363,Z1125,Z1125⟩,⟨(R u104 Z1880 104),Z5806,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2674,(R (R Z7081 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z251 8),Z3866,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5467,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u104 Z2087 104),Z6134,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R Z2836 u87 87),(R (R Z7289 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4412 u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1471,(R Z5562 u87 87),Z1471,Z1471⟩,⟨(R u107 Z2276 107),Z6734,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3037 107),Z7536,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1008,Z4608,Z1008,Z1008⟩,⟨Z1625,Z5716,Z1625,Z1625⟩,⟨Z2522,(R Z6936 u28 28),Z2522,Z2522⟩,⟨Z3339,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,Z5385,Z1145,Z1145⟩,⟨Z1949,Z5839,Z1949,Z1949⟩,⟨(R u113 Z2718 113),(R (R (R Z7136 u28 28) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4256,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u26 Z1314 26),Z5491,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2177,Z6366,Z2177,Z2177⟩,⟨(R u104 Z2872 104),(R (R Z7422 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),Z4516,(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨Z1510,(R Z5583 u87 87),Z1510,Z1510⟩,⟨(R u109 Z2323 109),(R Z6783 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,Z7580,Z3093,Z3093⟩⟩,⟨⟨Z1031,Z4652,Z1031,Z1031⟩,⟨(R Z1673 u128 128),Z5734,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2554 113),Z6964,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R (R (R Z7747 u28 28) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,(R Z5419 u87 87),Z1162,Z1162⟩,⟨(R u104 Z1981 104),Z5870,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2763,Z7191,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),Z4328,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R Z5525 u87 87),Z1387,Z1387⟩,⟨(R u43 Z2222 43),(R Z6554 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R (R Z7443 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u26 Z894 26),Z4550,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5668,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2360 109),(R Z6829 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),(R (R Z7626 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1067,Z4700,Z1067,Z1067⟩,⟨Z1778,Z5757,Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R Z6982 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3521,(R (R Z7816 u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z5326,Z1107,Z1107⟩,⟨(R Z1858 u40 40),Z5783,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2654,(R (R Z7035 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1218 8),Z5454,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 Z2032 104),Z6066,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2808,Z7239,Z2808,Z2808⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R Z4385 u87 87),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨Z1446,(R Z5547 u87 87),Z1446,Z1446⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6706 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u43 Z3002 43),Z7492,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z986,Z4580,Z986,Z986⟩,⟨Z1590,Z5699,Z1590,Z1590⟩,⟨(R u113 Z2510 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3258 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,Z5368,Z1130,Z1130⟩,⟨Z1887,Z5813,Z1887,Z1887⟩,⟨Z2678,Z7099,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z281 78),Z3875,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u26 Z1258 26),Z5472,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u104 (R Z2098 u72 72) 104),Z6302,(R u104 (R Z2098 u72 72) 104),(R u104 (R Z2098 u72 72) 104)⟩,⟨Z2840,Z7399,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z705 78),Z4474,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1493,(R Z5567 u87 87),Z1493,Z1493⟩,⟨(R u45 Z2309 45),Z6740,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),(R (R Z7560 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1019,Z4618,Z1019,Z1019⟩,⟨(R (R Z1649 u16 16) u64 64),Z5720,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6942,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,Z7703,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1150,Z5392,Z1150,Z1150⟩,⟨(R Z1965 u40 40),Z5846,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2726 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4270,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u26 Z1324 26),Z5496,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2196,(R Z6454 u28 28),Z2196,Z2196⟩,⟨Z2879,Z7426,Z2879,Z2879⟩⟩,⟨⟨(R (R u15 (R Z750 u11 11) 15) u47 47),Z4523,(R (R u15 (R Z750 u11 11) 15) u47 47),(R (R u15 (R Z750 u11 11) 15) u47 47)⟩,⟨Z1516,Z5655,Z1516,Z1516⟩,⟨(R u109 Z2327 109),Z6789,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3100 u128 128),(R Z7595 u28 28),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1035,Z4660,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5739,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z6969,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,(R (R (R Z7767 u28 28) u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3774,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1166,(R Z5424 u87 87),Z1166,Z1166⟩,⟨(R u104 Z1985 104),Z5972,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2776,Z7198,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z449 65),Z4341,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1391,(R Z5529 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R (R (R Z6566 u28 28) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7451 u28 28),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R Z930 u90 90),Z4555,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u78 Z1559 78),Z5677,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6839 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3153 u126 126),(R Z7633 u28 28),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z1090 u87 87),Z4708,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1782,Z5762,Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z6992 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3545,(R (R Z7831 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,(R Z5332 u87 87),Z1111,Z1111⟩,⟨(R u104 Z1864 104),Z5792,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2664,(R (R Z7052 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1238,Z5458,Z1238,Z1238⟩,⟨Z2048,Z6074,Z2048,Z2048⟩,⟨Z2816,(R Z7248 u28 28),Z2816,Z2816⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z4393 u87 87),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R Z1461 u90 90),(R Z5552 u87 87),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2250 43),Z6719,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3011 43),Z7508,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z992,Z4592,Z992,Z992⟩,⟨Z1602,Z5706,Z1602,Z1602⟩,⟨(R u113 Z2514 113),(R Z6907 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,(R (R Z7681 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,Z5373,Z1134,Z1134⟩,⟨(R u109 Z1918 109),Z5823,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z7114,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3880,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1299,Z5477,Z1299,Z1299⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6314,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R (R Z7410 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4494,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1497,(R Z5572 u87 87),Z1497,Z1497⟩,⟨(R u109 Z2313 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3073 u64 64),Z7569,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1023,Z4632,Z1023,Z1023⟩,⟨(R u80 Z1654 80),Z5725,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u49 Z2530 49),Z6947,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3399,(R (R Z7726 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z5404,Z1154,Z1154⟩,⟨(R Z1969 u40 40),Z5854,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u62 Z2742 62),(R (R Z7157 u64 64) u128 128),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u8 Z365 8),Z4296,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5502,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2202,Z6476,Z2202,Z2202⟩,⟨Z2893,Z7432,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4528,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1520 26),Z5659,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2331 45),Z6801,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3104 u128 128),Z7600,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1040,Z4676,Z1040,Z1040⟩,⟨Z1754,Z5744,Z1754,Z1754⟩,⟨(R u49 Z2577 49),Z6973,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,(R (R Z7781 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3799,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1201,(R Z5428 u87 87),Z1201,Z1201⟩,⟨Z1989,Z6012,Z1989,Z1989⟩,⟨Z2783,Z7204,Z2783,Z2783⟩⟩,⟨⟨(R u26 Z469 26),Z4348,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1395,(R Z5534 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2233 107),(R (R Z6598 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2962 26),Z7458,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z934 u90 90),Z4562,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u15 Z1575 15),Z5684,(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6851,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7643 u28 28),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z1095,Z4726,Z1095,Z1095⟩,⟨Z1807,Z5767,Z1807,Z1807⟩,⟨Z2634,Z7002,Z2634,Z2634⟩,⟨Z3572,(R (R Z7847 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R Z5339 u87 87),Z1115,Z1115⟩,⟨(R u104 Z1874 104),Z5801,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2670,Z7073,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5463,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u104 Z2080 104),(R (R Z6098 u64 64) u128 128),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2827,Z7263,Z2827,Z2827⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4402 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z5558 u87 87),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u107 Z2270 107),Z6729,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3028 107),Z7514,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z999,Z4602,Z999,Z999⟩,⟨(R Z1621 u79 79),Z5711,(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨(R u113 Z2518 113),Z6932,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,(R (R Z7687 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z5378,Z1140,Z1140⟩,⟨(R u109 Z1931 109),Z5829,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z7121,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3884,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R Z1305 u90 90),Z5484,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6336,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7414,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z716 78),Z4502,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1505,(R Z5577 u87 87),Z1505,Z1505⟩,⟨(R u109 Z2317 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7574,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1027,Z4637,Z1027,Z1027⟩,⟨Z1662,Z5729,Z1662,Z1662⟩,⟨(R u113 Z2550 113),Z6960,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3436,(R Z7738 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,Z5409,Z1158,Z1158⟩,⟨Z1975,Z5861,Z1975,Z1975⟩,⟨Z2750,(R (R Z7172 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4314 u87 87),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1371,(R Z5521 u87 87),Z1371,Z1371⟩,⟨(R u43 Z2212 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),Z7437,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4538,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 Z1528 62),Z5664,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6821,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7608,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z1045,Z4690,Z1045,Z1045⟩,⟨Z1769,Z5751,Z1769,Z1769⟩,⟨(R u49 Z2591 49),Z6978,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3501,(R (R Z7795 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3813,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1207 8),Z5445,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2018 u40 40) u47 47),Z6034,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2787,Z7218,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),Z4355,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1404,(R Z5538 u87 87),Z1404,Z1404⟩,⟨(R u107 Z2237 107),(R (R Z6652 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2986,(R (R Z7467 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z959,Z4568,Z959,Z959⟩,⟨(R u15 Z1580 15),Z5689,(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z6868 u64 64) u128 128),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R (R Z7651 u28 28) u64 64) u128 128),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z1099,Z5316,Z1099,Z1099⟩,⟨(R u107 Z1827 107),Z5773,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2646,Z7007,Z2646,Z2646⟩,⟨Z3589,(R (R Z7852 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34139 ok34139)
