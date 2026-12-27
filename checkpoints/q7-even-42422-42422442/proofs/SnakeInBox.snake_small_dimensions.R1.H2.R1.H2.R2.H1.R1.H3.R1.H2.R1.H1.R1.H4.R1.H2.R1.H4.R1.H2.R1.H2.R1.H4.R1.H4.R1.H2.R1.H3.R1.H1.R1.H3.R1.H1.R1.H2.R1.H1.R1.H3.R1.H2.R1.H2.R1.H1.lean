import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 900803493189877784) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772278987) (lf 8855355999663247949896) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 91270471270436) (lf 7315742795) (lf 7315742795))) (node (node (lf 110512261111943) (lf 92369915805712) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288637453) (lf 11274616860) (lf 3288637453) (lf 3288637453)) (node (lf 101553901283135817486237712) (lf 14161428530) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194349) (lf 16375513136) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035389090457605750792) (lf 1080962877555081268) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 7822257243650597011486) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007709) (lf 9002650696090946486284) (lf 1007709) (lf 1007709)) (lf 14093884496544902529118)) (node (node (lf 6789122479188201341064) (lf 109955994845200) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526433) (lf 8855337974269622157364) (lf 12953526433) (lf 12953526433)) (node (lf 1892515) (lf 6567779561946705330196) (lf 1892515) (lf 1892515)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 8264898033328603856920) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 116007603929096) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 107763145932836) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 10201096216) (lf 11476770955) (lf 11476770955)) (node (lf 130853293572238) (lf 13690830876) (lf 130853293572238) (lf 130853293572238)) (node (lf 134705007206549) (lf 129756532932688) (lf 134705007206549) (lf 134705007206549)) (node (lf 958517) (lf 134152364916786) (lf 958517) (lf 958517))) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881048) (lf 8855247895680004816936) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395)) (lf 3162371)) (node (node (lf 12550660251) (lf 918826688060915728) (lf 12550660251) (lf 12550660251)) (node (lf 112713432342661) (lf 123157785346106) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 97866467393556) (lf 16443580645) (lf 16443580645)) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 113259898847256) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 14966587440) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573198) (lf 107763280150566) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 112159649513604) (lf 116559171977244) (lf 112159649513604) (lf 112159649513604)) (node (lf 102816485367955) (lf 927851479636181020) (lf 102816485367955) (lf 102816485367955)) (node (lf 1827033) (lf 6125057697579801018376) (lf 1827033) (lf 1827033)) (node (lf 17114783975) (lf 134153170223166) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 954873085252239432) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 7600959370658021179432) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 9002812825677532119052) (lf 15101305037) (lf 15101305037)) (lf 3293455)) (node (node (lf 88521357615255) (lf 14227767312) (lf 88521357615255) (lf 88521357615255)) (node (lf 13893181639) (lf 123158993305676) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118569510) (lf 11007164452) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 8265042148516679974936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434569) (lf 122606686961702) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 127554758180906) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 13087604776) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 1071931485487235080) (lf 5973385289) (lf 5973385289)) (lf 8523833403)) (node (node (lf 31337759285257) (lf 810731499300257808) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200686117051) (lf 131953475846196) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457315920) (lf 10738581518) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375389)) (node (node (lf 105563922088088) (lf 1008916274136809488) (lf 105563922088088) (lf 105563922088088)) (node (lf 99135754527527676485877768) (lf 8855392020763685584954) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584161833) (lf 1044936279357980728) (lf 7584161833) (lf 7584161833)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 1026919682362613922) (lf 1143997876691763224) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 59928551710789) (lf 8265096218100487585864) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 8707628904894762926116) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261243017) (lf 1335312) (lf 110512261243017) (lf 110512261243017)) (node (lf 1351139265060618252) (lf 927833887449874460) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 680003) (lf 14161576004) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 127550328799280) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 12483584058) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 7527136360068471586846) (lf 4362543157) (lf 4362543157)) (node (lf 614427) (lf 9002677717688710758412) (lf 614427) (lf 614427)) (lf 17114816703)) (node (node (lf 7969822190145161576584) (lf 131948911755280) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 614467) (lf 8265069185507607035956) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 8707610881700160389140) (lf 1990851) (lf 1990851)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 7084360455804573614104) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1044957718224109576) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 130852890460196) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624270987) (lf 878307490654584856) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 16107044892) (lf 3288670225) (lf 3288670225)) (node (lf 9003002018649834406036) (lf 6124949611188743929864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134705544077493) (lf 12348686392) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516071190675) (lf 16107462768) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 112161460944936) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 747674507178983436) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 1279038238836817932) (lf 1144006672784883728) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 112163071557696) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 8707691946493453205524) (lf 15906676933) (lf 15906676933)) (lf 3211583))) (node (node (node (lf 1006706695) (lf 3424627) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 139648178307096) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 116011631378500) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 8707745999584586399782) (lf 16175194347) (lf 16175194347))) (node (node (lf 13691363460) (lf 139651063988252) (lf 13691363460) (lf 13691363460)) (node (lf 837768498751226002) (lf 1008918473160097820) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728711) (lf 8781388844198808289288) (lf 1728711) (lf 1728711)) (node (lf 7852597305) (lf 15570108496) (lf 7852597305) (lf 7852597305))) (node (node (lf 2080563219) (lf 1008918479804039244) (lf 2080563219) (lf 2080563219)) (node (lf 9224227823600260169882) (lf 9371846801737359360040) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 107761535320076) (lf 778319) (lf 778319)) (lf 3457297)) (node (node (lf 105014166282391) (lf 864793387331960848) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893165191) (lf 123159127523406) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 1044926383753330726) (lf 15638257831) (lf 15638257831)) (lf 3293509))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936279962452104) (lf 9371873814539030609944) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843434513) (lf 14161362986) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913457) (lf 828760191729549360) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175854093) (lf 1008913530189774888) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 9371756724247253647390) (lf 101716973740197) (lf 101716973740197)) (node (lf 794713) (lf 104462731952136) (lf 794713) (lf 794713)) (lf 16846315707)) (node (node (lf 10330573028832560988168) (lf 918817891967762448) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819325087) (lf 7600896326860307644468) (lf 12819325087) (lf 12819325087)) (node (lf 876647) (lf 9529851918) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 1008911880453079192) (lf 1008918473160097808) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1044953874296258756) (lf 8265042170506912530496) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789404841) (lf 1310800) (lf 132506789404841) (lf 132506789404841)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 1324080283297005574) (lf 7084261376612771282968) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 59928820162573) (lf 8855446073854818779212) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 1044925280483147812) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793297612932) (lf 109964249595920) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040419495) (lf 864790088797028380) (lf 16040419495) (lf 16040419495)) (node (lf 1990867) (lf 1826896) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 1099005860212703280) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 8855301933377975222302) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 10738565132) (lf 1810635) (lf 1810635)) (lf 17114734785)) (node (node (lf 1946378259) (lf 864777994168942608) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 9002776801278559600660) (lf 7315726437) (lf 7315726437)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 7822230218754297856024) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062962225558880396) (lf 14966423564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307833233612) (lf 11140464678) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 1008908577555300380) (lf 7583703057) (lf 7583703057)) (node (lf 729111) (lf 78074452492296) (lf 729111) (lf 729111)) (node (lf 1103514964915290292) (lf 1062950674377605176) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104749883086422042) (lf 131952670539816) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321693) (lf 93467883945996) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 918833285130780688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 131954281152576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 134150351650836) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 7379562404179991855128) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770998050958) (lf 90165523906596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114734831) (lf 6789203553321033809962) (lf 17114734831) (lf 17114734831))) (node (node (lf 43432789794823) (lf 13087522846) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089973376418857106) (lf 1008919572671741980) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023647) (lf 8560036922513145774088) (lf 2023647) (lf 2023647)) (node (lf 1693418338862694456) (lf 129757942218856) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10671562903) (lf 1008922875703066708) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 9371900844932887904296) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 130851279847436) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 8191210140627843104918) (lf 900825483422728208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 131955623329876) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1310768) (lf 15503777959) (lf 15503777959)) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115115) (lf 10603446300) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192781) (lf 1826864) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 1044936275599491120) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398543) (lf 12080144436) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 112160789856286) (lf 134702322573477) (lf 134702322573477)) (node (lf 729113) (lf 129751499767816) (lf 729113) (lf 729113)) (lf 1711434936395595868)) (node (node (lf 101715631349911) (lf 1080947480969019408) (lf 101715631349911) (lf 101715631349911)) (node (lf 1144019871287689374) (lf 7379562419573154644020) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892581) (lf 8707691943194918322190) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 352291) (lf 1080987063388209168) (lf 352291) (lf 352291)) (node (lf 1044953874296258696) (lf 8855355995265201438784) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108474212521) (lf 16375873652) (lf 128108474212521) (lf 128108474212521)) (lf 3244369)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 11342766215) (lf 6641584554839210524696) (lf 11342766215) (lf 11342766215)) (node (lf 100344827939109294114947084) (lf 122606285029384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194667) (lf 9002812838871671652388) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885804043) (lf 810731499300347928) (lf 2885804043) (lf 2885804043)) (node (lf 16040583335) (lf 1144013269854748700) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726248130400632900) (lf 15839420524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 8707691962986127622194) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 13691805772) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703129) (lf 9372026940224896368670) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 1098966279404814348) (lf 1826971) (lf 1826971)) (lf 17047617728)) (node (node (lf 2080595979) (lf 11274616848) (lf 2080595979) (lf 2080595979)) (node (lf 97926681115941660810297348) (lf 109963645616186) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1044916484390125588) (lf 7315693637) (lf 7315693637)) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 102264782405656) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 116009215361044) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1062940778772693030) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5167521805) (lf 1335324) (lf 5167521805) (lf 5167521805)) (node (lf 62126769446929) (lf 927847081589604380) (lf 62126769446929) (lf 62126769446929)) (node (lf 581655) (lf 10738532360) (lf 581655) (lf 581655)) (node (lf 974963) (lf 12751339582) (lf 974963) (lf 974963))) (node (node (lf 954846693886673028) (lf 954870336271843392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610987) (lf 7822284270745919422504) (lf 138001528610987) (lf 138001528610987)) (node (lf 761933) (lf 76971183046668) (lf 761933) (lf 761933)) (lf 3293449)) (node (node (lf 10551960965571011592206) (lf 12885426192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 747687708834709540) (lf 7047274535) (lf 7047274535)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 8265006119719660945432) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412365) (lf 14966620196) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 9002839863767970807850) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325255864371) (lf 1144030862041055260) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023575) (lf 9127198728) (lf 2023575) (lf 2023575)) (node (lf 1040507) (lf 134156257230956) (lf 1040507) (lf 1040507))) (node (node (lf 711652314142883974) (lf 1144037463741677664) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1432213955031851038) (lf 112162266251316) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 12986944728738600517712) (lf 8707908114877520871436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408153)) (node (node (lf 106113677910169) (lf 1080969471201902608) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874249) (lf 139654083887216) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 129753110380592) (lf 7047274569) (lf 7047274569)) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267627) (lf 954849988058529820) (lf 7315267627) (lf 7315267627)) (node (lf 53331750363153) (lf 14965932080) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510795824) (lf 655408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44533509398537) (lf 927840490224205876) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 131951999451166) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 6051171644292049518604) (lf 15101272265) (lf 15101272265)) (lf 1711434936395595868)) (node (node (lf 101715094446217) (lf 98959536390160) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 8855301945472603127860) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 1071934784022380558) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 1400995) (lf 810731499300290584) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 8265096213702441074752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1049465172316979368) (lf 134151156957264) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391829))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 918817891967795224) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 8265069196502723313736) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 747687703466000420) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001325701) (lf 107213658325008) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315267621) (lf 864783491727163420) (lf 7315267621) (lf 7315267621)) (node (lf 101553901350691461298487312) (lf 14161477688) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194345) (lf 107757508788272) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035389090457605734408) (lf 1144013272338382900) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098979476296204436) (lf 8264979101420431556638) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 761883) (lf 6567707499954620760076) (lf 761883) (lf 761883)) (lf 14093884496544902398014)) (node (node (lf 7969714099905612644488) (lf 112155286536208) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115624272032) (lf 9371846808334429126708) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990891) (lf 6789140490831622602772) (lf 1990891) (lf 1990891)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 9371702677753190219800) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 122604673695752) (lf 130305886871693) (lf 130305886871693)) (node (lf 893005) (lf 11006509092) (lf 893005) (lf 893005))) (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (node (lf 130854635782286) (lf 13825064988) (lf 130854635782286) (lf 130854635782286)) (node (lf 134704470204565) (lf 130856044576848) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 9003074055346641010738) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 14228676692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 102265856147496) (lf 101716906541208) (lf 101716906541208)) (node (lf 1663131) (lf 738667310071709708) (lf 1663131) (lf 1663131)) (lf 3195139)) (node (node (lf 12550627475) (lf 927833887449874448) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 131953878499386) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 8707664924895688933396) (lf 15638241477) (lf 15638241477)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 116558433779736) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 1310803) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584177088541540430) (lf 11140726822) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 112159649513604) (lf 116561319460892) (lf 112159649513604) (lf 112159649513604)) (node (lf 133603213615283) (lf 954873077803057180) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777863) (lf 738665108900970504) (lf 1777863) (lf 1777863)) (node (lf 139654554599654) (lf 13153992772) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1677910035) (lf 1008916280780783688) (lf 1677910035) (lf 1677910035)) (node (lf 1126004372998078618) (lf 7822320299542938452008) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 101164465455116) (lf 14832804045) (lf 14832804045)) (lf 3326223)) (node (node (lf 88521357615247) (lf 15033171984) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503794375) (lf 131955086458956) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 1044925284241702948) (lf 16040927463) (lf 16040927463)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468516) (lf 8855337958876459368472) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523123217) (lf 1004403883113906214) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946257) (lf 129753781469226) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892837519) (lf 900812295390167080) (lf 13892837519) (lf 13892837519)) (node (lf 64325255864357) (lf 6862999530218191224862) (lf 64325255864357) (lf 64325255864357)) (node (lf 729173) (lf 97865662087176) (lf 729173) (lf 729173)) (lf 17114816755)) (node (node (lf 10330428896601853558792) (lf 10200743952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575583) (lf 139650057355316) (lf 12953575583) (lf 12953575583)) (node (lf 15101304993) (lf 87970460336142) (lf 15101304993) (lf 15101304993)) (lf 3391773)) (node (node (lf 123156108132504) (lf 1080973869248479248) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485861384) (lf 7527172407557188288576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 1098979474886524984) (lf 7047028777) (lf 7047028777)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 6641539518842936737816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551710733) (lf 8855446071655795523656) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 828752495148138532) (lf 16846282987) (lf 16846282987))) (node (node (lf 756688309476966532) (lf 548880) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1351139265060569100) (lf 1080956277062172700) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 942163) (lf 14966882372) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 129749620490288) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 12482797626) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 7600923336363444011038) (lf 3825639465) (lf 3825639465)) (node (lf 1007643) (lf 738678309214519308) (lf 1007643) (lf 1007643)) (lf 17114783983)) (node (node (lf 7969822190145161560200) (lf 139646432673808) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1614019) (lf 9371873829932193398836) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 6567806583544469602324) (lf 1990819) (lf 1990819)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3506535) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 7379508360984463310872) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 1062965519663857672) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957302051044) (lf 134151425392676) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476885643) (lf 900827138058944536) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 17046683676) (lf 7583703081) (lf 7583703081)) (node (lf 9002984002601856041108) (lf 630578717843881992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416615636) (lf 127555697705016) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 113260972589096) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 91268860657676) (lf 6510321749) (lf 6510321749)) (lf 3293443)) (node (node (lf 10478164980977407000588) (lf 12080021520) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 113262583201856) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 9002839851673342902292) (lf 15906676901) (lf 15906676901)) (lf 3244351))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 8264979098121896673304) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 127558315409512) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058063) (lf 1044926379995037734) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (node (lf 1089973376486105250) (lf 1080976068271767580) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 2023635) (lf 747672308155727880) (lf 2023635) (lf 2023635)) (node (lf 7852466233) (lf 15838576720) (lf 7852466233) (lf 7852466233))) (node (node (lf 2080563207) (lf 1080976073842098252) (lf 2080563207) (lf 2080563207)) (node (lf 1564735) (lf 8855355982071061905448) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 9395896332) (lf 1040479) (lf 1040479)) (lf 3490065)) (node (node (lf 105014166282383) (lf 1008908577555300368) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503777927) (lf 131955220676686) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 93469226172458) (lf 16040911047) (lf 16040911047)) (lf 3342661))) (node (node (node (lf 22541666164743) (lf 3539325) (lf 22541666164743) (lf 22541666164743)) (node (lf 1400875) (lf 8265096191712208519192) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 14966669354) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 11945787440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44531361898509) (lf 1144021519011135528) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740181) (lf 102265185058846) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288921) (lf 107761266884616) (lf 6510288921) (lf 6510288921)) (lf 16846250171)) (node (node (lf 10330573028832560971784) (lf 927825091356721168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325179) (lf 7822257255745224917044) (lf 17114325179) (lf 17114325179)) (node (lf 843843) (lf 78070694674446) (lf 843843) (lf 843843)) (lf 3522845)) (node (node (lf 123158188531864) (lf 1080976068271767568) (lf 123158188531864) (lf 123158188531864)) (node (lf 972888033719779464) (lf 8855337980866691924032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108608430249) (lf 15570567272) (lf 128108608430249) (lf 128108608430249)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 1324114368224616482) (lf 7600770210677578252312) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928551661581) (lf 8855446074954330406990) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1062939679261065252) (lf 15772246187) (lf 15772246187))) (node (node (lf 900812294652502150) (lf 112163272884240) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12819193999) (lf 900818886352863260) (lf 12819193999) (lf 12819193999)) (node (lf 1728659) (lf 15570108499) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1071986461069115440) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 13423108168) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825541145) (lf 9371810767442782191646) (lf 3825541145) (lf 3825541145)) (node (lf 2056413) (lf 855771899526365196) (lf 2056413) (lf 2056413)) (lf 17114603713)) (node (node (lf 1946378251) (lf 1008893184392282128) (lf 1946378251) (lf 1946378251)) (node (lf 46734412161093) (lf 9371954894725486215220) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 801722100888240148) (lf 7852597349) (lf 7852597349)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 8264952076524132401176) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097464460) (lf 1062926485121818636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957302001868) (lf 882796790993518630) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 15944059559947) (lf 1144021517937393688) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416572945) (lf 1144016568389681180) (lf 35737416572945) (lf 35737416572945)) (node (lf 680007) (lf 8707502788712033533960) (lf 680007) (lf 680007)) (node (lf 1103514964915290292) (lf 1098979471933440056) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 864793393975787578) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276715) (lf 139649252048936) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 8707628891700623392780) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 1279072873654419468) (lf 1080962874132037648) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412634141899923931268) (lf 139650862661696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 9002866873271107174420) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 7527136356769936703512) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998018190) (lf 122606552743972) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 97867943788586) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961593089371192508422) (lf 864777994168983582) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 1144027563506122780) (lf 1482805) (lf 1482805)) (node (lf 1826967) (lf 8707610875103090622472) (lf 1826967) (lf 1826967)) (node (lf 1693418338057388088) (lf 130857453863016) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705567) (lf 102266661453876) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 134149814779916) (lf 2089183) (lf 2089183)) (lf 3293461)) (node (node (lf 8191210140627843104910) (lf 918839882200645648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 139652204838996) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 104464342564912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490121))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 864777994168942620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750395921) (lf 116011630624816) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 1098979471933243440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175837705) (lf 13087703092) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 113260301500446) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 134149546344456) (lf 15101272277) (lf 15101272277)) (lf 208915397509228)) (node (node (lf 88520954912905) (lf 1143997876691730448) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 7527136372163099492404) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9530114062) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 417827) (lf 1144037459110920208) (lf 417827) (lf 417827)) (node (lf 1044953874296242312) (lf 8265069192104676802624) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789159081) (lf 107762877595716) (lf 132506789159081) (lf 132506789159081)) (lf 3293521)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 92369177608216) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939107644646129676) (lf 1004392885984198664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893035) (lf 101166076067876) (lf 893035) (lf 893035))) (node (node (lf 5033287691) (lf 810731500307120152) (lf 5033287691) (lf 5033287691)) (node (lf 16040386703) (lf 12482723868) (lf 16040386703) (lf 16040386703)) (node (lf 102762089264516544363790356) (lf 15839518828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958579) (lf 9002839868166017318962) (lf 958579) (lf 958579))) (node (node (lf 46731190542357) (lf 13826023502) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973658265) (lf 98967321215016) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 6125057699778824273932) (lf 1728715) (lf 1728715)) (lf 17047486656)) (node (node (lf 3959676955) (lf 837761893560287248) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943859833552900) (lf 112162668904506) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1062930883168043028) (lf 7852564549) (lf 7852564549)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 14161182740) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 1071947978161651750) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5167620109) (lf 1597468) (lf 5167620109) (lf 5167620109)) (node (lf 11216124835161333628944) (lf 954868679756480540) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 974871) (lf 855771899257929736) (lf 974871) (lf 974871)) (node (lf 1040503) (lf 127556100358206) (lf 1040503) (lf 1040503))) (node (node (lf 954862087250813074) (lf 1144021520621748288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816351084699) (lf 8855301938875533361192) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 1062926485121531916) (lf 6241755165) (lf 6241755165)) (lf 3195149)) (node (node (lf 10551960982613777399830) (lf 13422362640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 131954818023496) (lf 5302198343) (lf 5302198343)) (node (lf 7986864231) (lf 765702107344224292) (lf 7986864231) (lf 7986864231)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 9371810764144247308312) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434573) (lf 1044957720103157796) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 104465013653546) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706443) (lf 954849988058570782) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 6641584558137745408030) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 882780298319101960) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1007731) (lf 8781713136357328388164) (lf 1007731) (lf 1007731))) (node (node (lf 1253401) (lf 83564762955792) (lf 1253401) (lf 1253401)) (node (lf 1432213954964701214) (lf 113261777895476) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 12986944728738600517712) (lf 9003074034455920082956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424537)) (node (node (lf 123705863954585) (lf 1144019866924613648) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485877828) (lf 7822284280641524072506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584161893) (lf 134151156957232) (lf 7584161893) (lf 7584161893)) (lf 3244363))) (node (node (node (lf 79791760605869319544422404) (lf 1597475) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2885984269) (lf 1008893184392282140) (lf 2885984269) (lf 2885984269)) (node (lf 62127843385361) (lf 127557509644336) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488242360368) (lf 15570108464) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035244958226898321416) (lf 954862082686615587) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 828761849185206420) (lf 139648580960286) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101272217) (lf 639588116121894924) (lf 15101272217) (lf 15101272217)) (lf 208914994790492)) (node (node (lf 101715631349897) (lf 229392) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926222979120) (lf 9371810779537410097204) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925351) (lf 8781713106670514438158) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 1466531) (lf 10200776728) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 9371900858127027437632) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110232232) (lf 1099009161700474990) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 927825091356753944) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634004080183119200394) (lf 8855365006862502707272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 8560036937906308562980) (lf 16846266603) (lf 16846266603))) (node (node (lf 110511187370117) (lf 98966985670672) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315267597) (lf 900812289282998300) (lf 7315267597) (lf 7315267597)) (node (lf 101553901350691461164236816) (lf 1044957721445335096) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177961) (lf 1044942872669356080) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422724115) (lf 1144021519816441908) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 9371783745845017919518) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 6789068428839538032652) (lf 679963) (lf 679963)) (lf 17114816759)) (node (node (lf 7969822190145161576596) (lf 113254932381712) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 565315) (lf 8855355988668131672116) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 90169885884436) (lf 1925315) (lf 1925315)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306960629957) (lf 1004403881100640264) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 127554355527716) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10403045515) (lf 864774695634100248) (lf 10403045515) (lf 10403045515)) (node (lf 130854635749518) (lf 14227767324) (lf 130854635749518) (lf 130854635749518)) (node (lf 9003002018649834406084) (lf 1071986467847127148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852433461) (lf 104465953177656) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371454885892) (lf 15033720928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105565532782744) (lf 105564391079976) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056347) (lf 8707601870102859120652) (lf 2056347) (lf 2056347)) (lf 3227907)) (node (node (lf 12550627467) (lf 1008898681950502928) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 139650460008506) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 9002812830075578630164) (lf 15638241445) (lf 15638241445)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 123155503644696) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 1728672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 129753513033766) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13691363466) (lf 123158389325852) (lf 13691363466) (lf 13691363466)) (node (lf 133602810945683) (lf 1008916274136809500) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023641) (lf 90169080578056) (lf 2023641) (lf 2023641)) (node (lf 7986913337) (lf 127556503011396) (lf 7986913337) (lf 7986913337))) (node (node (lf 2080579607) (lf 1144024269602144328) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998013082) (lf 8265042157312772997160) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160135106764) (lf 9002839847275296391180) (lf 123160135106764) (lf 123160135106764)) (lf 3375377)) (node (node (lf 105014166282395) (lf 16107044880) (lf 105014166282395) (lf 105014166282395)) (node (lf 13490512007) (lf 139651667968076) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 828753601639153702) (lf 16577798375) (lf 16577798375)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044928033423917192) (lf 9371846792941266337816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192783) (lf 14161330214) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 130853293113386) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927828394254614662) (lf 918841537642201128) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864341) (lf 7084360459103108497438) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385241) (lf 101164197019656) (lf 5973385241) (lf 5973385241)) (lf 17114816747)) (node (node (lf 10330573011789929414664) (lf 864774695634010128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114341567) (lf 7084387492795500675124) (lf 17114341567) (lf 17114341567)) (node (lf 15101272225) (lf 90169483231246) (lf 15101272225) (lf 15101272225)) (lf 3440925)) (node (node (lf 1008911880453079192) (lf 1144024264971190288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 110514274869385) (lf 7600959383852160712768) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 12751994942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539277)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 86871619387416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162629) (lf 8265069198701746569292) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 11006246948) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803497552822404) (lf 1597456) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819194023) (lf 12080021532) (lf 12819194023) (lf 12819194023)) (node (lf 1745107) (lf 680016) (lf 1745107) (lf 1745107)) (node (lf 111830139851395719213236274) (lf 1062977062656868400) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (node (lf 3825639449) (lf 7822284265248361283614) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 765699906978791436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 756691601501437968) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 8265096207105371308084) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 6789167512429386874900) (lf 1597603) (lf 1597603)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061863) (lf 7527082313574408159256) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970472097464516) (lf 9395920908) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994218402152652) (lf 1044925280483409956) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624500363) (lf 918841536568459288) (lf 13624500363) (lf 13624500363)) (node (lf 4362477585) (lf 864793387331960860) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 76974940848136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615604) (lf 129754720993336) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 117110136283283) (lf 17046683683) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532957909018) (lf 116559507521576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321741) (lf 7231871351402665394188) (lf 6510321741) (lf 6510321741)) (lf 3318163)) (node (node (lf 1279072873654468628) (lf 837768490630152208) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125907840311429) (lf 116561118134336) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 9932767252) (lf 16443547845) (lf 16443547845)) (lf 3277119))) (node (node (node (lf 1543626759) (lf 3375481) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335525) (lf 8855274908481676066840) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770998051014) (lf 134154579869812) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 1062940778772955174) (lf 16175194343) (lf 16175194343))) (node (node (lf 43432789811215) (lf 10940039198) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 1144026463994478620) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728663) (lf 6789149491433807593480) (lf 1728663) (lf 1728663)) (node (lf 1693418338862825560) (lf 15972810832) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10256524826167014998022) (lf 1144026468625399884) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244511) (lf 8265069178910537269288) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 127552744914956) (lf 778271) (lf 778271)) (lf 3522833)) (node (node (lf 105014032031887) (lf 1080966172666970128) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486430125394151096454) (lf 139651802185806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 11409817642) (lf 16040911015) (lf 16040911015)) (lf 3408201))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 8855392002071987912728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843418185) (lf 122607894986800) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 1098976173398310960) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854089) (lf 12080021539) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025331) (lf 105563719991326) (lf 134702591025331) (lf 134702591025331)) (node (lf 729161) (lf 9127460872) (lf 729161) (lf 729161)) (lf 1144052310303654074)) (node (node (lf 88520954929301) (lf 954846689523597328) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200551866527) (lf 8264979113515059462196) (lf 140200551866527) (lf 140200551866527)) (node (lf 843811) (lf 1062927584633159694) (lf 843811) (lf 843811)) (lf 3359007)) (node (node (lf 303139) (lf 1008919572671741968) (lf 303139) (lf 303139)) (node (lf 1044945627757707400) (lf 9371846814931498893376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 15839002732) (lf 132506789388489) (lf 132506789388489)) (lf 3178833)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 10847144904496058220550) (lf 8855148807692109463576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 8855446078252865290324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 6789203550022498926628) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900812294652502148) (lf 139651063988240) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040583339) (lf 918833285130780700) (lf 16040583339) (lf 16040583339)) (node (lf 1744981) (lf 15570985064) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 1099008059235991600) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509587) (lf 13423370312) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710483300376) (lf 7822320294045380313118) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810587) (lf 87970326118412) (lf 1810587) (lf 1810587)) (lf 16175079617)) (node (node (lf 3959660571) (lf 1144001175226662928) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943860034904130) (lf 9372026952319524274228) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 828743699055116308) (lf 7047258181) (lf 7047258181)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 8855247886883911794712) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 1062965519932293132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 91264834207782) (lf 1957999) (lf 1957999))) (node (node (lf 1946296333) (lf 107212987154460) (lf 1946296333) (lf 1946296333)) (node (lf 62126769446953) (lf 900825483422728220) (lf 62126769446953) (lf 62126769446953)) (node (lf 679959) (lf 738678308946083848) (lf 679959) (lf 679959)) (node (lf 134705476960436) (lf 9003074058645175894072) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 117110136283269) (lf 1008913531397734458) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001528610995) (lf 7379562412976084877352) (lf 138001528610995) (lf 138001528610995)) (node (lf 761941) (lf 9395634188) (lf 761941) (lf 761941)) (lf 3178761)) (node (node (lf 1302559) (lf 1144013269854748688) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 113263120072776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1062930883168305172) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 7600923333064909127704) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 1004403882979688484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 9002812842170206535722) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961593097067841052682) (lf 864780749256523806) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 31339638579237) (lf 1008922871206674460) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 93467615510536) (lf 2023623) (lf 2023623)) (node (lf 1693417238545760312) (lf 134155988795496) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 1432179870104240158) (lf 105565196386356) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1826975) (lf 882782498147827724) (lf 1826975) (lf 1826975)) (lf 3211543)) (node (node (lf 8191210140627843072142) (lf 927847081589604368) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 131956428636256) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 10738073648) (lf 1908841) (lf 1908841)) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288686629) (lf 900806791724777500) (lf 3288686629) (lf 3288686629)) (node (lf 62127843418129) (lf 122608700391472) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 12751192112) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361882121) (lf 837768497676632116) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 116558836432926) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368585) (lf 8781713103371979554824) (lf 14564368585) (lf 14564368585)) (lf 208915397509212)) (node (node (lf 101715631349909) (lf 86863432089616) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356228145) (lf 7600923348458071916596) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 129751902421006) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 1351843) (lf 1144046255204073488) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 8855365002464456196160) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 127554087092304) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 7084306412609045069848) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114897932) (lf 1004393985495842824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 8560118002699601379364) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 10200834072) (lf 9597722763) (lf 9597722763)) (node (lf 104465014505614) (lf 12885426204) (lf 104465014505614) (lf 104465014505614)) (node (lf 102762974726248130400632852) (lf 15973736558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958565) (lf 11946033202) (lf 958565) (lf 958565))) (node (node (lf 46732801155093) (lf 14227767331) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288604825) (lf 7084360464600666636328) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 6272631652368769122316) (lf 2056403) (lf 2056403)) (lf 139654084690112)) (node (node (lf 10671579283) (lf 864783491727163408) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 113262180548666) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1098959680723877908) (lf 6778560549) (lf 6778560549)) (lf 3309875))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 122606553661476) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584177088541573222) (lf 8560118003799113007142) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 81000833945388945089052676) (lf 109964249595932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1008911876090232860) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 87970057682952) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 974951) (lf 129755123646526) (lf 974951) (lf 974951))) (node (node (lf 954862087049461892) (lf 918844288233209928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001260109995) (lf 9371810772940340330536) (lf 138001260109995) (lf 138001260109995)) (node (lf 761885) (lf 6789203536828359393292) (lf 761885) (lf 761885)) (lf 3211535)) (node (node (lf 10551960982613777399822) (lf 13690830864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912811079) (lf 139651399532616) (lf 6912811079) (lf 6912811079)) (node (lf 7449927751) (lf 90170691289124) (lf 7449927751) (lf 7449927751)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 7600959361861928157208) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523155985) (lf 91265035534374) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762366017742) (lf 107763548586026) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671480967) (lf 954849988058832926) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412517) (lf 92369580261406) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 1044909887320358920) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 1099005860212703312) (lf 1007723) (lf 1007723))) (node (node (lf 31337759301653) (lf 711652306021711888) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575611) (lf 116560312827956) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348696) (lf 8707529813608332689422) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490073)) (node (node (lf 123708011454623) (lf 918844280247222288) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135164195684672269221896) (lf 9371846811632964010042) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454227529) (lf 11946688562) (lf 62129454227529) (lf 62129454227529)) (lf 3375437))) (node (node (node (lf 92919001325703) (lf 107212584452112) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315218469) (lf 1144001175226662940) (lf 7315218469) (lf 7315218469)) (node (lf 62128917192721) (lf 127558314950704) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 15838576688) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10035389073414974177288) (lf 954870335466537012) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098979476296319140) (lf 7084387480700872769566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564270233) (lf 78074720927756) (lf 14564270233) (lf 14564270233)) (lf 2089087)) (node (node (lf 119307817394313) (lf 102258473926672) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575609) (lf 7600959377255090946100) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 10738630676) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 3557105701) (lf 837753097467166744) (lf 3557105701) (lf 3557105701)) (node (lf 15772262603) (lf 7600977402648716738632) (lf 15772262603) (lf 15772262603)) (node (lf 1080992018976014504) (lf 747687701318516772) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473749))))) (node (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 810740302977712260) (lf 954846689523630104) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 9371873840927309676616) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 93469494558756) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111941) (lf 286736) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315169293) (lf 918826688060915740) (lf 7315169293) (lf 7315169293)) (node (lf 696403) (lf 13154017348) (lf 696403) (lf 696403)) (node (lf 132507124990184) (lf 1062957271447273520) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1812127763) (lf 12482723875) (lf 1812127763) (lf 1812127763)) (node (lf 35737953542169) (lf 7379562407478526738462) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007691) (lf 81373255860236) (lf 1007691) (lf 1007691)) (lf 17114816751)) (node (node (lf 7969822186296669536392) (lf 123151744991248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 581699) (lf 9371864822732938641460) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9002749779680795328532) (lf 1925283) (lf 1925283)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 6862999526919656341528) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793800333) (lf 14161084424) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 129753378816036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 864774695835664408) (lf 11476787339) (lf 11476787339)) (node (lf 4362477609) (lf 15033171996) (lf 4362477609) (lf 4362477609)) (node (lf 8117540287063797563540) (lf 720652915320127496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 107764488110136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840616371656237060) (lf 15033983072) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864792845361676440) (lf 109962437656616) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 8781388846397831544844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3252619)) (node (node (lf 837756402512576650) (lf 1080956277062172688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 101165002326036) (lf 16443613413) (lf 16443613413)) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728186064937) (lf 131951596797976) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929432590) (lf 1826976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090831) (lf 130853024677926) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112159649513604) (lf 131954482479132) (lf 112159649513604) (lf 112159649513604)) (node (lf 133603213598867) (lf 1144024264971190300) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777815) (lf 8560027915313891016712) (lf 1777815) (lf 1777815)) (node (lf 7986815033) (lf 129755526299716) (lf 7986815033) (lf 7986815033))) (node (node (lf 1677910023) (lf 927853686511222860) (lf 1677910023) (lf 1677910023)) (node (lf 1126002723126591642) (lf 8855337967672552390696) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 104463000387596) (lf 794719) (lf 794719)) (lf 3408145)) (node (node (lf 88521357582479) (lf 17046683664) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503843527) (lf 116562057658446) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 11141382182) (lf 15638257863) (lf 15638257863)) (lf 3260741))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 8855355973274968883224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412305) (lf 93464058789930) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 134151828045866) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9346855575561) (lf 1008898686447255592) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 7822230222052832739358) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 8560117987306438590472) (lf 6510288969) (lf 6510288969)) (lf 17114816699)) (node (node (lf 10330573028832560988180) (lf 900803493189845008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117023) (lf 7527109350565335220276) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 8707610878401625505806) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473693)) (node (node (lf 123158188531870) (lf 927853678659469328) (lf 123158188531870) (lf 123158188531870)) (node (lf 128106595131529) (lf 7822320312737077985344) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 13154648132) (lf 132506789404873) (lf 132506789404873)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 6862900447727854010392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 8855365009061525962828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 90165322580004) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812293645844612) (lf 107215269134352) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11476983951) (lf 837768490630152220) (lf 11476983951) (lf 11476983951)) (node (lf 1728707) (lf 1728592) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 1071984262045827120) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 8265006123018195828766) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 87970325856268) (lf 1810643) (lf 1810643)) (lf 17114734817)) (node (node (lf 2080612379) (lf 10603446288) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 8855392017465150701620) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 93468420816916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 7600869289869380583448) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 14161117196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131957302051020) (lf 828753594659766310) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 7453250302387237781643) (lf 954870333587488792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 918836583665713180) (lf 7583834161) (lf 7583834161)) (node (lf 974937) (lf 720654014831771656) (lf 974937) (lf 974937)) (node (lf 134706416484532) (lf 134152767569976) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 99516071190661) (lf 17046986878) (lf 99516071190661) (lf 99516071190661)) (node (lf 11585104751532957843482) (lf 123156577386536) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794717) (lf 765688905688498188) (lf 794717) (lf 794717)) (lf 3326211)) (node (node (lf 1279072873654468620) (lf 864790088797028368) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377182341) (lf 123158187999296) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 129752305074196) (lf 16443547813) (lf 16443547813)) (lf 3326271))) (node (node (node (lf 2617368583) (lf 3408249) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 9371783742546483036184) (lf 92919941079177) (lf 92919941079177)) (node (lf 999912930287337614) (lf 1004393987374891044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140203907735759) (lf 11408900138) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43432789794827) (lf 10603749406) (lf 43432789794827) (lf 43432789794827)) (node (lf 8929061900174174208146) (lf 954876376337989660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827015) (lf 91268592222216) (lf 1827015) (lf 1827015)) (node (lf 1693418338862825528) (lf 16375513168) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10268893331) (lf 1008919579315667022) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 8265096200508301541416) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 129751768203276) (lf 1843423) (lf 1843423)) (lf 3178773)) (node (node (lf 8191075032088930599054) (lf 1144016568389681168) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 123159530176596) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1062942981286101034) (lf 16577781927) (lf 16577781927)) (lf 3424585))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550758539) (lf 9372026936926361485336) (lf 12550758539) (lf 12550758539)) (node (lf 44535388905489) (lf 1728560) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695729) (lf 12348489776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898505) (lf 12080930868) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 109961766567966) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 127552476479496) (lf 5973286937) (lf 5973286937)) (lf 8255348845)) (node (node (lf 88520954929289) (lf 1008889885857349648) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325151) (lf 9371783757939645825076) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 101164599672846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 319523) (lf 1080977167783411728) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 7600977398250670227520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 15973220462) (lf 132506789388457) (lf 132506789388457)) (lf 3211601)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 1324114368157466630) (lf 9371657641756916432920) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100344237589254090412032012) (lf 9371954912317672259668) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 97867541135396) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 107212584484888) (lf 1006739467) (lf 1006739467)) (node (lf 16040419471) (lf 1008905279020367900) (lf 16040419471) (lf 16040419471)) (node (lf 64327135043605) (lf 15571083368) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 101167015591986) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 13691543628) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115288703145) (lf 9371900839435329765406) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 1062937482385784844) (lf 2056415) (lf 2056415)) (lf 17047617760)) (node (node (lf 2080595987) (lf 810740295393411088) (lf 2080595987) (lf 2080595987)) (node (lf 97926681079912863791333380) (lf 105565599039546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 9932505108) (lf 7047258149) (lf 7047258149)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 9371756720948718764056) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097415308) (lf 14161133582) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826572574799) (lf 1044926379994775590) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42333143965709) (lf 98966985670684) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695639569) (lf 918839882200645660) (lf 62125695639569) (lf 62125695639569)) (node (lf 974919) (lf 87970057420808) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 107764890763326) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 900827140743299136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 7527136365566029725736) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 882782497342357516) (lf 6241820701) (lf 6241820701)) (lf 3227913)) (node (node (lf 34636696870935) (lf 12482723856) (lf 34636696870935) (lf 34636696870935)) (node (lf 8412670172895966150788) (lf 116561655005256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 9003074038853966594068) (lf 7449944167) (lf 7449944167)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 7822284261949826400280) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523156041) (lf 14161313828) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 101166478721066) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671480971) (lf 864777994370547742) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579221) (lf 1080980466318344220) (lf 31339638579221) (lf 31339638579221)) (node (lf 1630359) (lf 828737101985349640) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 130857722298476) (lf 2056315) (lf 2056315))) (node (node (lf 10671546503) (lf 1080987068958376032) (lf 10671546503) (lf 10671546503)) (node (lf 1432213955031851066) (lf 109963242962996) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1843297) (lf 1062926485121794060) (lf 1843297) (lf 1843297)) (lf 3375385)) (node (node (lf 8191210140077751713934) (lf 1008911876090232848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161895) (lf 127554087092272) (lf 7584161895) (lf 7584161895)) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288686605) (lf 918821190502694940) (lf 3288686605) (lf 3288686605)) (node (lf 62128917192777) (lf 14160625712) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 13153894448) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 44533509398541) (lf 918833290969448500) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 123155906297886) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368537) (lf 720654015100207116) (lf 14564368537) (lf 14564368537)) (lf 208915397443676)) (node (node (lf 119307817394325) (lf 92361661317136) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926223028280) (lf 7822284277342989189172) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 8707745986390446866446) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 1368227) (lf 756688302966538264) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 9371873836529263165504) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461608) (lf 129753110380624) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375445)))) (node (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 7527028270378879615000) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871749) (lf 74772361117704) (lf 130305886871749) (lf 130305886871749)) (node (lf 925805) (lf 9002839860469435924516) (lf 925805) (lf 925805))) (node (node (lf 10403029131) (lf 10939990040) (lf 10403029131) (lf 10403029131)) (node (lf 130854635782310) (lf 13422362652) (lf 130854635782310) (lf 130854635782310)) (node (lf 134704738771093) (lf 16376291444) (lf 134704738771093) (lf 134704738771093)) (node (lf 958549) (lf 129754318340146) (lf 958549) (lf 958549))) (node (node (lf 46731190509573) (lf 14228414548) (lf 46731190509573) (lf 46731190509573)) (node (lf 105565532881064) (lf 7379508369780556333096) (lf 105565532881064) (lf 105565532881064)) (node (lf 1728667) (lf 738667307924226060) (lf 1728667) (lf 1728667)) (lf 16107962560)) (node (node (lf 10671579275) (lf 900812289282998288) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 116560715481146) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 6789203541226405904404) (lf 15906709733) (lf 15906709733)) (lf 3326259))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 112160387203096) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556239) (lf 122606687879206) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503521126143666995278) (lf 8707691956389057855526) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9463480452) (lf 112163272884252) (lf 9463480452) (lf 9463480452)) (node (lf 11289920812058490978322) (lf 918844280247222300) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777875) (lf 1044923083607834632) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 130854635290686) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087250813060) (lf 927851487487967304) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 855786745484361882) (lf 7527172394363048755240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 97865930522636) (lf 15101305045) (lf 15101305045)) (lf 3244303)) (node (node (lf 10551960982613777367054) (lf 13825064976) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912860231) (lf 116561923440716) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 828752502127525924) (lf 7449927719) (lf 7449927719)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 7822320290746845429784) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412361) (lf 116009617195046) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 11409162282) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955783) (lf 810740302842593320) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 7084306415907579953182) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 1062924286098276360) (lf 6510288981) (lf 6510288981)) (node (lf 1007675) (lf 1071986461069115472) (lf 1007675) (lf 1007675))) (node (node (lf 31337759301641) (lf 756688302966505488) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115691405471) (lf 123157382692916) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348688) (lf 87970460073998) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522841)) (node (node (lf 123708011454617) (lf 927851479636181008) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527523827993837576) (lf 8265096210403906191418) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7584161865) (lf 12349341752) (lf 7584161865) (lf 7584161865)) (lf 3391821))) (node (node (node (lf 110511187370119) (lf 13086457872) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315218445) (lf 810740295393411100) (lf 7315218445) (lf 7315218445)) (node (lf 101553901350691461298487368) (lf 129756532932656) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192107241) (lf 15972810800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605750796) (lf 1008905283517022260) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476296319124) (lf 7527109338470707314718) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 761931) (lf 639588118269378572) (lf 761931) (lf 761931)) (lf 69827243663423)) (node (node (lf 119309428072601) (lf 105557411463184) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575585) (lf 8265042163909842763828) (lf 12953575585) (lf 12953575585)) (node (lf 1892547) (lf 1098966279941685268) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 88255274414891845003001860) (lf 864774695634042904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 8265060189303468556360) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 6789149506826970382372) (lf 7449976939) (lf 7449976939)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p31247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1272829c53d09e21a7c7f450518d760d3c7e94f9f9f3e0de2827c0e906f1413608881aca09713dc80247f9893a1fe43ff8863103a213c43888690d9a1c0433086f0a0933c7442750478d763ef2822c54709d214bc7d747a590c61e92821c0330185410642786d0a07f3f6c426503d8776200e4378803097940ee35f86c10b1d1ef63df87bca07321d43f5c8450fd540de08d869f1f713ba677490358a1206ba819c07102d140c615c837aa05f02dc68b502d8d421b42815c4e90a621572814c7031fba1572779c55506da3bca254c1330951409e27690258bbe1b4a2acc4e708ee1562811c4910a4d3ece08c81ac9f3706b47cd8fb2a03f155480f502189ce11e42ad44d189a2136480fc35f1de53fbe2988fd48edb1ecc3dd886f103a1db440d8fef03753e062468f80a03b3f540a2881f03761dd63df8774a03715042b350198a6213ac7ea8167202f205c80ac8530eb5404e43188610ded3e8e7d181ba9f3f3e7c43650118aaa0da4779500f8aaa40361b48f989fcb3f943b6500b8dca1b8c2c7500989221b8c34b50078aa61b9c1b6870ca00b12342a184a8a0073aa41708e22a003123425444a5873a12927ffc59f0c553ff624684a49ff7207440d4ff9832a06b27fbc1ad1feb3ea43ac4ff3828a3f2a04ac34b06f1024e049800501293fc63b6886f0f660de27f7c4b10ab93fb632a86590b1d3fae03883dc9fd3046c7d8c4871f613f9e36f86f49fc7152c7f14fe590de204a7d9c54b1f653f8e2ae881310de3ece3b6886d1f653ed629e8fb49f7313942438fb89fc30ddc7efc81b103a1eea7ddcfbb0ff13f764098fdb90de21b27ecc0e703553f5e138858e9f6b0d447da4fd589d615727e9c70310da21bc7e8c7b306ed3f3e1e083f09f9b218c4304fcb8a9a0d340cd81ba9f9321943fd849c9f8f1ffc40e88690de93f163fc88630f993f0e37a8fc19e2a3baa3fdc8530ff53efe24384df093a3c7c7754fbd8a961b647ce870310c23eee43188709f7312740b38fb78ff2218c3ac4fb58a961b647ce886110c61dbc4388fb3837612ec3814fb1893a1fec429876503593ebe37a855d1e2b3c544304fad8a161bd27d5c6990de91dce40e87729f53218c3b14fa78da23e9640d881d10ad3e8e1bb8fa18eda3e7e43787b29f3b1b6437a4f9b90de1d827ccc1511de518ce2a786329f2f0eec1ee4f95833e07427c9c543073a129a7c8c31109e205a23c0c0790ba31e0442d87348b9f17442e784da80c707dc2e880629f1f215c3aec81d0eb93e3605080be9f1716b425186b49f1316842fb4f8583f23e127c3c6091f0b028413940c98156149a062c0c5000e03227a4c1fb1e913e0e2d686ac9e93042c1798f489f0314fc2544f7f870a104c1cd4f7d8a4e3b9421080c68c5b18b43bb4f7b83f60bb434982cc8f9320443e44f79818e3dde211842b0a4d3dd61e183f09ee7042c7b8c03b026d3dbe1e2801e9edb0d345704ee383f63b8a7b5c4f509b53da62cf85f680c7018c1104f2380863c8a7b3c6030c553d960d281a3003d3d8e1ae833e8e77217439d47218e42000a7b0c1a306851c8e39180029ebf16ac31547958f2a0aea1dbc38b08520eda2cdc3850b36125c1cd4f5d884a107c29347998e9e216c3cc4f5b82d21cce399875e9eb31484219405f80be136a7abc38b076d3d560fa803d040d3d0e0fa8f429e8307d47a04f5390b61e02414c1f5008a16c410647858b8617da393c7270f091cc62b7873110513d461c6805f0896172c1e64f4f8c0a181c29347958f02216c3ca4f4d8d261ab23cdc1f50d2616bc107800905991e3e42e878e8e531ca43cd478d871601142d883b28ea70e2c02285b10769084e0f782128e5b048c39687528c5b216c3c644378c1218b2218c4370a2210c27a5c4fd07e11f1642587c49e931a4c1674f4783ea01142d8820a8ef7212c3bd4f458c2602b41394f438b5e1a4c1678009041d208e39388230add3d0616482cb001215d410746338a7e13cc2b3462f8c5e15cc3194f3f90de1db279ec5c30be93cde2d185f49e6b1a4c17886b093bf277c79b8f3508da115c4f749df9e7a3cd44f1845b13bd3cf679e8c0108ba301279ec47508d22ff279dc30f0622286a79cc31314753cde23d846f08c6303a79ac9e713d611844ee43f380960fca799c0ad0a4d3cc634985a10d5502a605485268fa321542fec8450fa117ee2fe85710bf53cbe2a7848d09e6136a663c231044a331a784c54f1e113c162a88f049e5b31d463984da9e57183432e4f298dd61ba42c74f279df2075c792c19f003d0fce2dc821487db0fcc26183ec9e470e2c25185ad076d1836306860b0a4d3c8627e81869e3f205478ec8630ff102be0cf80ae9e3714dc24d81ab1e331fec42987649e2f1d8c78ac86310293c4e1fb84169e23100c22a4f0f8aa6136c38285269e1b0c6c09981869e1715441e08f0987f6113a783c54f1e0b0f042294f0387823c062a7844e9dff0fec2164efd852e0d1277dcccb19ae08d466e44858e061dcc40e88768317065419641818316131c0c0434187aa0e5c24287c310ba1fba19fc3410a4a0cfa77cc155033a075a77bc5a10be93bd618483769de706840e84ef181120fba777c38508ee11c41cb4eed8cce198c7684eeb8a8e137c295855c9dd314b423984169dcf13ac2ac4ee5813e028c2934ee382160b32770c03b0181) (ReplayFast.packedGroup 6 0x9ca80cc0450b62083a7f4cfa50ac13f0e2f482649f7f12dc1ed4fb38bbe1b527bfc7cf101a177c1ed84b70da53ce61fb8440904b3ea44124f278baa09a278dc53121f93c3620a85070ded331e02183b290df0fd4431c617086521761e083e890b704448024853806a00e4253485180b2136a425cc79217d0d061c28340909314bc86748458a5e3f0a41ec547203120e629b8fe88edb151c3b648338aaa3c9a415c4871e35209e2958fbe904b14f47d948218a8e408240ec547205520462cc8f7e901f0c3c79c47bf845e331a1f9c23707e51c0e27b8f0c837b15340de421183de08422b0c5470ac10afe0f982be842f07bc10b426d83e209b21cbc385072d0e661c28398872b0e141ca439b870a0e6a221c54908851276243849c8933121c24c455f8a8e157a380c54b0e0506e62a681b8837f15340df44478a961c02222c549088d11062a4844083ff152422241ed83da07fa3d3c7bf0f4d143640e850c8faf20743eb474b903a1d2a3b4c81d0ed11f4e40e87d28e4b212c392473790961cda403c85d100d1d5642e87548e47217439147c390ba1f0a3bcc85d0ef11f8642287e08f2721143c94749908a1d22346c8530d191f6642987d8901b214c42847db90c61f6a3efc8630fbd1e464318790900b21bc40247a390de1e8a3d8c7b11079202e3d888328feb1ec43fa47cb8f621f2a3f9c8110fe51d0640887408e73204439c47ad90721eb23d0c8390f411d4641c875087f3216c1fc472190b61c82346c8490d19170641585c08adf20942b74809904e15ba403c8210add1436407850c900b202c28647db901a143225ec80909791f6640284bc8faf201c25e43f98fae0fe23aac7d907f11cbe3ed83f8829b1d540a640038e5e000a392c7250005440635d907b8dc2066c83d421583de08522acc5470ab143fe2d086ac837715340dd50fd89d6156e2a3855aa1f7005416744a589ea150c25250f982a207427cac5551f29166e017859a9e6b16bc79a4f4385e23d0a3cdc2f10f353c462a88f10841f07d4107420d83ea08321dac38b07691a5e2488696821f124c087420983ea0822105c1f50415081e0fa8206844307dc11045678a9e159a256c48d0959129e24684a6895712342554405871e10121d8c38b07610ece1c583b2889f154422743cd871a0f32139c1f904e511462a88450889b154422644538aa2114a22ac55108a91c362a9870c859f07ec16742d183f60b42166c1fb05990b260fd82c8859707ec16541d58aaa07520e7c555039d07462aa81d083a715540e950f789f2406a804c6bf20113e1e0fc8f869e8b07e47a24ef98aaa3be20ebc55503ad3b9e275854702d2405c77350f587f610ca7adcf5b103d43ce81f86d0a1e300cc04550ef8aa20f0426d50ed85ca0b9c70d481b8d4a206a80dc54f203519d630e8674a1d714f47ea50e98a7a3fe2873c8690fc720743f1481b890e14f440d50e58ffe21a27eac18f035919d631a86749f931b6429e86f49f5f151c7d7481b8dea04847e4475b8a8e3f5440d8817103a214c42b875b21693fbe2a38feea1c71944803505589e214f482a50b589e20c4c03a85e3216942a629e90a8a1c30544779455d8a8e1572867c4e9219d437e36f9044a1bb3fdc0b14f8f89e20c4c03a85e302d23e3c36950db83b6061286cc3fb21af15042164f998a9e076c7cc50d58d761b6429e86a1219d434e35d86d90a7a4346271869f219f1b44427886190c6218437a50cd909e1b32865c54d028a06ea864c53702363fe2863c11120011f5608881848f9f214c3e7475f8ebe0f743df87d4a18b207c7fc876b8f7e1daa85ad0b502d141462a586e120a1430e369884d10db21bc2a5886d0e0543067d286d2a17f31dc71a806309b542f629886e1032a0d4c7f1cfe3096212bc24250bb8aaa14541b781d0a17303fc12280fc8937121c24d5089a1121d6a85bc53702363ee285ac4bb0da542ce7d487b4a16305ec66e50af87760f82836c53b20d93ec629b8fb0a15b07d417e50ab824206b284fc2fd213e0bfa854c1211f611cae00188110e55429e298818f203b153480e50a5828a059a851c3ff0a4d428603781688ec720544318763035d427e020820aa13b3ea43a3509b90a242264299088a11714ec84547ff903a1ffa3a6c7bf0e991f9e43787e682d700cc05f416382d612c40b1500d8a9e076c80650998a1614040d6509785be06b284ad0150f6d424e24384e302421a8c29b849c894b12342524f93891a3e4a848c5e309da01cc1dd846307c1423e01f80bea11b1ef41bd4fdf8a8e40ac7ef8ef490872114421508b816e06ca844c7b706f53bee71b824b1df51eee40d881d0f760dea843c11b03593e8e2a68fa289531234254508581ce06ba841cf9d21031b44831d06310c13e861a6814506ee3e847e54f0781c6196c783507f9f9a1ed283ec53d02323ecc7fa8166a0f70d4c242c54b0909419e2789066a0f341243684fd38a963f4a83bc6d920e54156243811b20a941d609a812d003d41ce3509044a0e3177c1f0506f832a3eca836c0b7035541ae1fd8526a0d3194438f50298a8e14bc36c90288ff314d43fc506782ce3e3c3685065824214dc3518fb0a0c7218c42750618ed2207443447f98db21aec24384e30d3e1fe282fc6df20bb1a8437a4485890a06ea82dc4f70309416628985150685415e24390558d3e)) (q (ReplayFast.packedGroup 6 0x4a5a94cc4f102cd4a5e3199258a52b43dc5ab529389e614fc94186931dc64a12948c693251f169c356528d89e614fc940cffd25024002945c31716bd4a262a184aca50f06840f152858d5a16b42535283a0023ff40859281808604da81fc5130a2a0d12223c6d1207e111a93fc0b708de03f293ec403003d49ee229845109ae148c0eb527989ea3e4a93bc0f902d149d63038404a4e313d41f8477f8efe07b2792c03b007e129a0abd25f03aa074c0ab8f24a4b349d49389259062e0c147dc811b151949d618b925916b949ce275855ca4e30c5c92c831d144949be290842ca4db0d7c0d08342a4d706840e95269898e135c1f75267902e3c6a932c3171519498e00482cca4c337746be82db1b81497e0ce815503a1448e2959122a20b0674882525d86be074a92dc6d120c61bea92cc31707021abc92bc6a11be1495640a8fee83ff0fdc0ff5035a06a10628b3c4e322cd494e2719064a4a313e43d3524f83460b32926c14515c1492e34a82cca233055c88c524980e2058a52fc4e309da297a923c36303a940f62a4903ca0f31a7c83c52438c3a490a922c0b70a7606ba921c6df0ded41e683c8498883b14cc1c9841ca4831a8486f521f8a5e487a91fc50d10d148f613982970dca1c3291dc6230ded487e350921ea46b48d491e923b1c9d48f613a82811a6148ee13d8d34a46b383491a8e06a47309d41418e62a46f09f473e523584ee3482919c041246316bc107522f979e1a8c5af4a6b89d2138c2788a6a8b8b171c2e284daa45b16ac107522b8d76271a914d0e51f3943ce36c90f30e01489e35d8bd29f4b1b447d2855aa44b1aec524522389e2203480a86d30976059a910c6231db1466e271869f0a6a466a90fd08120bd48760ca853d035d486e67b8caf01e6357a90cc47d0abd3f562988fd4a40314c4900881c9eaf3d5c1f45217823220f278fc195035d04fe78f9092827704fc004813aa42b038c78552138d3e1b42908c69f0de9483e003808c9fb305140c784e5023614dc7db849d0fee200479f876b1fb206e23e5c119061a20f2001c7cb0005483601e80bea417029c00f472f90461cba904c0e308a901a639880690005481e3048f5ea40b43a4901cf171fdd480640a8fa91fa91ac634986b0a1430c4c8504f5780723d5a8ffc38f0a4d47f62d786aaa3f714ac2ad51f98c9e11328fbc4d903ad47d62d591f3807a083a8f8c081010e007a2f8c5eb0be2163a8f7c06f06263b9a404c8090f920e5a8f6c6e7068547ae3ae8168a3d309c41a251e7819a06e28f2cfcd0a6a1bd28f1c00504411dfe3e5877ea3c316a41d951df831e06ea8eec3db0fa21b32890c3cd09b5107624c91210839476e35281211b6147663b08f3f0fce468e8d181b8a3af0f240708f089aab0e4c6aa51d58b423bdc8e9c57d0d593c8e04485f309f61e9c1f68f2323551e9e2f983f0865b0cb43d3886aa3a3138c34f8fb0a39f1a4435651cd813a02fa8e5c80d0da14726373870ca38f0ea425351c5878211328e1c81522233ea47e69110a383150c80284a70d320e447df51bf8a0e10628a4c80d0f9e3efa20ac52f08e2156c40a87df1f9a18748a48414a37b196c78851bb898a13640c151b989b206128dbc523086546d61dd8f38a247448c24e51b3876a16a421951b183ae46be06b80dd003d46b61fd912a8c0318044024fe59fca156a8d5c4c309ae061a8d4c65b08a9469e2d88f56a34b0bec7988302a34712e422143a7874e011a8d0c29104de0984100801ea33f015c131516d816e45b28cec39d10b9466e83c849ca33318d42235197807e0eca8cad0e50de1464e329844ca073110481c8446a3231944386518f89763b9a8c6c09d01853ede7db849ca3171f3c1f051498a0e1bc21f1c4ef0d3212b41c883e322920f728c4c4b902d1461e01c808ca30b032c0eb5183883246063f08766a2ff014c046517d8db245ce35d9172a2f702348bcc011026d45de186816722eb12ec36851738c6e111a8b8c039006610c28b7c42d211f0274847516d8a763ea43ef81ab0a12105a8b5c03b017d45a61fe858ea2cf424c3519078a2cb06ec8b1c50b0e0145861378344a2bf3b94061515d810e0e941f5515b8802191c226515989e245627e3c6d90a7a1a7c7e39054a2b30c3486a51578db21aec22351558342075a8a9c0350119454600a8136a29f00cc217514d8b423bdc8a5c57d0d55452625c86c902d1451e25c83dca28b003c04651438c2e19e28a0c6e1227f1aec38050c78d32431a14dc29b04c544f61ff842ea2771aec81451398776110a1d8c039076144de429808ca26b131c0eb51338b4e18aa898c3fd0a4d44be0a2818f037144b679f88130ab944ae3298450a25314ac34f8eeb1e3e1262893c5310aba063c4098f3f037144967ee855ca2473c7440a855ca2431f843fe511f8a561a8c883511d902a156a88dc50d10ed443e887870ca0e30eec838511982aa007a88bc6bb222b1b6438051138a461152888d0990de9443e31a8444a21b019c1ee510b90ca1bd2884c5ad0765410682484988d6b0fec22646af8d6a15d43574fb989ca1a7c29a849d1f723c7425d9040a20f156c78f849ca20b05540874fc59f8a0f72881c34b03ad43f6256878d0605433e3958808a17f14f47f34fb79f6e05927dfcfbf0d9940ae4068f7f1f660e4434c84ac8e9f1c843a750218c1e) (ReplayFast.packedGroup 6 0x346258f8d1845133e6118c4b01424bb42678c1b25be307497392e5052208647c385170a320d0c16182c10c1207e496d92fa899f4bb460c82d31882133c598862f18a64bb462585510a9e101c2148c9118ea167401881ed0efa1f24777839708c22d32267cc1925da312c6118c1b1882182405084cf09821a1463c8c7d18b210a41f48c4f18e9316631885a71dc20c0a620cc4b25da308c3048c410d0a324462c8c97099e13041f48c4f191531069768b31188232749678c970ce6324262cc5a925e1313e1e98b2698832cc43358c90984731c462c8c6a983b0d747c34c1ba5be0e046234c19a5be30646278c231839306697f92df18360e0460c4c3d85d60d0a60ccc3d1832310297fd2df25fe308e1c08c22a5b7146428b803325b60a8c050801f04e60b041a152ff84ae321297ec5a10bf10ede01f85a9076d4bee13482610b9208642c7801f0b4200ec18152f98c9a19242c752f78d3e2ce21f9c2ef068507be0f783f2a5eb015c04552f1885218c260cc23b1831308e6118c40984b309497a4c5984ea3162976cc9b18e20a0c62c4c6d807a253a62dc5a518ab00f41054c3f8b4a30fa625cc3118b20a046384c3f84ba30a601b820a84af095c9784c25984a30a411d8c5a984b08f497645cd8b9a0882611c223187a089411e8c3f25e2312a60dcc251836314c11f8c229837091411c8c1a984b31b462a823b1849087e2bf821f003d4bd66298c23048631f2979c19520a5318e5868393160d31865768bb306a62e5a627cc4f18da314c1138c60989f4bcc627823918c54bce116822518a94bc62e492ef80ae0882976c24918354bae1748342983b30746308c230452314a60ecc1d044a08bc60d4c1d983a08ec62752e7814e4b9a974c0e7009201da973c5510aaa0a3c9628260a5cb098c96782a4a5c7086c13152e186a20d3c57552df8aa6153c38d52dd80964b3296dc5510aaa027496252d99ea6084a96bc66925ab16dc2f252d3809e4b32108c04f04214b467a98210a59f170c2a885530c0619fc32e52cd8b7e0852965c09d01c947ee26f91faa5931d8c2af52c580a60392642d2c5190a31b411e8c54a58f0b8471552c5a58a31f41208c52a58b08e41238c5aa58716ac31852c18f1a0ecc01c8268a57f0eec22f8442a57b13ec0ef8184a57700cc8c64c05980a300422f8c0e97fb11c45fe52b988b611845ff4bfd88ca11dc5fe4c0588b211ac602464b8c960f1c22652b78a860fec31383a908594ad624e8f1920d91076270841ca567139c22f855aa5630424052801ea55f139c2b052ad8a623f842ae52ab9a6a38341438e7ca04b00f40634ccb918e177c45e44478d76111a590c00b002e02fa58fcb210bbe2c7a660cccb047a08c41248cc099974094121822b199540968128cc2a553398471282751cf54a9e7128d4d050239ea952c30302160b428a3d2a5228e34c413e8d20a28f09fc8a352a59a9e389c13d8e62a547001c00a8138802300140088138a5432424486903aa53f08ac1188e0ca53b006400680c6a52f05cc04541b38b5606cc1054957806e253e2d5820a9287255c4a18461129d441e26f9106a5171d3440f526583b20742104c5af041149368c78a9aa353388c6a582811cf146764bd80b91541463e05d80b51379451e1438e06864749641914fe581d203dc7f281b89c2b09d413c82771c2a3a648fa8d3ca25b3b948b5511d9f524472860c083213b01f400f5025846e37f27f4c4e90bc243042ae4fb3835e3a6e84e80fe9c33005409e4d9f9dca3c9405f4d819b3e3a6c70c82e51b013a6e17182e11b49367e74d8d9f05ce38527c9c5ab04113dfe01d813c8367002c006903a835306a428181b280070c7418b8a2500064992773c52d0ab5000e18b8003135519d606f80d9003d105601f918c80074a5c9458fef102a1f7c7d485310702105492c8317060a2b847d98f9316b202dc33a84950a623fbc40a881711da23c47c98b590006044440f874d101a3dfc28a8fe916ae01c493f8ee7019605040e74fe99fde205c80a880d09d613d425586990daa1b4486f85d509762d4c0b4901f00ce49a2001c0b71f52000c8b64f939fde205c80a87cf101a14c42758f929f6711f4239847908ce2d845ac8b57233a2d6a7c9c5431f263dfc088929902c612ec03886d116ae1a642524f9389d60e441ce8b5700e2451c7734f7f89d6129c25684f50d322d5c3688071231d000e80a92990356488c0b18143028e064c2ca806d00e2000a774c8150fbe3ea42988ee88ceb0e44774400380060e621c3c1f703ea09920dfc041095906660208045094d065e2bc800b0b1604dc3569000824b009486581bf0a0a063c0cc819700921f6409283870e9d105694b928b09d2496418e8317060a0df494e8a25082a2d5c23b85df1fd2158435b86bb102e20645b1880d1efe488c4218fb30722044434c84ad0a26150c386867516b1105618b81b5063a2894926929d252e4a2c2749259060a3e4c5ac852d225a10527c9c4f51f26044441e8a8c882b13d40da924d0cbe13a4296855d102e405494c8111204a4004253869907221052812c1b5249a14445468717031e06e406589ab019a2d6c1e091a89fd313a423b8fe920494a761c09297251613a418b8b610e222d8c29786d90aba20547d48fcd151a063c0d786f725370a146e8519d8be613d48ce52978702))) (q (q (ReplayFast.packedGroup 6 0xc240cd834d1f7e12c47d14fbf869a066c1848ef51f464f6c3db47fd89321ff478e85fd109e3efa9f6c5e10d9d4fae1a68fe720fe0dda9f4c6e71e660d149f3c61308094f9622e8f12a7c73ca429353e18baa217299fc309267d4f7e1a89116a7bb12d43ed53db901a45d2411c635239117662ec88229de31a7c778441ba1ce106a9ecc45d08854f2e9e5841aa6970ab49a54f8189e63e029ebc4f907820faa9a5c62326960dea7b7c38d1edd4ece35093b2a7ab0c345aa4feb88de3faa7abc3c109f23d5c7e753d38b52167c1f453d18bbe2dc29e7c5d51f9d432e18884f10d760d44865537987824de29a6d34d109d4cfe99f93408c4311d405c862108314f3625987daa7970e449e4c6991ddd4f1e2f98686a78b167c2fa536d8a724db2968c35117ad404e1a68ba0909b14e431183771f461ed4285901282cf41a4386412586220514278854d0d760d4436c870125a221cc43b884d0eae1dcc3688f9102ce1a7c092533d8a724d3a968cf3f1fb64cf239ad2d10e693ce61fb87e7100a12cc79c53c38af2162c35651d38ae2474a9e0c3111f414efe70d8e9705b6369a196c32d1fcd4ef62bb85890d594eee2e78220a77315dc2bf85f6a76f15fc2c486c32661325e2c48585071e325a9dac5770afe17d29d9c69f1721469e1468262a2c701148d350cb8da2213479f8fdb22c6432a9d8c04124594a9695282fca75f15cc2ba86eca75b042c16753ab89e63e048848c1aa753188415880b91a753dae1e28f6aa74f182413953a597420d4c5eb53a394860c4c59642b7856e178433e52f1a5e2219a9d0c38306c21c5a9cfc65f0bc22c7a9cec10b05d60b3282bc4e320ad08362d5820ca7371a443765067828a419a9ccc5730b061ab29cbc9c706a626da9cac05301153bc636c8ef0a7271aec59953918ae6160c355538f828a479a778cef1222d4e362608526a717086c15253898b4e16a42565387898a1c32604c4e309da30229c2c3c507e14e0e3509362a7031164773537f8d020a7a9bec5a70d5541ee35d907aa6f7029c15253799e22114c9bbc0e1003d467e8cf8268a6eb2e6403889b6a6e73c547f353718d5e36aa9b7c69f0d422d729b6c6df2475467e8cf808c8203091c1258100a6d70d4c8a05369862e0e0a9b3c623017210629b2c6bb17b14d8e274855d102e203480a9176a63f24a4495801e811f015c04744099f9a3c7429c84e30d3e1264204931ea6c316bc3564f338aa61b9c7998344a6bf01c41f150fd8c461bca5c7c69f0d422e3a378d0fd2001102620486f0a1fb13d487e535d83ea0bea9adc46b13c54d661018302a6af291c1868b60a6ab214c0c153538d424d049a8d0630d9d41ee0a2907aa6030d345d252e1a5c24c04582534f86ee3e8c3da850b269b3f3482e534ba0fe1bca9a4d07f06f14d1e36b870c9f9f13e47e7533fa0fe0dea7e8c3511fa23cfc7ed933ea68b0ab41bd534386a23e8c2858fd2a37f1bdc280c501237d3f461888fd0a6831a8430e86f2a67f0d4499ed13f0a16432a99dc4f106221b4a99cc6bb17654cde350869f16ed4cd675e8e6306563a7a999c2730ae6083a998c38d091e136a820c4e32081043e160810ea65f15cc2bd85f8821f053c08751b9898a46e2996c15300c94cae34291f504d14ca673b8e81264f125c6cb532586a20d3c5715301869a4c02991c36b20d24722990c4fd03060614044831e93db11d4238845b13d94c7e24385330fb5230646088c3003d4c7645d88b9003d1b3e36784af0da94c6e32991c4a083410436a4c4189c6310298cc30305f61a4c1684f1181b63c42468c8cd11a2007a98bc34d136d4c560a9807f03054c4e044831b03014c461b4926aa61f1aec1a88fbca61b194c782530b8d7e0b32984c6bb0a661a7c7de5307869e2aaa982c4c30acd1f4636a87d107b54c0e2c081f703f2161c32e829ea6030d3c57d52438a72490a91ec0a72479428627890a0a23f13a488f48458d4a211210fc1f7043d30165fe8c04a573119495c52c78b421e1294bc035252d441e2959106a5871824961523785ca4b1a8aec275246d44a627a915c8d1b137c894448b89161a321fcc38907f11d561c487549f6b063c7da48398b5a20e2932c15124c94096050902494bf13c452f4811805a20423fcc54b0ff14b9e0a892e6983713cc60d523385f248ca97fc6e1069e44fa804c2c3201140de29e90369037138c40d4fe38db20d447f152fb9fe206f293ec45308a20f2493e52f1908619f2973c1d9203d3dae2468f6aa5cb117c1dd8440a5b73cfc2a686df1f96066c25a8804a1071aec84143e580b20f941e645178a2e0c0a40dd0650a16206a967c3f7257d47ee75682d91db14656311861f12953bc64388fcd0de13bbe279853f1ff9361e1c5838f21ad32761c585890aee13dc2538ffd02661ab264bc6ed0a4d310634f8c40992336046d582d51b0d31d62ef88aa8f7f330463a87bf1c0a08ec6684947866e149a49fc4fd07160e342f98ef0927b24f422c846b127d24f64a3845f1279322e27e83ea98f30e3c1c691f898eb330466e8e11045238da62cc52b0ec647ea4a2c94d128a0e4c4aa4c53850639ba627c3112531310629a91950939306e29f84a69073128c1da46fb89ca20e2305c5c30c16163a379c6f30a021bea33cc61f0cf1306634187168efb0c0c2d3851785f61a4c35544cf899e) (ReplayFast.packedGroup 6 0x2f0a2f0c6230bc125b63198aa50daa13ec80d896c94bf37b468882871b8125b6319940b0c66063c5df8bd1170e2702396c72d0f391b5636a8fd10daa4f7c43c87bd10ee1dcc4388fa906a2297c319896d1532281a81bc2ad06f12a660c7853d035e413c0de4a5f8a6a1a7c98746d58daa18cc38790370daa1c3c52446d59532422487b863314be27ec554814521ee2a9429a869f153e0c442ef90410daa215c3ae8f9107aa43aa844c18f0c6643dc8da8311028a414c5e88bb7138201c415c90891f2146d631990f71486291c4b18a3d0d3e11ec2ef90ea90470dac35b8822a29b02d40d750eb9bf245346fa50cb869a4d3a54cca990c66292481bcaab0622051481b8bd2a14b0dcc38c4c438c3e1bca54ccc4315322a82621cc43153218cc1888aa512f61a7c9a54ff59e4a03027f8c7b51fc70abc1bd4df7874a214c7928199008d310e4fd8a99831e18cc54c8c4320a62efa621ca99147d06ee7f881ba95331c3c54c4b878c3a14f405b8475035e2e0e3b3876b0fc221ac8df4a99970e187454c83110c6614f40c78a430d3e1bcc43487690ffe06bc9fa840f17052e1e54c8311148d2a663198a990e1e063c8298bd1281a27025c1c62f1bed2d2e22b91b495331c3c54c479982461e6415f4a99831e2a62558c3f72302105a54cca47281a258a0bcd0a51fea43aa092cb4b02f204949ef88771ff62d7c47dc4e9063d04960bc8b4b1562049427d901b16b123ce29a9056824b2d2c31981250d3e3ed486589f8824b23ec0928a3082f305e45a58a9902f22d2c4da8ab1170e0dcc87b863317061abc9d987191bf2118c4798b8a95332e4c2978fe315312d2e0bc837318861c6a479c6532609216629a8fe68bc3178460085e3169517862f085df167d05e60bc88f310b24d8c5a986df16be4dbc8225363a7f22d4c0cd93c1144a2d7c27b84e90a5e0c7c3b68813102a500479f8fa9060a466c546534f8dbe4d2437a53058a824c1435a533d8572033497d519b831e06ec0d681410fa9428e7b290a291e71b9c0bc8ab106e6216499e869916b24dbc47988ef0a864c8c26286bf0d823ff41d48fed0b1e466c38f533d90b205e41b98b5f09d214bc18f9323102a205c35b8fa9101a1b441828311144a41148dc850b022206b4546485990b218cc9b741978036065a94ac3a91ddd21660bc8ab1252a13b45ac85410e1e2d842ef885906222894990c4fb0acd21663878b610daa21643de903113554a560bc8ab1252a2d628e3c58f233718947dfc3fd04e218520bccc4306120dcc35091cb1f7e0d2c0bc8fa723362e826f1c6af0a42144c8e783a91bc53e9e35b8ba109d23e9c18f519ba80a411287fc5210a2612941ce91cf1bc7169c21647a78dae41120bccc4306e605e432f871e82f32ac41848c430d423efc9a7817909da503c26a86b70d7e1b4442788571f9a3fec3798617063e2f54328868713861ad43d3846317911e9e87f8df8863f14bc2ae417995620c2462186a11f7e4d3c1b991c7267a4c8c27e84d909aa1adc35f93210222466c9b186af17a2378c18f81790f4d4d8e252839d26c54cf699e8bb8a38f2ac41848c430d423efc9a783730642378c9de86af2732471c27a839d2646135435f9363a1fe0fa28e3c5430d422ee451e8913264614bc9b184c5207604448e3534f97360dcc5e0933d89d214bca0a4fa589d23e9252ec7b7101a1b3a4b5c96b08d211ec52e496b92ce11844b552d18de60dec33786cea3971a8418483770f6e20348ba934f0a063e8a8bac4b122e919e6157867898871a84319940695634f6c558853918862a5c274855d102a3f349b692d0988714e42a6818f18864b4436f933d09d2157440988151f523f348e581aea67b4f6c5588b5ea5a34b445588b52a39714e4402840b0ded2ac65588373239618cc38d4ab1a5a24f6ca0f830906e614e4350933d1f7e0d2c55884e90aba411440b86d7101a4ff43684f83894e3e0c800541fa7b64b4429d818f0d424cf480984e90aba20547d48fcd035e1bcc2088de8a83b188c05c850127dd3f8e0c78b5f1fc62d8a968d41d25a22a32a0ed2d10a72472c0c7863316be13a42ae88151f52506e05d81aea8330dcc38f4f0d8a723c32a08d061035d4b46a08837325a2505e2ab871aa5a34cf4a0891cb0c664b42a08c6a1061214e41b994110aae13a4a0ac55d102e20349a186d0a8231a8429c93db154e063ca0890fd8ed621ac87e541381960a8aa08c1af016e270a9edc6332395476606683f723b206ba99ec6a106124cf49ed8376a81f0dcc99153db8f6e12c49ed540d8a7602dc15c81af281342cc1bd53fd8d6e059a8e5d1cb0d5e495c5ae53538696059a8e5d1cb0d5e1a7c346852d09d2157440a8fcd27f94cfe42187668ffb11b43fe50a989c61a8c8545183816e460c9224ff79fee313a8e5d40916ba502435783090d42472c5e7940b17a24cfc9a986731bf1502e3878bd2a8131a7ca03c6af1be142a60c790a8a80b1b5c0b3540386120c445125401869a0dda77ac34d1de94ffe34091c8a7fb37e420686f2a7f70c2c9f653f9869a2d4a423c74d108d4fde1c993f48ffb14cc1c985df0ff94fd6271853309314686373836b239246841a24f6b82a63daa9f4d3e90a4d4fce1878b2ea7e3214c0c347fd89da1ff29a1c6b72645472e1a886bb26860ddc25891cb0f6d4fbe29c923a9f7f)) (q (ReplayFast.packedGroup 6 0x2242f992688bcf17b42f3526989fa49a40c35461a34a09a2a2fc52f20bd179e2f3858ea3ff123c8ff545d8c9e51029f6c30f27d947f68fe82faa8b7119c5f254599db2399c13c8e80a6bb07ec9ae545780fe3c82a2ac6df0a5e0c7ca29cf150ded1f1e1a691ca8ea31d443e3452b8a561262a28c49309220b42a27c6df289b187c37b544b88fa119c5e5532d84324cb2816c30920595126991871aa88f0224790544580ce061aa21c5f307d151061fd8450a56f12342a883fb0c964ada835c55120d550fe1d584a6a83f0fec98d502b8aa20fec3258eff0c4e189481146d589d2177ca0f8477102e1b5481553778846113206dc0db26ed50f62f2839728771f0c417514387f650cc21986352285218e0588862a873187ca1bc2b10cf950d634f86cca8670fec8e254318aa2192c81153e388ce14b42ad88131e7e1f9ca1652b7a56e4f8aa17c3fb0c9615441e0915b2046189c1cf8efea047163c7949022a85b0fdc8d1c0cd234547e61fd91f8a8570c4c59450498d46424c82486ce8f4b1e9443843af86360eba09fc13f1dd550a62e285f6a2c33d948b0801ea84f046c24e54258016006c09b47a58f4a0cba185d425143a0c2c5145425861a0c4c58e54238216010409e4839808620e2a10c76d06f1507e23b8560a8370c444fd54158f621e2aa09c4a722124002861c6bb2185503e0208206a81b0c2418783111431043e094810ea80f0d44555540589fa04c46fb5401a09a4002980c35126014ff61848b56a7f71a647c053f5845e4b729f5c3251bbd4f7e1ba8dd0a7b707ec0fc833ea3cb1b7c8f25341a7f6213c7e69340a78b0174110536d8b52169c7fe5363807604e29a9d3c50b3e46f29a7c5a90c554606989817923021402989c53d26254d2e2a18526a68749e417b84a4a627188c0bc930fa0c21bda909c1611fa9480e34c84aaa3a3480c90e51bd8af618aa8d9c8691ff623ea87ec26f054542262c3862aa0f3177c36750578d3e437a80ec52f2039413e029801ea027138c9094fe586f242cc0d74fa7816e0e4c4154fa389f6406a7d0c0e9035d2a667cf92fe8ee71bf43b8c3730e35043e0d1810e89ff46cc21743d189fe06ba1d7c083025e06020bcc53b283504961b983d1024a1bf438d414f8a6a1a7c7f3412587a2053c5eb814f02f20f440928771031e0ebc088813323a22f3a1d7c771029e05e41e8837315321dcc1e88179029e1dc454c818f075e2f3c7d0837326853e8634f84e30a7a41e4368925b0722213c30b8fa9035e02c4209843117810ebe09283d102f2053c3b88a99124e24941b984f7075e04941b986a926460dac8dc903b05da09c419f43afa0024c8c1b583af207d2a6629e818f20262e8487e81af138602dc5e08fa1179e1a7c85f885f10d63cfc3de8a989f4313dc802869921111dc60a783d1154d053e0bc83d106e61c6c1e88373029e1dc490081110ee614bc3b8818f09d20c7c40a8fa9035e4804088814f024a207c3de8817101a0f441b9837b1f424c8c35b91b90da20c6c34f8b2d056627027d0c11109d204941b984f726461adc8dc86d106361a642558f4712db0a046e0472d820a1cb23b8c12509d20c7c40a8f1d0a5e1dc4088813320ae2a923b8c14f07a20dcc3b88773860a46e49914771829e13a418f881f0f7a0f44092837306f64c8c8dc831b054e2a020a7c96d09d20c7c40f87bd102a3f347d488131e7e14bc1e8837315364804088814f173e1a7c37a86d70ee20c148dc89b726a62a623b8c4e9063e20547e6852f0dea1b5c40f87bd06e60ddc7d39352829f25b454d920102222424486818f09d20c7c4098f3f09ee1dc4182830f03020614591814109ae053c0a980830372007c4db80cb019a46f45ce477192da2a6c90081110a5e063c274831f102a3ea40d7881f0f7a3f341e8837306ee0d2c3b886991f4e501437a477189ee40145cd80b7136d05e61e8812506e61dcc987818f1fca29145eb8311028a13c47d0905302f23e8c5d08bcf02220d2c99186b7098a194429e818f075e1dc4a0981b88ee31dbc3b88fa9101a06bc36880bb0d3240145e043af898a249c492826f04e240ec354900509562f041d785a9018e413a7f2d30f0a7a063c274831f102a3ea40d78fe5016a258a7f2c53d031e13a418f88151f5206bc40f87bd102e2034900811112da0f441b98311028a414c1bd8fe50e3627044db9323098a1adc3688699200a463a987c3d1154e27ec18884e9063e207c3de837b055a25ea8dfc6a923370ea425650eb8d4e1a5a4b6c4e9063e207c3de88151f9a204c3d1852f033643aa3b9c3d128311b56088922287a304942a686d509f625b435d93df10e221cc43b8fa91e3a20343b9919b237e121c27185350d3e415c24c86cd0da20444182830f030a05043ec8a8107a24c4c54f51bf89f61aec9ef88711f5221dc3b991bf23371b641a8853d23360c147e951bf8c662a928dac539177d422629e9088a1fb1dac4358fa90f6a1d843d1853d031e43ae1a686df065e0de413c86f6a1130d347f393eb10be21a41828f3f0ed2466a4b6c96d21121c3c55550898daa13ec80d896d0c5e2a84554861d1bd925b636a84fb203625b2820c9291256428c98f49a7854e0ab415789a692db25b434f818f0a6a41043878bc5138e02dc87e81aea08318bc062918f209e410468b504f8c4602ec68b50418c3e) (q (ReplayFast.packedGroup 6 0x2be4a798bd509f653ec5d88aa9138a063c1b5853d0dce1534494892b0cb61c3426a86b70d6a11342298f1117860fd420080cb01c202dc81d81af0ec21d943b38f3f101a1d243f081bd037212c425a902d100a2d84087931f025e08141d38bbb08de49fc07f8419082e0f5c1ba86ef0d9d0e9e20a8085074d53eea79871317a953e62548bd0a9ef155c38f54f3a9e62be2a7ac1e7024953ce4e28aa9031e53c647d88151f522aa4a77c531229953b605a8102a9d7203480954e98b5e0cfc1788f4c970305445c054298b4a50a2a73c1a10dce0db41a254e58a860e74216445586de038c38685210a4a115426b81d6a9c714d434f90469f3f1b647cf913ea9c346bc149925ea9bf3d1430480c904e553761348267040208648b04fe19fc23fbaa6dc6a122ed1f963f287e10ed6219ca6ccfad035d2b9e3508ae6a9af07ec0fc834893b304944c749a7934e276459d82b11339276615482ab13b1535668780e7196d534e1a68ba295cf1a7c573523982a6214213dc27b1b7946f62b891bc84f7372c13d8d0ea2bb4e448994eed8d3e2702769ce6f1cf205ec07a8cd89c4f389c7768ec90cc23b2a713cecd1da619b476b4e079c0e48e48ae8e4e9c0f383471382791c0d439634f90bf21ca23ca0e7c19f039d534600482d0a99f0d7c16850eda1da369a74bce9705b20b8c70b4e979c360b7474b50eda1da3aba92ec647238942ae29b90aaa15f05fc0b884daa06b077492e46c789da118c3e79015215e1b1c81947e38a7a02dc6b588690ed21f8c81a5461810604bc1009460a89b14f4a2654cd8702374278ac0bb0c46353a37cc41921ce1be2773cf151dcd532e08c920483171b7c0c5513b89d244ea898d1310b1d2e060ed84fb29222e040e8432d8dbe0cb2892c4e9224a4bfaa64c6bb06223f4a8fbd1f70e19531e26684930a36075c2168433007e46baa62c31120a1530e7d48178a9833fec40e54bf81424832a5ec36903ad52ee313858ea827214ca0953ab8a7e214c9d554b983d60742404c38510114f7e6f293df1bbd52de1ae8272a96b4e242569001085213d48cb54b3881a0f541cb54b186763ddaa57c66308761202a56cde506563732030c0630442018426d54ab817e027c0e74be997d2118c5f94ea19b8237441128dc685cf0b9c6c28e2b05be385a173c2e71b420b746d842e785ce0b6c75054a981d6343a9cfc00f000e022a091c10502451a2e34582bea577165c0f64415882a4aec1f5534186de196c071927aa06713bc819531589fa3dbc00f807f07d54a2e3f38f3f031e50b2558c53b1f023bbc0888391156206a27a8c3c307dd278e1798ee2920319cc1ec89e291ff04240d348fd8d424d0247cc4e9224d23de29688dfa51603fa45bcfab1f01212635d8b6288971c4c5af8a8d0a7a112c35b87111092240445b830500063fa446f48b789d214f40ec91b902221574442cf1721d1212622584c503b205441b381d10a2a497c4248b812372003464e813c90931b7c22586b703b205441b381d10a2a0c14424869f110a327447e4885951a112c182800306ce1c4429e81d902a207440c68f9524be13a435b855d102a205c7d4880d035a1b4c0888b1f23764c54042801e88971c4c5af844b26de437a225c1d902a21c441b381d10a4a1c3428f85151f2a497c389855509ee4d5426d844b1ea23dbc2bc858b11fe22dc48088f90d5a13a423284a5110a529c47b4b8183120614029803525612c7e9cf8b1f0bc62e02923c15103b2491a9aac4f702624d52a53c539223b02dc88e921c8f8716540f78783872e1f0c3c154a588ce5212955d093024220043b581a89a434aac69053e986da0684373855327d10f8625884b907c14dee9bd82729dfb06843738efd200d30f61f98c3d04c5057e27784b902be0f82254c4f7095137de27a8df6a9471dac4358f9ca94318441394fdd9d4238ac16a8eae90db52147ee92fe83771b641a8818f03760de425d886ca93f14f47d48fcd21d24fec7f3549d8ec2217c87490bf27f704449fd528589ee150c9429004a937182430283448123015c1278090a933382c70e82311bfd360e6c182df1c3d4aaea4c92ab0502353aa4cc287050634d2690ce271a424aaaa4bc7e71e7e468a8a1cf0b01960ae48a1452d8a5a11cc2af5495821204daa49c3a1085a10bc342803307d910f6259843d0fb552460a881db03a9523e0048005059a15f4110521f89d2487a8fed1fd05fd5236298855ca9170444a44c16107c540be062902ea90f066c1a681bca90b14bc2af5301902a3f34297944e86470c8c19052e1a6024b82295c4df0a5530262748c08a62b13f498a52c78d064b1a8e0c4ed23814ad629b92b49b3f12346cf517789e245da8a4c4ed22913ede2728fb68683009c1a0534fa69e10ba410c52f10414dce2979373063d450e07f80b12285520e32d947ea9031a14218513799da0f2489b45058a0a200a890c159224151fe1b591c88cf3119433c547d8a16218643087b490db21b43d9547b8b5e1aca690c2851a4151e63528c42a8ef1694a3ac041041d51ce10d8266a02f405c0b254718c1218aa8cdd2312336083aa37c699188551b61c7838b086935ae36c86f699ff33fc0798d6aa8d7124c24882cca6b30c5c9ac54698b461a1a934c08924d14f569ea8a3aa8cf0c241888a2ca8cb0c241888a36a88f0c6ca2354638636) (ReplayFast.packedGroup 6 0x42140dc4417938a036452385cb00e22eec03381ab07c62be434c84171786129425844179552063c06c8a47016e105c5e8811b09ca20ac20e83910ec24f5c9458bca882f2aa405b853b031e036452381451dde3e041c8811122da41b43b7876716c206e43f08bcb0196105c1fa8f028b9706ac55483e315f2063c06c8a47028a1a644e285cb17a21bbc5e1853b016e1d7c7778f81072204448b6906d0ede1f343b38b6103721f845e580cb082e3c4c1fa8f008ebf271455486ef178602dc29d81ab07c62be40c780d9148e2f543b18f1a8ddf27141f18af90356172c5e880d9148e051434c8aa9094a2eec277875f02ca04447c086ef17aa1f3c933475f938a0f8c57c81ab0b962f4434c84a51552063c06c8a47028a1d5c80a8f3f102e479c0dc8f1b1796032c5ea8f091f020f248a98cec8b972aa40c780d9148e051429b811b09ca05943ab8759202a3cfc7d48f1d102e479c20e906d09363c6c5e580b117860e445ea83fb0a8210ba0d5caa907c62be40c780d9148e051434c89c50b9606ac5e8811b09ca05943ab87591e7e3ea40dc80eb083906ae4e2869907c62be42e58aa9031e036452381450ebe2f547c0811109e214f40b287570eb23cfc7d481b901d606aa2e5caa9031e0364523814500e203d40778bbb03721dbc7d4841d17a21d7c2528bd517863c447c0441d8a6e046c0d543e38962107406585cb01c60f8a3afc47908e64d7a1f1c0d9148e2f542758699155227145e5944b1e36205c3e790150ebe0f8c5e1475f81b2291c5548f1b103e1d3440a87df10261f9c05b83f70f964f6496780fd07220ee45dd806709ea0faa377c69901b2291c1f1c4a50a860f8a2e5c6991dde3e040888391083a2aa44e2927f03522d840718bca896b118c89c441d8d322aa406c8a47138a24a4495841d09623bbc7c08391022213c425a8ba3034240d45d883110dde06a405b8bc3094a172c5dd8bcb00e2118c1dd875f02c51bbe06c8a47096a2e8c0d0903517623e040888765202a1bbc62744b59dde3e0402184b5176203645238311155206547c081111dde0e4429e90e921ba1d945b0806700e2488c5e593cf177512d6494892b03ba1c4c0ab8bd9069612d2789c0d9148e0ee41e08bbb09de3faa2e5c53f091a4a54a20906b1e12172c7944b618ece1f843b287cf01b2291c55487cb178612945dd84ef00e2118c7cb47cb8a7602dc9f246ef82821bba20ec4b117aa271420e8aa901b2291c29884eb0ab6205c80a87cf0d321f2c5d18b611e262f0c25283e3977601c40afc3e30222058c0b286c902bd3c4e55480d9148e14c4275911c96c3036452384eb1552150ca538bc28f9746cc5d88bd5138a107455480d9148e14c4275855b102e405440a869906be4554263814109ae1364a1685431786534c5ec90070c6a1f2c8f794e720b22d84598860f0586196c4e28aa9016e2f5406c8a470a6213ac2ad88150fbe204c3f3892912562f2c7898b4b07222eec2f883e8a9a71bf438b542d8282131c55480d9148e3ff48008391022205948b6807126bf2f0c2528bbaa3672f544e2841d15520364523853109d6156c40b90150f9e20547d4837303d646cc9888ba2a3671a6455480d9148e06547fc924502222f0c252854326be2eea852d0611f911c063de9344895f3cfc8ef43a78ec23ea47ed88150e0212bc2ae40d981b242941d344b5a22e3f6c25a513f855a2a62877c1510ddf0da48aa441da36611e45dd4409831e0d440d787611e7e3f6c8ef84bb22290e9e5d883a717aa13ec0ef89c508122eec2b38541178611bc2048bbb17620e9c5ea89c51552101c05b86ef29a62f4434f862308391bbe06c8bd917622aa429e90ef29e5102606c8bd917620e9c5ea8aa903be1024182831916c2435427186ee88132ec41d38bd503be43dc5e180d917b2271436c84fb21de152c494892b0ace18cc2888bd108121dbc3f48871227e455c1a586351702471457c8bcb08ba50b2a79cb610d4253aea088f9ca9a7077c27d831902664eac0c0531fa0c206c28ecc083030d46ce239944b1e162f0a877caa9031e065457c92e7174542ee2ab87169e23044483643a78aae1c5c06cc3a702a203645d881d925ce0d9c38981d117462f5428a91b31e211eee40e830f0f75195e0ca914c81b32aa485d8bd50a6247645d180d9074e05441b691550196271493f80df855a237a06cc3a7138a05441b69155034224a4495847928962eec06c80df0cae11cc5e14657878213f42a983fb28661954385865721de143c2499023003e0e7c04283ea91bf237c2af527f938a02d455451d9955242ec5ea8531103a20547d48195035e02d44e24095819603a404a81d6a1770e9c7d9c15109f6076c85d85669e232aa429e90bf20be1a6434f94f916c13a6e74d921c8ddf18cc5e8450d8dbe121c34f850d10d221621d3c3a7138912d6554885f293a42fc258c69f17a10e9e55480b5155253ec5d883a715f2534c0c782ad0a7a3f921d3c9c50dce2aa457c94fb176253cc5ea818f0aa614f40928563074e2f2c0668415178612d479f91e7028212c425d86ef1776118c55482ad016a3eca377caa90a7a063c3778bd121521a7c7d88b61022202d4a2381af16621d9418794ea8ddf24a4495848d24f250141ce812b2082003c98a44b595522be44e2853d031e1d848a64415831e02dc22e91d8874f))))) (q (q (q (ReplayFast.packedGroup 6 0x44fe48a84610bbe248c76ec69f1db91f2e2a7923e8a67244448d9277122a1f2c8c2450d8a660fdc28649459bce37ac1e98de88f971c3c6c087cb112625341a7913e8f973604446853b032a0e2c92287610ece3f6c3f092ff0f96251460d811121ba3c4445950dd862201c486e5277922a246c4939277230a139c9c088151f5249fe0ca8178a4ef246448d892708be139c8c281950a62158440a8fa91ff206bc08880b50716437c82b86992512270264ec5431939499e04583eaa0c71a7c8099063217d48fe0a8923b89f64eda8f7c69f1271479e058921ca3cb306c9198eeea19b155c0f24d838dea3f348664d81871600341c780190a8202fc2174c9187160e3427c94428ec702d43b142dd9922360416c82dd1b053f76110829c9d2f3a5c7ee51c386c64992468c00d003a006400988d0a367207c3de88130f4606541a7832f04ee0de28c2c00d003a0064009931ca2f70a9c737516d83ca049289bd0130d3e4794427511d89ee129a832c555034247fa523c4e9148d3c4629f8c9c9c3f13dc7884c919b02324416b82db1c3d190e27090648c8306348c245698c8215a43214fb989e20c347dc510ba98620527bec5ff1ef93fa62988fe9097620f2879cfef0232470a397c13324f10ef61dd83bd0e5d1f762a483f7100a1f72856c4e10bbe50d2653c0e9194d416e099905aa13f42b484f50e7998a08bc700502786220f8242ac3f107da0e847b745fd81c646b21f0c0710bbe11ec813885510ae17f43ae83e0a16f089c73850b18a4610b23f2c7e51d5140e66e4852c9e2f02dc2968f1703513c4609984aa9dfb3bf48aa445b8db21aec22d83f722fa18dc78890388fbb1f7420c5095a47e490a788d3cd10e12a661a78a988fc7187423a87e283ff0c4478841b987ee1aec36c854b22ae40e4438887509661f6c3f5818d037207fa845c11b0ff142160cc92309b933c5c92249e38d26278a6dccdc9048236e27ebcfd7054541f601a917aa0db38f411e8e2ea0cf150c95b504189ee15540a8924726aa4edc8d74feb803200740d391fe9fb315f42fc4fb9831e051483e467f8b3e19fc315407b82c2009403d4f7d8cc616fc21d80d30c7e1ec43a141f1807e3df204cc1f1013201243904fb789ee3ff27d5c5751dc537666e682791ba1373e2a181be9b9716948f941278b3600bc24b81269a1f343c6884969818a3442359c5830d65256e4b480b90176256a4b4c969016a280a6ddc0c51a1b345c6e84d0b9b76343413a8d0a9b770a0413b8dba9a2f344413b8dcc8ea3160c31841278ea2049a3a2cd0f018a1d12687cd0f050a09fc6e54d0f9b9e09dc6ec47459a1e345c13c8d0c87a303340c780b5055a03fc3a28747292e3ea41e84f9fa81206a27cbc7b70f9e40541f0c3e120653c6e8d788329e270ebc00f4f1182363ee2780c6d71f552f667a384aa97ab057c8ba4bd182663e025e5c531032a02d4964406d89ea024a034c06d00d106fe02281be978707ac0f3815122a92eee038846301f92ec673890b11bad2e8e1a88f9e888b0eec231844496c30fdc9b3486d88ce21b2598c4e30d3e1aec8794aa98a7a48ea06fc531016a037a24dc11b0935291e34f9122938b439c37b492b8ece1dac3f0886b0dee1bcc28393ca8e6705e428593ee883b14f408c93828373032c0e941ab8342149a06cc41d109e2aa406c8a4710ae3fec7f78bd51e3a41545e881ab03722ec20d5c0d9148e2aa420e88571ff63fbc5ea86330a7a213c7e68fa903560dcc0f0892b0de912c629b9426883b06ac55480d9148e10745ea81b9176212c45e8853702361394a1388010e662be2258caa90a7a036452384f116c210745ea81b9176212c40d580d9148e271418891750dea21a4435875d0f7a2cc25b0c41d17aa06e406c84b10c6607845d881ab148e271449587651f5240543da831122ea2cc693b837a95f30c448ba8c4e92571b5c285853f091a12c455489c5248a42645e1811124f22eec36f846317462f2c0d0906a90571fec285910a837312c40d58aa901b2291c4e2871317b214f47ce885f10d23cfc3b487ff20aa2f4431981dd15f205140c781af01d606e23f2c119060e1f940d487651f5240543da816301f20dea3f2c0f701ea0dec84a8162896306ac554927f096224ac42744b1966220ac5d880d9148e0c4427884b103562aa44e286cf22ea175485b9033253205a45e88bbb0222019c60d92791f9e14f43f2839117864f945e54b3183562aa43ac892b9f523f3429e94d8905720ac5d18aa9032a06ac4e2853d217e24a64348769229920ae5b084b1155206ac4158af912523c043b78fcd0a7a3e743898bd892532aa44e280d9148e06ac7ec8bd10a7e13cc246854f125224ac033807100de2eec5989279094a0e74389811107da0fac9b290670b4217ac1e293571e5204d409690409e0312c455489c501b2291c0d58fd917a214fc279818f028a479c0dc8bcb01963c2c89b8f0896c327145548bc3016e031431786231aad20ae25881ab1552036452389c503ba407c0a0853d10562f4408d84e5093a3edc40080710ed62eec87b908b178520ae25881dd0c651d7e09a8df68ddf02d40d445cb81661c843e0839a89632f5420ec1ab138a411428594f0882f063c8a643e3822206a20d5caa901b2291c4e283e315f205140c781ab0b96105c5ea85311e36204c40a8f3f1f52) (ReplayFast.packedGroup 6 0x111604a81b503c6004c00c80e50cbe246c1c5800d011a4ed42228cbd1bea358c42c8df2888b197c48d8465128506e604a81b51236161400c857f0026039438a87130cba223406680d908d235e431b893082cb16142bb893e82bb0ab45d140ff816a03fa04ac15d121a02543f5891b11a205942b087cb098e06843a2871306be40d40658875037243dc06c889710fa22cc22288aa912f232445e84458c6e111243ec9310c6e111484589408373036447088b310fa225c456863708d214f40dc48e1801a007400c801312624c74845892290eb0e2c7778cc319251d163a289108fd71d1438a89108e8b1d140b288748e8b23440b285610f9613640d085850aee0db437391c903a6419438785410c520a5c3a247cb8f9621d437387ea90eb228c498831109e20e2c006801d0032004c98e81ff129a4f24491456191a215843738ef30fd7158c83247cb83ba24422b0c8d10aaa4edc2b28560888b455c43a87eb169611146c088928ac34044468416591a215540a881652476025604a892682cb23440b2809506da3e64493416591a2054404a855502ba16142bb893509f64cc495087ca812b234404a856102c91f5618287d48ac34b9c4584165916205943638c9102cb0d7c0d0838b001a006405f816522aa131c64985611a42230c289905907e60bc425548c39ffa0be4253456187160e3c2c285770c62127e2a1842e82cb00341af81a1003202fc0b2838b093e40fc19f83bf2469127e1c5800d0b1200749de82cd026e0d2428984ac877f0bbc17884ac82cb230c14783811186071c06581650aae15541c5800d003a238483286e7067a4edc38b83bf093e4ef409b84ac877f003400c80bf002602341df8266893f00342bb820b213e127c17d43bf89d2246c1c59481127a0efc2b048e189d2246c29485430aba0efe409881f0fce1d3462c83bf122a22348c78bba91870d7c1c5901f098e230c6498cc309563ff482c82eb0705230e1af8165001a004c046857f0aee0e0c92c82210bf2238410587be82cb059434c838b001a007400c8013118613d464b48c38d8e059645884e91236324427a8c9302ca225c298887d08ce158440a87df1f9a2d8446188ac99870e2c00e8cc3094e0bdc1c14cc3a0b23dec1c1416589ea0d7c0d084e90aaa246c1c58cc302ca49e425385290aba20543ef888d1232119c5b0416582220bcc17b82f906861b9c9db8141117613a47f7883d102e24c4189880d202a1aec47081650d9a019c7934cc389ea0e2c006801d0032004c64bc4a50956044498e888d1e2e2462649c38b001a007409b93bd09553246451892309d222ec63ac11b2245025646880951161316645e92cf117d0256a0b88bb012a1b9c832852909d2157440a8c591f9a1f7c48d88a312463274446891908ce507262cc55702b630ce1b681a1264621ee26c94b8812b1b9c832852909d2157440a8f1d20aa244445186e720ca155c24a8545080e14a40d0891b02a21a7c43d809511192f2e23380de92b31a7c37949558db241124a6c6bb21023f2249fc62b1b0d23ae1669058837b063c0de48e9848e090466148e58fc2219c9f7444397864c421dfc8ad259e22aa04ac4df08ce157c40f87bd102a3f3478e88130fce126488386f50de600bc28585070dba1b6c2cc8c59012a4afc22183bf1011230e1c585431ffa3c0483248b582225112458c15d121922be3158d20904b209440a4891892e36ba0aec15d23090e6e298908682bb246c0ae839b08ca14c4274855b102a1fe67e6944e8737224406c415d924e224406c839b0652003400e8019002605743fc88c10e2614fc279854f091e007400c8c97034e07742b347f982ba0e2c4918c1b1dde111e08886990a6505761cd891b115e1b7c34f815d112e42fc42f8fdb22e61c4c459415d892a16242bb86ab0d3e1b7c27188910736246c2c2857f25e61fe4389865d119218dc223815d220237ec0ee88b48ff31fe438988c8915f14d424a85890aee0e6c3558891123622bc389869f03be246c2c2857f0cba232431b8dfa915f1a7c36f858909f6121c2a783290b0a065485f909510be3f6c8b987130dda25349db854102a23faa448c891115e249a44ac36724c9224638a839a90b303341eb88908a1b144c386439b8736244448d88c310b21432436c69921bd1436006801d0032004c98e892710da1c3c28648838d3e360a436c70f071600341c6801310da13e4648926690db2564a6288b08a1b24fc43681950a1a4bfc4388fa9032a414418788e9110649146c088e48a1b24fc436854912b236047888bc50a1a2552436c86d0a62449444a88eb05661eea436c87f10da2322461c91b115e223449380d9230a00342c280190aee360448c853d032a101c05b861d212a03043148c32915f246c42cc00d003a0064009931d111a1dfe2338bca8a6714f4874876b10d63f9a1cdc39b0a661c7a363c69f12450e6e29993b51222246c1c5800d003a036489f86c7092a306c777813705f20bdc169839b1996225c1888eaa87370e6c1888ea908d21184448439b832a0e2c63a8e251d563b14649853d0062167418790950efe0e6a363c0d9276a16242bb86ab10b21b1c4558c75115e118476e46c7862207fc4a089c1204e01c481884bb0d8e1eda42ccccb112e230c188869f26a2216289fc5890aee3c44355913ea12b1b7c2a483f72129)) (q (ReplayFast.packedGroup 6 0x120c6408c37191207cc082809700920e1424b87210f822042257c2f5184e091464144838a361234287843322c512060fc8491091e18242d5858e881b17242068249192910366138571044630a21fcc27718d20f7c1428c990d02481a1efc28118ad0a1e301913284fb0bc464f4217899212fc1f841078b2e08ac2dc85e481ab0f5c3e140d38066123c249809d209d02f625f938c80031a143418bff042e000469d8e931d1635b404b80eb087602f47438d21187e3d1c66f822304a201243a08e38817b1a0c3428bff042e00041c89481017a30fc69040bd9a763a2c2078d6d1d2610ec0758cdf13ce0f5478289dc8003085c73c82170d0a2ffc6b482170d061a1432f8e7f0fe20004694828d1a5e09f468f85a5187e09447a3820b195634dc01080ef0819000621d85ff0baa0d2c13f82870822025c07580010e7e1cf43a188370eaa1fd43d8887110e6120c24087750c7e15a43e785470ad615b42de85bb0a5e1b6405e87d90fb601340838725005a008c1ef40bd98ba0a34633400181d6025c208843b01a60354000804900a2013443e83f9106a20ec39d87f3017a120c3ba948d095e204a1fcc54d082217fc31f85690b7612f43ba87ed0fde0fe439d80bd0a7a063c88a86d922351dd624184e7090112f62a684bd0fae1dd443b916490fb314461f8c1e906f17fc3a187b10c7e15a42dd91148fe310ec2ff85bf18b218fc41b87c50fe203ac4a147f1844634842d28c3f1e8e082c6558d370042243210bc6830d0a2ffc32f8ba3051a30046a782830fe221f467c8d271a3617fc21d804f0b7e18fc41b8727042d1fc66a58cfd0d0635440788c3f0b4a17fc63a82231e8e082c01087f1045e32b23f8cca91a5a103620687f098eb10ec32f8d2b18b316fc96994150c7d30065d1868517fe0a14690828d0d0a1a0c2d28c3f180201041058ecb1c8a33c476b8d75044603c40258c5925a5300661f85a5051a1a143418c010416088c12d8c75004603cc64b804918f236d476f8e4d1d624b4c0b08c90992f35c46b38d5d1af6058402593f51923174403b4c799dae012404b80f30876034c39f87270e6e4fd448d8d8902c238fa63acced19ea334c65980f1012e013c21d87418e824b4a600cc3f051a1a143418045290233c4600822f1c8930060228ecb01e6300476d8e491aee4fd40258c59812e10ec3a0c7890e82034a600c3d5081e26842f989dc97471a0c3428bff05422e8c2e485a504a2478c1054bff85262eee5dd8bff1a9e09e46984bff97760a1413b8e62977739f469a827f1c9d2e8e5d18281050a09dc7044ba39746349413a8d32974709e41418d1c96c30c3c56e4b4b88f211f46004a6b88de35524f7c9ef08ea11c44f049ef93ba11f45ff44498aa213242248526928f203480a90b485c743b491b8d8505c636c219cc339128d250e02789428fe324341ea87c50fe252ba4a1c0971ef92506085813884f7342c13d493f834247b249ec69f27ed03fe15880fe87330f5c1cc490181f224023e1c0270f8524d623994a69237008c974491989be31d23bfc5390efd245603e932c8937139424d491189e64eaa486c599296519fe301867e89631394258440188024972048c037012123de05693e691c331e404a45498a923ce2468c543233523260d28f328617503418548b384c605ec13248b188e623da456c53b115a1424283930f248922b629d80b70832460c3f0850b10ce1bda455c0b70a723ea47e692450352142c08888b69153066c2979420914700cc8e64897807e0edc214927123c1223e2a1943e90fb383c1428d2290eb21d443e8e0f046238b243ec22b044a3a2243ace4b1c6a08f4701485990b221d477d8247048a334243ac859199a38bc1248e3c90b3216443a822f0462339a43ac85919ae08dc7384859845a08d41198cdc847308e442c9499045a08d4708423990ea41b411c82411c6d21d66ff8dfd048e381242cc225045642da3f5c5550a4e13340e846b38ae61aca3e5c45913dd1eee6828d0905b2340a3bfc45d16c11db625585448e8b3bcc26c90068d8f2a945218b5d064604ec08c8da6874f14c40ca89c1074e2bd420ac34d0eda20741bc8813102a3cfc7d48fa1290d0e9e4e081950a6210545e986e1069e0e9c8a64415882a2704521877f0ac22f1a20ac9c11fde14c440a8fa9032a06bc20a8bd310263cfc7f98af50efe4d045e344558cb6115231bc36f0cb6038c22a870523ed15fe9808fee8ac3196c0a8836f01c611540eb84d52225105637091b2837320547d480b5243903368398b5c812b461448d8095019a06e40c7881d102a3ea429881af0162204c79f84151f9a15840bc89188ac30e2c64e84311246185c4ac443d854e1eea20ac1b5219a0494454938f111d06e6493891b012a4614446853d082a360448c40cda30a06e449384e9087a02540c781b51236162400c85770026039444680cd27c6246464e86ab12461a7c446800d003202fc05a8d00888b1a6434f8e1f138110f648d8095230a06e422288a3124e05142788931103a20544098fdb11f214c40c785490d761b648ab843d087632344014445888a1c4406c44458372461422286c714d6228c4918c75124d111632f81b9116202540da81e3088a13d464982d30afe15849dc457f916213d464982d3037202540da81e3071600341c6801307de022c2b0c0032741) (ReplayFast.packedGroup 6 0xef41b287ef0e5a1d043aa86e50a42144c1c086d503ae48f499a855926c2381a2acce97203215647fe842d09ea277c7548ecf05b23a722acc13b0ab11b5626381c7054609cc3ae8f830d5e20dc2acd1db0c3e1cf225ccce919aa0cac67144b38e2603321dec72d144a1d043aa80cd0e5a0ef4259811b16b912ce2598713240a2112259d0e514610ef63d387ef0e5a1d5436a8a3509d21f5c51683bd21fe28aa1dec72d0eaa1d043f78a3509d21f5c516889b1132151c0ca853d0a4a148436b85130ab2177c23b8813102a205c7d48fcd0f9e3f9c37b869d0d36185c30c91e7086a0e441ed84b909660eec4028a2f077a18dc04d88f914151b563f787410eaa036429e8fef102a3f340ca8fa921d204447f38817202a1f3c39284f50a261b545ab47e591de1cb444f8755019a1cb4a12874106ca07e42bc81fb0dc6046435686a10fc9211651992f317191b5623b94890da920ee23b948b0da920de8fd8e9e906b065429e9411217d204627992808feb52b46ee47f183ee07e414f47ef8e2203323f6d07314891f966d98d91065636923ecc00522f11f0e9a890be8e5b1d043aa80cd0fb21cb428987130dc61f943e1863e8fcb2f3c09090e48e5b1cb43ecc7410eaa1e9c0ca853d0dc61b5c289904511f620547d481ad022218fc9b747d788e23b9c92147a78f4e03323e1c53d02221f0c87447a78e262d7a392c72524a91dd6090811914ad1d760039150819b1d043aa80cd0eba2d5429e86e30a26417c40d88690ed243a4088863f17591d763a08755032a14f406686d70eea1e9c3ae81ad0f871dac435905e8f4f1dd43a08755019a1b8c289853d20be206c434876920de43a452b81110e751dd60668b548ebb04648398a588e871d0c74b4755819a1d543738b968eab1d543738b528eab1d0429e86e30dce149436b85130e5a1d5444a871316061a840c786f510d21da43ff909317be413431f47558e5a14f437386d70d421bd443488650eba20343aa811922ed1d563898a4a8e8705d417347418e822a9c38980cd1539047608e8aba8e832a34396c6a10f4d198e292851303a2497c2639280861b0c3408e86a31b55168e2d185a11ff916f699b8db08b77194406c40cd8e5a03342dd8663135516ee2de85bb0a4a1c2487c81db019a2d7a396c5250b7a18dc04a85bb02a21c2487c81db0a26033437386e30dae23d45478b6d135a2da429e94a5102a3f3437a869f16d618fc098812b2361198e54681b9837220722dec6e7019a1a2c38485bb019a198c3968ae10dae063c5af9045103a4dbc2de88148e5b03345464663819a1c1c75f86d70e1e3ae4546853d01b2198c33593490ded16ee2dd86e7019a0dcc2928b5316be2a345128fef032a204c40a8f3f1f523fcc1cd8ae116ba0dbca5c84c70e4916ee37380cd06e6500c19085bb27f21c3c2928ae101b218dc5ad8ea908d226aa345cf6d27f22b8a332c10500521cb434545bd89ee1c92066c5bd019a1b8c36b85130612472c35083770f6a3f3482e85350a7a16ec3a0817502fe3e0c332474186e6033418483210b7516f606685bc8e7f1a8482e886910ca1d7440691768e7b2b5c60a8be1299629b239dc4f31f05199653c81db208a2b5231fc4f71f050c1e29e8195263e42fa066c34b0dc6149436b85130c7e0c1c066864321f229c43509045103614cc57b8af5022213ec7c1464386e60c84a018dde819b0dcc37183070dae1994066873d0642500c39d40cd8c861a8406681210a6503360668bce8e7b1b8c28984f71f0605d4184873b8d423abc35693610b4e1c8670d8c531d59199631f86d70cca076c538898f0a7a0c2435084bd0d8f1c3c06c466586e61b8c183863f0a4a144c19094030cca13cc7c181110d423abc2998a710c6e25ec5518ea908ba378c5504665a8060dcc19086af0d8e1a947574643954e211455244bd90c240c2183c6e7069618fc57586e71536190c51c853d060e1a6425e90f3174112f632186e714720dcc37183210d5a169c2d084bd0e0e1c3c71389cc860f1b9c1b9864314720c1c19086a11d5d190e37385250dae05440e881db0e4118fe18486e7069a2a6c0c786e30a2618fc51c86651732190c5cf84f71f06063c29e86d7022206b43b5886b20b91c9629e86d70a263ea47e681ad218e1bd2332c6e7069a1b5c3328721a0e62e82332c4fd031e14f41a686e70dae144c387931701b240c43da8fa91f9a42ac0d686f5218e2e7a31fc6e7069a3ee454d45bd8e1237922ddc7091d49165e2d585a705c515b69a7862e8ad71ed41bc44bd860e1f92257c4c70acd103630e92f124850fe61b491b087bf0f7c332867119450f7e652866b19410e16248848d0d5509f61ef840d070a0fe413b8c690a3e147424684c9099612fc25784831e8e30ec64a85ab0902322410585d3000e00dc9d38c271ea20a341eb83431686125c13e44af8906080c20683f904ee31a4248848d0992132c24085d3049a1aac2068c9519061b2464f440d881a120e1428c98881b169413b8c690162146c2878609090210342f48f47085e18c2206c277240e31a21c2c28519320e14117822307be255c613438598ca0e1420685c918ae08f464a440d870a088c110805718ae08ec613438584461034977827718d210342408385050a30aa1c2c4af04ee31a420684811876091401480b11932327c64182e9051e))) (q (q (ReplayFast.packedGroup 6 0x14c490c46798a2614842174415832a14c420a43dda98221a41ee406b80d618660dc89c087bb14c4a2780d8874f3fbc40a8fa9032a53ba091c74f0245058e1d38bac80d72a940358b9e81bf05447ca8f1280d701ac0b183dd01bd177618d8201087d176e15888de81bf155c5d68af5201e0da45e189c101c6037a25ec6252975037e06580df08ce2f1a21fc08304c110ee184837a87bb058c0da855729ea2eb20b1c06b25ce2bd429888fb102a3ea420b89c081670d2c05981ac80d72efc0b18a4300d62e7c2ab8aa5175a3fbc40c884307ba06841b494b909b210ec06c871d0c6e401c5e386350cf110ee26c90e30e350f765d6855703ca049457a40cf84ce4bac132406b973e290c2758aa50a5e0c7c40a8fa91f9a27040358bd30e22172c06c406b80d606844e0835d09d60c7c40a8fcd1f5214bc48f8aa512461b640679259016a51347ce81a901b21a64088830326b20bfc10082c1058646c48d792f907b9033e03589c1036a0dcc59686fd09d60c7c40b9015101a204c7ed891d1242455c89d922721424e8c85a863506aa45d43698bb728661ea434d869d0b6e2f1c31c880680d713ac18f8817202a203440a8fcd1f522a94491837315ea05148539127019610ec5e983570e221ea406c806b0c3e3f5437981110d3212f2035c14509d6449c065891d12422cb49d190b51fd205a45db8117022601ac7858723019e2f1a21dcaf5028a13ac55291270196063c18f88151f9a204c7ed852f0a8e1b642ed80d9235a2f1c8ab843b087e323440245db8db2513455245d7976e50cc5e345cba29a142ca2644bd8cb222041ae900926b23fb47eb43f9858208048d783f907bb43f488c4163954a290c20e8b5c81670634a5c4069862240c43db9015101a1ed47e68fa90a7a1b7c25e869b1ff2487437b8117022602cc30c81630d3a4cec25d86bd00d23e420b1c5db0bae051e8678069028e3e420a1d0310f721d243db9015057201c4654903302c6040c1ee85dd0286051c08b85ca8ccb0ac405a8d3a831706540c5853d217e43a490e90970cc90416082879891cb455c188908d10f11f561bb87d521d11dfe472877e995301c47cb837a994b1b7c9894ca38f1a230a473c4fb03b605440c148e38a8241aa440c1f903f63d8a1c3c1f503ee0e1c1f687bf1102238c23c88e68357155416682c928d61a540d54ca1859a0b9a106c23910b200dc1064c9d83ea07e4703477583f607d4173411d8eea04744ff4c978ca649ea64acd951ce60b7c7344c91864209822a8c0950aa247fa641ce2b1d020a046a94c81891a3c948af4c5198a2388a63cc68f0d8531d62ba8fd898d731b418b91f498cf001400780c698cb130c26285d298bb09dc7304c598b924f12629cbdf053d314672f82751cf130de6e08c319b9a09d46e84c2b871a0e3c2268094984f096c62d4c1f9cde350c1428eac982b0b047b04c01871a0e3c8c9809497ff4e9457b4be18bd2163a3cace1b1cae09d473747278e4e1eaa109c79504252f7e329809525f12e8e7408d5304ee399a5c6ce6f1b2e0b5c7354b6d98e231ac13b8c30827b005400480c68037002c00d813c96d700dc9164157a35e055a5a1cf5325b92c8e01988a329552c0e071809495c709dc6c98d9d05b2365256acad51b1a396416f8e5095ab2b546c882d71ca92b5617282d91b1529b68428ffc94af00240868f7894970ac406c4a338baa4522518c5cf0b8a08e2517c015001202fa4e6c0071c3127160b98035026d250e2b9857521f609ca4a0c5af23e524fe05a92aa91f303e40768cfe91eb15c48a542f585ea0822454c5a50bed196632c86c128fd089e1138db91b89089e4548de1044e370a454c22b046a36fa44dcddf1972092c6f546e38dc61a3c3864899867e492c1a2487d90d21da40d4432d832a0cb241dc2d30632000c04947d782a6515a3e3c7c7047e091470847c79ce208ec70e432f95ba06d45408b2f1646063c3e386df11f6437c82b8813102a2cb43d18fa9243a43a43eb80d910762c941a688a904ee0cba41dd0bd0e222cca3ebc8fb102e40543e7869909d21f5c59484a50a862c9c254883b14351f1e3e3887d165d1f1e58d8b2315022b7429e905f10be3f6c9b58b330e261f1c592487d963613a43509373164521de23a861d05b921ce18e90c103011b76298914d206e037c0c6887289cf205c40688151e3a139c29583d70d99180636e86010ded21ce065910290c3205429648458a7a3fda41bc5350db20c4435d90d08feb14f423a80b70c3a0b7492247ef86360bfa3f6c531218a3baa3f2c13b12820bf23d3c30f15011e067728ee08eab0c6c8ec474189564064459473d8d6e12dc887472d8a7a4442392ceef198e3e021eec4ef0f9e40548c483dc8dab0db449f46638cc603c407c8cae8cc732dc0778d5e8ab30e0431944b39e762c9220cc2c50d2d0ef62a190f4804b012c0f783d9004a1e0216ec5090a16271420c40cd8a4a1b5c3a083bd0966033431b907305ba1b5c39683bd09661fb2066c4b3077a1cb43aa87410dae03343f694cb05bb3ee457b40cd812a1c1c2ac86e3251e0ef43f280cd06ca1fbc39686e50dce144c16582dd0cc60e0474b85ab240e06fc2c7829f0436083216ec13b06463d7c16e45598a4a03341b2855903a61c1437386e305961d5491e87f48ab31c1437386e305961c1c29280cd0966) (ReplayFast.packedGroup 6 0x68429f848d0c6e4fa2697c6a92529349e1b481a10a7e1b9c83294d706d240340d0853f09e612342a786e71a4e149c68f83ff223246c40968d289a5b3f6ca4e4d2985824412693d2931a4b1b9c1b583429a47168c2fa4d1f826a223a66ac83508ba335268ec3e30f69325e0718c96916f14f40c783511f6a1b6434c8f8102223e6a2b5c34d293e15aa1f1c53d1f523f341f188b69a370ffc93c839d02564c52470c65106d61fc435f865911c21b9c2a184bd1f7e1a1c2d1903a9a070fdc6814a998aee162454c44179f52105a5f0d00b0e19033ea6b80cf0bde2f82685c4c509b22f2ca5c432d8a7a0cb2684ca1702322ba2682d1d71eca238a42dc69910b5340e22b91388837188c05d93131552142420d4d018262223a67cc33f249e0d1267ad00919c71f84a3f4cd58d322ac2652cfa91f9a3eb49224c1796ba26f25e7c1a106d22f3a296c52d1e2e40e460b88150222142c1c88fcd24061bd260bc0b71dd214b25e7d4d723612e1e7949130874b0e942554877816e21dc5c34bcb8a2a0634a004bc7808a0fb25e1c3a30955111e93c844709492ede5d294cb16c52e467a7862a970701ac5e748b5916a03ea5a8c6d926252d3e32986b4962b02d469a4a9997be0e3c904809494d302ec4f4487d816e42940d447318c7218ec39848799796290241fc973179629a23ead3271ced1d1e1a789b6896f21c443c8fa90f7a1f52257c43108660e7c8b440ff8a6e03fa04cc2b90c3e02d425b944d095e2f0c37d8747107e219c0908793051650e41208098905711ec2348a3d242a290237dc0b510fa513233ec0e3288103fe37d882b0961026605a867d01fe02640814a4381c643ba0fbc1f703ea098224ed229093912be257944c92a706841b494b892a30eb421647779e7e521a270c4e11f4d06460ed90e0813314dc28581910dee21a443387690f2606a4144828b023e02643bb92ba92471b7c78f82850ded24862628754923f0ae406c4755825e1d5248ec4950d4a4dc2316c26d0c5a07b247ec54121e92396043826491bb0dcc619445586de115492f809502ad11561b7845501c613640ea48db9afa379c24b8df08ff31fe480348b186de0a92439c36f05451fe61b684d922a90d261b681a106911f8632d80951fd91e6698b898e847f08fc7064767a0c21bca3a4c3790ff21ed239fc2bd0baf09fc198411780d2175c3878a43115a27045e98921123a045a310c53d02321cfa0a3c53d268a42cc32b4117862213c44a6869d0d361aec29e9345016a0ab43da87b711ca3ea47e6880d202a06bc0d48d6b267606440c981170c3616dc0a345d7948622b45e7881d0622207c3de837b055a2702034c0d900d21e643a488ad0bae403457a45d793820ae43fa89c1031e20643b3876b0fc2210c435853d1786187c28386f30c421b245df94390cee11ec23486350bad206629e84168feb0ae41bd87b98f6a12de7d48fcd096d1d263cc88ad00d227045cf82b90e922a6457a8fb317a51d260c789c105722e7c1a68a99267a4bec1bc8bd3178e032c3da865b1f5251043a44799915a01a415b87990f72270415c80b702c62f3c45880cb21de2bd23dcc799031e2f3c885881c88870db42214749a48a2efa034c0691485110681890b30fe901a603480d8828713e44394069915a0c4415b88db138221bc81887b51f521fd40a1844100d112de29e85ca88830c4481887b51f521fd45df853d0e320db4373831120621edc80a880d03421ee43a487cf0f6a3ea43d987e7057218dc5e3846910322edc27c88dd0d6e12ec25b873d200e3e440738635035e142422048dd9246247c18884f10da24cec34c936f0baa4024439806729d901a64e08b9f1242247403448db856e1c7a0b1cb9f02c62f3a456c2b7175921ce1f883ed09aa0e7c7f6947e82872efc4e082b703c2236c46e90f7162a11ec0a1486f836a0784092481989e201c483844afa0fe3f8a23ac86f0ded116e25b918a856f2a9422d88ad056e4b9c57a445b895e2efc22d818f1031116e22d88ad08ea03642578bbf0c3a2efc4e0862f205d18660a9818888eb077c5e742b7973e186415b845b8e2a2f3a15bc0d9173e12bc5df89c1115a329415b84af177e22b422d80e3248d0ade23a80b7032a054429d82b70e2618745c181b102224af492c831916a223f45c842b7832a0adc6e4871c856f11d405b819503b214ec60b895112a6225430e9243033a067c5c188670362210c0888873056e2d3a652c4af19c62efc6528b9e915b2a9466a871501b2270425788ad177d339e2378cec88b706542a5853b08b62f1a671c18f032a2c0266accd51549337e5ae8814915b187423a88ac99ab290c5e78fef102a12bc5ae8bbe907b044441e4cb38a42148c1a14b5d9f9a3ea43994819a0722702257cb5d10323354659854115ea12bc80f4b5d903233542a09321154a290c40c8cd516ba1c4c913814521ee2edc7c78bd3031e1b642428b2d06964da266ac8190e2a335266ec53d082e1a84a514cd5954a036440c81dd15ea2064389818f13822f4c36c8bc2996732cc5cf4cd38cce39ea668c4fb03be406a659c8191966333638a80d896bb290c7dc8b5c999713ec0ef856699870d8ca484cb3954a2704657c1950dbe2f0a654c37f1ce92f0e29e89292899206620387998f322f3a403c36307051e660358aa48e9f497c8d781d48e3b)) (q (ReplayFast.packedGroup 6 0x1ba479485e70b9e0f0c1f8808b041e098a31bc377065a1ecc7d48fdb0352445c5e280b7136917d629f839505363bbc0e48cc70aea15c440881550fb2052c03f86c31e5e0f342e2c369192d0ea629f829b09e607241ca875d1fea044439687b5109e1d641bd8af906e60c846a28eb301ee258a14dc395022207240a586990e5a213c3ac8af905360c24a32946710fa258214dc14b072a4e648e981c90a7e13cc0cb8c9300fe044434c872d109e1b3c2ea832d06961d6457c84a30eba068429f84f30a9e0dcc19092250da213b451e885d080a408c9b685af0d0e0fb43ec853f09e6214c04589c505363be2196c8710f6a0cb21cac1a1039214fc0a58f810e761a64374869328060e541a58342872b0ddc29e87b30f6a3f6c7d48fcd222e1bd45e2850b248a25cc31089b48393052c0e483a9072915ae184831128ca110645b8a0a872b0dcc190940306e24b8475241c983920ea403f814b09e6500c1b983211d521f6408884070a7e12542b584410b8a3394429808b20fa088c2f983cf088e0e742528eab1d4e1a642ca83950e5a1f24427875910e239bc4188af925ae455c52745c581f203d47cf456b86ee1ecc3da8fdb293e1cb488b86a116dd07267c0853f0e761a4c882868f1bc6474c279888f18360ea40cb8c930296500c1b983211d52072475291af1ade11040788e6e88831d1c4e341c99d5212341a581c9039607141bb8f2f1ade238c3da83e5293e339407789b687530dcc0f081a1075212946f1929306d20d0a1d4d40325260dcc19084f30a7e065c649854f091a36240d083a920fa0da41a184410dd23bbc4089295008605545c385c5041e3aa47558ce51d2e0f645ab43a99b124a4c279853f032e324c2a78c1b1f02223c88283a923a64e646f181bd1a65110629f84f30946378c1a18523292a3c9421743c586ee1ecc3da87b71e7e3f6c396880d222e45d48ef8d08865b0ddc88b9464837b06941ff902282971c3c03fc07f01b10526a4e834d0ad620d479f80e9037901fe1b9807f0e31048e4c788b7138d026e1848ae080ff11040ed815b0a7e13cc24a853d00fe0f14a4e949f109e1f342fa82d3095204cc34c809b057221dc2b58af1088e2bbc2ef847b2381026e299883500523cfc29e898f110e222c3cc8fcb25b6521c19681490296026c09145f5a93e1ed42fa82b90ad610ec57045f593563bd44c743c580fe14f4220853f078a12a40998c1b072226dc43b85f524f22e6a2fac2b90d3214f45cc85df08f645243db884110ca0de433d86f5069618d436b870d0d823bdc74443c580fe14f44db83c510ee2e6a1e2c44100fe26dc0668f110a7e13cc2a7848d1a020f1493c839d094a04ac9e1931507fe3b9421743c5888214fc279854f091a2e642ef847b1d92168c8ea85f51f0205b42e2407f8a7a1104788863710ee0f143dc8d5d122e01fa3dcc13324f213cc680853f09521a9c35486e703b6153c24686591dee1fd4182830f0f721f0c2c38913016a187c89985df1b3e35623e1c6e71a0a35c45938b2b08f60f423dcc305119a35c45b043c58c6e0f1429e887705722d643dc843a878b1b9c2208f110a7e13cc2a7848d1a021f0c93c839d094a04ac0b983eb27860f148518f6e8f8713cc2208d010c6e0ae437381db1e2212343e181110fa20c249fe88ef15c211ec68283d116b51f4629e837b0f6a3ea439681ad0d42063c57047c389e6340429e8f110a7e153c2468f81250a1a649e186bf0d2634940c685231eca054c91c8187060a0dec3da8fa91f9a06bc43186f28c6f110478887c30c6e3574444807f86d614fca02813309521a9c354810f0dce13cc3e887e100fe4de47b28d369abb04cc60d853f09521a9c35484f32212244400587d18cb20dac671858f09b209c40c382ed067d18de22081db0c6e357408887d09abb14fca028f110a9e3e0431f93c30d7e1a4c7b58d668c6f11040ed853f0fa2044460d8f810c7e0e4434c86bf1a5a51fc32d89bb0c6e0eec4df47c389e611046808f110a7e12343e184a9026634bc34c86a71aba0c141878889133235c632c8ce30b1e136426a83fd030e3c3c03e8f649abb49e429e8889137613b46b847c38f861102696c30913551f0e2798d0103b63c443e19279073a12940b983eb2786278c1e28d668f8713cc68086e71e22153c24687d102223e0494293c30d7e1a4c6928f6502a648e479791ab060a34143e147d1931e35744d547c398363e0494283910d321afc79783b90c6f26ec4df85df09da11843e845499a5a4bfa220c3730e32036431b84410a9232bc51c44418622152415c863708820dec3da949f17360c442a482b906f61edc6bc85df0f6a527c31b8d7b1731152606c89630c6e1f0c6c483110a7a26dc0ca86df293a527c3da837b137a490c4328d790bbe19cc33489bb0a923c1c4df4d8986e607823e1c0d912c618dc6bd89bb0622177c6bc8765136e1f0c9fd90e89afb111c51e4d7b862249e425281110d321cb47f84d79901a488c9fd86ce9abb063c6ae463786e618dc38c4d779a42349e80c91e48c6f0dcc0f08d270c6d35c632c86e71fda338c2c786b71f7e185c92d4d679eca34926aec6a1061214f40d6872d0ed61ed4427886b25a13556367866f0de5188618886a10c420464285872d108a213c8ba4d378a7e12342a7852711ee0d12699d119179d2ac622e8ab08c6f) (q (ReplayFast.packedGroup 6 0x2ef41c8946286f324b433d8b6309c6063c34f8fb102220dcc437854d080e0de41e783d1061e2ccca23808909ae49421e8c4e30d3e3ec408f8537090e0dec3ab87b30f6a1af435c8f1d1f9a12644ac86010b3220221bcc37310de19ec5b1810f0d3e2ef427f8b3306f2135c5a783d086f319ec5b1837310de0c6c5de8125125e24c4271818f0d3e3ec408884fb030e1d5403e801f06f20ffc04e912b07a32f3423183d089ff0c3c2f18a5d06f50ec634f8537029e432c41a885f01d21dda1bcc07f0ac60de45e283b1016e29aa1bcc3ff09fd07b62f891f110a9026638086cb03da02647d9870f01b232bc57541ed8d961c04387891f0e1e0ca434f853709c619ec06c87470c3e02d4379837910d2219c1ad87690ffe1e4c3d581a909320a2c3bd811f0b3a07b204cc1ff013228323a3c30f21364fb204cc1ff0e1e14dc04c80d910ee28fa04cc70f03fe1a7c29b80d9114220ac30f80990de6142c49447018e021b2c34f874715f51d5e84d86d08e8f13ec0ed901b178a02dc41a900d17490de67f2947d06f11c0636581ff14911b2e365807f0e1e01a2365c07f17a519ee33d81bb00fe19ec854940b00d119ee33d86ca8ddf1a8c090813b1b6119ee33d830900fe1aec8b389c08d9701fc36586a105a61abc37781db1be11bbe03f881b0dde01a233dc07f061219ec35d9167022e0b4c357874706121aec8b38af48cf719ec365830905a601fc357870102421a8c6d88df102ea3aba380c2d30e0201fc5df80b70eae2c0457388348eaf01fc16986af0e8f076c92b4701903601fc034900d0ddf1c3c58b46cb86120b4c03f83730276045c09086a30d5e0c846d5467b86120b4c03f85410cf61aec8b3811709f6159c0ed8ae71f921c04435467b80fe19ec49f86ca8d9f20043b586ee8d9713ec034901b0e1e076c58b467b80fe24fc08b463780e201cc51145f5985649f21ccc595073115ae149923c8a930e3454c43498dce0d221c2c5a707090a1e3408286893714dc24d4505804e2432220c2b715750cb627b8d0083771b6429e8351222e21c47e686f7065a0a140dd41f783ee537220bc1d92081057e276815e8813143ca6343db880e40ba1e2c53912550e8e18d9460872b4f6c8b0432d8a7a102214dc1f929c1072690d94d501da329a0a5c0c51aed01fe03f863282931edc9a241238622283203fc1490392076c45b854915d605240e481db00fe3c440a5829b02461b6445b81db0d7614f429f84a90d323ef44668fc910d21da40998c1b07220e8c1ba914d08360634578906724f22bcc57784631cf10a6e0e481db0296048c0a488b70392076c04d83a3029307240ed814b0246052c0e481db065a0a6c29f84a90d322bec0a48ba4869b1a4c31f432d8392076c03f8f11029614fc091829b095204cc35486a718360cb4182830f15f62ccc0c78395055a0d321cac3910d322f147919245177a4b043b2846f14650d3649792f9069a17a4343842916290cb60918afb065a1ed49a2432d8a7a105a14dc1c902960a6c0ed82ad02450a6e0a581c903b6048c29e8b6308761ed47d48fcd053641720e4c1c9029601fc19683c5072a0f6c45b94c515d50f6e5d293c115f50e562788311072a253434c8f81025a04d436c94c90696325c18884f1129a1a64777838b298a14f44db8b9d121246bc1ed8b9b016e2ac21edcc97173a3e0408884a517324dd486e846319da0634046805503ad0e5618883db06ee0d2c64b8441178a2e944e383951799110618883db06ee0d2c64b84f10a7e2e94a4f8447109e1f343ac89c7179a2ef4038903308c62f521edc3110f6a1edca4f880d202a273c4558bc507b61a647c084a5022249245ee43db86221cb48ba8111206649e45ee43c5865a0f142a48a38878b052c5244395816e3352196c373065a07821a6cf2925f2471a196c07f029607241ca84f10622068419686d9129a532434c834b1dde3e041c58111025a04d41e28c971a6e14841ed834d11110f6e0d091af2362050488c8c4f04de02bc3ac80b107c50f162788311129a1a647c08135025a0444777838b0db253241a586bb0a96068425285fd078a26fc44489bb077646c40a08c4f108a14143ab43c586220d32196c07f029607241ca83110a7a0cb44e343a98bd21a1a1cac395149222dc5064395872a29244b186d906d2325c520877f147d0e8e36c834c872b360452486d9072a17f44b18a41016a0e8c1f188690f9a3f2434c86c90d963bbc2528391147a0eec23183da874702d444f87690fa606a40888c1b1f0249e41c886a70bfa0c1469781a10a7e153c2468b871e76290451e821b0bd20eec23184ed221a099a1cac6d912c60d369a280b51a390cb69a280b50f6a0f8c7d4829b8a1645320e4c14b00fe072414d832d0ad60d3431083950d761b649928fd2872b2dbc9e08ae8869b15ac1ca86a1078a0d3445b9051141d0d36527834d142d0cb61d1831109e2188419686bb0db253144a68fd316ce26b434c834b016e325c5588b68865b2dbc5e289b5293e02dc19688350696325c34c8ab117150e8e1d183a9069e28e21d4c6bb0a7a0cb47de949f0d42289a1d1ca4f178a28dc4b980b70d4220d21cac441146d0a6e6c494030a7e0a6c408814b03920e5408883a90d4218dc1a58eef0bea0e8c03f8155008613cc94187d90342065c649854f091a0dcc19083430dd6) (ReplayFast.packedGroup 6 0x40020c5c09b0622131c0a0883d200102ce40e88151f5214c404d831102b601fc1b992171fbe04640a080b282c70dcc0f2863c8137190c0b1807f0136062c20a87408317190c40e88151f5214c404d81630cae263a04dc09b0c86207440a8fa90a62062c0c7914d136d062e0b18aeb013701fc0b186bd06ee01fc1ba81630136062c1948643103a205c40688151f9a3ea429884e906e61c0437e93230d6e0de446788cb06b62bd439987ab148e2564908868d0d3e1f1408f85990c361b6c36685d9072d10ee40e8817101a20547e68fa90e66404c035437989b20c6c0f3905a86ef0de40c583750c86058c03f837306ee0d443a3932308764804182811103ce46e221dc643103a0ddc0c583510e8e063c40f87bd102a3f347d4853100fe0dcc1bd81af2646131421e8179050a2ca44ac88e116590dde32181630e91062e321881d103e1ef40b1807f206e1d0209ec6c9104d026e321881d1026026c40a8fcd1f521e8c0b1813d16a61a2c0c5413d8136190c40e881f0f7a205c40688151f9a13a40b183091fbe10ec1a592e1019a40b409e86b72322036209ec6a11aa9026e36e864309d2058c04d813d21aa2b8209ec643103a207c3de816301360ddc1a58817101a20547d4853109d201fc1b98afb019a4c8c26286b70d7e1b4434c8ae717963494a6b82cd1dc612ac802801d0d7e1964066813d203233e4138858f0b5234823a4c43d15b91d1e21e8b328e830dcc0f389d88dbb01fc0b186bc8317053c0c5464380fe058c32186bd86e653d2321c07f02c62bda31ec12515ed058e0b1807f0ee5180666c80e71ad1058e1ba81630c861b7435e863d103a20547d4807f06e61d2c4db8601231e487236ec63d087a266235ec63d087a26646968561012a0dbc40e8817101a13a40a8807f06e61d1ca7386d527b6404487793230e3e0a3c13884c50d6e1afc81d86d11dc617bc34c87411dd918f61b78561103a207c3a687bd102a3ea429881510dba0ab48a6846708f20dec0c6830503ae032c31e84fd1769190e4e3881d103e1d343de88151f5214c40a886dd055a453481b846708f20dec0c6834b060a075c06580e30c7a13f4603416380fe270c1ba86bd0c860ab405a807f06e61d243a5875702c62e8434f88348eaf0dcc03f874b0636158404a836f02a213dc09987030eaa511c9ae807d177220cc5e48ba108c6032c74d474b8ac202540a8810f0dce4c8c4908bce8e9301fc9f98749055a02d41bd87b50d963ea490e474980fe0dcc991871f0dce158404a836f0342535c15680b500fe0dec3da87b70f2220343a494e70ca21adc1358271051240ec30b86870baa17b460486d28e93131437385550e91190e35e82ad016a01fc32147498c5a34d2321c36f0aaa0dcc38f80cd0ca21c3469a84c50c851d1e1b7881d102a3f343a389ab28be26da3a3c0cd0e8e13a45a98601126a2d623a3c81d103e1ef440b880d09d20c2481880d90ca21c3435b902c8e0301fc3b846cb80fe2e8235ec07f17ad18f605a88b5035116fe2df8215282a18f235cc27504ee37048fa8d108cf71b2473d4677816a29a2321c62d0d5e48bc740462d818a150c6cf4601903a20547d485311ff204447e6807f06e6053c86f81630d32412a2fbc5430951168e2d185f68be314f482f453ba00a1e3225bc6d928990dd61ba865f06f301fca0c437586ea0de440e88151f5214c425b8963229a063c50644b786f214c48928a3912c601fc1b981eb06f24c4406580e310f10dd61ba84b714190dd603f837303d60de4298881d102a3ea429d8a4906de17c432886430fe20dd46e884550402370451c82811e3d17c64b88657149914ee03f837303d64c4406580e3186620fa27fc1e50c8512de03f83d186e606d48b6437980fe29121bac3731e764faa0ddc5370a762efa04cd49116062e0203fc099037601fa091c1db1f45037e10d8c5280ff037c04c81230db214f435d807f06f20c145b0898f15ea138c34f94e3056a3f246c18375022221a42ea874b0ffe12641c8926915de0f4c1eb94ec86f3434c57a412389f6026403f815103b6403429e8123060a061408882b5173e4bfc1a784b6856b138c34f849c8247434c8288b9e81bf026403f811721a6048c04c86bb0db201fc08b84e30a7a1a7c6c18fc910d21ffc24c859510be3f6c8ab88670f261da42ea849d023e434ca718375069e0c3c0ff867b12c60ad406f80d8856b026403f81170d3e3f2442f8fdb22ae219c42188690e961aec36c84e30a7a360c0ff87e322fa177c3338a3f148228f42a0914281bf28e431a85c514821a1c31c86170a7a02d48a6828b0512064c316409981321b2c06f82b506f214dc98b89b701b20abc3a443798e1e271a15ac67b0d96138c04c869f01be0f444e3870f031e3ec408885371356036415a89990636187c15786f310d2219443387ff101a210c24c839106f226ec2ef90ad104619da1bcc4fb011246ac1f542b5856a1d1a06fc6cb01320de41e8867b131e1a7c1b7819103b61584387949124be025406e80d9136e053c432880d27da22244d580df13310f4636581ff0132258a1bcc9c70133026436583790d3e1c3c06c83b18c3e1d9c40c43798d9602641d88ba5055a1b2c04c83730e3219ec5b1837310de063c1e8837917890f46271869f1f62044429b8ca5248a1ed43b2837b0ff60c3c49e84991666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259452880731439199651080711689195e03a89e08c8725bc0398a608c7b1a7c22046218d3e4d42308c61d161111d61fb84748be3187c3118aca8bb315d42c1862a8b7b1844376450d8d761b6444144e598c62c220d8c53711e620043fd876b10ca06c4285921086eb13ec1ba449d8d3e2f6a23ac54d0fb61dbc3f491a2886f14f4a75437582a2436a186cdd91bd90c1e1fe8f45296e32ca145c1e3032f37444b68d10823300cc8a280be816702cc08c819716bd07fe019919e832f0dd4059411985161c5408c815b032e04ec15b86af09ca14dc08d8db1086e07fc5c7419785161c540ad853f09e6349c186875d22d60c1c0ad828b061a1d748b58d2709e61c542a781971a4248d494a9470861b349c279853f0e2a153c7c08f8327321a448998d9f1a410a2e08c837883ff0ac46cb411982b607fc09d8119056e1abc191830c8233056c0ff813b023201fc35785bc83ff056c69384750e2a07fc317828a88eb456404d44379dda12744da418b80fe2c920b1c5750ea1052e27b82b6816702cc4e180b302c6052c059818a87b713dc80c90851f6d052e66e8b5e8167058c059814b086e14346688475018a0f6c32f861f0c5e199406286af13623bb405d8d5a87b7077c38a862f170a26cc31183da8a1b143485482b68a1b334423ac1df1a4e1c54062862f14bd10de5128437018a256c38a862f05b6353a21bc18f03fe494c15b41ff89e6406c27987151a4e15042a78381032e4a0c74b4197a732378c899862d1a41052e0a5850d19a2065c0ff82b70d5e197c31783e38c3e1a7c76c41ff8d5e1c543178b8f24422e120cbc50d03fe0ada0a5c14b032d0b6e30f862314cd065e15b86af032e1c5431781ff145a28d430f869f017603146ad4197856e065c29b871521ee0b6c51a8a2b0db21aec34f84e30bbe360a16dc2b70d5e1bba0cbc1dd1036282a0a5c1970e2a18bc0a5419789e6065c16d8a0a832f13cc0cb82db12b9065e279819705b7077480d4197816a0b6c2798c930a7e065c24686d907c61bec3508871022220d48b9873b111e283c50986e91a090b6e38a8a1503ba43dc53184ed26ae4352059c163016601fc23a82db266e1abc21b42db88ea0d3403f843b19ba2dcc16d881888eb063c03f8475266e16644d7925313811666852881888eb051c27d85410a9e349c196843b08ea18b405f80a11bc63bbc2148e0688eb02d4616818f0a9614f436c88190ec21dac402886b08e90ec630f862317e102ce0b180b3028d0d3603f83b0816702cc03f93370d5e0d346f8443780fe03146a983b1816a02ec4e9434d80fe076c572881b161902ce0598632860f348491a936d086d02ce03f81db132202d403f8ae50a7e14f436c80b30d4220d437a834b15fa21a43b481a9035e04440c6834d0c7e3e04348834285170314690416382c62f5c04d83070a1a0a2c9d989b507621c545ca428b8a1a1abc15b81df02421a8c2cc8715051627d22ccc0b51afe346418eca2f1efd0c1e51b809b0d421c544b983b114dd0b6e31183c482c7058c5c98a3715d201fc5bd92e716de05440ef89b5016a0b6c15b86af276643946a981111646239a16dc07f16f624140a881df120614fc144416397ae026c0b182b70e2a0364145d47910d21ffc84941638b32026c0b1828a85134d5418e41638a7e1c54279854f02c62c144ca8b190d4217c405a861f05620c1c43381110f2618fc7c082890aea160c348908504d618ac31691468517026c279853f0b32293c4b980b50d4217c438a830710ce29bc08887930c3e0ac47c08f8305164e6434982db22663a7a2ccc09b0b320adc352812114924b9c47987fb10ca310c38a8b188b33026c524850d83be18ca27fcca91ba10d3627b834d200110ee03f89b8882f01fc5d3422780ae089a20ac5df23810f461e8899d00ea27421e8c07100de2cd21bcc07f16a90dd635081190e5a213c3ac9176863b0d8c3a742b580fe2e5a0c5c18b15ee29148e18515033a249420b82b717ae2d7c0ffc53d02420ad20c5c07f175d058e0ef84fb0a9e05448e18cc306c64edc7ca85150a3e067407180dd0e2a4c0c04c801f082e0c1418e82b70d5e4eec5b181210d4636c402080351666330482440b38d4202ca0a3c07f147502ce29e904681372ecc03fc0b300fe026c0ad83d08167051c04d8311103a207c3de837b102a3f347d485310166058c4918aea82c7026c188881d103e1ef47f180d90e020dcc03f93230d6e131440e88150166026c1888b5d08762384578414780fe2bdc059c0b3082a026c188807f028e3f841a58701283219443f8881d102e203404d83111fc20d2c278815b03fe045c1ba818a828f026c188815b00fe0de40b18147138510f66a18e6f0502386a20ac09b06e6056c03f895309b251221bbc03f08590d6e26684cb1df902ce04d815b00fe0dcc1bb870109fe1054059835b16a5105604d815b00fe23721bcc09b00fe1b2ca628bd686ef01fc5af862101350d6e04d8531103a20547d48ff90222056c864811709e20c4495694cb298a0ca45db886d06b5062e04d83111fc20d2c40e88151f5214c40ad807f06e6062c685816686eb1a6435386a90da241143f086b7268d058e1b98ba11866058a0c5c09b02b601fc1b985130a4a062ca5c435b8136056c03f83730d1641a41b7835b2972131c26c850d20010d6e28a8525270e) (ReplayFast.packedGroup 6 0x65439f82fe929b28e41698195129a0c1400184e9244a23ec82b8817056e203436989632072286c51f85e31af9253636f819509d223ec86f891d110a204c40a869902221e8c7d482ff0e7e48722bfc57f01b1241612494cc911b086c1488be0911314c40d781a90a16044444490448aff172c2bf48898d320c0a2bfc9631fde205485d85550afe26dc32c81a10daa0b0c44688891f9a3c747d4905500d2123460b944d0a8642644ae8b868e8b1d1448294e6925714f44a9491d8a5e25ba41ec4f712991dde5b08aec8d47027c41e430787fe0c1a281c38f0a050abe03f82ae8cc3500c9ea44578d46115a2c8c5910cc11b2e15b892a8b1b093c3bb454988521b2a0dec58d0a91005e00b81bc895f51b4257448f802a295a204c48f0811140e1968d1a85bb0b4c48e42378a060b72106c2230419009611b802493d714f48a647a780fe1e9a4f0c0e3012a46ba375c6eb23d1277691a93a71a4112de2e584b7138d27662e58962939f0fec785916f21e924560a884c509aa1d548d789151e3527262338baa873749fc1cd49a193422eba4e2ca7d00fe2c4a2fbc52f12de411431185f715fd26d621381f09367063c3b149b18ec6271a4d6cb0f00fe29ea48cc18f12312216442831e934301fc55349339b363a1c24b8e949233187c48c86f31f8201aa1a4c1fb03f20d24499499583f2482c41949898a5e3eba48cc61f017611c48c044899fde246440a8b5d00d50e6e03581950735057e038815e87130e24244895282cf0dbc0e981d50a4a13640b3497d88f211cc5f14861854e25da3efcabd024a29ea2adcb5d10c1140631180bb0a7a156c40a87df1f9a1404554471d82661c722fbc6990d3e17da2e5c53d0b9517de2fb82b68ec714f43b188fa92eb150c15b43a589ea0e924b8c61f01b125bea2988fa92db337c47d496589ea2f0a4aec1110e3b150c8df45cb8e3a20547d48fcd0b9525669e88b78855f0abc156898892a71b7c0ca88048d7b254c35e80731401254e0ad806f0d79047624a807f023604724a6c173282513c6278934489df066c55643e180e213bc18883e088b74b8463043e188f640c41f085df08b61eda49fd187229d016602c8f088f6b14d48da405589e6214c02a808c89e322ac3da405580aa016479744bb89e20c440a7913710d212ec8f54935a9c62a921f2c5df153d05be1f2816e926304441828374925f01fc54d492d80fe22fa495cb0d00fe29e2494c9c900fe25f2492c99100fe25d2491cb0700fe29d2490c43b12f5247e4e8807f1301245e0c78afc9227206499f94388c43188443b47a5996e375c1218dbc81e7374c68980f319751b8637087a4921b3f3443b4905852e49aa0abd25f02ad240e03f8a9e91e701fc54648e789522a92471c133238121e603f887891c301fca0348dd87221f7c7e68f0c919f01fc55048cd831e1b649898ba891971b6435d934d205922de09288b580fe29c2455cfcd27dd227e03f8aaa911f01fc4fd40f581ea33ea259c80f0965220e05a887d823606c220dc53d083521e61a88a708883045c22048778a6a4842437ca0929c6281a436c46f158d219e433845281ff1a7c07f486788a2130c288856690c718dc5a448518a6a1a7c27190828a1b138c286484f828a13ac8934845801200ec650482385c2208a420c5711081210e36e89f0908315ec3184399804e0e6222bcc051816304422b8c12907f01a456b483d945e069a418ce5d1b1e125c73348239d9233b41eb8ec28d472ff435148019a56353465680d51a9103ae411880101d520ae13b8d4a9047208c67e40eb9ad203ac73c48239a6a03c46a5481b89ae174a408c00f241d200607b80e91ae51fd605a87588fd3315c6378281185d09f613e8c6e8eb3341c6a484971aa51d263ac8cd91a6a03d473c43979a0e0b5c69f422984520e5c71847418e9239ec737824b19b1136e3a084db19b11806002800f017d17fe3ab86008b7f17fc2df47e3873a3cda26dc4db1cf11f6e02a88508fb314548584229872e08a4706476f80961dba3e8c8db056d08ce6958d43046632b23e6c5131eb1047608e8a288f9714548db47c982a2075a3e1cb3b00fe2a2a3dec1eb03a51ee623d89ee85974a9416547b387b22d145a08467133d1dfe4d08b3f00e2287a170c2e11d8a0f6467542e187a60f5467742d585aa385c16b8d8485ab0b541708da0845308a466c46018c0234d226dc0ef1ad105be0be816f09b50ef63c683bd0ea51d663bf87588e0307d438047998dda4e6c9d7869505fe47ca3c9c9011bd11e162d2878483d307a41864791a232075a3bfc0f901e6352a3a0c74119da03c4658477b867a1a5416841ff83fe09a23bbc03725e91dce01e804508691dc6053805f81ca1d4402f476f804601e23b3c69f056d09f613e8c2e8eb332b407b8cec8eaf23e465680e919611d4602d80e48e9f03e46f4474b993e322424b8c3a8e931d2467782451d551d26124824719c91d1e1418ed0872f439c11d8225199d041e6e082831bd900c62ce8031072e50ec08343b3879e0eca3a0c0f901da35ca39dc1f91e5252821f3c3e708611cce2ce80310452012c1ea878325991c062d78bde8db71b6c377c47316951b763e589ea8cc3198496a46db8db611c49ad46db93d611dc4ee46cb8b52465a35ec97713ee01c454246a5953a4c1c54d46a3a572300c2368c0c8d17)) (q (ReplayFast.packedGroup 6 0x40609f8289010a107408080cd03421234090855500fe141c1fa83f70a4e150c8398b7286f34afc5d3410181f610742b08121010a03ec20e85570512110ca7380a701960544373810f0342059c03f83490aaa025407e84e9103a204c3f38157027e119c0808379037a140459b4379891a2cd425a8d0307ea4d2c5d44101883a04842ab82890886032c40e88130fce1b9c1b680fd027e119c39e881f0e9a205c3e7880d09d214c4848841706f21a6436681011f490de607d8085083a0a240a886e7021e025409983a5179d055e27b87030eaa427209fc07f02422eaa07ec121010a03ec20e85570512110c06586e70342059c03f83490aaa2754274881d10261f9c24489d1037a274c22c8500810b03ec20e856105121074090807f010a4cdc0ab85570886032c373836d175a207440f874d102e203440a8f1d10261f9c274841d024203ec03f8827212614ac09f81110722119c39e90130d9a0c142ea8101163a49a41bc8b70810b048403f8bad010a0a2407d8151083a04842ab84430196055c07e849d0c9e401c26a91f9098a059c03f8349021e1b9c0d085450aa219d43aa881d102e203440a8f1d09d21adc21d92f7166e1a34366893d07224f845d3443b903a207c3a68817101a01fc8098ba9016e42e2042c28901f6054420e81210aae110c0ab80fd093a193c80384d523f2059c03f8349021e1b9c0d085450aa219d440e8817101a1adc239847912fa01ac04284b681fb107414480fb021e055c09085570886032c0a8836d02ce01fc1a48531012a207440b881f101a1d3421d93230d6e245405a88df01fa0aa40338b3925ee139c25bca47202604441828f21174d10ee21d815686f312d42838378893b055c090841d0aae0a2422180cb0a6202d406c847d0bb5122624692bf1a060fd49a589d2889704bc2cd413f80fe04fa21dc12100fe272220ec55702421c6a1bcc53106f215720dec72f03790e6e36c839a87f314c4296413f827e2dd21d3c20506050a2603f812102ce2e5a0dec4fd0a860e742528503085e378c31641678372055e21d812182ae1c440de815701f64b9c0b38121056e24240ec8151112a14549aa84548243048488f80d908fa26da0b3c1bd01f64b9c0b38b5284db0c641c141bd81f607640a8815706ce07540de83192482112a0dec0fb03b2055c1b3838282af06f407d816725ce055c5d241bd832a03ec0b390bb03b20544298881d102a3ea40d68111037a470c28a828904da0adc31f93550b160502144d0bb037a207440b880d09d2059c07d83a7060a212436891c30a2a07640a888ef05124dba1d3c16701f64b9c0ec81510a620e9c8e1818d103a20547d48fcd035a04440c284f7056e04845b786d910ed0e9e07d81d902a214c40ca881d102a3ea40d68111030a13dc82b82b682cf03ec0ec8319100d055e83b8b5282830d8c0ab40fb8282107403f80fb147505060a080fb82ce107407d871101b2172c24e4355870209a207dc167083a12241d380fb093a2d8c0b380fb06523fbc40a8fcd10263f6c0da807f2276455c1aa87af11e223b4298855b1f3a2d641fc85fd16b512260b38fef102a3f3425b80d8874f059c20e848902ce03ec1d38b528913122424ec0fb135512260b394cb136d059e0b3871113b203620b3ca4920ee059a1cdc81d06f3243440a426d82421fb20b3c0fb144905061bc80fb84da03ec2ab8c3304da0dbc07d814107363fbc40a8fcd1f5213ac298855703d612240b389890dee1a646ec8d0b0ad5122628586df13d624a21cdcfef102a3ea403f839b093a12221adc325060509b607d9416828f0db41ad4141828e03ee2bf864106be03ec18b8711037a23ec40988150fce3ea478e826d20aa0adc39889c716ba02d44f58bc50352142428585fd022205045e692790c6a4b945de473191f6204c7ed81bd065206d403f86d92276455c1aa86350f5e050447d88131fb6455c36c8815182e222c44385fd208a26fc1fcc69d0d361cc2136c57f0c820d7c07d831711f620547d481a10dd61c440de93db0e7e09b44b980b507f2411444481a90c9a1a6410181110b1e0b0c17f426d865209b21fcc8fb102a3ea40d086eb27b602d4822888903521a64101820102220bfc16082c313c24e2c2c7426d91f6204c7ed9157227620540da807f113a22841aa8b5d0f5e411451f869d0d3617f43988a4082833fbc40a8fa909d64f6c0d080b5131206a434c811106060fe417f40fb8c8215fc388835f02823fbc07d8fef102a3c7482a82b706be4f6c19486d904da06f4a66891d05060a141c081571b8200f4688426d836a3fbc35d86d909d240a440b881500fe2d74822891d0d32186c3c7826d06a91e3e4cc89bd128e12944dd473f8a161b643b18972828315fc3208711036a0ca491284e900fe29244b18a1b0db20aa42ad9029299a411448e83550c3609b207dc817202a2ccc4e3806f2142050407d46418afe1c442bf894d0e7e2e9447d88131fb606d403f86d92276455c4db83550f5e411448589070d3a1a6c3988b9d0ab617f45cd459b84020c0a136c7a90f1e1eac3e288fb102a3ea405a89eb035222240c9859b1e8e09b46a494bf1cb903ee40f874d102a3ea405a89eb0552190407d473f8dbe14c47f788151f9a1bdc8e8873f050a533239fc5310dbe3fbc40a8fcd0dee204c3d184eb110a04448e889890d32) (ReplayFast.packedGroup 6 0xe2c2c28577001a4a7400ec5430a8a3bfa006c01307160e3c24f8085001a16142bb86311a42083c0458f1511b1004e60080130aee16140b28628802714b46c38c010026030c9da40138a5614b46c3807f0aee02547ab88bd0a5a361c60085510a5601fc006801d0032004c29d88c70ffa23022a8c92d0a551516600862a8a5714ac3b391ef0a57025429585450b1215dc355858502ca18a44a588930562465474a416582ca14b22a2c4070b1215dc35585850a8a18a48ca8ed8818715dc2c286290a5a0254006838f00323c0c615829701862eea2a2c52d0e1e30ac31a85450e2a24e449d893722ae3eec49e4545812a14b461584070aee1a0c7ab452d980214b438f453b801a007400c80130d3e2302296c5850aee3004315800d003214b405f838b086114b66008019001a030c2c285770c5614b407e89268a5b21fc46393a9117d14ae3298c2a8a0f02748b5920d0601140e6ec8ded1b9a1ae46e8450187fa3d3c216435386a61b848a044fda2e22152273c26f1a65137e05080ea896f0db43a2449d84f2398473386c91cad1226234846317d511c662592ed18460ccc7c344599d0a366424b8e90820f0e04083413189ee04c2083c1072999111e36c891c888734847c68e0681a30bc4068443b9e8e230a20ec5a51e79105e80c8a6c882b150c9b6441190c626a2098c13127e10fe60598a9682d305a4555439b8a863eda09fc39b027d0fbe4bd808513850f764fd808514890e964c580fd13e50e6e37787b9181611bc608438da02a2034a6d43899b0a388424b8e2a86f319b473d436181024e1216dc07d0c310afe434886502221f4c406841484ff0c0c08582fc8477257c4d4898d20f6266a113c6e71eca0d120c4c4c309ae06220f9c029016506e62ab80b282d30d4c53841218f4a048465a82491b8504fe36d89c282431e9411e823b197d044e59780fd15010416232847d130904061c08dc681170414045831901fa00a4388835d0242044c099935d09ee387c18182ff071604040684121826613dc02881138d32063c4aa89b0820b022c07e802921761b9c2a984f70c5a19643738361063204cc9ae810f09ee04140898703235613640a991c90cb602540fb91a1072a14548948d2282271b9c041807d072a15dc1c68589071e02543f0844c820b19641b0831902664d7427b80510d4e1aa43f08ce309b2061c61492ef053e09c445740518606014417f408b8116063c3b18962811714c493988151f52205c082830502420c5c275808b0e22044c40c899882272034182806f245624143694105831e155c80e834b010a078c1c140fb85862f7a045c0fd0a62022c18280fb00ce20ec090811281f7155c07e8029010a078c045835d26d2063c07d813f268617ec3b18deb12ce178c4af40fb8aae00a404281e301160c141ae93690a6249cc4278121102a032c07d85fb299a1e4c6f540fb8aae02140f180fd268603140e48c16811700a41ae8557010a078c9b480fd02d2019c049939f09ea05ac38b865901f604146888543094a49e468f80b50b460be4045822712bd03ee1ae9369031e03f42989273024203ec40a81111f5249e40bc942a82d3155c04281e300520d749b48881031e03f424687170dce196460a8169020a150c46481b90bf6226c3b1895e8373150c27a839d0ebe3dbc2d183ee82d3377c2989273102a3ea49098cb8827f0e04082412189d605147ad927282270e049a181058c5e0b6c6f640fb89d6051480b927281a30bbc29d84aa80a30bbc5ec402981f6034401488fb102a3ea490e854710261b7c48e805108161044646892a81a3063c01480d1217a0f7408290390e22271a082d0bd0e222f12068c0d1031e40e44db40fb92da03460148b9a812f11c430e9485102a3ea47e68fd50de61a6408888dd095501460428af0805303ec388805101a2063c04b802901fa2d4c09f8a3909ee20743508815102e1cb406c880d0f9e044423e9279082a2e6207dc05101f641dc5d240fb80a2025c5a940d1873603ea04bc097005226cc07e854309521a6486f881d102a3ea40904097805202142ab81e300a203ec51c8fef214e051440b834b202a42849b4832e80a306e4014c029136d01262748378805304147f78817202a204c3d18f3f1ff6532c0ca83a50cbe13a429885470dbe437c8e888850712247434e869b0052044c1cd90bd028a44bc13f8097066207cc15f879d0f3e1ca439587b101a20124028804f0ad2186c0b4856f0d8a1b242e0439b81fa13a408288850222437c34c8531088e532c042855707360af4577875b065e000c17f8ae0820b13a407e84950dbe523492090df110a247440a869b1f52041490e43a587ba26da082c0290dbe204c3d1819504fe0414198439b832a14c440e88151f5206bc40987a30dbe175c48e4379a6e6216c4424289850a39e20b3c6030cb904fe4128fee8203043c04485f304ce09a40fb821b04063ca207ec13f0e2203f415b84df0a62157440a8fa910320adc26f85310aba2054042810115f504fe06c85cb01f9048604289eb0a1617da07ec0fd0e220adc1cd89c681fb0adc07e80d90d3e246201ac037006a0c0a080cfcd0a621a7c7ce40fd810a263a07dcaeb010b03ec1448a4301f602142aa84f70a6203f409f84670abe204c3f381210512155c20e8443019604040b3807f06920de40de83f91751))) (q (q (ReplayFast.packedGroup 6 0x33bc07c83408063155c0f78ceb0b6e0f4c0188cc88d2f194c14780ef008e101c35a84d5260a112434280e30e2a078405393a70c4e18240fc854107f6170419d80e10b160c242ee83c70c7e14dc875812f0efa0c140bd9433004a15246768ec31d920354721447f88fe33b44258e8901aa3a0a23fc7bf08fe38cc71b85b71c7511fe23f8e851c223a3c3998bb088ff07bc66d85b719c107be0f783d90f121fcc23f40258f7e150421792a707221a5c3ee8e791c62365c66c8ed300491f763ee8cab07b22c9a34bc6970502388c6628e011b0a03dc01246979a0e34ac6568d4b01f20092023c30901de038c147829301c2011c2ed871503c1176e0628196808f03140538449274e182408780950bba011c319826d0c62169c2d48c830d2e176c22246979d424bda2edc2ad1ba1011e09780c50c62169c2d4830302f6011a184c0ef0892182432980e3051e038405383bd0c4e169c2d4859f018a320c7778eed0e2a4cdc1568dd10ac60784156807f09f621742b388b30bb60c247698d348bb729fc54a8a9308de21d2224cd210886031401f90d8877b1c541de80c50c6234821dec27303f21ad42a0930507f613541e381e10b8218fc29b833b0b161a5c19686ae83131a9c5e840f380fe33a473a8eb901f225ea077c653014e06249d387150d0e1cfc071828f052603843878729187e15ec200915b0bf2096c22d94bf014e4e9c47e83bd23ca4e44224856327be03cc0778eb68893029c9d394a103f21124403858f012a4ccc226c10d05fd0626329873f01c2029c13885db0fc218c407085db04e2194c39f829303f21a1c38a8c3f0ffa144482c85630c964c6c22685370bf20b0c12d8c1f031219823fec6530d0e30fc38a80e10bb609c439f829303f21ff42908cb30f36201c04a8c150fd9201e0208045037e1a743a489c08ffb038c07086530c964c6c22685c10bf2130c26b858b04b6159c020818703c11cfe2d5873e8fdb083c916873e8fc307e435a854111fa0fec26483c70b5610bc31f80450c51176e0fc803d204a162c2a085a30bb61d4c2fb47dd9d0610a469c47d3804e16da1a3c58b068d1f1e2f494728f8b31ec63e852689cf170c27347b98622223a3d8c3090f5f2ebc3d5c08515391ea64eb808512fd016602c893f0119016602980588f4b16149ff42498d2a1bb2077c9c113a20e4c4e940e781de039a07accff01f203d2121c7c70492090c705406b80fe01ac5fc424984921f1a3cfcdd51a2a03a46b1479d8b0a51fa3c9c07f15451e467a785a90c611e3e095801e8d9f01fc50444b182361b3c2584775a74e0a34003922d04c51d6e0428a8c8eb32a3c03f8b6481cf23e467f80e71a711d3613981a10c691d1e2d58f668e8b10c421785ab07fa18aa39fc5a50d0d1cf680c842c8e7739d46a382771cb50be617c879b22091cc62908513007a011421745b78b2a0f4c2db943c8e5f4db4318472d8a3e1464292809f225a1cae0b581808e534dec14f46f389561ac20e7c601017e162c0508344830b054418d8755030a0b6c09489e1039e007a377c06915ae177c56146e198d231bc13a8c5687334ca4418827911223b1a126c8c3082d040612d8259049a0c5c92c9019070237ac1c08cb9070212546f383990f823d4c0f781008dbb03641558b1a8db71724454467b92f603f44e1449d8cf6516424e8ead0d923b42368c601239a3f7235ccba326521d6413b8d8f092e3972358c69d056d19eea2c867b1cdd1aa691985af18520602350c9a5010a25da164c10d06764c64164469da6521d641428daf1d8e125c76c469b9d96388c1418e788d1b37b46e082831ba1139e3078536801b003427340db801a036a0a0c00d0281055e00681568ceb00344ca464f801a2232320c00d122918fe006873a8c6b00343c84017801a005a0f6c00d03d9033e00680ce8c530034682461d801a3c6a0a1c00d028512f600684bc8c3700348d841f7801a07da30cc00d22310a6e006829a872b00341ca460b801a4c522f3c00d0bcd17de006902a8bb70034a1745d7801a408a2e0c00d2861168e00690668b370034305458f801a4ac22c5c00d1ec9162600690748b0b003481d457f801a402a2bbc00d1e5115be00688328a6f00342c7401f801a007a286c5370a1914d629a8ef08ad715e48444227801a089a2b4ce250e8e39ea2b0c2230d5e474c63c92fd091a13dc9778c2500c1157e5ff802902d305a454d455185a602ca2a2c62301532c2403f8a7680b7003426984cd00b63d94054801e8317062c540453b8b4e1ac223ecad508fa14aa296c543251e12b223ec2e505be11f2295cae30f75127e24f852b1d320b7c75a452b893e0b9416b8ea2893f36dc6d182d91b5111f670a8e68871f11f41c7849f08ba119c608449f908611f64f6847d08ca11a44f4447d93da279c23e8c0c871f304c36e8473181d0e2e71c8e8701aa3a3211bd10513c1081e11b87dc82cb07e40fa9234803707e40fa92351c0e15e42c38631085223bc2c5928f0eea50941cd801a8187144c9374095801a07e4905408b9f26081c01e8bba803b03f4546401984ce51dc1304013a54a427ca68820a801b30042bb801d0b0a18a4009838b0032003460d8ee10115003638f801d001a16142bb8631253a022c4628f151291022e009838b23ca348200ec013012a0e2c2c285770039003645d8013012a) (ReplayFast.packedGroup 6 0x1c5409185410a9e033c1d087530072010c1d68d2113ba145c312841f0325033e0cc815d0136070c0e5811f0a8210bc2188f451966189c16186ab019e00d43a440cf8136070c0e5811f033210c4313815d0a8210bc7a28cb305861aac1fe8521022a0a3c38a8123064a4e7417480cf1906021c0cd807f055a05320cdc4410fea18f20ccc15d0136070c0e58007051e0a5c005811f0e2a048c2a0854f114648348b5803f0332102421680c30d0e14047a28cb3234a0b0c06783248333189c31284231f0e1df40c9c5d71f860c920aec09b0386072c08a8007051e047c38a812302360574451920d192105760ae8189806e1d220aec09b0e2a048c09d86af023600146908c830d0a4cdc07388e500fe0ab48c3814d9cf24ca40bc411f81361c54091854109e6047c68f8f250756214c0cc811b2902039a08fc48d0136048c2a0854f239a047c0a6923523ca3d745dd414d891a153c2938f4501ba0e541a18c152525047e8e6809b02461504290842f073a45fc3a441158bfa026e08f809b022a0064a0f83fb0c9615040a690f5085e48d43a983db0312059425e414d87f6507c00c814d288215048e688a3007e00f42168c510d0a0b820a6c3fb0c96150432386811dfe10cc7038b210b621d4c1ed81890a6d047e04d941f023e1c54491411f8e2a026ca0f870f174e01fc0ae8ac6822b1c5432981e1260901661fd854100b102ce96c882c81371c540cd80b30e1e026a059c19b0e1e045434f81b70d3201fc2ab80b317a22eb208ac19b0b32066c03f870f0a9e155c0dc87151616271446a80b30d76045458681bd0e3a2f4409989230d321a9c60d846307762f7c1c8811f0baa02d46a584290d0d047e27691dc822b1c3c0dc8715138a066c03f8b0b0aae02cc46988d702b6101c026c69f09c6125424386bb0db214f405a850d10ee06c4428843710be21a44328111023e0454182850903263f6c3ff9157093218ec31c8595009a2024344848b057a47f2026c7e7207a12d40268723029906e60cd807f036e220c38a8a10836f045c38a81e10c65066e38a8a71153a1c3c0ae8aaa82f32b3c2318ac282931b7c1888877097621ac07c908c82630bbc9d8411b828a046c4fc8a7f06261c54193917b1521046e0a281310e2a0c2c19381791c36046c0fe811113ee2a0c4bb838d0291046e1718c1b0d5d01ce049819b0236258450c8a2b0d3e01cc679419b8d3e36c20bcc1751f1616b47a693be82eb0b8c74b813b02164a320a2c70f037104c64148f551f2610c207ac32509661e52077c3d10d1503b619e85bc81c7315c64c828318dd02ee5df846f17cd02a668c8df901ee376a018c79f006233dc07b8d5e806303c4a5440218cc637546b180ed19790066329802108a2184c20181ef017622d4329802128821c3c986886708a60f24228851108061c5400c80bb00621ed403f904300ce0fd41dc84d7098607e40548bc5177e0d4407780f523960c3c0cd8a95150e038c55740a980fe02a45638ac306a24c22054c07f0152262c56c846f09da0e4c7e2893c815303ac09889c0806307e441e89110b1201fc0a28a03006202a20a2c07f0a7222d40a280311401051603f88b509da00c450488cb13f102ee38a80bb153904c627686bb0db2152c29c8487127a1fdc7ed8805100606dc88b40bb8ca6008422884030c2607bc329802128821144201801920861c54309851108a6130c986870f0262271458486d90176151420d8d4f0e5e1392098c18f0e1e194c01094410e2a4c344668bc517da02ec0bc86230eca0f143fd893d17f503d635d86d90a9a445c24293dd10e103ce0c78352806305141888fd1178a238442640198ca6008438a886708a2100c288845307925104986870f03f20064079830502621e9c0ba899d166a2cdc01884ed19da01c450e81db235603d456f811125ee2ce40c792b482630c3c18281f902ea04c40f08309235603d40888777031e2ea44dc84e1175904c60ed880e81e7006432980210e2a1144201861328824c3438780f3026207be2e28272826305d41848131167a2cdc0f78ade8613248c5f181ef17d904c65d481311322276c0f7c18f16a105d64bf8ab7156a2a0c098c07319cd03ce03f865300421c54a20870f018a03cc1a58c9711c2271449280a90db213c207ac4d7235604c43c740f38032008438a930d0e1e17fc48f8977131613b42f186d92185006632980210e2a219c22884030c26114c1e484d7098607e400c80e304e503be5988bc481c717140f0810f0eaa007a00cc65300421144309851108a6135c261944101c603bc0628019030e03cc22486310e5e169c7768c8281e71cfc12d86310d0d006638786530042219c38a80e303b6510422984510c26100c07781f9079203cc0ba8019051a32cc0858ee3003e15d402083bc81e7116c1b880f3137103be06285fe81c7194c010871510ce1144291845309ae51040f081d7051a0c843308261204a24843ab80e319ad039e190826881c7039c07a404799e233641418cc480632cd42378b36804b0fec31385c08043194c07780e3051e038405384390aae197c0fc84490c124e9c1848047080e1ad42a0930507f650cc31384c309ae13541e385c10e2a1a1431f85370676162c0f090eb00421774097877d060a05ec3df80250a9211fc34b81ef0062391c2db8e4083df3b1471285570b3a)) (q (ReplayFast.packedGroup 6 0xc7212ac30305c60002129c6670ce639fa106c42b0c5d082691a94b503fb48d415b83b7265220c413a838883ef0e0428141f385a63a5c7b982e2837b199c3e94105837a04142348ad08213124c0848f5c83373b040cd8ea483df312461c8497189907b623d8469158221f44b540e18792038422741c7838e118423b8b88838f2dfc2328b7c837b04144c3401384e615cc2c18012837352842934181818a02fc215809f172104ae2d580410415023e0b1937c811723cc5484063a1ee18ba030c061032e0004693920720320824a07869d11e60adc5bb406184f63e4c687400183621c54000405d8c1252da000c0610002017480c808b00c60cfc81f879b0256023c0e3412b8362000c0f68382811f3edc0f7406383620004047405d800206c4047812b0002381c340923500c206e419f829f0546018ca47809d00ba03949bb918c825700040d88e070d021a1491a80610036000c995826300ae00cc2c5835d01be0cfc44c82a3058e12f48c6408f86fe140a030c1b10e22023a000c181036201840018001037a406417a8f55281e04aa0dec181000234840508b5f0362031405f8a8d065a03f20c0c1b100c2000c58d81b100c2000c7c983810d0a065c0e58120829700cc01d818080c30184a5f81b10e22018480c8001011e0d740e381ef09ee0f6c2a1905925861e6c37981379f5651d2095c69d02961bca030c00100c234840e38443018a0cb40f74061836201841b2835d011f06c40f98a8c80c300040dc81b11356006c1c187110d0a1a040e3813703de07dc0308543163608346428063051e06f42b0808f1f6e225c2ff406183ee13dc2468609003603140b188410c62312c94786c30b52018425582a50256036c3b841f789ee18240038009065a4e9c0b188eb0e5d07be00e81b0826f22cc134828f026e072e050816a826f03ac4d540018372000414580010362072c00181ed0d1a30741c14001a97e06c40e58003037226ac0f1901907060004149835d03921dd401b93332462083c00a8811026e259435841ed8372078a0e5c9ab03722c6c15481e31ba1071e0d8871107f106e63ad8b5e836f022c91a41b191e62d520cdc6c91d75015629f80548333199c2db400d83f20032073c03d01cd037e2c080de83270bd435441898876105a076c69501d905260fc84e682470c6c225411f83f61a4c29b411b982a07da08ac45d08e903d627c81ec81cf0b4c42240cf8926123a04dc02b0db2026c073863303b621e406740e78136039c07a807f126903d637e807f06e60d2c7cc86a481cf21e436c802b019f445c45588708137223c36c802b00fe25ec18884f080b315e40fa85870c62381a015c07f1542002e38a802b00fe002c4bd402b9372002e04d8715024600ac51d802b001643dc319870f01361c54091844100b22ad47e38bec80b318cc22090f700e237a465c846300b22ae47e38bf6805701fc005901b098e43dc319870f0136048c80880cf141227f41a7802a819f01fc6f485fd02f201fc41b8149156500ae03f886e8017002c015809b024602be075811909b5002e015809b0a8213e407380af000e002c00483a12926033c42a83e90a46108c01b84d7297a2772057c0e709f200ac04d870f0e2a048c2a780f50c4a1a0408a83ff033e137c15182a1015e0da421483ed07d24e7c127825309921e547bb86612736092417e4115817e03aa07ac0e70056026c38781230d0e110c326864903ea03d40a682950e9903d62a0854f07fe067c219842d29ca02841cf8f47254603bc00b81f10f32096426d40cf800e033a077cc6918de09e464c40e78056026c38a81230a8217cc08d85f30d0a039c62d844300761d7c19291a481cf0f9c2ff40cf8016002427e4039a2e24e52015c09b03961c5409185410072473401593950236013406784f9246a029c07780e704e503be0fc857b0b06182425740e7a39a48d405381f913c2110c60a86270d0a3dd431f40cfa39a033c077807f0d79033e6568cc505023362026cf47129e10c2015c223013600e48e681c70386072c08f81150e1e1c5409181b50a82101c32f854f02ca033c22192350c4e189414780a7274e037430e868504ca098c953917f079e039c65991050bae10bc088813b05ee16d41c882d31906164c2f2882f0ef201341568e0d1a6a00ac95d40e785820c82067c09b007247340e581230e921634067870f01361c540918039239a1d2412c805301ce070c0e5811f022a06d42a08407052e02543f68d29182a0444290842f0722013403f82ad283639ba026c441009a2a7405a81a91e32126a026c9ff14aa296c45288a70099039e04d8039239a072c09187490b1a097407380a7052e4e9c34340e7a39a033e9bf8bba8073057404d81c3039600e4067800b000e03d40a684bd09221894313870f0e2a048c2a0854f246a3144451916b08463ddc2eb82490d220b9c28380e70eb219fc25c829f01f209543308e6e81eb026c0e181cb0072033c00580070e1e048c2a7811b01ea053431284bd092205744ee8f7704921a44283415d807a06220a6cbbb241a381a07ac00b067e0d141618731097a381a067c11f01361c54091800b01be046c2a080f5007a033a06fc57d0ae2037a067c8f50afa15c4067832500260d1429087cd0e6210bc021877c819f080491a40398332057404d81c30396001c147800b023e) (q (ReplayFast.packedGroup 6 0x47c3289059196617640914171876201fc2f841239a42110c1bb80c481ab51fc328948306d64f6c32c86e70aa64c8c2b185650246269c0bc862f0e8e19fc14385a926da101c0f681cf0c0200cc01d83ed0efa0d6c1e68171215e3cb42e68c5f18f6035461041ed934e305491a87e905220e1c3ed8395252e00d40bd835a82f351fc3288123134e4c8c2b2856306d64f6ca4186e7182a19640bc82050f0a16c42d78395039e39ec0078431074e182c4ef85e11d1505e64d3844307ea1a6c6908f25007e00ec14880c50066101c023817907161efc0f687c287173e2499441ed8ad219b41c54179907e27040348469159d048e99185650ac60dac9ed857528fe195432894830dce3054101812308860fd434d8d21000e3c9401f803b052202c4062803301ea0e8c13285a101b207b44e0806902f107b630f893303da0abc4dc412384064c8c2b2856306d64f6c2ba947f0caa19443738c150c5e19fc14385a926da048c91a92a7085e0a44137852301ea30f437780d907f239e415782b113710fe6339932882474f6c37381cf0066048c13281e10522539a1fac3450a464f6c8a380c512a2073a1f8c06915490e9e1b586e70aa618bc60a83250966307c6338c8126c60e9c1ca43e793722eac23480d8875f12245fa847b17c90b6e087831b05b60ebc1ca43df806e2f1a05cc34d017101d6208807513ca01bc53243db81b617d21e8c2d505f6000203ac4110c6e01d44b143c795a6262c22e8acc817325fc05c8ab6878b188c3bf43bd9a9e188c40043bb83f209c43ce43b9871a1ea21dbc00b01890e86373871a873f45ac12a439381da52c21c8c2fd00010e365f4847928b50e262338a8885ab0b549df43879cee336473d80d51c610d3e30786031c0d0cae029801e84b701f400f421786560d3c7a3825904b6085a1a7c32b1e8e132c1958389008a12348b181f50a36124424984c90a1e09dc1a782670102007c0508433240e12f434085d2869f17cc1c38971069e31fa1c4c4c9097e094412783f0870f0cac7a382770bd612021b8c00b01b109de2468c6901de0edc13b434f86563d1c02285b103ea124424984bf01de0d3c61a80a1003e0d842f9814907be03621a8cc2f069f120c637433598d209de617827718dd0cae26484bf07d630fc1f44199891a537c38885bc805b00b4342868106560c4473081991cc90cae0168277062239fc0cc8e7a836f0b4c0db92591a8607de1728d0682c711f456a852b02c609dc73682d71ce5058e23e81f71a8904061938617018a0cd408081630c5e48d42d586310c0a0dfc19543419cee09dc72e432ba46a1c5410684e907020d44a2a924c841b19dc56480b9130d04063178681020107de23e87bb05ae3502080c32706fe0cd4062834103ee0d3c080862f0c2e1cec388820d0d0a058c318860506a20dc46988d511a7e0cac5d28ba10dfe24721b8cd4d1a861e6c3648ba286a71d244e14351867e40fc67c879b05de1bc415b91630d710d3e193833503ee0d041058841000a08841bf829e868316ac0fbc1f7066b4b0c3178609064e031434286310b4e0cbe64192a70d920e0421e414b829619cc3348ecc8297052c73c4327818a36ec30486310b56065a0ccc40f03310c761be91a68623397c4158e7886170c2c55f847913050c2e239846b13010c2668b84fe85eb083c18b820a837f48d40df804500820b9e35c82b685c3162c052858f089a069a163c37f05450a0600082cf05cd083638a862e83030c04173800082b348b439e413d9c0e48d409e8281041a21048e9842b08520564099c13322390566140820d0302381c91a813d1082108c325842923a61a1462887150dc2308c0f181588497092c47441598c0228bc0ac81ff21e2048415041ff862e098c0ff84f50b9d0a869658b2f21e20fb433189a308be267a140ce07027a169c370923518461abc355808f0d221a4c2158f77225a1df41be833f0d4508367038181027a1b8491a8c23041a0a0406282958d4e2c8425e42818b4e4a3c8e78f7702c50836703818118a21a1438a813d0dc248d461185150a4a44b40fb8429223a08340f18502841b169c312811f24f21a9c17d84bd10760e1a0fbc0c52469060691a8e07027a18bc62891330c0a46f410682870dc2308c896915d24f23bdc954825301b1052e3338e7e827b381c3708c230502052c09e923503ee0a540c0859f06fe28bc05f809f041a3b94150830302e60d542b886d08543033444c93ae852b48d4106803b0411052e14081f71c0e48d409e86e11846052c0c09235050207dc703813d0dc2308c1068295225a3b94395429587061c241ae93ae850307dc7039235027a08343708c23052a0e0c140912d0a4a1c2414593af066a0bf4281429584ea078a145c20d17210a06181850284eb381c09e81fda46a08343178ccb08523bbc5179363041107de91a81f70632180418b90f11c0e28bc590837d027a083437091bd04423da43df81770ab252d42c4871711920cba0bbd23502db4d8c0fe413d827a0e04281813d07020df47039235018a10ac30086850e2a0c6418b90f102422a041978b2f067e03f417594b4827b381c91a80c50c4a189c214842b16421a1495487110e2a1b84611879504ea0c0c17e8111225a09242bb83350706078c0b9816d02ee0e6c1aa8a31056e04f45974275818a00040f982e30736) (ReplayFast.packedGroup 6 0x1764003894f014e1a0438a87110b06052c17480250e52093c2ff83ef005f157c0cd402d803a0404012901927623e4c9168223006e373c92c802f0b0617640a587110002099c016828f0bfe25ec07e8550805b2e8c0db802d068100be00e926324590096919869305e251ec80c852c803b007401292351a4218240318101050e169c0379133023e1a1438a88f523a605dc2a1813305e60e4c253805d0986131426383830ba60a3c0eb81e2804b00743498025005e01bc1c18471183a04f41b3835f299e0d6c067406f85da4a4201cc66d0ce639f2017c68d004b03141c0837f003a1a4c20380251c0e4bb407180a102da0cf419d89b50d36041c01c802f0b42052408f80d90b8e172435a82a5114618048b5804704c203942fd81dd24f2041407e823f0d4211a45a6402f8d36381c05083810ad245ac0b5804706aa0fb41ec824312022d1c73b8595005d00e60128e07003a4bb4071816d067a0cec4da83810e2a00e41488653017a1a0c13185690d36381c050816b008e0fb43d940398e2a1c440128e0703f6007434992ed01c605b419e833b020e26d41bf86990d0e17542d08f310bce3d3408f854305e617a42e48133094e0a9426e8039008e078c03a86bb0d9a215c7fd831f0232190c0378656820f0ff4083416d804a381c05080e325da0e0400e86931e8a3e147a494a10592041a08cc6650d41041e2b985270a861aaa012c01d0b4e10ac21480251f0e308c37081071eee2e4428087112735041e7c3813d050e0dfc030c1c3054500960128063034204f2012c429085600742d3838106fe07eca4d9133023e1a1438a802511ea474c1c28133099e0bcc0309279094e04f43ca8c512552131c08c81ff04961a845978085071102f611192c7047101867c3833d1eed00760838101003a12342a1816d06fe01842aa80bd246a10a4a5a803b225a3ff48e68525226902f60b6806107020dfc0838101003a12942a180bd03f6018c0c38177095a3ff408584c703ae029c14780dd22a616241308175059905de03186090202150c2468429083e312c293833d0d2a06642b64061817a01840f1816c82eb31d4197416d820e040400e8543091a02f40b6813d03063ff40bb84c1070605d4199869529bd060e214819682ef150c256810b05d63dc40cb416d8202150c0b6806306c6074c0e8829b098e0eac7fe416d8202150c0fd9235296a00ec0a0401d817a0184083816d038e05dc1c181f3183a04f40c1801d058a4d8c1814177820e04040e38429084610ac0b682b7017a05dc09e8f87067a018c62380cf0a4e4d8c0f7417786fa041c08081c7084610ac0b680bd24be05dc0318f87067a1faa0e3c19702db02f4030810702020e040b68609038e07f418187e50086052c19741fd82760b8c00ec01d16bd071e0c381e28357071c11541878202018c7c3833d0142108c21585550a4e033c8b58491030d05b605e8107246a28bc0b6418786060b320c1c35f059505d61c18333059502f60838101017a10ac21292350c12052c1978196829752047ff40bd817a48d40a5833d294200543bd414b820e04040a580bd18961fa47ae839b056e1a7c64140bd820e052c080842302ea3e1c050833d017a061c7bb84d30305061e266818382d645ac0c18381030d05d608084290296308c09e86e10a024b9c44a82491eed052e28a8523021a018c09e923503b21cb418c81aa80c7149428c851f0a2a018a030c10702021504665806080c70ceca6f406184fe01841c086330645018613f8715020e05d40a581fd0e2a018c9a98383183a0c74030414b84fe041c38a91bd0202150406c87130a9e077413a860901da18ac7ff8943067651ac83582af1e56052c9534393814244f213fc1070e2a46f42ec81010a821c4c2a78393060609fc1f181dd0aca09d4304862b1ffe4db42d487e500224d8c01a87e9085e0fb41fd86c322410f8e1c9827f0606041c38a85d9070618cca6792a300ba09d21c9c381032e041c38a85d902021504389854f145e159c16884bf098e407c1c9827483e30f8c76c4107820e07c2207c6e729410f8e71582831d0107c6703840f06660cec19e8d21014245ac0f8423f8e42091411f41f181c64bb469084110a2207c425682b705c60c0c1f1822a88230c0c17182550706038c97685270ac61c5c1c1856304562d7c2088a8d010a078a208ce071a4202840b88443018a1c34196865b01fa041434d440f9c0e34847c28583059510263ae839b1399100e7ae879087ff1a1c06c43f587ea065448b43f589de29ca03bc685240d008e01180768763094436d42df893e0b7c14283b119290b7e16f87ba8457000406c42158136262a006c1a106d230540068344805f0f4c713866d052e0a446cd8d6d1c2638e4017822b009e16e43c182148487092c12143e79dae0a0c71443cd8c32186a1d8c3b105ca0b5c73643b19b3a0b646c943a7898a093216fc2df1a820b5c6a242df85ca0b7c69e438b8b4e3e1c143879c86ef014c02b829d20420a921adc6050dd90d3673782d91cd50abe06281f11eee16ca0f6c2ef030e05e612792ee82e31364262816b22d6061a06ac36b27b61964373948328fe194432a80d519c633d408f85d906860cfc0bc81ed153a52fc15787cb02e239f20f6c343067e01fca5f87cb02e20d341f38d5682f30dac9ed80d519c651fc32c865519ea))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc492404380860cfc30493db0b56481c96187a50213002c38d4043867e005c0bb82fd025601dc02080030222185c15b80430272305436b8c4080874f6c0b9811a802f169c919817f02ca48d462587e90c1244cc318819b036e06e40df8307037a0ce435782f7070623d435586850d02069c2bb80170d1e20e4021810928663dbc09c816f1e9506fe179853a837b05fc0cd81b9005b00b4001837f20b106e60db819b246605fc91a86090b4e18c4899800b0d3204444ee80a7056e273495182f7087a1a1400192a702e6209c134824b0bfe26920dbd23302fe48d430485a70c62066c25184a1034f00b4183842e833748cc0bf92350c1244cc34085a70c621fa46258165033627740d381b70a26002c0b2871b0b0a1c341b78182836f18242d394df019223d42bf41a7894612841c9419ba46605fc91a860922661a042d3863100160eec38d418383ce065a0c0c0a1013e308c3708f7682ff05d491980bd0c5e44cc61186e1085618148964175a46602f461186e1030205d40bf41818b4e160c30286250f021284355417f9642169c318842b246602f43708c230a6e1a448964175908210ac214857d0af61a043429233017a1b84611937d23a604cc17b879525c645ac04e817505460d742594175813a3b9415187090dd9049e0f38c368187381c69080c50016101c5178b21030602848b580bf02d6060412a803f02ea07c402380c30d361f640cc85fd0d1a07ac0bf815b0f920a5c38d870d09aa1afc985864107d6039c1dc807f024e03e4430419983ce1a32093ce77024e365a0c1c1831a41061e74b83908307381c050839f02ef0e040014175866605b6168858304e50566019809d065505260bd8320828339e46698e7e819309cc9cd8f45019104c62d39470809b0ac477681f08037000c38a804d1a4e14fc00d8072824702d46a7410788863c94690407383ba0dfc039404d83be04ec15b81dd00361c542b1837f0d5e0134039c13d003a0294a388122809b083c8f9804d240e06fa00dc01b1a4e16ac2d780030ac6077c15b813b0099006e2ba8571003604c42d381070202167c2d492950a82036400d80030aca00741bf838103ba077c74b813d056e04ec1c980a5085e28bc0b5835510aa01ca098c003003a158c1bf8e07024302940914073963e01cc22c82b112f1046e133821b04d2080c2bb811a823f0bfc16f800082330f9406c4107897a0402079c3fd0ee501660fc805881db096461440cf9e8a06e2059ce81050a354a052ccb31e8901e67038bbb18aa316c2d7849c80c7018c338837880c73b243378e7880bb094424e40279a9a317473d40039ba2017401380a103f202940598101004a10a42158f87183a18240318383060a033c03c9261000603b4180826d050e44cc1c587150d0a0484079926d24d64044268863f051e206a079c6990202108c2148a81165e4e4c07e85311f4a180414a864b054103b600086dc819f009c02e80bd814245aa059c05d004e0284906868c814b009c0e5805c80f3169c9c487d080c730746358382804f017418681010852101c6e88c311b8237a46f38c6d18d6088c1c18027197209741278deb1b8e16541e986730b7202cc2f24027844637a43a7802707aa018c6e3804b0e6a01e2031c22304a237ac0de82991bdd01766868c45188e017c01281970b56040430b830700c6481c3888715014a41642a1834b00ba0adc05380310a6a0e92052c339085e0e0c02282f480c7017c0cb85ab274e001c105922d26d20d940b28141014e09ac9038715006225ec0148993139603cc4f9405f9bda37441428d10809b406434e803d241a03140518158806b0bbca11402fa2c643dc3a94025804a043400e802d007a07ec04f8601003d0096016801d02020094098842b296a10a42d582b70e9600d414587110e2a00ba01ac54f0aa600be00e802d007a473400e802d297e1c5c340802d003a04040128131085652d421482c70fa100b6017837f006a0404212802d009a1244161869500be311ca6f404d805e013402fc37f06960c22026c333017900be00e802d05d20e0c01a804502021094177802503f600bc7af87470bb246f4903860516da0cd4201810d05a206942c581a1009a1c4c8e484c5200a1d4c3eb81e2809b0cd45b6838303f61c5c36186290aca017c151402f803a00b401a8101084a009438886850e2a1a04312804d00c60924a28802f16da100c037c0a5054500bea2882e929be15540174063803a00b401a87110d0a1c54340804d020207ec16184bd1e8e09bc06f40618e920fba026c1010c4a0ba41c18f47008a07ec02682c3058212f400f83cb043a174c13384d900fa014c8aa81e2809b040412493a728a22db47ae810d00c2069a01ac01d020200b403a82ef05d200942d581fb056e1ae403b860900c6481c03785370e221c5434080ed017a013416083330bee0e4c01a404d803a00b41778101004a01d415b86b900de02f4199802d003a0bbc080802500ea0adc35c806f017a0b040fd85ab0c1214dc90385110c961c4407686810e2a018c03b82e9019e00d6083828f009a0f3401a820110b20574350404da58a039408d80050099041e152821f006a17fc33d40cf856e09bc35c40bd85a200549d340758a860efa037c02d058600741778101004a4e9c1c9854300de0dfc3e8406f803a00b408082c3274e) (ReplayFast.packedGroup 6 0x3240c3415986fe000a0a3c2b5153503de0a3870f01ed051e32f8ccc8287316c0bb8c1e825315fc38d406d89ee01b2093d29f1cf60894712404f8252186a01dcd211c0e00ec38780e30e22013c093836f0331049e32880a1081e154c152870d098a136430093ba809f19447038d210142103c061855305261b8c3868687098a1684093403b8aa634843288e07014200ec14782930186103c371870d098a013c2f781278c5a1aaa027c8a304c900ee70386510dfa03a401d828d009e0f9c73f404f809e35a41418d64809f088c32f804f1c620a0c700404f809e16fa01dc7110ca20a9410c8d211c0e028464e870f024e079c0f587f91df21f2400f85150a4a00fc01d870d223a1afc32086af0501049e3888d211c0e0284328870f024e4c8ca50870c824f1c4438784d903aa0662083c10f04b503de4dc807f042903a601c80e881e70ca413940e981d2248206ac03d01a903a673e8ecb01ee353c0788d7501f233c464e8a2f02b1035614b8e0681731e74139406b806e05e41278571041500e601c8ed71cfa008c06c866b1d9500e603586fd00060dfc75e81771d5a39f41b980391c8a08b405c80d501420a5c8108d7506520844393835681ab02e4001837f0072381c906809d053902e60bb8ead00060dfc75e80391c8a39f4116806b0e261bf41b98d4f17760a5c6ba80e904221e1c3d087ad06b20d5c0da81e302b60c5492089c28073008c06c802305223b2c703803907623b42035c06b00461c5a035c02301b239f40018c991936158c0ee8ecb0cd600e476b8ed10b8601ac05c80d521b2273c79b40d58c023274795865d0d46162c079834e817323f43e58f2a80d7008c06c8ecb00723b4473e866b1dae0ac415580c51a9e2eec69082970522107461f8d751c8a0f3c67882110ba21dba011c7110cbe0dcc6668177000639f4756837f004633c403580d51a4230fc76882470172093c72285b90425035673e88a302d600cc0508443187e3b4414e8247049e02e2035c02319e201ac73e80b51a9e228c6ba80f11d95008e73e802301f23b2a011c1771d5a39f4122806700d6000c64e865f199a1c4464d80b90046353c06280d501fa0214014854303c61f1c27b81070c5a09342d8857681ab27cc29e8d6b10d21da40d481af243a05840c789cb12c64b9c4c940238cbe33344e180b1177605dc7568e7d048a01ac001865f199a0dcc04281e302b60aec3cb87371236008c6ba804b051e391205cc9a9088e2692035c7111556197c6668447154d00d601a806b00fe050c69080b91a4e4cdc35780b381663b6205cc0350286348405c806b024e09c432c836b0e1e059427d86e7028e14dc2c2900901aa0b6c0c94147840616c42d789a71d0234d405a8444828701fc05c806b006a049c38784fb01ce18bc09894710a82105464193372642050c38580d4828701ac03f80b9006a049c073870f0c5e04c4a3884fb082a320c99b85a928fe135435a81b70889049e27d86e7177648d4387836b0cb217643a38345067e1c3414f81a3059a0ba426c81ec81cf4b0c0059206806b154c373806b017213ec31680c50a82002c034803501ce028405f916b007e049c071915d0e95049e2a986e7017201ac07380a1017e00fc093916b02d613ec31680c50a82002c03480350c0201fc0a1814703e223d435783a301aa08844d386bf080e1aac2d08386828f4cdc1d189a70fa9050e09380a122d605ac2a986e700d602e427d862d018a15040058069006a2c8403f85d91eee4574304833b1ffe050c3a1830112b24cdc76a40e789f618b40628541001601a401a8b210c0201fc70386e10bb244b42148f7722ba162c0a383a301ce08ac4d782b12651051e4d39328806b2c8430094bf241a00f41a38ee5006a1e6c13b874a824f01ac0628541264202e2035c13b0dce154c0f38147018a2c84622806b02de10ac7bb86270c4a3b943d2920d066e049a0b7c1470c0228bc09d86e706d60e5401e819880d7051c3008a2f0276079c03586e706d60e5401e868c80d7051c06284070276079c6228b2101721b9c2a985d9085644b42148ee5223a05ac03591bb19c6169c46d41478e3e04ec0f38d0d02764c8c35f86c1023b079c08e818300be12f4961413b817201fc0c887ae823b07d40fc827a817304740da81e102de01fc09d8541017225a209dc11d02de01fc3738553027612fc2798441031e06d40a380b503c22064688876b018a44b477280bf10d6002c01f88db28de03620a3d05312c504ee08e81b503c2159c0b7411d82fe05bc03f86e70652154c0f089b906da0684a7383490aca158c0cd81471192149c309811d268206e4202411d80fe1104330811d064606c409d82dc83731b54161870f0aca01fc194834903420db437385532682196406a800d0dd614dc26584d5040a0eb40db8f7700661a6c1f583ae836f10c48d493d3075d066ea7386d503420db43738553091a4a4c4648527182a184c1e693411a3e10120bfc16f00fe1b9c2a984b7124a284405a88830d963444279862c82df248405a807f03d612dc0b788d5135a284427585310b961574588855b102a2c247d48f1d13d606a482a818d022211042d19279071a37a20b7c07f1242063c0b7876314b105be49081eb031e02d403f89eb1a221d847d4871f018a3cfc40a912f271e3fbc065945d17e504961b981eb024a)) (q (ReplayFast.packedGroup 6 0x3c0c32e405b8006014c073805d0036080410185630aca077c38a80d903ea48cc1778cb3086601d403b8343182a162c09c872506c217ac02d866b007209c4070865c80ef1ba402d866b0ce219cc01c859b1ab101d68c7897b27522a82029c02d040600240fa80530aee014419f82010086000c0bb871703c6043c13787c700de007a021c00303ea0774004802d00a2014c1018201067e15dc03a8297014e08dc06e858900860ea438b4075800607740048051067e00b410081d9250e07d4137863480b725c469d4053801207d4016831700a20d0c1c1926d182a08042c5806f00ea014c82c8219054a078c02d870301fa0d4a03acc19023501be03e81e280a700b410081f5001201441a1858b031a30549368317070632cc82c833f04320a940f1805b00a6036c381811b056e01dc243871712f617cc02e8433078e0c2c36c8ac914f62b4429c8114807300e476b4051805a0024037802517760cf40ac8079016603240288201001901b610680852339014601682e9183e2eec17882ef00123d1c0288075098e13d40369155051e008e011820d12b602141898a808047008c65682330789032603780790166078c00140b3805a0ba4004815905e207d470f84f71e8e03442f98089023501e60378025005a0bbc0638f470b6201141da8009278e07d407d406f8e2e01bc3858025005a0bc417781f5001233d432d85b10de6031c03a84f5019d01be38b8009004a2eec19e8159005a0bc417781f50e1a1314138879d0b621bca01cce7f050a3542016c03900f20adc00480b300de02cc80c93b11f264964357810102c600b40d340b3a0323cd409b80250d3900e603c82b7000208ac30f803920324ec49038f5f0d661ae203cc10d007203240bb8c1f0f3604dc08f800101660b9403c82851b2d047e004810d1776032419e815920321e6c25686f30a22150c26184c509ea1c5c386829700ba113c22b40c9821a01be0bb8c1f007201bc4b8800101920b5c9198d97050a341a086d019001204049d88543095a1e6c0ac81a7067d033e22b805c818f0adc79a869c80f307dc0594061871e017607482891a9500a630f80e88013031c0308009177600f48e6815902ee00a44bd8079053a093c26d4029818e01840048bbb007a4734058815902ee00a45d0883500f20a7434c805c8013031c0ac8061001200f48e68f850ae6183c0868c5480130184004801280df34fc1428e6a801301840638039001215cc2d88273014e10c4075897b0052188c5e0400980c2000c0ac814b0e2201bc0008177183e0024063811f00522a6c0b48aab0db213a41f79373063e1a7c362869910260adc0678fdb2331047e553800300c205640a5871117fe01bc0008177183e031c4e180b5174220d434f86c90d320adc6a68683019f327408f909f008204b44f082a5049e17fa004cf45018e056400180611e865144004816d0ef602ac050815d005200e40a580cf0e222ffc2aa81610c46149c2a18bc082c31d9c059415d801205b405080a701d625ea067c0610027057406c4009818e3d047a1815902ee018400a80092042004c06791cd021b0a9412880ff9c4e0ffa067d451021a058407f8061002a031c7a18159000600e40a580b301b2188c388869f154205a415b85550a86033a07fc061002a000c0ac80290072052c06c871117fe15540ec80cf0c460f745e080ff12e90586030815d8c3e00e20a5c03919520a146a34105854a0ec471340c780c202f401c801d02ee031a05ece07017a3482063c3d112e101be030817700de381c690801d017a0b52037c17700720b4c80c806f041e48c42ba8105275a0b3c4a180151776516406381418732234415b410585a601bc1078573246203247c29459069a09e472b82d91ca5032660f80b3069a0b641428d3e80df0b4c0038009007a01045dd8c1f04e6160c1678b8d050a0e5a030c61701920b4c0bb8025020a01bc80c91f5245a01843888685006e0f7c4118ac7088e2b12082c2d5002e3a5a064c10102ee0564064806f0e2218943408685020a018439486170282093c3a4898b088e261a030c06f0d02040431285ab02b200a403093a726f6001c105824f06a50186014806f0d0a1a0408086250e2205640bb87290e7605045ff824f00c105062d5894f18523d1c1ef815d0e82208c4cf41059f0e00f48e682a280df04040378105085210ac38b8f5f0c0a1d1c0ac870d074e4572082c06f01b23d7c30285ab28e246f43a3815902021c5c386915d098a150c12687e306220504339802680df00940bb8161020a01bc06c41058b5651c42ec810105fe406429682e680df16aca3881611ebe18143a3810500de000c01485ab28e2044419a8b6d1ebe1d1c5d081950296070c7a78529035a1dac435944e80df1d1c2d594711ebe05845d1833516da04040378f4f0a861d9a082c1590e760c44080816f02ea1ad4082417589aa1c340b4416f8cfa0412037c15900de23fa0b0c5ab28e21d1c01291f30a0e052e0ac82a28193009400181770202032491a813d085628bc0ec814b0bb2058417e8f71041105862d3801705f61ab20a5c3d102ea061a064c02502ee04043048f87274e03242a184252352052c9538161002e0f448994161856e0bf411589cd07f103269d380ab1f0e312c3f48f450c1200940bb8527019204c42ec82fd019a0d6a064c1770e22) (ReplayFast.packedGroup 6 0xc03e92df1eb90026001807900160024001806d00161c6c32893c7007501b603c8f4700da022e6258d210fd23d72036c0791e8e002c0458003246a029c005871b0e1201b40c1408b80722772044c0030e3501e60448f470b6207d403c800b0116000c2f481288117000c04485b103ea01e4214800b0d0e1934094408980f210a40058e07014200e4a504079885201e4071807d891a085c3a940798842109c293807780064b7a03ac5030d1a409402f4073904601c61f6805c80d3022402e405587f6471402e40418472007201dc00300e62a74020806b00e6015401d800300d24bcc51d403b807601ac02a806900821b7c02e90e50d3e21dc088886506ea203406c830520f10156039803b00aa000c29f815103b64d54487845480af000c51d405580d60364001803b00e626e4038805d08f614fc2798ced00aa214c385917f011a015c4584071800601cc4dc805d00e228ea039c07f0076010436f807303b622e4035811900ea0dbc22a8099065a0c1431083f080eb01fc08c80d900ba2a84236840d057225ea039c07f13f601fc02e806b01b20f844bd406b8e1e00ee001800500d600ec4d0406f897a0312036c0030f921ef2035c0030f5d01060018041172e24bc020c06d00fe25ec020806b00da06443dc805d09da0db49ed94e70e1e12dc15685650ac60dec0cd87b7101a01bc8e486b70da6404c377406f852e02ba036c003153a00d6001803480d7000c09d8aa68087000c0a340418082000ca7b40418076000c3d5403b8006155c02e84ed00fe0dbc32887f100d624bc37381a129ce47241dd80410d6e23ec40b880d205a022c60a800d0c820814021803a80d7000c328836f0a5e155c03f805d0dbe01ac95988151f9a417c0a786f50dee022c34c861700da0a94439806f007652fc09280910bfd01be03f87c90a2a239a036c00300d614bc95988130fce032c681807f102a3f3482f808b0dbe1bd40a78817202a1f3c22f86990aae01fc1f78aa1154a150c254815f07b901ae9a0879280bb240c02e4061a1ca24c4831405d80062e9a02dc00303d5014e29f932080a339e466c83d51ced010e00186850d0200741538e7b00861c6a026ce7b1cde1d0411a82411c6201ac70640438006539c99187f90c1206cc14781271c6208f4700404180060dbc43d870c8073000c1d0402d8006079a015c0031241008e0018a9c803b000c0c5401b80062ea200bc0f70e1e002c5dd92350e7e18c4200878d23ca4e445d1801700fe00ac04d886c802f000c34f80ba8027000c4d040118006079c686400983ce017a002c71f000700140bb801d0022056400180090036158c03981dd05fa169c090813c801300140bb801d0022056400180090e2e0cfc37386d50686078c0558013018a45ac05f816b02e246ac17d80d905aa00fc196870d056e1abc1a782910cb6187c21f8017009a24ca00bcfff1e9608e458f81ab132e2b6c4898a7e8027000c002801d001205dc0088159067e348430481311ffe0cba008c3d1030e005c05e400580263d1c011800518da483406280a321ad001601180131e8e479415b800500223d1c5dd812b22ba1ae2008c0130046039c7a391e50022056401685210a463d1405283f3018d00b60098f47000a008c2a787130006077406c80e702b215941a8805d0ac61d14016817703be01041488785052e3c0c04988590bfe00e411d40419c4e47142fd402d93be00b471381052852029c3a8402d8f0a183c1f483c30cb9008e002801300223d1c004802300a200b490381590e2e416465986e7086a305403081f50cb60eec228820501b500b67b180088047002400281f5007a52fc3008159044e1c5a008c01b0059001638a80090006004c7a3817702b200442d7879b246653a462a820b18524164003800503b20684936863f0dd21c0447a81891bee131c0eb828f18ca1a140a194810045001600980110b5e082c0028715001205643cd9059185248cc016817700063d1c0f18133235623d4089822110b2322c2fc401180261c54016815902ee00240fa80410022144c82c81cf00a1004638a8177002600b402081590012000c7a381f5002212b470f8ffd025a4a1c0f184c70c3500b67aa802c80230adc0ac81770e2a004c7a38041041615c42d5801100861a74a5f86d08087000c2d2817300261d0408940118026010410585a50b5615c415b800900063d1c0f1804300a21a746598011086a4a5c110806d0779010e2d285ab297e1272020c03d0082014417f402598da0c32009c15902ee000c009803d004a002438a81dd0ac64734a5f920d0d460024389854f053a0a8c128874701de3b94306939b093900960128203002600f40fa91cd297e073c2bb821b05390096009803d203247d44a094bf241a0314a2c84090281004e00181f500261c4c3888051001200b419f905919661b543738201240e078c1a18c15034a162c03781530e0607d4219805d22c6182c09f401380a61c5401280e70025009601280530e2a0364021873b00ea016c1588d3480eb05a405a805ba72e263a012c05b1776009419f405b80a6000c2b185650e2a0364073805b00ee10cc01cc075007101de00d81f50a42184c05280ad182a0b0c17886f320021d4c07a91628073039c38a80d904e200e430f8d3a8073039c02e871501b219ac33886730072356414b85c3083a))) (q (q (ReplayFast.packedGroup 6 0x38460d4045806a0004017801b0cbe045c070806b1836278c36a40358d3200c6017807f0962015a017c07f0122000427d81db030a039200dc00100fe036400d81db00a64034021870f01460184456401b80020364017801b1f0204b409a8001001601644f080c501d5006e34c8001001614f4008807f0116006c22e80b707ee1c3c04986d90c461be2017c001001606ec08b80010e1e121c005801100fe02d4441806d00f2023436c845d0c46081a000c01300021a7c822850b0ec600aa000c0010062034a000c02f00fe000427b88ac800314c4042807f09d2207440988150f463ea47e68035008602ec9b988850dbe417c90e94550d320444058861700a20124255800101b2019404b80d4800300045dd8d2104d601142d88331057a1fbc10540518c2e02c429885471706101c209840b1a4220148b18c86809300d40248042806300bc0ad8085013e00c401a804280633fbc40a8fa909d6487494d9454805f01fc013402188f20142002c0e5000a00bc0188c37032e1a340508021052e017c01f8081010e031a02fc0c126ed00860188c37032e00140728021010e3e32018c02f000a039402f80311a1a00fc01588a31bd203c46b04031a40e037c0048071010200dc5b58f8d006201cc04a405f80be52fc186403d81be0362017c5db064e01f402f400581ca00140178c370d1a182431786310bde02b2017c00501ca00bc02f807501da00f410183b2805f001496185ab1a1a00f41d980ec800b033c0768009005e0012076c0831289033e61b81970d1a182421480cf12890396012801c815b16a44a24025804a32e40568dc7045e3742012c025015a3a82063c29b01c9009661f8024815b00940568257004102b6012822318b10086010802a804b374406380ef044603d407b8c6d0b56009414780ed015903de07a8223004a0a4407f40f59ba2371c1188dea81df37446ef82471bd5038e1fd80e281cf18bc07440e38182113a007c00f06ed00960128d0c80bb0fa402e40e1873a017206fc5f300b9021e043805c81b717b402e40d5919e006a069c88f00ad0236046807f140901b6367806c81a3227c0494035806a155c04440cb8cbe0012031c06301d102e68018dac814f30fc264821701a6113c02e80a7055a02e464740a78a3e14746398c7707a61f1204ac609014e02541498c1504e503261f680c900b902760e081c3038a15ba041cc3f007d01f6812830c80f71e4c045406fa46a381c03d806f0c5d01ee70392350c0a06040b5803e80df160c2c3857b00dd01061318040808f3484703807b0396011a03dc067007d01ce00486788097020c083403f819600fc02584290189014603e807f15a1012e01f80730d0a032c01584db00e600fc2cf804b149631c46378dd10516070c016404b819601cc300803f0b3e00ac26d809d0a9e012c0288c6f1ba201749eb828b03860392025ca4b005500fe01580e90196136c04e804b241a47340a68047007e035407c8e771cfe141414787c104522d0c718404b81a20f3c065802b09b602740748e7919da1a6c154827922d6397c6d682971d9a0a3c721804b27ea1e243c58739101601ec2c88ea9184e3b22068c0cb0056136c04e805d01a2483434d40d181a200ac06584db013a03e4906804681a300ac26d80cb211e0142067c6851ffd032e3a4802a819333640648e7a806300c401540ad839200aa012c025186d0196056806481930f5c73b40c79b8208f46f540c39cf239ec1e98e76805f18cc017408181020172060c3c100b9006627c805c802b036438780128023006400a80111c0d000e0018148817b000c0d840bb80060fd205cc003075d02ce00187b0815f000c3ef40ad80061842055c003297102a60019336814b000c99140a380064ce204fc00303c9026600181e08127000c5d940918006243a047c00317dd02360018a548117000c5d5407d80062fca03cc00314a501b60018a5a80d7000c38c406580062c4201dc0030649009e0018bae802b002c00880191776194c0fa803d07b6005406040118d0a004200bc7bf04ca0072008c0171f9e0174005803b004e004201dc78d1045009e00b8fcf00ba15244114017876e005c34085650ac600440b2800b0a9e16ac01b8b6b01da039c31883350c0e10048ad8f4f08a2328c1e481c3011e0b8200bc0170b56004200bc68101ee002c319808f015218c43049235004e03b400b86c91d51004600c92348013002400181088013002403280111e8e01ac703803b0c8a1a1c997839d2722030a01dc03b0ca251a2035c06500223d1c00484290b52189401d923480cb3274214816480230044322862500121494291861500ca4f1c2c1857b0016000c03586a30239019600180110c4a19149e380090a4a148c30a80ab0a32147c28a800b03420ce40d1870d09b2019480c875302ae0794a5f805e80cb000c0cc40118022189c2d885ad018500463288003001200ec00884291c0e406404f803f0b0a149428a800b0d0e4f1c386825d04a217a43a985370d4e43ac20c84a901a2007c26184c700ca07340f4403b8156194405c40118b0a00242928bbb0d021c341b7800b00210026001800b00f201b400485a90c4a1a040b2807d007604a438d870901be1b9c38487050c9e4dea03ec00300f200240b286810c4a16a4036800b011648d409480390e36086c384937a8077) (ReplayFast.packedGroup 5 0x2fa006c00100c600ac02a8099006a48d2000c001001a00ec000803f02f60394006c00104be00fa000c03f000200ac0248001005600bc0228001005601a401182b90f7239ba000c02b007200041b8802b007a009403e800c804b0dc402b805b002600f401285d524824abc1158815102e3f3440687cf00ba053c018405d89ee238a02bc03d06e200ac6f48479002500061b8800100550096015806f06e2015c000c011005a009400e803d08f2000202bc06f00fa01bc02e805706e200ac0308067001a1a6a033c00900f20dc462d8dcb040202248e6808080bb01bc033405780de028c032837100ce017c3f88087012a022202ac02b00ba11ec02a805d00ae00aa037c06f013e00fc61f804680df01bc0418e0680df01ec01f8c3f00dd027e2cf809e80bb00ac0248e788033006402e40a7916e008a052c65f02cd010e32f80a68037006c02140a381b60362025c04b0085002600480d88143046c021409f8cbe51c204ec3bb0085003e194800e8137026c06c40998cbe1d1a04bc65f1ebd02563ce804281270ca4394408f8cbe18ba046c65f0ad5022e19489dc810f1bac02140858cbe46f2040c7f9008501fe877804280fb17f406c407b8cbe3ffa03cd48101b101d6a73804280e74044021406d821e010a035d0070085019e34180d880cb068402140618d0a036202fc3690085007e01b801e80af11a403d4053a482004a028c02d0aaa027429340498572008a022c02b00730074011830f056639ba01ac29701d5000600080ae8063000455240238002008a010c8f724ea2eea00dc01b0112042c98580a4803700e41a14011805a37a2006c4630041002e02d8de880030034000800b028a006a005c02b0002002c06c861f007e019c05a80110002002c06c82b1001a187c07485d9251e01fc02280a91d010046158847b0bbe040c4239436801b0004015800d0022002c06c82b1005f11ec73c40118056031405a801b1a960034015846f08c60042006c03f005602d4006802f018a34d4154801d1a2201a404c402f807e00ac05a800100fe002c06c82b11cf234d423488a301c6022a008c00100fe0044005808e801b0034015401b92e2039a006c01b0cbe00344b8862f018a048a006c001005e006c01a811709e6347c01886991f020444024800d0dae1bea024ccaf008500c6000802f006a045c279801b006213b42ef847b0092010c85f82bf0a65012600084f31a3e14f403f800d0dae1b9c02440358036197c24a869f006a187c8ae80e88093028c6c14035803600c423d8ece806300bc0008035008a045c34f8030808b03847774035800200bc34c8035008a010c2998111022e)) (q (ReplayFast.packedGroup 4 0x3c00f400586de1b1c2dd81d103ae02ac06e801100ea01b404e828f0cea081400580048023000402c836f0d8e02ac00c81d701ae03740e893410b76005400b803f018a022c008827d004200dc61486e50c3601a402882f907661db200cc12f009d005e0be803e802b035c1b785bb0ae60046000803f018a024c04580f31776093c4ab400d8026026c00a80d080170184023400980a608aa002c04102f6005a000c00d001600240008071003200440bd8069003a0014026401980160034004800100e2004403480e480230014006837100b63742002c00d00120004005807106e200ac154801d00d2016c002400b801a0dc400480010056009401f80bd01860ab401384791042004440a800b1f9a054400c807300fe05ec0b988a301722dac2184025801a002400080c3001a0dc4000802b05520ab400e8091004e11e44108011102a3f3400c805f1bd2016c03f831b01ae012c0504019801a0dc401582ad004e14bc00486df007e1bdc00c861704f210c47c68e5e803300dc01991a8801b0004031800d00560ac40008429019200cc7c6800d00560ac40008429019200cc2158085005e030c61186e118a24aa412980190182029438380248033000400c80ca805f003401582b1000210a40648033084610ac046809700ee010c30280259dca) (q (ReplayFast.packedGroup 2 0xb405340038d8e16ec1b7800504560334059870d0d6e000c032921f0025000e000836f0b760014066870d09b21b1c11580b303a2002403a801b013a031401f80030b2e307a002c00106de1b1c02c85bb001e001426c815102aa01ac02d8455000e002a007c36f00ca067c0ce800b80020164062803f0116) (ReplayFast.packedGroup 0 0x8003011e00a2001c023001a155c04486c70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31247 : (runProg 6 (evenMask 217) (s31247,get4 s31247 0) p31247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h62 h64 h72 h78 h87 h88 h91 h94 h104 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R Z4912 u78 78),Z923,Z923⟩,⟨(R u109 Z1930 109),Z5792,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2687 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z177,(R Z3986 u72 72),Z177,Z177⟩,⟨(R u22 Z1107 22),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2072,(R (R Z6498 u30 30) u94 94),Z2072,Z2072⟩,⟨(R u128 Z2868 128),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z378 u16 16),Z4454,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1358 u94 94),Z5262,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2300 45),Z6899,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z612,(R (R Z4759 u72 72) u78 78),Z612,Z612⟩,⟨(R u128 Z1670 128),Z5621,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2514 113),Z7191,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨(R Z986 u91 91),Z4947,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1976,(R Z5982 u88 88),Z1976,Z1976⟩,⟨(R u22 Z2750 22),(R (R Z7454 u30 30) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4075 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2200,(R Z6658 u104 104),Z2200,Z2200⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7703 u30 30) u94 94),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z478,(R (R Z4491 u27 27) u91 91),Z478,Z478⟩,⟨(R (R Z1462 u91 91) u124 124),Z5348,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317⟩,⟨⟨(R u109 Z660 109),(R Z4791 u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1770,(R (R Z5658 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z4995 u27 27) u91 91),Z1004,Z1004⟩,⟨Z2017,(R (R Z6248 u16 16) u88 88),Z2017,Z2017⟩,⟨(R Z2811 u23 23),(R (R Z7532 u30 30) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4166 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1286,(R Z5158 u78 78),Z1286,Z1286⟩,⟨(R u107 Z2227 107),Z6779,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3042 107),(R (R Z7774 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,Z4600,Z512,Z512⟩,⟨(R Z1514 u94 94),Z5383,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2357 109),Z6990,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3388⟩,⟨⟨Z751,(R (R (R Z4843 u27 27) u72 72) u91 91),Z751,Z751⟩,⟨(R u107 Z1815 107),(R (R Z5682 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2600,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2600,Z2600⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),Z5024,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2055,(R Z6356 u88 88),Z2055,Z2055⟩,⟨Z2841,(R (R Z7600 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4268 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1321,(R (R Z5235 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u43 Z2244 43),(R Z6826 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z579,(R Z4738 u72 72),Z579,Z579⟩,⟨Z1602,(R (R Z5594 u27 27) u91 91),Z1602,Z1602⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7059 u16 16) u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4871 u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1862,Z5739,Z1862,Z1862⟩,⟨(R u60 Z2646 60),(R Z7357 u16 16),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z931 u86 86),(R Z4920 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1949,Z5802,Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z7419,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z187,(R (R (R Z4002 u27 27) u72 72) u91 91),Z187,Z187⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z5081 u78 78),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6574 u30 30) u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2893,(R (R Z7673 u88 88) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4470 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 Z1426 60),Z5269,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2310 45),Z6915,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 Z3241 128)⟩,⟨⟨Z616,(R (R Z4764 u72 72) u78 78),Z616,Z616⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5633,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),Z7211,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,Z4981,Z992,Z992⟩,⟨Z1988,Z6012,Z1988,Z1988⟩,⟨(R Z2781 u126 126),(R (R Z7458 u30 30) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4084,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1213 22),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2204,Z6717,Z2204,Z2204⟩,⟨Z2992,(R (R (R Z7735 u30 30) u94 94) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z488,(R (R Z4498 u27 27) u91 91),Z488,Z488⟩,⟨Z1466,(R (R Z5355 u27 27) u91 91),Z1466,Z1466⟩,⟨Z2329,(R Z6947 u88 88),Z2329,Z2329⟩,Z3324⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4798 u72 72),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1774,(R (R Z5664 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z7253,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3837,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,(R (R Z5001 u27 27) u91 91),Z1008,Z1008⟩,⟨Z2035,(R Z6266 u16 16),Z2035,Z2035⟩,⟨(R u87 Z2817 87),Z7548,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4188 u78 78),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R Z1301 u91 91),(R Z5167 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2232 107),Z6790,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3067 60),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u43 Z525 43),Z4632,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1518,Z5389,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7002 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3395⟩,⟨⟨Z756,(R Z4849 u72 72),Z756,Z756⟩,⟨(R u107 Z1828 107),(R (R Z5688 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z7315 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩⟩,⟨⟨⟨Z146,Z3878,Z146,Z146⟩,⟨(R Z1041 u88 88),Z5041,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2059,(R (R Z6414 u30 30) u94 94),Z2059,Z2059⟩,⟨Z2847,(R Z7633 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z356,Z4296,Z356,Z356⟩,⟨Z1335,Z5246,Z1335,Z1335⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6848 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z590 u16 16),(R Z4743 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1612 87),Z5601,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2495 49),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3456⟩,⟨⟨(R Z828 u72 72),(R Z4878 u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1884 u104 104),Z5756,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2661,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),Z2661,Z2661⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4927,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1959,Z5828,Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R Z7429 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z191,(R Z4016 u72 72),Z191,Z191⟩,⟨(R u87 Z1187 87),(R Z5117 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7680 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z459,(R (R Z4476 u27 27) u91 91),Z459,Z459⟩,⟨(R u60 Z1432 60),Z5273,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2315 109),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u45 Z625 45),(R Z4774 u72 72),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1731,Z5642,Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z7225,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,Z4985,Z996,Z996⟩,⟨(R Z1992 u104 104),(R (R Z6068 u30 30) u94 94),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R (R Z7503 u30 30) u88 88) u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨(R u22 Z1217 22),(R Z5143 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2214 43),(R (R Z6739 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2996 u124 124),(R Z7755 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z500,(R (R Z4512 u27 27) u91 91),Z500,Z500⟩,⟨(R Z1491 u30 30),(R (R Z5359 u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2333 45),(R (R Z6962 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3328⟩,⟨⟨(R Z696 u30 30),(R Z4830 u72 72),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1779,(R (R Z5668 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,Z5012,Z1019,Z1019⟩,⟨(R Z2046 u104 104),(R Z6301 u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u87 Z2822 87),Z7578,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z318,(R (R Z4208 u27 27) u91 91),Z318,Z318⟩,⟨(R Z1306 u91 91),(R Z5173 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2236 107),Z6801,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7787 u30 30) u94 94),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4674,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,Z5407,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7006 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3417⟩,⟨⟨Z773,(R Z4859 u72 72),Z773,Z773⟩,⟨Z1840,(R (R Z5694 u27 27) u91 91),Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨(R u87 Z1083 87),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2063,(R (R (R Z6460 u30 30) u88 88) u94 94),Z2063,Z2063⟩,⟨Z2856,(R Z7647 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z363,(R (R Z4423 u27 27) u91 91),Z363,Z363⟩,⟨Z1342,(R (R Z5250 u27 27) u91 91),Z1342,Z1342⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6852 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z597,(R Z4747 u72 72),Z597,Z597⟩,⟨(R Z1621 u91 91),Z5608,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2506 113),Z7133,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4894 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1888 u104 104),Z5764,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2670,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2670,Z2670⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z968 87),Z4939,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1967,(R Z5968 u16 16),Z1967,Z1967⟩,⟨(R u62 Z2736 62),Z7442,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u1 Z206 1),Z4069,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1192 87),(R Z5126 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2176,(R (R Z6586 u30 30) u94 94),Z2176,Z2176⟩,⟨Z2946,Z7693,Z2946,Z2946⟩⟩,⟨⟨Z471,(R (R Z4484 u27 27) u91 91),Z471,Z471⟩,⟨Z1451,Z5309,Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R Z6930 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4787 u27 27) u72 72) u91 91),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1755,(R (R Z5654 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z7233 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,(R (R Z4991 u27 27) u91 91),Z1000,Z1000⟩,⟨Z1996,(R Z6170 u16 16),Z1996,Z1996⟩,⟨Z2801,(R Z7508 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u22 Z263 22),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1221,(R Z5150 u78 78),Z1221,Z1221⟩,⟨(R u43 Z2223 43),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R (R Z7770 u30 30) u94 94) u104 104),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4568,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,Z5376,Z1507,Z1507⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6976 u88 88) u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3357⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4839 u27 27) u72 72) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,(R (R Z5675 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7293 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,Z5016,Z1029,Z1029⟩,⟨Z2051,(R (R Z6316 u30 30) u94 94),Z2051,Z2051⟩,⟨(R u87 Z2831 87),Z7595,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z341,Z4224,Z341,Z341⟩,⟨Z1311,(R Z5182 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2240 107),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7792 u30 30) u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z559 u91 91),Z4708,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R Z5590 u27 27) u91 91),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R Z2456 u64 64),Z7027,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3433⟩,⟨⟨Z809,(R Z4864 u72 72),Z809,Z809⟩,⟨Z1856,(R (R Z5704 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u60 Z2636 60),(R (R Z7339 u16 16) u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3663⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,⟨(R u22 Z1099 22),(R Z5067 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2067,(R (R Z6472 u88 88) u104 104),Z2067,Z2067⟩,⟨(R Z2864 u64 64),(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z372,Z4442,Z372,Z372⟩,⟨Z1353,(R (R Z5254 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u107 Z2273 107),Z6886,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨Z605,(R (R Z4755 u72 72) u78 78),Z605,Z605⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5613,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7160 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,Z5774,Z1913,Z1913⟩,⟨(R Z2678 u124 124),(R (R Z7386 u16 16) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R Z4913 u78 78),Z924,Z924⟩,⟨(R u109 Z1931 109),Z5797,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z7405 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z181,(R Z3988 u72 72),Z181,Z181⟩,⟨(R u22 Z1108 22),(R Z5078 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2073,(R (R Z6534 u30 30) u94 94),Z2073,Z2073⟩,⟨(R u128 Z2871 128),(R (R Z7667 u88 88) u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z379 u16 16),Z4466,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1359 u94 94),Z5263,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2301 45),Z6906,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z613,(R (R Z4760 u72 72) u78 78),Z613,Z613⟩,⟨(R (R Z1672 u88 88) u94 94),Z5624,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2515 113),Z7192,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z4951,Z989,Z989⟩,⟨Z1979,(R Z5984 u88 88),Z1979,Z1979⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4076 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2201,(R Z6662 u104 104),Z2201,Z2201⟩,⟨(R u60 Z2962 60),Z7728,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z483,(R (R Z4492 u27 27) u91 91),Z483,Z483⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z5352 u27 27) u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2326 109),(R Z6940 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩,⟨⟨(R u109 Z663 109),(R Z4792 u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,(R (R Z5659 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z7244,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R (R Z4996 u27 27) u91 91),Z1005,Z1005⟩,⟨Z2018,(R (R (R Z6257 u16 16) u30 30) u94 94),Z2018,Z2018⟩,⟨(R Z2812 u23 23),(R (R (R Z7533 u30 30) u94 94) u104 104),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4168 u78 78),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1287,(R Z5159 u78 78),Z1287,Z1287⟩,⟨(R u107 Z2228 107),(R Z6781 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7776 u30 30) u94 94) u104 104),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u43 Z516 43),Z4604,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1515 u94 94),Z5384,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2360 109),(R (R Z6992 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3390⟩,⟨⟨Z752,(R (R (R Z4844 u27 27) u72 72) u91 91),Z752,Z752⟩,⟨(R u107 Z1818 107),(R (R Z5683 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R Z7302 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u88 88),Z5025,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2056,Z6364,Z2056,Z2056⟩,⟨Z2843,(R (R Z7601 u30 30) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z346 87),Z4278,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1322,Z5236,Z1322,Z1322⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6830 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4739 u27 27) u72 72) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1606 87),(R (R Z5597 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u128 Z2477 128),(R (R Z7062 u16 16) u104 104),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3452⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4872 u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1863,Z5753,Z1863,Z1863⟩,⟨(R u60 Z2648 60),(R Z7360 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z932 u86 86),Z4924,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1953,Z5807,Z1953,Z1953⟩,⟨(R u113 Z2718 113),(R Z7424 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4003 u27 27) u72 72) u91 91),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z5084 u78 78),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6576 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),(R (R Z7674 u88 88) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4471 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1428 60),Z5270,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2311 45),(R Z6917 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3242 128)⟩,⟨⟨Z617,(R (R Z4767 u72 72) u78 78),Z617,Z617⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5637,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),Z7216,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3791,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z993,Z4982,Z993,Z993⟩,⟨Z1989,Z6014,Z1989,Z1989⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7459 u30 30) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1214 22),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2205,(R Z6719 u88 88),Z2205,Z2205⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7736 u30 30) u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z489,(R (R Z4500 u27 27) u91 91),Z489,Z489⟩,⟨Z1477,(R (R Z5356 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R (R Z6950 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3325⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4826 u27 27) u72 72) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1775,(R (R Z5665 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2555 113),Z7255,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,Z5007,Z1009,Z1009⟩,⟨Z2041,(R Z6276 u16 16),Z2041,Z2041⟩,⟨Z2819,(R Z7552 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z300,(R (R Z4205 u27 27) u91 91),Z300,Z300⟩,⟨(R Z1302 u91 91),(R Z5168 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2233 107),(R Z6794 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u60 Z3068 60),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u43 Z530 43),Z4636,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1572,Z5393,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3397⟩,⟨⟨Z758,(R Z4854 u72 72),Z758,Z758⟩,⟨(R u107 Z1830 107),(R (R Z5689 u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩⟩,⟨⟨⟨Z149,Z3879,Z149,Z149⟩,⟨Z1042,Z5042,Z1042,Z1042⟩,⟨Z2060,(R (R Z6416 u30 30) u94 94),Z2060,Z2060⟩,⟨Z2850,(R (R (R Z7634 u30 30) u88 88) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z357,Z4312,Z357,Z357⟩,⟨Z1336,(R (R Z5247 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u43 Z2249 43),(R (R Z6849 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z591 u16 16),(R Z4744 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1613 87),Z5602,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2497 49),(R (R Z7112 u88 88) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3458⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4879 u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1885 u104 104),Z5757,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2664,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2664,Z2664⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4930,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1962,Z5843,Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z7430 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4020 u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1188 87),(R Z5118 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6581 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7682 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z460,(R (R Z4478 u27 27) u91 91),Z460,Z460⟩,⟨(R u60 Z1433 60),Z5276,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2316 109),(R Z6924 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u45 Z627 45),(R Z4779 u72 72),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1742,Z5646,Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R Z7227 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z4986,Z997,Z997⟩,⟨(R Z1993 u104 104),Z6085,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7505 u88 88),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z249,Z4120,Z249,Z249⟩,⟨Z1218,(R Z5147 u78 78),Z1218,Z1218⟩,⟨(R u43 Z2216 43),Z6744,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2997 u126 126),(R Z7757 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z501,Z4514,Z501,Z501⟩,⟨Z1503,(R (R Z5362 u27 27) u91 91),Z1503,Z1503⟩,⟨(R u45 Z2334 45),Z6967,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3339⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4834 u72 72),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1780,(R (R Z5671 u27 27) u91 91),Z1780,Z1780⟩,⟨Z2574,Z7270,Z2574,Z2574⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨(R Z2047 u104 104),(R Z6304 u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u87 Z2823 87),(R (R Z7579 u30 30) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z323 u23 23),Z4213,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1307,(R Z5177 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2237 107),Z6802,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7788 u30 30) u94 94),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1588,(R (R Z5587 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7007 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3418⟩,⟨⟨Z774,(R Z4860 u72 72),Z774,Z774⟩,⟨Z1849,(R (R Z5697 u27 27) u91 91),Z1849,Z1849⟩,⟨Z2626,(R (R Z7335 u16 16) u88 88),Z2626,Z2626⟩,Z3658⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,⟨(R Z1093 u86 86),(R Z5063 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2064,(R Z6466 u88 88),Z2064,Z2064⟩,⟨Z2859,(R Z7650 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z365,(R (R Z4424 u27 27) u91 91),Z365,Z365⟩,⟨Z1343,(R (R Z5251 u27 27) u91 91),Z1343,Z1343⟩,⟨(R u107 Z2269 107),(R (R Z6854 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨Z602,(R Z4750 u72 72),Z602,Z602⟩,⟨Z1625,Z5609,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4897 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1889 u104 104),Z5769,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2673,(R (R Z7377 u16 16) u104 104),Z2673,Z2673⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z969 87),(R (R Z4940 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1968,Z5972,Z1968,Z1968⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R Z7444 u30 30) u94 94),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4071,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1193 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,(R (R Z6588 u30 30) u94 94),Z2177,Z2177⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7695,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z472,(R (R Z4488 u27 27) u91 91),Z472,Z472⟩,⟨Z1453,(R (R Z5340 u27 27) u91 91),Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z6932,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨(R u45 Z634 45),(R Z4788 u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1756,(R (R Z5655 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z7234 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R (R Z4992 u27 27) u91 91),Z1001,Z1001⟩,⟨Z2006,(R (R Z6198 u30 30) u94 94),Z2006,Z2006⟩,⟨Z2804,(R Z7509 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1226 u23 23),(R Z5151 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2224 43),(R Z6771 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7771 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4588,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1509,Z5378,Z1509,Z1509⟩,⟨(R u45 Z2338 45),(R Z6978 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3373⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4840 u27 27) u72 72) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5676 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2586 49),(R Z7294 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,Z5020,Z1030,Z1030⟩,⟨Z2052,Z6332,Z2052,Z2052⟩,⟨(R u87 Z2833 87),(R (R Z7597 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4229,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1315,Z5195,Z1315,Z1315⟩,⟨(R u107 Z2241 107),(R Z6822 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7827,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z565,(R (R Z4733 u72 72) u78 78),Z565,Z565⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5591 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R Z2457 u16 16),Z7032,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3434⟩,⟨⟨Z810,(R Z4867 u72 72),Z810,Z810⟩,⟨Z1858,Z5711,Z1858,Z1858⟩,⟨(R u60 Z2639 60),(R (R Z7341 u16 16) u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3665⟩⟩,⟨⟨⟨Z165,(R (R Z3926 u27 27) u91 91),Z165,Z165⟩,⟨(R u22 Z1101 22),(R Z5068 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2068,(R Z6474 u88 88),Z2068,Z2068⟩,⟨(R Z2865 u64 64),(R (R (R Z7655 u30 30) u88 88) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4445,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1354 u94 94),(R (R Z5257 u27 27) u91 91),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2275 107),(R Z6889 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨Z608,(R (R (R (R Z4756 u27 27) u72 72) u78 78) u91 91),Z608,Z608⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5616,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z7167,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z5778,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2679 u124 124),(R Z7395 u16 16),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,(R Z4914 u78 78),Z929,Z929⟩,⟨Z1939,Z5798,Z1939,Z1939⟩,⟨(R u113 Z2712 113),Z7406,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z182,(R Z3998 u72 72),Z182,Z182⟩,⟨(R u22 Z1111 22),(R Z5079 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2075,Z6552,Z2075,Z2075⟩,⟨(R u128 Z2877 128),(R Z7668 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4468,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z6907,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 Z3238 128)⟩,⟨⟨Z614,(R (R Z4761 u72 72) u78 78),Z614,Z614⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5628,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R (R Z4979 u27 27) u91 91),Z990,Z990⟩,⟨Z1986,Z5992,Z1986,Z1986⟩,⟨Z2763,(R (R Z7456 u30 30) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2202,Z6690,Z2202,Z2202⟩,⟨(R u62 Z2965 62),(R (R Z7733 u30 30) u94 94),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z484,(R (R Z4494 u27 27) u91 91),Z484,Z484⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z5353 u27 27) u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2327 109),Z6942,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3321⟩,⟨⟨(R u109 Z664 109),(R Z4794 u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,(R (R Z5662 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z7246,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,(R (R Z4997 u27 27) u91 91),Z1006,Z1006⟩,⟨Z2020,(R (R (R Z6258 u16 16) u30 30) u94 94),Z2020,Z2020⟩,⟨Z2815,(R (R Z7535 u30 30) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4172 u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1290,(R Z5160 u78 78),Z1290,Z1290⟩,⟨(R u107 Z2229 107),(R (R Z6784 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3056 60),(R (R Z7777 u30 30) u94 94),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4620,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1516 u94 94),Z5385,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6999,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3392⟩,⟨⟨Z753,(R (R (R Z4845 u27 27) u72 72) u91 91),Z753,Z753⟩,⟨(R u107 Z1819 107),(R (R Z5686 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R Z7310 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3635⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨(R Z1038 u88 88),Z5028,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2057,(R (R Z6366 u30 30) u94 94),Z2057,Z2057⟩,⟨Z2844,(R (R Z7602 u30 30) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z348 u72 72),Z4284,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1323,Z5237,Z1323,Z1323⟩,⟨(R u43 Z2246 43),(R (R Z6839 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z587 u16 16),(R Z4741 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1607 87),Z5598,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u128 Z2480 128),(R (R Z7073 u30 30) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3454⟩,⟨⟨(R Z826 u78 78),(R Z4875 u72 72),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1867,Z5754,Z1867,Z1867⟩,⟨Z2651,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2651,Z2651⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R (R Z4925 u27 27) u91 91),Z933,Z933⟩,⟨Z1955,Z5818,Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R (R Z4004 u27 27) u72 72) u91 91),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1185 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6577 u30 30) u94 94) u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2916,(R Z7678 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4472 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u60 Z1429 60),Z5271,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2312 45),(R Z6919 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3263⟩,⟨⟨Z618,(R Z4768 u72 72),Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5638,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),Z7217,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z994,Z4983,Z994,Z994⟩,⟨(R Z1990 u104 104),(R (R Z6065 u30 30) u94 94),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2783 u86 86),(R Z7474 u104 104),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z4092,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1215 22),(R Z5138 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2206,(R (R Z6722 u30 30) u94 94),Z2206,Z2206⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7737 u30 30) u94 94),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z495,(R (R Z4509 u27 27) u91 91),Z495,Z495⟩,⟨(R Z1489 u30 30),(R (R Z5357 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2331 45),Z6952,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3326⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4827 u72 72),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1776,(R (R Z5666 u27 27) u91 91),Z1776,Z1776⟩,⟨(R u113 Z2556 113),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3858,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1017,Z5008,Z1017,Z1017⟩,⟨(R Z2043 u104 104),(R Z6286 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u87 Z2820 87),(R Z7553 u104 104),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z309,(R (R Z4206 u27 27) u91 91),Z309,Z309⟩,⟨(R Z1304 u91 91),(R Z5171 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2234 107),Z6796,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7784 u30 30) u94 94) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z533 u27 27),Z4648,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1575,Z5398,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7004 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3399⟩,⟨⟨Z764,(R Z4855 u72 72),Z764,Z764⟩,⟨Z1833,(R (R Z5692 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3653⟩⟩,⟨⟨⟨Z152,Z3880,Z152,Z152⟩,⟨(R Z1068 u23 23),Z5043,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2061,(R Z6456 u88 88),Z2061,Z2061⟩,⟨Z2852,(R Z7641 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z359,(R (R Z4421 u27 27) u91 91),Z359,Z359⟩,⟨Z1337,(R (R Z5248 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R Z3153 u126 126)⟩,⟨⟨Z592,(R Z4745 u72 72),Z592,Z592⟩,⟨Z1614,Z5603,Z1614,Z1614⟩,⟨(R u49 Z2498 49),(R Z7114 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4884 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1886 u104 104),Z5760,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2666,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2666,Z2666⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u27 27),Z4933,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1964,Z5853,Z1964,Z1964⟩,⟨Z2731,Z7434,Z2731,Z2731⟩⟩,⟨⟨(R Z193 u72 72),(R Z4048 u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1189 87),(R Z5119 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2155,(R (R Z6582 u30 30) u94 94),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z7683 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z466,(R (R Z4480 u27 27) u91 91),Z466,Z466⟩,⟨(R Z1434 u27 27),Z5279,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 Z2317 109),(R (R Z6926 u16 16) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u45 Z628 45),(R Z4783 u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1752,Z5649,Z1752,Z1752⟩,⟨(R u49 Z2525 49),(R Z7228 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z4987,Z998,Z998⟩,⟨Z1994,Z6086,Z1994,Z1994⟩,⟨Z2787,(R (R Z7506 u88 88) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u22 Z261 22),(R Z4124 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1219,(R Z5148 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2218 43),(R Z6764 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7764,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z505,Z4536,Z505,Z505⟩,⟨Z1505,Z5373,Z1505,Z1505⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3351⟩,⟨⟨Z724,(R Z4837 u72 72),Z724,Z724⟩,⟨Z1781,(R (R Z5673 u27 27) u91 91),Z1781,Z1781⟩,⟨Z2575,(R Z7279 u104 104),Z2575,Z2575⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,Z5014,Z1024,Z1024⟩,⟨Z2048,Z6312,Z2048,Z2048⟩,⟨(R u87 Z2828 87),Z7586,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z324 u23 23),Z4214,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1309,(R Z5178 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2238 107),(R (R Z6809 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7789 u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4692,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5588 u27 27) u91 91),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7016 u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3424⟩,⟨⟨Z775,(R Z4861 u72 72),Z775,Z775⟩,⟨Z1850,(R (R Z5698 u27 27) u91 91),Z1850,Z1850⟩,⟨Z2628,(R (R (R Z7337 u16 16) u88 88) u104 104),Z2628,Z2628⟩,Z3660⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,⟨(R u22 Z1096 22),(R Z5064 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2065,(R Z6468 u88 88),Z2065,Z2065⟩,⟨(R Z2861 u64 64),(R (R (R Z7652 u30 30) u88 88) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z366,Z4426,Z366,Z366⟩,⟨Z1348,(R (R Z5252 u27 27) u91 91),Z1348,Z1348⟩,⟨(R u107 Z2270 107),Z6878,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨Z603,(R (R Z4751 u72 72) u78 78),Z603,Z603⟩,⟨Z1630,Z5610,Z1630,Z1630⟩,⟨(R u113 Z2508 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4900 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,Z5770,Z1890,Z1890⟩,⟨(R Z2675 u124 124),(R (R Z7383 u16 16) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4942,Z972,Z972⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨(R u62 Z2748 62),Z7448,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4073 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2178,(R (R Z6592 u30 30) u94 94),Z2178,Z2178⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R (R Z7699 u30 30) u94 94) u104 104),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z475,(R (R Z4489 u27 27) u91 91),Z475,Z475⟩,⟨Z1456,Z5342,Z1456,Z1456⟩,⟨(R u109 Z2323 109),Z6933,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨(R u109 Z657 109),(R Z4789 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,(R (R Z5656 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z7236 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R (R Z4993 u27 27) u91 91),Z1002,Z1002⟩,⟨Z2008,(R Z6236 u16 16),Z2008,Z2008⟩,⟨(R Z2809 u23 23),Z7526,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z269,(R Z4156 u78 78),Z269,Z269⟩,⟨Z1254,(R Z5152 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2225 43),(R (R Z6773 u16 16) u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7772 u30 30) u94 94),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4592,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1510,Z5381,Z1510,Z1510⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6982,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3384⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4841 u27 27) u72 72) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z5679 u27 27) u91 91),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2587 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,Z5022,Z1031,Z1031⟩,⟨Z2053,(R Z6353 u88 88),Z2053,Z2053⟩,⟨Z2834,(R (R Z7598 u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z343 87),Z4231,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1316,(R (R Z5196 u27 27) u91 91),Z1316,Z1316⟩,⟨Z2242,(R Z6824 u88 88),Z2242,Z2242⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7835 u104 104),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z568,(R Z4734 u72 72),Z568,Z568⟩,⟨(R u87 Z1600 87),(R (R Z5592 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7049,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3437⟩,⟨⟨Z813,(R Z4868 u72 72),Z813,Z813⟩,⟨Z1859,Z5724,Z1859,Z1859⟩,⟨Z2640,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2640,Z2640⟩,Z3671⟩⟩,⟨⟨⟨Z175,(R Z3976 u72 72),Z175,Z175⟩,⟨(R u22 Z1102 22),(R Z5072 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2069,(R Z6476 u88 88),Z2069,Z2069⟩,⟨(R Z2866 u64 64),(R (R (R Z7656 u30 30) u88 88) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4448,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1355 u94 94),Z5258,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z6892 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3211⟩,⟨⟨Z609,(R (R Z4757 u72 72) u78 78),Z609,Z609⟩,⟨(R u128 Z1658 128),Z5618,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2512 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨(R u22 Z894 22),(R Z4910 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u109 Z1924 109),Z5789,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2680 u124 124),(R Z7399 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z930 u86 86),(R Z4915 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1943,Z5801,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z183,(R (R (R Z4001 u27 27) u72 72) u91 91),Z183,Z183⟩,⟨(R u22 Z1114 22),(R Z5080 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6573 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7669 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4469 u27 27) u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1425,Z5268,Z1425,Z1425⟩,⟨(R u45 Z2309 45),(R (R Z6908 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3239 128)⟩,⟨⟨Z615,(R (R Z4763 u72 72) u78 78),Z615,Z615⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5631,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),Z7200,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z991,Z4980,Z991,Z991⟩,⟨Z1987,(R (R Z5994 u30 30) u94 94),Z1987,Z1987⟩,⟨Z2772,(R (R Z7457 u30 30) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),Z4083,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1212 22),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2203,(R Z6715 u16 16),Z2203,Z2203⟩,⟨Z2982,(R (R Z7734 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z485,(R (R Z4496 u27 27) u91 91),Z485,Z485⟩,⟨(R Z1465 u124 124),(R (R Z5354 u27 27) u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2328 109),Z6943,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3322⟩,⟨⟨(R Z665 u78 78),(R Z4795 u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1773,(R (R Z5663 u27 27) u91 91),Z1773,Z1773⟩,⟨(R u113 Z2553 113),(R (R Z7248 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3596⟩⟩,⟨⟨⟨Z87,Z3832,Z87,Z87⟩,⟨Z1007,(R (R Z4998 u27 27) u91 91),Z1007,Z1007⟩,⟨Z2021,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2021,Z2021⟩,⟨Z2816,(R (R Z7536 u30 30) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4176 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1299,(R Z5164 u78 78),Z1299,Z1299⟩,⟨(R u107 Z2230 107),Z6788,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 Z3061 60),(R (R Z7778 u30 30) u94 94),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4624,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1517 u94 94),Z5386,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7001 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3393⟩,⟨⟨Z755,(R (R (R Z4848 u27 27) u72 72) u91 91),Z755,Z755⟩,⟨(R u107 Z1827 107),(R (R Z5687 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3637⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R Z1040 u88 88),Z5032,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2058,(R Z6401 u88 88),Z2058,Z2058⟩,⟨Z2846,(R (R Z7603 u30 30) u94 94),Z2846,Z2846⟩⟩,⟨⟨Z354,Z4294,Z354,Z354⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨(R u43 Z2247 43),Z6843,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z588 u16 16),(R Z4742 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1608,Z5600,Z1608,Z1608⟩,⟨(R Z2483 u104 104),Z7091,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3455⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4876 u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1879,Z5755,Z1879,Z1879⟩,⟨Z2660,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2660,Z2660⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z934 u86 86),Z4926,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1956,Z5819,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R (R Z7428 u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4012 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1186 87),(R Z5116 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6578 u30 30) u94 94) u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7679 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R (R Z4474 u27 27) u91 91),Z455,Z455⟩,⟨(R u60 Z1431 60),Z5272,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4772 u27 27) u72 72) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5639,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,Z4984,Z995,Z995⟩,⟨(R Z1991 u104 104),(R (R Z6066 u30 30) u94 94),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7502 u88 88),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z244,Z4100,Z244,Z244⟩,⟨(R u22 Z1216 22),(R Z5140 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2213 43),(R Z6732 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7739 u30 30) u94 94),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z499,(R (R Z4510 u27 27) u91 91),Z499,Z499⟩,⟨(R Z1490 u30 30),(R (R Z5358 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6959 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3327⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4828 u72 72),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1777,(R (R Z5667 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u113 Z2557 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,Z5011,Z1018,Z1018⟩,⟨(R Z2044 u104 104),Z6296,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2821,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2821,Z2821⟩⟩,⟨⟨Z315,(R (R Z4207 u27 27) u91 91),Z315,Z315⟩,⟨Z1305,(R Z5172 u78 78),Z1305,Z1305⟩,⟨(R u107 Z2235 107),(R (R Z6797 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7785 u30 30) u94 94) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4656,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1576,Z5403,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7005 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3412⟩,⟨⟨Z772,(R Z4858 u72 72),Z772,Z772⟩,⟨Z1837,(R (R Z5693 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7328 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3654⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨(R u87 Z1082 87),Z5053,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2062,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2062,Z2062⟩,⟨Z2853,(R (R (R Z7643 u30 30) u88 88) u94 94),Z2853,Z2853⟩⟩,⟨⟨Z360,(R (R Z4422 u27 27) u91 91),Z360,Z360⟩,⟨Z1341,(R (R Z5249 u27 27) u91 91),Z1341,Z1341⟩,⟨(R u43 Z2251 43),(R (R Z6851 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u62 Z3163 62)⟩,⟨⟨Z596,(R Z4746 u72 72),Z596,Z596⟩,⟨(R u87 Z1618 87),Z5607,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),(R (R Z7128 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4885 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1887,Z5761,Z1887,Z1887⟩,⟨Z2667,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2667,Z2667⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4936,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1965,Z5856,Z1965,Z1965⟩,⟨Z2734,(R (R Z7435 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R Z4052 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1190 87),(R Z5122 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2175,(R (R Z6584 u30 30) u94 94),Z2175,Z2175⟩,⟨Z2942,(R (R Z7688 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z470,(R (R Z4482 u27 27) u91 91),Z470,Z470⟩,⟨Z1450,Z5302,Z1450,Z1450⟩,⟨(R u109 Z2320 109),(R Z6928 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R u45 Z631 45),(R Z4786 u72 72),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1754,(R (R Z5653 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z4990,Z999,Z999⟩,⟨(R Z1995 u104 104),(R (R Z6134 u30 30) u94 94),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2795,(R Z7507 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z262,(R Z4138 u78 78),Z262,Z262⟩,⟨Z1220,(R Z5149 u78 78),Z1220,Z1220⟩,⟨(R u43 Z2222 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R (R Z7769 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z506 u78 78),Z4556,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1506,Z5374,Z1506,Z1506⟩,⟨(R u45 Z2336 45),(R Z6975 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3353⟩,⟨⟨Z736,(R (R (R Z4838 u27 27) u72 72) u91 91),Z736,Z736⟩,⟨Z1782,(R (R Z5674 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z7288,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z5015,Z1025,Z1025⟩,⟨Z2050,(R (R Z6314 u30 30) u94 94),Z2050,Z2050⟩,⟨Z2830,(R (R Z7588 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z340 87),Z4215,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1310,(R Z5179 u78 78),Z1310,Z1310⟩,⟨(R u107 Z2239 107),(R Z6819 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,(R (R Z7791 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z556 107),Z4696,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5589 u27 27) u91 91),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨Z2435,(R Z7023 u104 104),Z2435,Z2435⟩,Z3432⟩,⟨⟨Z776,(R Z4863 u72 72),Z776,Z776⟩,⟨Z1853,(R (R Z5701 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u60 Z2633 60),(R (R Z7338 u16 16) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3661⟩⟩,⟨⟨⟨Z162,Z3885,Z162,Z162⟩,⟨(R u22 Z1098 22),(R Z5065 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2066,(R (R Z6470 u88 88) u104 104),Z2066,Z2066⟩,⟨(R Z2862 u64 64),(R (R (R Z7653 u30 30) u88 88) u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z369,Z4438,Z369,Z369⟩,⟨Z1349,(R (R Z5253 u27 27) u91 91),Z1349,Z1349⟩,⟨(R u107 Z2272 107),(R Z6885 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z604,(R (R Z4752 u72 72) u78 78),Z604,Z604⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5611,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z7154,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),Z5773,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2676 u124 124),(R (R Z7384 u16 16) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z981 87),Z4944,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1975,(R Z5981 u88 88),Z1975,Z1975⟩,⟨(R u62 (R u22 Z2749 22) 62),Z7451,(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4074 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2197,(R (R Z6594 u30 30) u94 94),Z2197,Z2197⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7701 u30 30) u94 94),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z477,(R (R Z4490 u27 27) u91 91),Z477,Z477⟩,⟨(R (R Z1461 u91 91) u124 124),Z5343,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2324 109),(R Z6934 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨(R u109 Z659 109),(R Z4790 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,(R (R Z5657 u27 27) u91 91),Z1769,Z1769⟩,⟨(R u113 Z2549 113),Z7238,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R (R Z4994 u27 27) u91 91),Z1003,Z1003⟩,⟨Z2012,(R Z6240 u16 16),Z2012,Z2012⟩,⟨(R Z2810 u23 23),Z7527,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4160 u78 78),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1278 u27 27),(R Z5157 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2226 107),(R Z6774 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),(R (R Z7773 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z511 u78 78),Z4596,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1513 u94 94),Z5382,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z6983 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3385⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4842 u27 27) u72 72) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z5681 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R Z7297 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,Z5023,Z1035,Z1035⟩,⟨Z2054,(R Z6354 u88 88),Z2054,Z2054⟩,⟨Z2840,(R (R (R Z7599 u30 30) u94 94) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z344,Z4262,Z344,Z344⟩,⟨Z1317,Z5198,Z1317,Z1317⟩,⟨(R u43 Z2243 43),(R Z6825 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7837 u104 104),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z573,(R Z4735 u72 72),Z573,Z573⟩,⟨Z1601,(R (R Z5593 u27 27) u91 91),Z1601,Z1601⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7056 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3439⟩,⟨⟨Z822,(R Z4869 u72 72),Z822,Z822⟩,⟨Z1861,Z5738,Z1861,Z1861⟩,⟨(R u60 Z2645 60),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3672⟩⟩,⟨⟨⟨Z176,(R (R Z3980 u72 72) u78 78),Z176,Z176⟩,⟨(R u22 Z1105 22),(R Z5075 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2070,(R Z6478 u88 88),Z2070,Z2070⟩,⟨Z2867,(R (R (R Z7657 u30 30) u88 88) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z377 u16 16),Z4450,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1356 u94 94),Z5260,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6895 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3226⟩,⟨⟨Z610,(R (R Z4758 u72 72) u78 78),Z610,Z610⟩,⟨(R u128 Z1661 128),Z5620,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2513 113),(R Z7186 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨Z907,(R Z4911 u78 78),Z907,Z907⟩,⟨(R u109 Z1925 109),Z5791,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),Z7401,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31247 ok31247)
