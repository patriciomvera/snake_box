import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s21897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369580261406) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 116009885696042) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573265) (lf 1071984265401319528) (lf 123709085573265) (lf 123709085573265)) (lf 1144052859925168320)) (node (node (lf 92919001325703) (lf 9371954894725486215220) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635749518) (lf 1004417078864248894) (lf 130854635749518) (lf 130854635749518)) (node (lf 193520556769360) (lf 1044932977064558640) (lf 193520556769360) (lf 193520556769360)) (lf 3522881)) (node (node (lf 114909770817679) (lf 1004417075240370184) (lf 114909770817679) (lf 114909770817679)) (node (lf 139100906021045) (lf 1044938476770623496) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241449) (lf 1062957276816310340) (lf 15638241449) (lf 15638241449)) (lf 94568201715736)) (node (node (lf 12550627467) (lf 14161281072) (lf 12550627467) (lf 12550627467)) (node (lf 128107132035271) (lf 1062930883168108564) (lf 128107132035271) (lf 128107132035271)) (lf 62129454063665) (lf 1080958478770372632))) (node (node (node (lf 1204363) (lf 11544100904) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 14965735472) (lf 128104447385737) (lf 128104447385737)) (node (lf 1990867) (lf 103365099257892) (lf 1990867) (lf 1990867)) (lf 3244301)) (node (node (lf 2885787659) (lf 138552290541646) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 127558315049064) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990851) (lf 104461389774896) (lf 1990851) (lf 1990851)) (lf 3539297)) (node (node (lf 12013723795) (lf 122608164110348) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866527) (lf 87970326413324) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772246187) (lf 8781713156148537688168) (lf 15772246187) (lf 15772246187)) (lf 1080950781652107294)) (node (node (lf 123705863954585) (lf 129757338665068) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634004080183119200394) (lf 801730904363253796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846315699) (lf 864783491727163420))) (node (node (node (lf 11074084997) (lf 8855301938875533361192) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 950373882530496562) (lf 129205167038635) (lf 129205167038635)) (node (lf 1826967) (lf 1044925280483213348) (lf 1826967) (lf 1826967)) (lf 3260709)) (node (node (lf 1207006483456303114) (lf 9298167925027583557696) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 64324987297813) (lf 765699906710355976) (lf 64324987297813) (lf 64324987297813)) (node (lf 15906676901) (lf 855781793520402482) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 117110136283269) (lf 950357387439915022) (lf 117110136283269) (lf 117110136283269)) (node (lf 1614019) (lf 855762002311102478) (lf 1614019) (lf 1614019)) (lf 9298240007368016167084) (lf 900825488254632000)) (node (node (lf 10773348927599102173218) (lf 1004407181514620964) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1062963875027697804) (lf 93469226729514) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16980599019) (lf 12885426204))) (node (node (node (lf 13355786375) (lf 12886310976) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674252) (lf 14966227000) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663131) (lf 103365233541158) (lf 1663131) (lf 1663131)) (lf 3211569)) (node (node (lf 1216014782356905990) (lf 950349690455752712) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1531963) (lf 846767998537875464) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 1062953972912341048) (lf 1908841) (lf 1908841)) (lf 3473791)) (node (node (lf 10330573011789929414664) (lf 122605479002132) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302198343) (lf 738671710534139924) (lf 5302198343) (lf 5302198343)) (lf 17114718443) (lf 900803493189877784)) (node (node (lf 1368103) (lf 122606687027238) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 114359947362360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114816759) (lf 1144019866924613660)))) (node (node (node (node (lf 155655) (lf 11544018974) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 950367284923760682) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724066449) (lf 747687701318516772) (lf 114912724066449) (lf 114912724066449)) (lf 3227907)) (node (node (lf 110510650499205) (lf 139650460008506) (lf 110510650499205) (lf 110510650499205)) (node (lf 167133284016168) (lf 1071972722542493758) (lf 167133284016168) (lf 167133284016168)) (node (lf 876645) (lf 12616925232) (lf 876645) (lf 876645)) (lf 3227973)) (node (node (lf 114909770817673) (lf 1071972718918615048) (lf 114909770817673) (lf 114909770817673)) (node (lf 139100905971885) (lf 855758703776219144) (lf 139100905971885) (lf 139100905971885)) (node (lf 8855486620552901755048) (lf 1071971073140834384) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 92368640737308)) (node (node (lf 157234323775510) (lf 14966587448) (lf 157234323775510) (lf 157234323775510)) (node (lf 128106595131529) (lf 1062952876085444628) (lf 128106595131529) (lf 128106595131529)) (lf 16175194349) (lf 123155503644696))) (node (node (node (lf 1089541) (lf 105564391079976) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 116011630624816) (lf 127554691580040) (lf 127554691580040)) (node (lf 14295908548) (lf 801730897383931940) (lf 14295908548) (lf 14295908548)) (lf 3293455)) (node (node (lf 11476770955) (lf 138553498501216) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376486105234) (lf 130856044626030) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 7047258181) (lf 1062977062656868400) (lf 7047258181) (lf 7047258181)) (lf 3178857)) (node (node (lf 15944596496403) (lf 1004417075508805644) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738356228145) (lf 103363488645132) (lf 35738356228145) (lf 35738356228145)) (lf 13429788193594314408036) (lf 927833891879370792)) (node (node (lf 864779649745617040) (lf 950350791846445092) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 59928820162573) (lf 936838893184614436) (lf 59928820162573) (lf 59928820162573)) (lf 13724904574675183108148) (lf 1080956277062172700))) (node (node (node (lf 13221601413) (lf 7600959370658021179432) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 116010423058482) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568218308758) (lf 1044938478649671716) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211559)) (node (node (lf 112709673787531) (lf 8265069196502723313736) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996881045) (lf 1044923083607834632) (lf 103915996881045) (lf 103915996881045)) (node (lf 7449944167) (lf 8781695112063214223410) (lf 7449944167) (lf 7449944167)) (lf 3506545)) (node (node (lf 954862087049461892) (lf 950363984509779982) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 46734412161093) (lf 801728704534691860) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007367613317292) (lf 918844284810657864)) (node (node (lf 99517413531813) (lf 1044951123033391140) (lf 99517413531813) (lf 99517413531813)) (node (lf 1504262754050629702) (lf 114359947362352) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 17114816699) (lf 14227767324))) (node (node (node (lf 11208417415) (lf 16107536496) (lf 11208417415) (lf 11208417415)) (node (lf 16040419495) (lf 122608701374532) (lf 16040419495) (lf 16040419495)) (node (lf 794701) (lf 1044938478783889446) (lf 794701) (lf 794701)) (lf 3162419)) (node (node (lf 9731956871) (lf 1004396184519131144) (lf 9731956871) (lf 9731956871)) (node (lf 105016045559979) (lf 74770549178376) (lf 105016045559979) (lf 105016045559979)) (node (lf 13282128667113555558440) (lf 1062963868517138488) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 13087604776)) (node (node (lf 84122774184073) (lf 950363984912433172) (lf 84122774184073) (lf 84122774184073)) (node (lf 13893165191) (lf 801722100888240148) (lf 13893165191) (lf 13893165191)) (lf 17114718415) (lf 1008889885857382424)) (node (node (lf 10847144904496058220550) (lf 1004407181648838694) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750412365) (lf 10738368568) (lf 53331750412365) (lf 53331750412365)) (lf 17114718399) (lf 927853678659469340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123155906297886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1044957720505810986) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178546321) (lf 7674593222366639472676) (lf 132505178546321) (lf 132505178546321)) (lf 3350935)) (node (node (lf 110512261177481) (lf 123158187999296) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 1044951125986181200) (lf 1466419) (lf 1466419)) (node (lf 876611) (lf 129749620293680) (lf 876611) (lf 876611)) (lf 3424585)) (node (node (lf 936836693155233932) (lf 116009215295500) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1564735) (lf 8781587002582412951560) (lf 1564735) (lf 1564735)) (node (lf 7449960491) (lf 1071986466303623276) (lf 7449960491) (lf 7449960491)) (lf 112159850332188)) (node (node (lf 88521357582479) (lf 122608298491966) (lf 88521357582479) (lf 88521357582479)) (node (lf 1044945627757707400) (lf 936830094138802196) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175194321) (lf 9371810764144247308312))) (node (node (node (lf 1409392645) (lf 123156577386536) (lf 1409392645) (lf 1409392645)) (node (lf 1342104577679573002) (lf 129756532932656) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 729111) (lf 7674647265562168016932) (lf 729111) (lf 729111)) (lf 3424537)) (node (node (lf 13624270987) (lf 7600977398250670227520) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 630578722407284744) (lf 31339638579221) (lf 31339638579221)) (node (lf 7315693605) (lf 855781789896474674) (lf 7315693605) (lf 7315693605)) (lf 3342697)) (node (node (lf 46732801187861) (lf 122604942688268) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441187619047669808) (lf 936852085981970444) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 139104127639725) (lf 98967590404148)) (node (node (lf 8265006124671624741008) (lf 122606552743972) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912724082829) (lf 103365234393126) (lf 114912724082829) (lf 114912724082829)) (lf 2089207) (lf 131952938975260))) (node (node (node (lf 7231862348606289805445) (lf 8265069178910537269288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 116011227922488) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973286937) (lf 855774096939008036) (lf 5973286937) (lf 5973286937)) (lf 3326247)) (node (node (lf 112711552835717) (lf 8855365009061525962828) (lf 112711552835717) (lf 112711552835717)) (node (lf 103366241058964) (lf 738665108900970504) (lf 103366241058964) (lf 103366241058964)) (node (lf 16577798375) (lf 104466221613112) (lf 16577798375) (lf 16577798375)) (lf 3252619)) (node (node (lf 10268893331) (lf 1071972719321268238) (lf 10268893331) (lf 10268893331)) (node (lf 117111747322053) (lf 882793497827508244) (lf 117111747322053) (lf 117111747322053)) (lf 13503584177088541573198) (lf 1080976070419546188)) (node (node (lf 125906229469349) (lf 1071972720797663268) (lf 125906229469349) (lf 125906229469349)) (node (lf 131405666967695) (lf 10738368560) (lf 131405666967695) (lf 131405666967695)) (lf 16980599021) (lf 17046683676))) (node (node (node (lf 40134926082057) (lf 954875282731991116) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819161231) (lf 127558315638888) (lf 12819161231) (lf 12819161231)) (node (lf 696349) (lf 801734195918815274) (lf 696349) (lf 696349)) (lf 3178809)) (node (node (lf 10671480971) (lf 116007603994632) (lf 10671480971) (lf 10671480971)) (node (lf 7010609527555859234970) (lf 7674647250169005228040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 132506789404873) (lf 127551134302264) (lf 132506789404873) (lf 132506789404873)) (lf 15033172003)) (node (node (lf 87971199107220) (lf 1062965520469164052) (lf 87971199107220) (lf 87971199107220)) (node (lf 40136939708425) (lf 1071938082557001748) (lf 40136939708425) (lf 40136939708425)) (lf 62129856946257) (lf 7084261376612771282968)) (node (node (lf 1384489) (lf 1044951123167608870) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 130854501482606) (lf 62128917192783) (lf 62128917192783)) (lf 2089185) (lf 1008919572671741980)))) (node (node (node (node (lf 1597573) (lf 7527136360068471586846) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 122606955954218) (lf 57728185999369) (lf 57728185999369)) (node (lf 8855446076609906933904) (lf 765702100364902436) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3227913)) (node (node (lf 7379454317793767399558) (lf 123158993305676) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11289920812058490978322) (lf 1062977069569114216) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990885) (lf 114361826410544) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 3422724115) (lf 950352989259120652) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705567) (lf 666609714423037964) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906726059) (lf 1062953973449588798) (lf 15906726059) (lf 15906726059)) (lf 139647641436188)) (node (node (lf 8191210140627843104910) (lf 122609506451536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15772262603) (lf 1062930883705405460) (lf 15772262603) (lf 15772262603)) (lf 16175145169) (lf 918821190502694940))) (node (node (node (lf 4630683653) (lf 9371783751342576058408) (lf 4630683653) (lf 4630683653)) (node (lf 12550774955) (lf 116010422566962) (lf 12550774955) (lf 12550774955)) (node (lf 2023635) (lf 801730901410463780) (lf 2023635) (lf 2023635)) (lf 3522847)) (node (node (lf 1155085) (lf 8265069192104676802624) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 7674512142180183867400) (lf 64324987412501) (lf 64324987412501)) (node (lf 15906709733) (lf 936852088532107314) (lf 15906709733) (lf 15906709733)) (lf 3309933)) (node (node (lf 117110136283283) (lf 950349690858405902) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575585) (lf 801718806782558222) (lf 12953575585) (lf 12953575585)) (lf 139104127590573) (lf 12886081600)) (node (node (lf 352291) (lf 122606552809508) (lf 352291) (lf 352291)) (node (lf 130306155323533) (lf 1071947981517602854) (lf 130306155323533) (lf 130306155323533)) (lf 2023657) (lf 918833285130780700))) (node (node (node (lf 2617368583) (lf 954862088592457780) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884109) (lf 127557509644344) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728715) (lf 936839987327270950) (lf 1728715) (lf 1728715)) (lf 3260715)) (node (node (lf 918828891648401540) (lf 9371954912317672259668) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737953443865) (lf 7674584199774221926408) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911015) (lf 130854501072952) (lf 16040911015) (lf 16040911015)) (lf 3416479)) (node (node (lf 10671546503) (lf 1004392886789505044) (lf 10671546503) (lf 10671546503)) (node (lf 7822338331541218279556) (lf 6567779561946705330196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175194343) (lf 711652306021744664)) (node (node (lf 1026919682631073957) (lf 950352991003951142) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 131405532684431) (lf 97867273240626) (lf 131405532684431) (lf 131405532684431)) (lf 2089087) (lf 927847081589604380))) (node (node (node (lf 9740205152083657170948) (lf 105565196386356) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 104465014505614) (lf 130856850522222) (lf 104465014505614) (lf 104465014505614)) (node (lf 1843423) (lf 1044938479052324906) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 88520417992845) (lf 950363984107126792) (lf 88520417992845) (lf 88520417992845)) (node (lf 9224218816401005428890) (lf 1044909887320424456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16175145189) (lf 1044939579771912254) (lf 16175145189) (lf 16175145189)) (lf 1008922877850550356)) (node (node (lf 10671579283) (lf 122606553661476) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874249) (lf 801722105317441556) (lf 57729796874249) (lf 57729796874249)) (lf 62129856716849) (lf 810742501127651352)) (node (node (lf 57727112241189) (lf 116009617752102) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192777) (lf 1062953976402378814) (lf 62128917192777) (lf 62128917192777)) (lf 2072769) (lf 1144030862041055260))))) (node (node (node (node (node (lf 90117) (lf 6862945487022662680606) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 116011094589482) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 127554087190632) (lf 132505178595473) (lf 132505178595473)) (lf 3162371)) (node (node (lf 110511187370119) (lf 105565599039546) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446953) (lf 1044957721847988286) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101206689) (lf 1062947375842476080) (lf 15101206689) (lf 15101206689)) (lf 3547567)) (node (node (lf 88520417976457) (lf 1044951121154342920) (lf 88520417976457) (lf 88520417976457)) (node (lf 139100906021037) (lf 1062952875280138248) (lf 139100906021037) (lf 139100906021037)) (node (lf 16175145161) (lf 1071964476071067716) (lf 16175145161) (lf 16175145161)) (lf 10201727000)) (node (node (lf 837756402512576650) (lf 14966587440) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128106595147913) (lf 1071938082557067284) (lf 128106595147913) (lf 128106595147913)) (lf 13577312605488510992464) (lf 7822230218754297856024))) (node (node (node (lf 1597579) (lf 954857690277511208) (lf 1597579) (lf 1597579)) (node (lf 92919873962120) (lf 14161510448) (lf 92919873962120) (lf 92919873962120)) (node (lf 1728659) (lf 936838887815643172) (lf 1728659) (lf 1728659)) (lf 3293453)) (node (node (lf 2885804043) (lf 123159530176596) (lf 2885804043) (lf 2885804043)) (node (lf 102266662445202) (lf 1071986467847127148) (lf 102266662445202) (lf 102266662445202)) (node (lf 1089999768121016514) (lf 1044949469739221040) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3162467)) (node (node (lf 12013756563) (lf 950363984375562252) (lf 12013756563) (lf 12013756563)) (node (lf 17114325151) (lf 6567779557548658819084) (lf 17114325151) (lf 17114325151)) (lf 9224444023324234301610) (lf 11275468840)) (node (node (lf 106113677910161) (lf 130856850292846) (lf 106113677910161) (lf 106113677910161)) (node (lf 1679437) (lf 90170691354660) (lf 1679437) (lf 1679437)) (lf 1126035163082014898) (lf 918826688060915740))) (node (node (node (lf 13221568645) (lf 9298023796645367906344) (lf 13221568645) (lf 13221568645)) (node (lf 12550758539) (lf 1044951123972915250) (lf 12550758539) (lf 12550758539)) (node (lf 2023623) (lf 1062939679261130788) (lf 2023623) (lf 2023623)) (lf 3309861)) (node (node (lf 9887797112474035109892) (lf 7600977402648716738632) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915996995749) (lf 103364831543304) (lf 103915996995749) (lf 103915996995749)) (node (lf 15369543845) (lf 882803391284674610) (lf 15369543845) (lf 15369543845)) (lf 3342703)) (node (node (lf 810731505810817156) (lf 116008006647822) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630403) (lf 738678309751390228) (lf 1630403) (lf 1630403)) (lf 8855504637150434525356) (lf 1008911879311720512)) (node (node (lf 10773348921001831055364) (lf 950367284521107492) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1062962225558880396) (lf 10737877040) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980598971) (lf 13422362652))) (node (node (node (lf 10134610055) (lf 13691617356) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 116011228954686) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 2056347) (lf 936839987327336486) (lf 2056347) (lf 2056347)) (lf 3244337)) (node (node (lf 87420906365067) (lf 1004392885984198664) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638576115755) (lf 7674593206973476683784) (lf 34638576115755) (lf 34638576115755)) (node (lf 62129453998121) (lf 104461389774904) (lf 62129453998121) (lf 62129453998121)) (lf 3506559)) (node (node (lf 10330573028832560988180) (lf 950357387842568212) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 13893181639) (lf 6567806583544469602324) (lf 13893181639) (lf 13893181639)) (lf 16040943823) (lf 918817891967795224)) (node (node (lf 1324080283297005574) (lf 116011094556710) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8781650092016033906830) (lf 127554087092280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114816751) (lf 927851479636181020)))) (node (node (node (node (lf 155659) (lf 918828892587393054) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 950373881993625642) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085556881) (lf 6567788577942053109796) (lf 123709085556881) (lf 123709085556881)) (lf 3252619)) (node (node (lf 92919001325701) (lf 109964048269376) (lf 92919001325701) (lf 92919001325701)) (node (lf 167133284139057) (lf 122608298131518) (lf 167133284139057) (lf 167133284139057)) (node (lf 876647) (lf 104457765847088) (lf 876647) (lf 876647)) (lf 3260741)) (node (node (lf 720655664502898824) (lf 116007604486152) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1135012671898730676) (lf 7674728314962298044424) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1925227) (lf 114361826705488) (lf 1925227) (lf 1925227)) (lf 1179676)) (node (node (lf 88521357615255) (lf 14161510560) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107132035209) (lf 103364026073108) (lf 128107132035209) (lf 128107132035209)) (lf 132507192107217) (lf 138548666662936))) (node (node (node (lf 872488965) (lf 112161460944936) (lf 872488965) (lf 872488965)) (node (lf 127554691563656) (lf 122608700391472) (lf 127554691563656) (lf 127554691563656)) (node (lf 14295908500) (lf 846774597486788644) (lf 14295908500) (lf 14295908500)) (lf 3178773)) (node (node (lf 13624254603) (lf 139653010145376) (lf 13624254603) (lf 13624254603)) (node (lf 133053390676114) (lf 5460866824533992112136) (lf 133053390676114) (lf 133053390676114)) (node (lf 7047258149) (lf 1071984262045827120) (lf 7047258149) (lf 7047258149)) (lf 3211625)) (node (node (lf 29139004497941) (lf 1044957718492545036) (lf 29139004497941) (lf 29139004497941)) (node (lf 1441187619047669808) (lf 801717703244398604) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 13429734148749317144652) (lf 1008898685172187176)) (node (node (lf 1008894837821472912) (lf 1004393987374891044) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928551661581) (lf 1044925284241702948) (lf 59928551661581) (lf 59928551661581)) (lf 13724936101521842143284) (lf 1134999473395925020))) (node (node (node (lf 11074183301) (lf 8265042157312772997160) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 122607492825138) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973385241) (lf 1062952877159186468) (lf 5973385241) (lf 5973385241)) (lf 3227943)) (node (node (lf 112711552835723) (lf 8855365006862502707272) (lf 112711552835723) (lf 112711552835723)) (node (lf 103366241173668) (lf 1062937482117349384) (lf 103366241173668) (lf 103366241173668)) (node (lf 7047274535) (lf 8781713126461723738162) (lf 7047274535) (lf 7047274535)) (lf 3178869)) (node (node (lf 954862087250813060) (lf 1004417075643023374) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97926681079912863791333380) (lf 87970862792724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 1080973871396290632)) (node (node (lf 95119098552453) (lf 1044957720103157796) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912858300615) (lf 127554087092272) (lf 114912858300615) (lf 114912858300615)) (lf 16846315707) (lf 15033171996))) (node (node (node (lf 13356032135) (lf 16912842876) (lf 13356032135) (lf 13356032135)) (node (lf 12819193999) (lf 116012436914256) (lf 12819193999) (lf 12819193999)) (node (lf 1024097) (lf 1062952877293404198) (lf 1024097) (lf 1024097)) (lf 3195187)) (node (node (lf 10671497359) (lf 116007603929096) (lf 10671497359) (lf 10671497359)) (node (lf 103916399648939) (lf 103363220209672) (lf 103916399648939) (lf 103916399648939)) (node (lf 13282160193960348811304) (lf 114356994572344) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 918841537642201128)) (node (node (lf 88520954929289) (lf 950367283447365652) (lf 88520954929289) (lf 88520954929289)) (node (lf 15503777927) (lf 81367618945044) (lf 15503777927) (lf 15503777927)) (lf 9372026984762366017742) (lf 1080947480969052184)) (node (node (lf 11342766215) (lf 950367284655325222) (lf 11342766215) (lf 11342766215)) (node (lf 62127843434573) (lf 104466222415934) (lf 62127843434573) (lf 62127843434573)) (lf 9408965512754617893054) (lf 954875276826345500)))) (node (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 1062965521945559082) (lf 31339370061833) (lf 31339370061833)) (node (lf 8855446076609906966728) (lf 8560036937906308562980) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3514795)) (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (node (lf 32439150206995) (lf 1062965524495695952) (lf 32439150206995) (lf 32439150206995)) (node (lf 106994141370981130044981282) (lf 130849266139184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055)) (node (node (lf 936836693155233928) (lf 122606285062156) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738356244511) (lf 936823497069035528) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040960235) (lf 129754989494380) (lf 16040960235) (lf 16040960235)) (lf 113259361976348)) (node (node (lf 105014166282383) (lf 116011631378500) (lf 105014166282383) (lf 105014166282383)) (node (lf 1044949476249747592) (lf 8707908119275567382548) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16175177961) (lf 7822338305145354944536))) (node (node (node (lf 2483134469) (lf 138549740404776) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966965346338) (lf 129757338239024) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 974919) (lf 8560090981101837107236) (lf 974919) (lf 974919)) (lf 3375389)) (node (node (lf 11476885643) (lf 7822338327135587500096) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 7674485120582419595272) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852564549) (lf 882803388063350834) (lf 7852564549) (lf 7852564549)) (lf 3178861)) (node (node (lf 83418980840614172431630340) (lf 950340894765252622) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175926222979120) (lf 1044938477039058956) (lf 175926222979120) (lf 175926222979120)) (lf 130307900154029) (lf 1409168)) (node (node (lf 1008911880453030032) (lf 950357388916310052) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 130305886871749) (lf 936839992696242214) (lf 130305886871749) (lf 130305886871749)) (lf 2023655) (lf 12080021532))) (node (node (node (lf 1105927) (lf 12081004596) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 122608297689144) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827019) (lf 936838890231824420) (lf 1827019) (lf 1827019)) (lf 3162411)) (node (node (lf 774698310208405636) (lf 8855446073854818779212) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737953542185) (lf 6567779555349635563528) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638257863) (lf 114361826410552) (lf 15638257863) (lf 15638257863)) (lf 3449251)) (node (node (lf 10671562903) (lf 1071979316391034894) (lf 10671562903) (lf 10671562903)) (node (lf 125908377247941) (lf 1044923084413141012) (lf 125908377247941) (lf 125908377247941)) (lf 13503584177088541540430) (lf 1008919575893114958)) (node (node (lf 99517413499013) (lf 1071979317867429924) (lf 99517413499013) (lf 99517413499013)) (node (lf 131405532717255) (lf 97867272749106) (lf 131405532717255) (lf 131405532717255)) (lf 16980598973) (lf 1008908577555300380))) (node (node (node (lf 9740061028098481635332) (lf 1080976072298594380) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040583335) (lf 129756533588076) (lf 16040583335) (lf 16040583335)) (node (lf 1024077) (lf 801734199945347114) (lf 1024077) (lf 1024077)) (lf 3277113)) (node (node (lf 10671480967) (lf 122604673761288) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150620029098) (lf 801715508247674888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 132506789404841) (lf 1071986461069115448) (lf 132506789404841) (lf 132506789404841)) (lf 15033172035)) (node (node (lf 84122707067016) (lf 1071972719723921428) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729796874309) (lf 81371645476884) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946225) (lf 6641584554839210524696)) (node (node (lf 26940786663461) (lf 1044957720237375526) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 12617777268) (lf 53331750395977) (lf 53331750395977)) (lf 2089153) (lf 1135020364117164060)))) (node (node (node (node (lf 1138823) (lf 8265006123018195828766) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 116010422517808) (lf 92919941079177) (lf 92919941079177)) (node (lf 8855446076609772716176) (lf 765702104391434276) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3293449)) (node (node (lf 7379454317793767399556) (lf 138552156323916) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92487031319405306755432466) (lf 1062977070374420584) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925351) (lf 127555966140464) (lf 1925351) (lf 1925351)) (lf 3375457)) (node (node (lf 10134659219) (lf 122604942131212) (lf 10134659219) (lf 10134659219)) (node (lf 12953575611) (lf 666609718449569804) (lf 12953575611) (lf 12953575611)) (node (lf 16846282987) (lf 8707908152260916215888) (lf 16846282987) (lf 16846282987)) (lf 10604380190)) (node (node (lf 8191210140627843072142) (lf 127557510103144) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758980235) (lf 747687708834709540) (lf 13758980235) (lf 13758980235)) (lf 1085498367919587536) (lf 1008893184392282140))) (node (node (node (lf 4630814725) (lf 7379562412976084877352) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 122607492333618) (lf 11611234443) (lf 11611234443)) (node (lf 1728663) (lf 103365099323428) (lf 1728663) (lf 1728663)) (lf 3178789)) (node (node (lf 1206980094170578948) (lf 8855365002464456196160) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339638464533) (lf 666607519426314248) (lf 31339638464533) (lf 31339638464533)) (node (lf 15638241477) (lf 103366039339058) (lf 15638241477) (lf 15638241477)) (lf 3342701)) (node (node (lf 99516071190661) (lf 1004392886386851854) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559201) (lf 103363622928398) (lf 12953559201) (lf 12953559201)) (lf 130307497500845) (lf 14228258900)) (node (node (lf 417827) (lf 116011094540324) (lf 417827) (lf 417827)) (node (lf 130305886822541) (lf 93469226237994) (lf 130305886822541) (lf 130305886822541)) (lf 2015464) (lf 927840484519739420))) (node (node (node (lf 9597689991) (lf 1008905284121002036) (lf 9597689991) (lf 9597689991)) (node (lf 846771849111306380) (lf 129756532932664) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2056403) (lf 1044926379994775590) (lf 2056403) (lf 2056403)) (lf 3309867)) (node (node (lf 43432789794823) (lf 950340894362599432) (lf 43432789794823) (lf 43432789794823)) (node (lf 1405158271937314856) (lf 8560027915313891016712) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 16577781927) (lf 12617416760) (lf 16577781927) (lf 16577781927)) (lf 3359103)) (node (node (lf 711652314142883974) (lf 950350790772703252) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8412634141899923931268) (lf 738671706507608084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114734831) (lf 756688302966538264)) (node (node (lf 1026915284316102788) (lf 122606686961702) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8781650092566125297862) (lf 12617777208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 210015244697710) (lf 954868679756480540))) (node (node (node (lf 84122371432583) (lf 123157382692916) (lf 84122371432583) (lf 84122371432583)) (node (lf 130854635782310) (lf 14161510516) (lf 130854635782310) (lf 130854635782310)) (node (lf 1827023) (lf 1062952877561839658) (lf 1827023) (lf 1827023)) (lf 3375425)) (node (node (lf 114908697059469) (lf 1004407179635572744) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227823600260169882) (lf 74774575775752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789388489) (lf 1062953978281427006) (lf 132506789388489) (lf 132506789388489)) (lf 1144030866671910996)) (node (node (lf 10671579275) (lf 116009618112550) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877768) (lf 103364025581588) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129722695761) (lf 11543969816)) (node (node (lf 31339370061863) (lf 116009885630506) (lf 31339370061863) (lf 31339370061863)) (node (lf 123709085573325) (lf 104464343007294) (lf 123709085573325) (lf 123709085573325)) (lf 1974497) (lf 1080987063388209180))))) (node (node (node (node (node (lf 155653) (lf 7084306415907579953182) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 122608164356138) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085556937) (lf 1071986464424575084) (lf 123709085556937) (lf 123709085556937)) (lf 3187075)) (node (node (lf 84122371432581) (lf 123157785346106) (lf 84122371432581) (lf 84122371432581)) (node (lf 167130062790696) (lf 1062965523287736382) (lf 167130062790696) (lf 167130062790696)) (node (lf 123709957996704) (lf 1071954575231434800) (lf 123709957996704) (lf 123709957996704)) (lf 3178821)) (node (node (lf 114908697043081) (lf 1062965519663857672) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115557138605) (lf 1071960074534895624) (lf 106115557138605) (lf 106115557138605)) (node (lf 16175145129) (lf 1044949475376562256) (lf 16175145129) (lf 16175145129)) (lf 864774701003046936)) (node (node (lf 156132597465100) (lf 116010423418930) (lf 156132597465100) (lf 156132597465100)) (node (lf 128107132035269) (lf 81371645542420) (lf 128107132035269) (lf 128107132035269)) (lf 13577312605488242360368) (lf 105563317338136))) (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (node (lf 127554691580068) (lf 14966816816) (lf 127554691580068) (lf 127554691580068)) (node (lf 1744981) (lf 1044925280483147812) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 9597722763) (lf 138552693194836) (lf 9597722763) (lf 9597722763)) (node (lf 133053390684339) (lf 129756532998252) (lf 133053390684339) (lf 133053390684339)) (node (lf 7315726437) (lf 1062963868517138480) (lf 7315726437) (lf 7315726437)) (lf 3228003)) (node (node (lf 7748434236364146507923) (lf 1004407179904008204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287689374) (lf 738667312487628812) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1941613) (lf 864783497096069160)) (node (node (lf 123705863954577) (lf 14161281140) (lf 123705863954577) (lf 123705863954577)) (node (lf 59928820162629) (lf 103365100175396) (lf 59928820162629) (lf 59928820162629)) (lf 68727329300533) (lf 954855485616750620))) (node (node (node (lf 10000375941) (lf 9371810772940340330536) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578930204810) (lf 1062965522482430002) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1630359) (lf 1071946878650089508) (lf 1630359) (lf 1630359)) (lf 3326245)) (node (node (lf 1207006483456303108) (lf 8265060189303468556360) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 103915996995733) (lf 882793497022201864) (lf 103915996995733) (lf 103915996995733)) (node (lf 1062977070777794724) (lf 936846586813218866) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3441009)) (node (node (lf 954846693886673028) (lf 116011094360078) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663171) (lf 765699907515662356) (lf 1663171) (lf 1663171)) (lf 9298240007368015970476) (lf 1080969473349779520)) (node (node (lf 88255274414891845003001860) (lf 950373881590972452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062963875027648652) (lf 12617777200) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114816755) (lf 13690830876))) (node (node (node (lf 11208351879) (lf 14228488276) (lf 11208351879) (lf 11208351879)) (node (lf 12819194023) (lf 122608298721342) (lf 12819194023) (lf 12819194023)) (node (lf 1126021966727823514) (lf 1044926379994841126) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3309873)) (node (node (lf 9731956875) (lf 950350789967396872) (lf 9731956875) (lf 9731956875)) (node (lf 172627486793778) (lf 8560036922513145774088) (lf 172627486793778) (lf 172627486793778)) (node (lf 13282160193960349040680) (lf 107759924707384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3539327)) (node (node (lf 10330573028832560988168) (lf 116008409301012) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15503794375) (lf 765693304271880212) (lf 15503794375) (lf 15503794375)) (lf 140203773452495) (lf 927825091356753944)) (node (node (lf 1324114368224616482) (lf 122608164323366) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1712209) (lf 129753110380600) (lf 1712209) (lf 1712209)) (lf 17114783983) (lf 1008916274136809500)))) (node (node (node (node (lf 548875) (lf 102265185058846) (lf 548875) (lf 548875)) (node (lf 31338833158153) (lf 1004417077522071594) (lf 31338833158153) (lf 31338833158153)) (node (lf 132505178579089) (lf 747687701855387684) (lf 132505178579089) (lf 132505178579089)) (lf 3285391)) (node (node (lf 92919001391241) (lf 112163071557696) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369155863667154984) (lf 1044951125180874820) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 942183) (lf 114354578456624) (lf 942183) (lf 942183)) (lf 3293509)) (node (node (lf 7674566190327676371080) (lf 122604674252808) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1135012671898730668) (lf 8560226073697495678984) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7449976939) (lf 1062977068025610344) (lf 7449976939) (lf 7449976939)) (lf 105562780467228)) (node (node (lf 88521357615247) (lf 14966816928) (lf 88521357615247) (lf 88521357615247)) (node (lf 1044949476249747652) (lf 8560145015501272629268) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16175194345) (lf 7527136356769936703512))) (node (node (node (lf 2483101701) (lf 113260972589096) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 122609505796144) (lf 1400875) (lf 1400875)) (node (lf 117112082825364) (lf 7010564478907416199204) (lf 117112082825364) (lf 117112082825364)) (lf 3277077)) (node (node (lf 10403045515) (lf 138554572243056) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 630578718380752904) (lf 1482805) (lf 1482805)) (node (lf 7852630117) (lf 1071986461069115440) (lf 7852630117) (lf 7852630117)) (lf 3228009)) (node (node (lf 46731190542357) (lf 1062972117002059788) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926223028280) (lf 801717707270930444) (lf 175926223028280) (lf 175926223028280)) (lf 13429788191944845590604) (lf 1080956279210246184)) (node (node (lf 1008911880453079192) (lf 950352990869733412) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114912724082885) (lf 1062939682751217700) (lf 114912724082885) (lf 114912724082885)) (lf 2023543) (lf 1409052))) (node (node (node (lf 13221666949) (lf 9371846801737359360040) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 14161510456) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510288969) (lf 103365099814948) (lf 6510288969) (lf 6510288969)) (lf 3260711)) (node (node (lf 95117487743109) (lf 8855446071655795523656) (lf 95117487743109) (lf 95117487743109)) (node (lf 103366241173652) (lf 87970057977864) (lf 103366241173652) (lf 103366241173652)) (node (lf 7449927719) (lf 1062947376379822130) (lf 7449927719) (lf 7449927719)) (lf 3228021)) (node (node (lf 1237015) (lf 1044957718626762766) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 103364831641620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826572574799) (lf 927853683088670796)) (node (node (lf 125905692598437) (lf 1062965521542905892) (lf 125905692598437) (lf 125905692598437)) (node (lf 131405666967755) (lf 129753110380592) (lf 131405666967755) (lf 131405666967755)) (lf 16846250171) (lf 16107044892))) (node (node (node (lf 7305658333200028598407) (lf 17047060606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583339) (lf 122609506680912) (lf 16040583339) (lf 16040583339)) (node (lf 794653) (lf 93462246850602) (lf 794653) (lf 794653)) (lf 3227955)) (node (node (lf 113810124972175) (lf 122604673695752) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916399648923) (lf 936823494652854280) (lf 103916399648923) (lf 103916399648923)) (node (lf 13282160193960214593576) (lf 1062977062656868408) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 1597612)) (node (node (lf 88520954912905) (lf 1044951121959649300) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486430125394151096454) (lf 1044916484390125588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974385) (lf 1134990677302804504)) (node (node (lf 15503532199) (lf 950373881725190182) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412361) (lf 127555966599272) (lf 53331750412361) (lf 53331750412361)) (lf 2089213) (lf 1135019264605519900)))) (node (node (node (node (lf 1138821) (lf 139648580960286) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 1071972721200316458) (lf 57728186064937) (lf 57728186064937)) (node (lf 8265082710607389065360) (lf 747687705881919524) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3178761)) (node (node (lf 7379454313395251101828) (lf 139650862661696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11289668610479358230546) (lf 1062972121565462608) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1892581) (lf 7785087024) (lf 1892581) (lf 1892581)) (lf 3457359)) (node (node (lf 936836693155217544) (lf 1004392886252634124) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 69823350956091) (lf 720657313635139596) (lf 69823350956091) (lf 69823350956091)) (node (lf 16846266603) (lf 8781587032269226901566) (lf 16846266603) (lf 16846266603)) (lf 123154966773788)) (node (node (lf 8191075032088930599054) (lf 122608701145156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1044949476249731208) (lf 8781695095570539806740) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507057856721) (lf 756691601501437980))) (node (node (node (lf 4630618117) (lf 139649252048936) (lf 4630618117) (lf 4630618117)) (node (lf 1342130965958639626) (lf 130856849883184) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 974871) (lf 8707664933691781955620) (lf 974871) (lf 974871)) (lf 3359007)) (node (node (lf 13624500363) (lf 8265060184905422045248) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 6567707497755597504520) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852564517) (lf 1062947375842525234) (lf 7852564517) (lf 7852564517)) (lf 3195245)) (node (node (lf 99516071190675) (lf 116009215311886) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115691421857) (lf 1062952875548573708) (lf 106115691421857) (lf 106115691421857)) (lf 132507057823917) (lf 112161729937484)) (node (node (lf 303139) (lf 1004400584444756004) (lf 303139) (lf 303139)) (node (lf 130306155323589) (lf 1044926383753330726) (lf 130306155323589) (lf 130306155323589)) (lf 17114783987) (lf 864790088797028380))) (node (node (node (lf 1006706695) (lf 864790096044884020) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 116011630624824) (lf 130304812884133) (lf 130304812884133)) (node (lf 2056415) (lf 91263223595046) (lf 2056415) (lf 2056415)) (lf 3195179)) (node (node (lf 918813498284261508) (lf 9298167931624653324364) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737953542169) (lf 738665109437841416) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638257831) (lf 127555966140472) (lf 15638257831) (lf 15638257831)) (lf 3187075)) (node (node (lf 10268893319) (lf 116009215361044) (lf 10268893319) (lf 10268893319)) (node (lf 117111747289221) (lf 1062937482922655764) (lf 117111747289221) (lf 117111747289221)) (lf 132507192090831) (lf 1080977169931173966)) (node (node (lf 125906229502117) (lf 116009483534372) (lf 125906229502117) (lf 125906229502117)) (node (lf 113813078204559) (lf 103366039699506) (lf 113813078204559) (lf 113813078204559)) (lf 16980484285) (lf 1135009369000722460))) (node (node (node (lf 9740205152082650513412) (lf 1144026467081896012) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040386703) (lf 129757338894444) (lf 16040386703) (lf 16040386703)) (node (lf 630813) (lf 93466273447978) (lf 630813) (lf 630813)) (lf 3391803)) (node (node (lf 7600770206283894702214) (lf 116011094310920) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227824150620029082) (lf 103363220275208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257865) (lf 129750157590584) (lf 15638257865) (lf 15638257865)) (lf 15033983072)) (node (node (lf 87971199107208) (lf 116008409792532) (lf 87971199107208) (lf 87971199107208)) (node (lf 44535120437257) (lf 801722101290909716) (lf 44535120437257) (lf 44535120437257)) (lf 62129856913489) (lf 92369177608216)) (node (node (lf 31338833174565) (lf 1062965521677123622) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843418185) (lf 936853186835775550) (lf 62127843418185) (lf 62127843418185)) (lf 2072817) (lf 1008922871206674460)))) (node (node (node (node (lf 1204359) (lf 8265060166213724373022) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 122607492284464) (lf 128104447402149) (lf 128104447402149)) (node (lf 1745107) (lf 801730896981262372) (lf 1745107) (lf 1745107)) (lf 3178765)) (node (node (lf 1138699) (lf 139651667968076) (lf 1138699) (lf 1138699)) (node (lf 102816485367955) (lf 1071984268823871592) (lf 102816485367955) (lf 102816485367955)) (node (lf 1990887) (lf 129754989428784) (lf 1990887) (lf 1990887)) (lf 3490145)) (node (node (lf 10403094675) (lf 116007872430092) (lf 10403094675) (lf 10403094675)) (node (lf 12819325087) (lf 87970325921804) (lf 12819325087) (lf 12819325087)) (node (lf 16040943819) (lf 8781695128555888640080) (lf 16040943819) (lf 16040943819)) (lf 900806796556959774)) (node (node (lf 8191210140077751713934) (lf 127558315409512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772278987) (lf 765702107344224292) (lf 15772278987) (lf 15772278987)) (lf 1990771) (lf 1134993975837704220))) (node (node (node (lf 9463472261) (lf 7527136365566029725736) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 116011094655026) (lf 15772000427) (lf 15772000427)) (node (lf 1827015) (lf 855774093315080228) (lf 1827015) (lf 1827015)) (lf 3195173)) (node (node (lf 9887797112474035109892) (lf 8265096213702441074752) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864357) (lf 738678308946083848) (lf 64325255864357) (lf 64325255864357)) (node (lf 15638241445) (lf 8560145031993947045938) (lf 15638241445) (lf 15638241445)) (lf 3162479)) (node (node (lf 117108257235077) (lf 950352989393338382) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115624304800) (lf 1044938477173276686) (lf 106115624304800) (lf 106115624304800)) (lf 139104127393965) (lf 15033565280)) (node (node (lf 1351717) (lf 122608164306980) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697860) (lf 103365502828586) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17114833147) (lf 1144013269854748700))) (node (node (node (lf 10134560903) (lf 1080962878159061044) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 130856044576824) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728667) (lf 801731996895559718) (lf 1728667) (lf 1728667)) (lf 3326251)) (node (node (lf 1215988393071165446) (lf 1004384089891045384) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1405158271937216536) (lf 747672308155727880) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 15503777959) (lf 936853181466918968) (lf 15503777959) (lf 15503777959)) (lf 3383707)) (node (node (lf 1253401) (lf 950352989795991572) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 846766899831537684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175194319) (lf 10200776728)) (node (node (lf 1026919682362613892) (lf 950357389050527782) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8191291231262545068174) (lf 104464342564920) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 210015244697662) (lf 1008911876090232860))) (node (node (node (lf 92918464454791) (lf 138550545711156) (lf 92918464454791) (lf 92918464454791)) (node (lf 130853293572238) (lf 1004410481794383934) (lf 130853293572238) (lf 130853293572238)) (node (lf 2089183) (lf 97860293378096) (lf 2089183) (lf 2089183)) (lf 3440961)) (node (node (lf 88520417992841) (lf 950367282642059272) (lf 88520417992841) (lf 88520417992841)) (node (lf 106115557187765) (lf 882808890184990728) (lf 106115557187765) (lf 106115557187765)) (node (lf 132506789388457) (lf 936856487249707076) (lf 132506789388457) (lf 132506789388457)) (lf 83572547616792)) (node (node (lf 12550660251) (lf 122606687879206) (lf 12550660251) (lf 12550660251)) (node (lf 128106595147973) (lf 882786895388934164) (lf 128106595147973) (lf 128106595147973)) (lf 62129722695729) (lf 918828892184739864)) (node (node (lf 26940786663433) (lf 122606955397162) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178595533) (lf 114359947657296) (lf 132505178595533) (lf 132505178595533)) (lf 1974465) (lf 1144037459110920220))))) (node (node (node (node (node (lf 90119) (lf 9371702681051725103134) (lf 90119) (lf 90119)) (node (lf 31339370061861) (lf 1004407181917274154) (lf 31339370061861) (lf 31339370061861)) (node (lf 132505178579145) (lf 129753110446188) (lf 132505178579145) (lf 132505178579145)) (lf 3219847)) (node (node (lf 92918464454789) (lf 138550948364346) (lf 92918464454789) (lf 92918464454789)) (node (lf 1369155863667154984) (lf 1062972120357503038) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 843877) (lf 97864319909936) (lf 843877) (lf 843877)) (lf 3195205)) (node (node (lf 114909770817677) (lf 1062972116733624328) (lf 114909770817677) (lf 114909770817677)) (node (lf 139101174472885) (lf 7674701293364533772296) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638012073) (lf 1062963873886077008) (lf 15638012073) (lf 15638012073)) (lf 918817896531591192)) (node (node (lf 1302559) (lf 14161281080) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 936852086518841364) (lf 114912455598217) (lf 114912455598217)) (lf 132507192107241) (lf 116558433779736))) (node (node (node (lf 873778601320824964) (lf 102265856147496) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1044928033423917192) (lf 122608297689136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135043605) (lf 90167738499108) (lf 64327135043605) (lf 64327135043605)) (lf 3162383)) (node (node (lf 10403029131) (lf 131956428636256) (lf 10403029131) (lf 10403029131)) (node (lf 133052988022930) (lf 129757338304620) (lf 133052988022930) (lf 133052988022930)) (node (lf 7852597349) (lf 1071971067906097200) (lf 7852597349) (lf 7852597349)) (lf 3342691)) (node (node (lf 1220629) (lf 1004410478438940684) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 76969572433932) (lf 1581121) (lf 1581121)) (lf 68727060930637) (lf 918826692624613416)) (node (node (lf 123705863905425) (lf 14966587508) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 855774099891798052) (lf 44535388872717) (lf 44535388872717)) (lf 68727329169461) (lf 1008898681950502940))) (node (node (node (lf 11074117765) (lf 7527172394363048755240) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 1071972721737187378) (lf 103915460059301) (lf 103915460059301)) (node (lf 2023575) (lf 90167738564644) (lf 2023575) (lf 2023575)) (lf 3162407)) (node (node (lf 95117487743115) (lf 8855355999663247949896) (lf 95117487743115) (lf 95117487743115)) (node (lf 99517816152213) (lf 936836692550746120) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892455) (lf 8707908135768241799218) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 954862087250813074) (lf 122608164126734) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1613893) (lf 87970862727188) (lf 1613893) (lf 1613893)) (lf 9298226494919463764140) (lf 1135012668878323776)) (node (node (lf 10773348927598900822020) (lf 1004417077119418404) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028331806735) (lf 104464342564912) (lf 61028331806735) (lf 61028331806735)) (lf 17114816747) (lf 13825064988))) (node (node (node (lf 13355835527) (lf 15033794656) (lf 13355835527) (lf 13355835527)) (node (lf 11476983951) (lf 116011631607876) (lf 11476983951) (lf 11476983951)) (node (lf 794709) (lf 91267250192422) (lf 794709) (lf 794709)) (lf 3326257)) (node (node (lf 87420906365063) (lf 950352988990685192) (lf 87420906365063) (lf 87420906365063)) (node (lf 105016045559987) (lf 7674611221371986198536) (lf 105016045559987) (lf 105016045559987)) (node (lf 108807456308923179341512744) (lf 1044949469739221048) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1597468)) (node (node (lf 88520954929301) (lf 116011094409236) (lf 88520954929301) (lf 88520954929301)) (node (lf 13490512007) (lf 765693308298412052) (lf 13490512007) (lf 13490512007)) (lf 17114718439) (lf 954846689523630104)) (node (node (lf 10847144904496058220550) (lf 950363986120392742) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523156041) (lf 130852622024760) (lf 44535523156041) (lf 44535523156041)) (lf 17114783935) (lf 1135017065582231580)))) (node (node (node (node (lf 548883) (lf 105563719991326) (lf 548883) (lf 548883)) (node (lf 57728185999397) (lf 1044951123436044330) (lf 57728185999397) (lf 57728185999397)) (node (lf 123709085524113) (lf 846768000416923684) (lf 123709085524113) (lf 123709085524113)) (lf 3293443)) (node (node (lf 110511187435657) (lf 113262583201856) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369155863667154984) (lf 1062965523690389572) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 843843) (lf 127550328602672) (lf 843843) (lf 843843)) (lf 3342661)) (node (node (lf 936828446616682632) (lf 1004380791624548364) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1135012671898681516) (lf 8707800026287440527368) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7315742763) (lf 1071984267280367720) (lf 7315742763) (lf 7315742763)) (lf 109960827043868)) (node (node (lf 105014166282395) (lf 116011228725310) (lf 105014166282395) (lf 105014166282395)) (node (lf 936859236700815496) (lf 882786898610257940) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192074449) (lf 7822284261949826400280))) (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861259) (lf 127558314950704) (lf 58827831861259) (lf 58827831861259)) (node (lf 974937) (lf 7231925407792333471780) (lf 974937) (lf 974937)) (lf 3375385)) (node (node (lf 11476787339) (lf 139654889193596) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 7674476113383164837896) (lf 31339638579237) (lf 31339638579237)) (node (lf 7315693637) (lf 103366038847538) (lf 7315693637) (lf 7315693637)) (lf 3309929)) (node (node (lf 46732801155093) (lf 1071979316256817164) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926223028272) (lf 76973599031308) (lf 175926223028272) (lf 175926223028272)) (lf 132507057873069) (lf 1134999474738790440)) (node (node (lf 1008911880453079184) (lf 1004396186398179364) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 130306155323595) (lf 90170691846180) (lf 130306155323595) (lf 130306155323595)) (lf 2023667) (lf 112161729380380))) (node (node (node (lf 13221798021) (lf 7822338313941447966760) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884139) (lf 14966816824) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510288921) (lf 8560145024297365651492) (lf 6510288921) (lf 6510288921)) (lf 3309863)) (node (node (lf 112711552868493) (lf 8265069198701746569292) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517749035156) (lf 6125057697579801018376) (lf 99517749035156) (lf 99517749035156)) (node (lf 16040927463) (lf 1071954575634579506) (lf 16040927463) (lf 16040927463)) (lf 3277173)) (node (node (lf 2080579607) (lf 1062972117136277518) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115943859833552900) (lf 855771900063236116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13503584177088541573222) (lf 1008918476381487180)) (node (node (lf 99517145063557) (lf 1062972118612672548) (lf 99517145063557) (lf 99517145063557)) (node (lf 131405666967751) (lf 130852622024752) (lf 131405666967751) (lf 131405666967751)) (lf 2072701) (lf 16912449564))) (node (node (node (lf 1122313) (lf 918836590108311610) (lf 1122313) (lf 1122313)) (node (lf 16040419471) (lf 127557510332520) (lf 16040419471) (lf 16040419471)) (node (lf 696397) (lf 103365501911082) (lf 696397) (lf 696397)) (lf 3277107)) (node (node (lf 13892722831) (lf 950357387037261832) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393267) (lf 1044909887320358920) (lf 138001394393267) (lf 138001394393267)) (node (lf 16175145191) (lf 1071984262045827128) (lf 16175145191) (lf 16175145191)) (lf 14228676692)) (node (node (lf 720660063086346376) (lf 1044957719029415956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1646665) (lf 1062930883168043028) (lf 1646665) (lf 1646665)) (lf 62129856946281) (lf 1143997876691763224)) (node (node (lf 126455112851590) (lf 1004417077253636134) (lf 126455112851590) (lf 126455112851590)) (node (lf 62127843434569) (lf 129754989854828) (lf 62127843434569) (lf 62127843434569)) (lf 2089201) (lf 1144026463994478620)))) (node (node (node (node (lf 1204357) (lf 9371783745845017919518) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 116009886187562) (lf 57727649128457) (lf 57727649128457)) (node (lf 8855446076609906966672) (lf 6567806592340562624548) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3211529)) (node (node (lf 7379454317793297612932) (lf 138551887888456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11289920815357093109794) (lf 1071972723750453328) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1925349) (lf 107764756545584) (lf 1925349) (lf 1925349)) (lf 3490127)) (node (node (lf 1204243) (lf 1004393985764278284) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 6567707499954620760076) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906726091) (lf 1044939574940074046) (lf 15906726091) (lf 15906726091)) (lf 138548129792028)) (node (node (lf 8191210140627843104918) (lf 116012436684880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893214411) (lf 8781713109969049321492) (lf 13893214411) (lf 13893214411)) (lf 16175177937) (lf 10603446300))) (node (node (node (lf 2483200005) (lf 7084387486198430908456) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 14966226992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728711) (lf 8781451909986754379812) (lf 1728711) (lf 1728711)) (lf 3490079)) (node (node (lf 7453250302387237781643) (lf 9371864829330008408128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 666607515399782408) (lf 64324987412517) (lf 64324987412517)) (node (lf 6778560549) (lf 97864319959090) (lf 6778560549) (lf 6778560549)) (lf 3244397)) (node (node (lf 117108257235091) (lf 122606285078542) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575613) (lf 6567779558648170446862) (lf 12953575613) (lf 12953575613)) (lf 132507057627309) (lf 131952939237488)) (node (node (lf 319523) (lf 116009483042852) (lf 319523) (lf 319523)) (node (lf 114912724033677) (lf 1062940782262845478) (lf 114912724033677) (lf 114912724033677)) (lf 17114783975) (lf 900818886352863260))) (node (node (node (lf 2617319431) (lf 918833291573428276) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 116012436029496) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826971) (lf 103365233475622) (lf 1826971) (lf 1826971)) (lf 3244331)) (node (node (lf 918828891648401546) (lf 8855446074954330406990) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638497305) (lf 846766899026231304) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040911047) (lf 129754989428792) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 10671546515) (lf 950349691261059092) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172896167502018) (lf 87970863284244) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175194347) (lf 1080987065535823968)) (node (node (lf 810742502202318980) (lf 122606553301028) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 131405532717199) (lf 855781796473192498) (lf 131405532717199) (lf 131405532717199)) (lf 139105000063164) (lf 918839882200645660))) (node (node (node (lf 9740205152083657170950) (lf 1080980470345105492) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040583311) (lf 130856045215854) (lf 16040583311) (lf 16040583311)) (node (lf 1024029) (lf 936852087995236394) (lf 1024029) (lf 1024029)) (lf 3506491)) (node (node (lf 79724190736521) (lf 122608164077576) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150619963546) (lf 936823494652919816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257833) (lf 936853188714823742) (lf 15638257833) (lf 15638257833)) (lf 16913031292)) (node (node (lf 87971199090824) (lf 116009483894820) (lf 87971199090824) (lf 87971199090824)) (node (lf 57729259970569) (lf 8707664924895688933396) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913457) (lf 7822176175558769311768)) (node (node (lf 22542605918217) (lf 1071972720931880998) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 1044939577892864062) (lf 62128917192781) (lf 62128917192781)) (lf 2072801) (lf 1080980466318344220)))) (node (node (node (node (lf 1597575) (lf 8265069173412979130398) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 14160429104) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 90163711967268) (lf 1728707) (lf 1728707)) (lf 3195149)) (node (node (lf 1006739467) (lf 123159127523406) (lf 1006739467) (lf 1006739467)) (node (lf 133602810945683) (lf 127557509742696) (lf 133602810945683) (lf 133602810945683)) (node (lf 1990891) (lf 130854501072944) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 12013707411) (lf 116011094343692) (lf 12013707411) (lf 12013707411)) (node (lf 17114325179) (lf 855771899526365196) (lf 17114325179) (lf 17114325179)) (node (lf 16040943787) (lf 8781713142954398154832) (lf 16040943787) (lf 16040943787)) (lf 1008893187614048286)) (node (node (lf 88521357598865) (lf 129756533358700) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893197963) (lf 90170691289124) (lf 13893197963) (lf 13893197963)) (lf 7852679219) (lf 11274616860))) (node (node (node (lf 10000343173) (lf 8265006128515753967656) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 950367285460631602) (lf 102815948431499) (lf 102815948431499)) (node (lf 2023647) (lf 936838887815708708) (lf 2023647) (lf 2023647)) (lf 3227941)) (node (node (lf 1207006482449645572) (lf 8855446067257749012544) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64325255864341) (lf 747685508200841224) (lf 64325255864341) (lf 64325255864341)) (node (lf 15906676933) (lf 8707718984583891894322) (lf 15906676933) (lf 15906676933)) (lf 3211631)) (node (node (lf 117110136316053) (lf 122605076348942) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 1062952875682791438) (lf 565315) (lf 565315)) (lf 9298240007368016167116) (lf 16912613500)) (node (node (lf 10773132748219717271556) (lf 950363985986175012) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 936861435992506508) (lf 1044928582776586282) (lf 936861435992506508) (lf 936861435992506508)) (lf 16980599027) (lf 12482723868))) (node (node (node (lf 11208302727) (lf 12483657786) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 14160920632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2056395) (lf 801732000922091558) (lf 2056395) (lf 2056395)) (lf 3178801)) (node (node (lf 1216014781350232070) (lf 116009215262728) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11511056563710483300376) (lf 747672308692598792) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076870068535266164902) (lf 1044939574134423608) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408255)) (node (node (lf 31337759285257) (lf 116008409235476) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172895966150788) (lf 7674584206371291693076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773485263) (lf 864774695634042904)) (node (node (lf 1026919682631049348) (lf 116009617260582) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8781650092566125297806) (lf 107762877497400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 210015244632126) (lf 1080969471201902620))) (node (node (node (lf 110510650499207) (lf 8265006135112823734324) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635782286) (lf 950373883335802942) (lf 130854635782286) (lf 130854635782286)) (node (lf 1826975) (lf 855781789896425520) (lf 1826975) (lf 1826975)) (lf 3506497)) (node (node (lf 114908697059465) (lf 950373879711924232) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916399665325) (lf 936852085713534984) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638241481) (lf 1044942878306795588) (lf 15638241481) (lf 15638241481)) (lf 756688309945958424)) (node (node (lf 12550627475) (lf 116009886548010) (lf 12550627475) (lf 12550627475)) (node (lf 110514274869385) (lf 936830091722686484) (lf 110514274869385) (lf 110514274869385)) (lf 62129722499121) (lf 954857689203769368)) (node (node (lf 57727649128487) (lf 950357389318963242) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858316945) (lf 1062977066146562152) (lf 114912858316945) (lf 114912858316945)) (lf 1843393) (lf 1144052852273938460))))))
set_option maxRecDepth 524288 in
private def p21897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6a305cae3099a2c44245866f15ee0bf457381b903e20b74576860b008e073c5578731014209dc11a8b070ca60ca4376c6050ce20b6a305c48d0cde08a425e82fd15c62b9c0dc81f105ba077c57f82c31b662bc455c860b0232001c3764869846a028c35d460b85fa2b8c57381b90cde07c416e848b091a08d432a86570c0e182c324866d1aca078a429c2fd15ce06e42a4c2350a1e1522399c33b158d1bb614c8d6903c5180e301801085fb19bc0f882dd15da2bdc6c7885303a20bf41948aff160e36cc1618ab916262bc408c859f03761bb457182990cd6181c3248dad03c91bb657b8aed05fa0ca41328b0685fb0bf45838db91b1e1bb417e8b070cde07c4576826d1b82191c302865f050e15b46e580aa85fb19bc0f88dc90c0a191c17e8dc115c50bf617e8d8f10d219bc10e8b0d15da09a42bb8b1085fb363c17e86ed815202bc087873285fb372430286471b9e0c44337885303a2073c6c781f1048a370457181eb03da1bb4430802709460bf414e8dc69b9f19bc0f885190a3e2c442cd821d15c637360db84cd03c9372e337885303a2363c28c82450a820c0457f4dc98cbe19bc0f8828515d91cc616e810f0e61214e6c782dd10a5371e25085cb004e05fc17a4dc5836e0a5a6e1c4c10a8136b62668dac9b8306dc0f281e3099a0164588826f156536fe2648dbd8aee13926ddc1bb0b3e0a5a6dcc26515c536de36886b69b5f167c0dd8dae86bf0d041dd835e9b6b0cfc2598427069d36ce02582c903bd36c61d984649b5f369432f466f8cde2bfa334c6d50cd136b61368b109b57117c1e04da98b7211226d1c067089136861a0835e9b3f01ac2244b0b899e1422345c68b0d9f1b0436748ff84e62c1a411cd850d6919be5898aed11fe367c1648ab915ee19bc023825303b6356c25e8b0b161a109c10a842d104519be5578da11ab62c2c58984b31b3e0b2455c842705ba0b0c578859f0cde367c1648ab905862bc408c8b130b3e06ec16e8da29b4f04642cf81bb0d0a36963028da38cd20a626d0cd9f05922ae41618af102322c4c2cf81bb05ba091c12a8ae7161e143c05082350cae182c33682989b3f2c4c16e8aed1b2e2c2c2598d9f097a13045868b0f0afa368455783c50756215c1238d5715cd3686023825303ad355e28781b91aad367e5898d97161612cc19f81d903ba091c12982550052012c5738aaf161e2ae40dc80a10a1e0eac2138235069e194c36a86849b3b187c6c2c6d70cc1355e05083ab1aad0b7616e8af68a93361c58742dd9b0a2bc42a482dd05c20ab458982bf1b262ae26abc52b0d66181432982348d7709dc55946118c221aea431c6d50c8d15260dc8ae71b1e06ec57881b91aae2b9a16ec2ad05ba15242608d8703b1152615682dd1b2e2c2c19f8b0f162612b42a488631b1e2b9c6ce81dd0052011c0258aaf157202841d58d551ad608da6cec2dd1626218c6c78ae70a922c3c25682ad1b2e2c2c57684bd161a15f46cc8d9b955e094c57f4d9981420eac6a882369b2f013c26181dc9b2b12b419f803507560d3c2d3852c90c72c3c1568d5b03ae2c2c0238863155d152658782ad0a1a143c5888ae71b1e356c0eb8b0b008e2abc1e2826f0756152216ec2dd15e236166c28af69b1336243234863878a0eac431464b8c16192a353c4930c221a9a6c2c2b316250f661a1806707b2135c1b642dd9b0a2ae4156804b05ba077c24c8d2685bb2bdc6ca8d8f15ce361455c811f009607c41568aed15fe094c1738aaf160e050c050832902ba08c432986050ce20b7228ac5150a2e11926cacd851572047c15682a29b27047c1514d918c8e1b5432f4d8f848e2bfa6abc2ad1aae125c24c8aff05d60aa401082449aaf0ab40ef8015002e355c6c6c2a9093e09126c5c65f051136166c28af69b13181435484e49b0f095457f4d819b0208cc557850f04ae2c3a6c2c2bf1625360e28782329b0302841184d7f8c9235f636b86549adb0b8c6b68af08cdf181436585a8852b046414a460d8c1a19ba6bdc6d50ce135e639a8afe9aef35ac30e473585861cd26bac341009e130c1ad4d73884a109c5858d718682013c261835c9adf06dc0f24d6d85862bfa6b5c6d50ca535a632486d70cd5359e02981ee9acb002414c4d6387360f026b0c52d01861ae4311c6990c45357e3108d5d8da21a226adc04f0986076a6acc6b70c7f1b4431f4521896200dc0e340b58a4202d41224d5785d62bfa6aac61d0d0a030c098834e8d4b182c35284929aa713042cd4d518a56194c36a86b28e6b0b9c15182a5002e12640ef4549821e1cd22a2c545092e15226a7c1b900b2079a6a6c6dd0c69146e02b851a9a9702d42324d49816211926a3c479081e12126a2c4791a8710742244adb83fe07cc56d4d4188f20fec1cb83dc94530df42244925945628a42244923924624942244d3f9a7e16042bf8cec9a7f323c2bd8c909a7b13b42b54d3b8b9a172c2514d399a5a067469bc17b004d146e26581e889db147428d846489d713b424384ea8d2f05ec05b45e188fa11242f084648c27184c34b4d35827e05ca699cadd15d2080c5774d318c6a1b7431746e38bba0bce31b869f0dc50bc6179846305e134be28785289a5b055c0bc819c9a5714c429c84a29a5305f40cb40ab96222c3c2b98aec814f029c05584649a4f047c1534d25836a070a691c04501a9) (ReplayFast.packedGroup 6 0xcfc1a5434d867e0d320e0c1b50381071e0da81c6838b06d40e241bf836a06fa008c6d10021186636886188d0f1b5c343463d8dae18f2358c6d70d6919e633c86c28d3319e4358468f8cf21a3a314c6990c51186e34c861a8ce71b04339462d8d8218b2301c6d50c05189e36a86bc8c131b5431340118c120042583c4cb03d306dc0f4465588f22c1a2d1c0391b690f760dc865486af0d041ab435d86820d721d0c4210b4504962118124868b0d141d0435986820d621adc34106b50db623d83dc86870d0c1b643df88f60f7a1edc47b07b50f8623d83e087c711ec1f145eb88fa17aa0cdc47f0335065623f8194832f11fc0cb419988fe0662578c5b515e134b623f8d2c9b6f05440b7419d88fe06726d6c365089136961cb83c09b3710241c74d8f88f60d8c2244d878a0616ea6c2c2bf058230ea6c0c17102ea04dc36c4aaf88fe2aba362c3830891121623c840509091a266db86888d2316143628690962712f4284478182a62c4a341c14f031118c63c0812d10ed059631881648d031a042ee86830dc935ce2e085bf09451b8e23185d686570cac6b981648cdb1b443364431886210bc37146d3833e054c23f80ed08060654230855d07bd0dee1b0837a8d8b1b4c3624d7b85060cc2307c0110d32183a36ec4b909451a4e36e86929af3133c2b5416382c635ce318867c88531074214485382a611fc0cf819502ea05c407188529a67316c10c8d3290a704d436c442b883a10aa35fc313029e0cb435f88529adb0c643714d65828204e40134d53872e1192371c6e3031134c604781748db3021403d80268ceb1b6433a4d298b6a16dc25146c78d061a0234ac6c70d292c4e23f83211a5110ae09f842a962310842324b0f88060f82586c0eb036518e63418638960f102c24246318da618c236dc5b30b5e128a365c6cb0311194e32986da8d9b1b443664af788fe0c7469445c58b8e17142514af1884217142d1442d883a10b2576c47d0b920c842f54ae7883a10aa214c35108512b8e1ff8397077d1a7e20e84288d3b1a7c34e4ad99a62058a563c15901370d9c22440998132004c04d46358c6a1b7455cc67b065d2ace2b0856709452abe0bd80e3032923fe36e86da90d3177436d86dd0cf60cb2429c313031118de34f86368d970cb435fc6350ca71b7433d464788f212120e1c03b0385137603a86470daa185226dc4dd09b61122055c4dd015508be258852a83cb12e42a140d9836a0b8c6c1400d8d7e2b8c36580d90c761b54329864715ee003456c8aed040e06d46e081e503c62b9c245822e8d7f214c58386cb01b218ec36a8653001a2b640da826504e609c435f8ae690bb0ca414248559b0a18f2351c4cd0d45214e576800d15b22bdc19482070d96036439ac63d0dae198414240d995ee003456c8aed040e1cd206bc0d7002a036239ac00d15b206d40e084b516251cce08f81428e6316c42dd46ed8baa0c32365caf7001a2b6415e8b128d7f2c4455986558a221ab20f3c059036a19540f384870916070433886ac8cab06d432386490daa1b5c31d86550382122435646bb80c61122356c0a304691aa628385ba8d4706d40fa81e4869f0cfc1d5834e8d1b0e8c05f46719ad618ea337c6990d1919ae431863a8c0b047c022814289d3143c2964493867e109c1a642dd81460b7217ec09f01750b760da8230815701ac0f7400d95fe19bc00680ab043a2c3417e8ae7037207c4576825504a62c3c557850f0afa028411a82db8ca618146c5400d81560bf4573800d0a1e14445878b1109820b6c0ef804704ea1cc216dc00d09162bfc16184e915e1003633780ab043a2c3400684c916222bdc17e8ae7037207c457682db04e609d45838ab30e620ca40518047046a077c32984c10c0a2c3c32f857d050d0b6e33780ab043a2c3400684c9162223fc3378af705fa2b9c0dc81f105ba2bb41948d6d04660b6c6bd8652801b2bfc24982c3001a2bc2249caf715da124c583832915fe0b74399885489d30bf457381b905ba0b2455c8b130232167c6d284e8892702ac57f873515e219bc10e8b0d05ba2bb4006827104e61cc458880470aee077c6a9885c801b19bc055821d161a0bf457381b905922ae4589859f094e13a430286530d4608d4006849289d319bc055821d161a129c0f882dd0d521b2c27485a906de35ca305c6d10d59181e0c0817f004d1526029802681570bf45718ae7037219bc0f88229097a182c0558af103ca192430386550cd62bfc2a482fd15ce06e416e8db31572046414c859f1625152617e8ae71aca214a055c66f03e22bdc57180ab160e0b74576832905fa2b9c0dc860b03ca1bb432340ab815635e2117c007046902ae30582fd15c62b9c0dc866f03e208bc58885110a92079c6a78007156608d432986550c0a181c32f86bf0ce20c9c57f8ac704aa0b9c0c980ab064a17642a746718cde07c457682871b0e02aa2a4c2fd15ce2c4428881b90c92181c32a8d65046908be17e8ae703721aec6c08549045e19c22a4c2fd15ce06e435d85488c3f1b5c30f46bb8cde182c17e8ae315ce07c432a86070c92353c35d467185fa2b9c0dc88688c17182c17e8ae70ce235960508d9a8ce319bc57184cd1622122c17e8ae7037207c411a86550c0e19240f18059156609dc58382fd15ce06e433781f1091608d432986050ce22bdc16e8aed0652)) (q (ReplayFast.packedGroup 6 0x243246ec8dd071225ba4e7c6630cbe18fc6b581bf0382000c24484b509622a9c1288235143124c60e084b51261272e4e58a3504e609dc4ed81e7127d272e28883dd046a24fc0038271125b21244ed49298c76218c135826504da24fc4ed8a35122b016442448399ade078c2668059146a09bc49f4803906e200c18b8838922701640f44233846618ea395c63b10c6078a394c6eb122a244c395872913a6249c12e83050612163423e84790c01249e267847b08fa144c2c3856a8e5324a4493854b08f611fc13f827b014a019439480f4924f11f423f89bd05fe0c92424c4cd03d11cae39586eb122a21244bc472b8dd611e423f872b124e24a618289bc8e571bac48a891302ba272c4d789b11252143c2be82890cc6197c30c8d6b046a000c00380a300e61cac49d484988f211fc42481ab020608aa425c533094521264e5847b087a11e423f89790356033c0838103138e0e4c4718379109621241f4884692531bac48a89cf04b226f2493c1af12f1244e3758915049a26f2396c059160d1cae07b88e28e5303e44bc46eb8dd6091c12489208e4713342b98e608dd71c8c37589208e4f11ec23c87290e561c9c1f885370e591bae7418723122607240ea81d308ae114c23c844108fe0c1412a82c3059206b40d7892d024a2b9c047807b01fa04241ae80b712520f044938027074a1baa741c91308f2110423f8e83060a0b245024e838e462482502c17303591c8e1298a25122607245028e8308f61c8c4168107019e03e441583e912953a0e0e48e2788f220c2502ca051226389c0818e829d0b11e423f81ae9d07094c12b847908fe3a0c0d74e2792262814713825304ae3a0a16fc15d05bd3a0e19380a30296143c53a4e2788f211fc0d7825304ae07240ea847908fe041c06781ad087a11040b9813f1c4e0e3c53a88f714da29a41ba83a5108d28161298a049d0318643314e7f80b603d2393c47b08f21cac39483e90e4d052e0a582849227244c129898c9cfb0c2473c8e669cf700cc0df4e7988fa11e473bc56d0c0139d633882349ce70aec6264c4f989e0af468b40bd806a0d2c6af80bc9ce300b46924d59896239ac6ac852a9cdf13247364e678142399a736c4ab1c7a39ae0198d249cd30e1c6ba4e678a223996144814b829608d2731c0591cc536761448d9d017d398e2658e61851236440f44e5f890e122c2954e53814208d2468c1a70ca9232e01e80f71ca5231e46588c707da2342461c3f7118523161f583ef1189230e1f883f91185232e1f483f311953716289853e99d301740b48e5c99cf0e2425d804306b9301608e80ad004d30062cf8dc4979f010c25d838906b52de66748c8d0afa339a56ec5190982092c2a14ad1980a2f3c2be8c00959f2b4410581ff042e2b3a568cad1042207e456e4ad196f22b425dac36f06952b265648bb503ee2eaa72ec03f012d396e1688e59823e0aaa65bc4c103b52de61028c0896eb00840a44b5996ea2de461c82bf16b12de615e82bb16f12dd665b8b75058230a20ecc4c103b1395e02281489cab0124729c0a501a908ce6b582329ca31b8434a8d389c971a7c7258ae69c9f2b9c726c69f023e392e02681429c9311140ac836d073f0e7c0134e4787c20f7c222846103393916074810a9a6f07ac13c41999c6e066c0cc81591a6d390e07280e9004d3906043807d004d38860238e209c7f12641524e3d89ce1a643224e3b88be0ef271cc17d033138de0bc8157032d15962b2834a9b6b05e46da4e3584720982719c4e700ea1abe30d86ae9c630f4420b4dcb82b2372a69cc3f506c234e2717c0eb033538b61a284648b8f171c2f54e2b8c7e1882714c11b02b52b660a78ad90d05389e0268da09c4b0e042244e2389a613442244e218982095c0ef431b8636387e11c82f69c3b08e417c4e1b8482128a70cc287029735f433041478296005c0a34e17881a043a069c04701a5385605780269b8714646e14e1390ca11c43d643fd87fa0f7a708c1eb0445383e28984a28f5f149c3d745658d1e19122afc5650abe128a706c4bf06b5382e1a184489c13169c0988b8a9c0f17242f54e05810205540b94e038b5e0e82700c04906b137fe22381709bfb11841e04dfb86c20f226fcc35d097e0f026fbc19d01e703c407980269beb37742eb4df3811a05da6f8c08d02e937be22281729bdb14042514deb898636826f4c44702e9379e0a98174839f073c0134de58b5e0a926f1c3190d053786024835a9bbf111c2dd4ddd88be0f0a6edc5070a020d6a6ecc01d0285026e031809a9baf35cc2324dd582fa06726e9c02102850f5e27683d70689374602183589b9f0c8c0ce46c9873211922c1c3c90b06184e30986c89b97055c0134dc981d6042a6e3c4e10b7537062a583db872e0f6a42acd2510aa0a3a6dcc4ab1a4936d60ab81249b4f12ec1ad4d99888616ea6c1c04d06b5004600880be9aab0ebc2324d398a9a0f22587c50707290046008862095b700fc021842c958f0184224435386a61a7a36bc33f1aa91b562578d988da30acc6d346c388fe34e2360c47b161d070e25b81c28d7b11fc56346ad836e1ab21a7c4af069d0a560fe8ada837706ec14a451b840a146a35ac1b91b0514860da852083c706dc0f1429983760a6214bc1bb052d0a6e0dd829a846b06e411a4231837208c211bc1b9046d08ce0dc82328697) (q (ReplayFast.packedGroup 6 0x26c40e083050612036400289b1013a02e411781e7135e097c73e89d3124e09d411241e784ce09bc4d589d31cf213341438663027f192c6b74005813a036412882ff060a0ab44d8813f000a00c44ac81e7058a0a144eb8daf13690eee2cf866d0531094618481c91c4e11b423587aa845f210c23b87a0827f04fc06c82ff060a027423c847f127626c4471809f03ce0a14330861f12f206b40d78109011e02344e3883b107e0fcc05f41e788fa11fc19289c103830ca44dc413f81b20c24182809d08fa11e403781c1013e04fc30b861b0c3e199405f822f03ce26c2117c3a3060a027423c844108fe074c0ea8255059205cc57381ad1b4226841d58994838303641828479088211fc49d82c902e606b449b413f80de03641848305013a02e423c847f00aa01cc0ae81ad021625e40e4870908ee1cba06cc0d903820ab404e8e7b0c7a19841848305027e01bc1568e7b0c7619a46b5886308f2110423f89fd07760944502898281b30704156809d1cf6190c30d863b10c600cc18280d9045e28d439389db0e52099c49f472988f211fc02a807302ba06b44c1472780ae2122117c2691072276a0e0c2ad013a39ec1848305045e027401982ad1cf6190c31181c10e4e18ec431847b087a10fc23c844111da27f439480bf07460ea41d58a2d124a0e1c20a810913051ca6003809f127e09bc133892d14691c9e73d863b1ad61bae2878e52838303640e08a32852f0b8c14b41c1813a03640e080a1055a39ec321862300660c1421e843f08f2110423f88ed017e0e8c4c181ad035e02140478109145a0e9c706892484a30ab41628a37143a0b8c6dd41c19466093c4fe40d9855a027473d863d0cc2094204ec2ad0e520274182830901b21bac12c824d03810eee4fe89cb144d070615681c10c7a198409f83ba8383070425a890c877723b451989fd077612c4287893f038219c41a646eb926218f4330813f1235109631e866105110d36051823481b30d3448d834d055a1ca401681bf0c7635ac431809d04b2093451989fd1396289c28782ad005a06fc321861b0c7635ac11a800701b2287416289611442057c039434d855a1ca401681bf0c7a198404e825186120c1409f422f8c7a198409f41e79cee0a2209fce790511027639486eb055a289404e813f005a06fc31d863d10c619840f3825104c624bc493822f125509463758729144a027409f82ad005a06fc31d88630c7a19840f382510699105e02b81e8869b115423e8479050a0a24193856d0bae18020f3c06f036a097412d81e714f2249c11384250a26249c23d847d08f20a242b6856b098e0d3428d858113de0ee44be8107082d1096493806f08f610f423c82890ada109406780f901f60e4c4cc88c3118a2142212c72708fe11ec05280f500a6144c23e84790ad6131c0f489ef077238c20f3c42514f104fe04e8a250e521bac156813f04ba096c0f38a78877711ec23f83ba83cf079c4938a7083cf23dc25581c10c7a198423d847f084a23740f383bb814a0eea46ec47b08f20ee42c58105082d079e25581c10c7a19841448581141a252c0f389ee884b144c23d847d09b223742b5413f813a1ca4156813f04a224bc493892b0956070431d8863045f08bc1348916845f132c0f4805904de243a09fc09d144a1ca4156822f0c7a198409f422f838212c453a413f827e08bc143434d93e6244c4a6422f8ada11ec23e8a7514f215f428f856b099e29c209fc42514f209b4532409d944a1ca4156847b08fe24844e7809d04a202a409f834d045e03d402d88f6845f0ab43948a251242273c04e8251027e0d34117828711d210944a7422f8ae608bc483494f93ca0994532434d869a0a242b98906921b12c455348e994ea251c25889150cd607021a6c105069908be23d84790ada15cc2bb822f08320e2c54d44258652293a09fc251055a273c09f834d851208be2bc8573152904fe156802d037e191430886430c3602a412889cf027e0dbc117834d01f60a2403a857300aa253a1a6c47b08f2237420b422f805a11ec23f80cf051201d42b9805300aa03d44a7413f88f611e423f88e90746033c20c856d050e0c9c0d789a10a1a08ba04ec2ad0e52289449089cf0dd60974212863b0c8635ac337861b027e29a425b803b013a0d34486837514da0ee4474490d86960e8c474828900ea15e40038a0d1203144411a48e988f611e420988dd8ada0a221a6c06f08f610f423c836f071e0e441dc8595082e041c07d807500aa24da04eca69007612dc4e7834d051215e446e83b9019e11ec23f8a0d120214441ee82351296027473f48dd88f611e423f856d0af2104c50689010a220f7411a894b013a0eee07b8e7e869b29a41b7834d08de0d2a09fc425055a01241dd84bf06b60dbc4748a19027d109615681bf121a070209fc4bf00920eec1ad896f0a220d7c156847908fe18ec3208d6b0c5a08d4001842511ba04fc1428289064e15e40d6899d179e0e1448048e9855a0dbc50c896f0a2200b44748671037d28662558577099238f40e048e986de0ab401681bf0c86191430d869911d212ac508c5770992139a474c8e912df28441c28a0d0af20a22474c36f046a001c03a442580920eec1af835b084a25bc4748389142125be23c847f046a002c099815d050a0c9c0d6898c921b12d425584b7005a29a41dd8aa1179e) (ReplayFast.packedGroup 6 0x9bc2cd4a0d8512281e6c881e29343033c29e89a090070c5c4014a058af22f824fec1d304b527ce0fe872693df0a0c3d349e986522f124f2c53704c5278613f89db80ca07ba4e9c0450289273e11d8d649397248412d46bb80ce1aea4e3c05b004d27060a7878a937b009c49080e5021526c66fc83be935f0edc70049ab80f6248408849a3881a04424d0c39707fe0f023fbc4ab038d18d63fb82830f49062631a8188933b033c1e248498c9621224cac3fb0c8d0f3e1e78448931b08e412f4983897e0d5a4bec55d0b35146e18b88aa89bb146c02b84dc92df0da4036492f892a24ba1f1cc4f19bd0db61f1859106d925861c38385045625660278dea92a70d641ab8d75008612ec115494f9cb60b2a4a6c11f0551252e28c8244928f072412d493f8392098a49dc3851b4d145e25f85170a7d24de26081dc9263146429f492f893614fa496cc9119da15dc679492b86d20f8a45dc4c90d49222611c827a902f14bc251474b87d222ea2e3cdc50b8e14fa1a2c46509da15a41a243f387e61d2a401c31311111b9e40186e7102d24a61418820924b2f342418ca49247120c68341df848a125c0ef4921818e0334013491b826e36da48bccbd171a0ae468b4815887605ba092c15102491d4e2c98e2104551b9e18988148c270fdc1f587528b0b1b9c01340798c26161203bc077000201e2487c31d1c71231e18a87d0918b10043234815862a205236fc20b143119de0ff8e628ceb34fc5bc46379186231a1f6c3f111890f861598c0083870afc73941b5836a070a1a7c035069d0b9617286770cea18dc36f85dc873f0f841ef8369073d0f5e1f68dfa8163119405883d6921b067c0a98175155e1b62483c08d0a1123ee0b4844891ef346c65185731a3923ce5ac8b85055e2d8214acacf11e60a54609820915c9177618c85dd086a0622479cacf15de30940fb8c5a90db0bfc11c81d504b51b9627b8dec8c7318e437285de800b0014436847910cd21b6002885f88da1eb2404c86d10be2022476c2f70555217e18c885e86bf012425f835e91d301f470848e38ab2155c25148dd8a46128a428c0591cc1146e0db851a908b011c65b413f827e195a41dc6711cf50a6e2cf829a9073082c410483580aa01cc413c6190cad203623e84790a0a1802400c4bd044201040ed47358b3608be10f822e8e5f09e426c856a8e4708ec01346e989b207ba16fc2df0dd226c410688ec8dd3084c10388e285bf28844dc820911e5001616f800503e228945278215042607ec53888f7045e2792339c4d503dd0b7e18282ff05be19ae397847d08fe0cf640788950632220a16fc2ff060a11f423f832505bd0ce619c8a21136207d44ed4339867226ac10389e0867307ec0f989b8863712bc6ab42df86120c14002843d087e110416f89c1048e09541648253144e281c5438a5315162b9c4918215042639e42568a8311f6355c6738a7c85bf00140f88a27041607cc1048a8313d223ec117c4d50357017c0f740d98a1e08d204ec05500e5001616f8005013a02e406c81ab04b6072422a8457063608bc53242df800a036419c898c835706ac06c8005013a0ab416f833d1362289c4948e7a867b0c9c156866b06720cf2335c73513810cf619e897904d609941368e7b126e25f433589a285bf06ac00280d904962994135826504da0ce44c18937134225f44d180590e4507ae1638ae6835706ac23f880105be06ac0f542df81b2001422a8457063606ac413422f88fe209c40081eb88fa0c6441a41ab862208ec00280d903920cf40f581ab137907ae23d847f04ce088c07e8e7e83570ab404e8e7b0c7a198432186230c8219cc019800501b20cf40e480b904c608ec22a845706360c9c117826903d608ac4068285144228d451786e905be06aa374ca2f099215b429b85350b2e39b4374836f00860d6a0d5c09f08f611e423f80bf074606ac0488109145a15d446383c711ad203649f894d12a6201e2bb828683d70ab473d863d0cc2190c30d86230066087c2c981eb100e0a1449f480788f211fc40381aa83d7087c2208173026a04ec0f582ca900f027c05c847b08f2043c14280bf11da0e8c02a807509430dbc209422f844a249c14040d9800a027405c80d9045e096c25082390e5d128606c8005013a02e4156825b094209b41358a79137a251c4a78e7b0cd719ac48a44a1800a2992117c22f100e0364002809d01720ab423c847f04b608e411d880d1d0a20e40d641eb83d6128472c4839888202340b98223023e04ec0f582ab09431284013480d92f2260c39ac7351cf5201e00280d905951cbe23f872f10070c5c18a880c8e5f11f423f888906262052394ce2b01751ba64d88a2d145e28ac1b98e6e84a3115c22a847d08fe387419240d981b207240e98005013a02e422b84550e520be4163829d131a115c2298479088211fc0d681af04a205cc07e80b70dd2009a394c23901b1094623c844108fe06b40d7807b02e508be23c883f08da1e8206cc1c901b2001423e847f064a299206cc47d08fe200c23e847f01b220140f3c3191089036623e847f03cd001604e847d08fe0c1417f8309000a07241238255045e036441381e786260c5440340d981b2289c06c8a07150e39e40e0c0a10a1e399206cc47d08fe0c92002c00501b20c1404e89b10382270413b826b13a639f44d741c181b2)))) (q (q (ReplayFast.packedGroup 6 0x283c3518a1503ea108421182ab054e0b1418082ff12ba285c2a08d1d1426190c33781e3083a016402b893d11ce339c4e38a0912320eac2d149c7807a107c21180a5138d2f2e20e8423174f05b40a249d3883a108c4e94b8d92d2057c47c4b8b92ce057c47a4b5d91ca057c4ad48eb92be057c4754b1b857a3872329c3a9151d177e0e182e7102d0f5623d843707aa11922edc3310ca6177a0e1c5db03862d7415e8b8a8e4f14443938d7f04692be608f814488632e9c5cf832917450c4e18984308acb00ec2b24aef80560272274c4b109d12ba61258dc285370ae414d45418a26150246ac46d11a9211612b884492c325844a946d58a1e1b524f2c0cf13c92b96164804b0285159625b856503692b7e2588d2495ab07f40fd8ad4892712cc24947558eaa2b7c699821504262b9256fc75515be315410b8c648eab1d5457481fd03fe2be2574c75515d20814647475583f6080c1008aee841f083c3aa8b8d03f6080c612420f963639dc103820f18b52c6e6068c09042a304a3aac1f303f2318a1f4c3e90ea92c666628b91056233aa55dcafb15760ac45794b1796322c6c1598b1695a32b445e585730aee2ffa5e5cbcd0ade2f2a503c059140e0a12395c64b03c51bee02c872b037d0ad615a86fa9cab349424389129c7f08542724e3986de0d0a717c46d0f91367e2f788a681b7033c29b840d16b2166c673810e8023027c06d80109b1b110c1c94d818292009c0aa8d809a63023c0b9490f9caa243a65bc1ef04f50dee271837a96b7067c0a98b5a9857067c0a98d3096b70c8c7174b59881a033c6c64817902e2d6415982b716b5266661589988df70aec5e94655834a195237cc0bf1aee0362377c19f1b3d161618a80258a9a177a011c3410d3e1bea00fc3410d3e1be200cc01f08e2006200fc8f30ddd006600c80250046007c2c248f386821a7a40bcb5911e60ac415a8c468aa7088465b45518aa2122c2a940d7820e035a29ac535102d1a9e0db84cd0d4d37c671f81dc9b3f054c6f84c8d834a38e2435c5f710d5318e0fa8c8e8d970b543654c5d809a24ea57bc153033e2bda62cc0b11c0d1f362fd87cc89b7367c26d4c2398ce303415b8c5c982330446468c6303e630fa608cc59184607ec6084c5983ea081c62c4ad595d22b7c0f98ad49a4702946914e7798ca082c62a4ae196f62b822c3c4090781150625c85870a8139ce1598d3e9cdf0edc49d4de1897637822d5c5cf0b5539b60dc80a300aa180a732c2e10555105e08c84169b13132c02c8d888537046414d4e63884e1b441a74e618b5e0a9a72dc5d50a891e4e1d584270f251686305865685df0bbc16185a10551396631180be9cab06cc0d781531ba92ae66e58448915b0c5c2ee8ab88f9b17dc3e648a7914e1f3645684770f99229e3e685f7114d39267118508914f11b44534e3d811a05ca6d4c05d00c236a271cc0eb121d37d629e8df49c570b1c6c94d4f88920e0c0ba46ad90c635ac6a7848b0d5936266c481e88a7f12e429f4e2794f2349c2d084649c43054409a81709c3b0abc6664e1188420aa2700c5e904f937ee0aa8ac69b0b143c73a8520868b11f42f18344995f0c5c607c869086a1b2a5bdc20d0402303a2edc5db16f530ae65782b3057a30aa657cc3b056e32ba2edcd8519b510ce0cf878087931a4c47f83c90866176a6fcc31905c937b614882ce946f0fec51b4deb84c20b2412f44318862177434d4beb887605ca586c0cb01a2009a0cbc197161a06724f4cbeb13d22f6a46ec41f0842116422d88dc969b2d345f982bf17b536de25d835c869b143c1a64daf870a0d5a345cd6b0d69124e21384930d1616a26d3c2b505722eba4c7c991131e11225decbeb05c62ef26d0c50f046d364626a8d569b1b14dc1e24d57815607bc03484489763092c4004ba5974a2f140f98bb09aa704640994d3f8b3e0a6268ec4b5058200dc0e24d1b81460f7406f86290cb5345e00a823b03b533ce25581c499db07d40e24cdf9caa232c1c74cbd82f2065265dc11d03051fae233846908da1faa46ac47508ee23525bccd9703ba12f41c84b6196c22de220bc8630cd2105c246829883af24dc13081d6996f0104627c4bd03b93136211841d0291310602a802b00e930066b28ae6954f07ec6b74999997631341578cda932f265c4cc84648d030c5c0c4c189065e10d434042f3862e177c179868283bf0b0c12382eb154e0aa401081de971b307c62081ff18192de65cf8ba3042a2eaa5adcb5b0572311a5b0cb610416081c5f14b619796083c5e144db89b6382a588c11d02852b3e2228194954f005c00a82eb048e363236bc4af07561b5a429c85302f22432218c4310901200e0318e288dcf200c3734aa1834a231228bc3b30a2d1b5e01a86d69537055c72446d583721b5254ac3990a45177647f8d4d0bb92a2e2b48a87863e381a541c1ed045129f62e585cd0dca34ec2d985ba94f3108c21082a6949f15a45274a71848602da495c397125529b6281839489f713040e4854289e313ec2784a698cce0a22278c4f1094529961cd80b68e8b1d041fc874494a7020c0b94a4f81de0ffc51bc39707bd28d629e85d69467108c21082aa87fb0e5c1fe4a2f88f6354a516c4a31a762c423a5c3f70e9528ae2a687d8927f14f40678309127d289e25f8da0944b047c510c04b02912876490810a9433) (q (ReplayFast.packedGroup 6 0x11641e1841d03b62084025821312ca035c52d42c9827e000401a80a10592296c1a4c3ab0df10b2625e8557027e07241a4841d08760b24093842702be05cc3bf42c9800212f410e81c9069207c4259833f0842107c16484cf0946142c2d5895b1b66278a2d5c0571ca61cac32b434981720d1c22c83c3083a24141d58871084e236c6d988f4827f00042ab84b3067e028420e843b00160d240f8821d039216ac1648127084e05cc3bf815f16ba2424266813f12010b2610e81f10002028435382c912e6236c393895a8d4f08740f88001014229dc28889010cba1b3446d88e5058e1a9c2cf88ee8d9b028439389e28b5723c452e872713bd0d262ab85ab0d9a29342ab800b000216ac366870111ea208401a80a114ee1c1c4808727074e195c4f18a6b0c3213546b3834906de01d2380c21311e91b36164825512ca236c10988208b57107421385ab04aa384a2d5c127087605cc20e8a4d11ea2e2c10987768aaf12cc00080a1055a08842ab870100161dcc213877907460e9c53b8a6b12020e2c2ca83490cae24bc36685aa8ef302842d186851ad6240453b47738e02155c259833f0ee60e9c1108001014206e43bc85111202195c4b38a6b058e0e2c51e83490b3e131c352477b84e202da3bcc00b14ed1dce38088010aae088401a800101421c1e00584b3067e12f40dc8421083e259c53b82c70a2228f411a859f0cae3574352834b098e0dbc29a85088e03155c40080b904c11b7e6b580d88aaf088440083470172116420e82c90586095418283c3045e155c51c8a4512c6277450d83ab084e07ec4274557845e02e41a38459078608842ab842712ca257c4b883ab12b607ec415455781720d1c22c83c304420004050841d0aae213c45986d112be25c4141831a8aaf088420e83a7075628c45498a5b0716155c4fa81fb105d155e11084bd0842107c26a84a30a12155c46e46d18b461a143688d6b01b2296a000c41d000226b450186df090e20042a98ce704a6095416482c3141224645098a171402257473189fe8dbf280424388e7000226b4501870712ba057c21d817313f6084c22c8421083e107425e86df12321c0410e84d50eee128c50b8427141225646b88d5b070a14cc1e04707883a108c02582c902911c064ec8057005627ec109815f00e618543808a7913fe0ac420b470193f6084c5018001135a0ab4161841713fd1b7e00089ad097a239c501843b04a636cc4ae81730d9f057c3bd46a384e62372334c3a312b119160fd88288c83107421b839107260edc4ac462d883a108c51045a986de35c22b2c10504bd0e962c78e30869312e42ca85088017133c00540d7884e0eac43840018002280204ec59f02320a62000c0011405002e210841f0972383a000c97f13f6002c04e854112ba00dc081800113b200f402f82070d4610740df86450c7a1a64330834901ae283c10f8ce71042025450482590716159450983a51415035e10380d714160db62c0828881af035c509857d09d50d262a0895d006e1a8c10381bf0c8a1a64308800113b2017c01e8103138e0dbc04a821f141e12ac3bc8a0906e6282c06b836d14260e8c3b9409d801627ec20e88e7013a283c1a4836f06ee0de450489af14150d2601686a3040e06fc321861b0002276436f8133142a09d449e409d91ce00b410386a30002276420f8423037e190c30d809d026624f403280a5004e01144ae81c582be01da099c05500e90276473802d0d46081c0df86450c22190c30d800113b210741b7813312ba274c0228a1702ba36dc50483751416035c50981c5142a09d404e41c5820e12d42b9850d0a560e8c06a80a506d904ce473802d0d46081c0df86430c36071421d812702be05cc4d881331411035e12c83b901ad04ce1ba8a0b020e107c20e842300e61cec380805506920c1449e870703520344079400b93f6081c0e286a30002276420e8919006606fc31d86430cd2188c30d84870f06239c4a9836f0016282425d8db706ae01341d1895d017e057c0038072801700cc35181bf0c86186c31186410d9e18b431d8669038a12dc005815f00e6001c00480bf069204ca005c95d058a285c4ff859f0b520d2405f800b1a7d254e03b807502be00244ae82c5142e34fc4ff478389aa24640de8421083e107410f8ce71042282412f84b90a6a14241b7838b0aca0e9c5054779808610746e8835d074612fc50987738afa105672f84e4838b0714473800113b208bc243436d88b210dc241841506da106a0e2c1c512ba1a8c00089d90842107c20e843b00de08340af81730ee61e0c50b8d1d084e190c504861b090e135425d89b109462c1c03b877906de14cc4a94b07837a097c3bc49b1883a01246db836f00ed121e21c85ba813b027449e41c58d4610740a3815d0876108c0a4803f02ea239c106804d141212dc4d8891900660714321861b0c462bbc49e841d00e601dc0038375017e282c1a48486936301146264541883a108c01f8ba6890f040439d403b88b210744d883588003000425a8a1680030004324863d0d4633b4014802d006e239c4ae8bcb12fd000635181f5083a1504334863b00022c1c0f48a0f090e33b401d802d1412339c473400183ea1074000805719da33cc47384b7141e339c50446a3855a0abc53c89fe8a8307d46b78a0303ea12342a089ff053200240f145418996) (ReplayFast.packedGroup 6 0xa66194814b0916122414786630c16139204ec967001e028411680b908b200c404e8261078229ac539850f075215fc05f88730c4a16343088a6f094a14aa14bc3a70ca506e652d83a914ad02765358009001e002c05c822d083a027453785810372096c4dd88390b1218c439b808d17d506e60058a6f0a26108420f84c1052e128c52684a7098e085427281298d3229a204ec00b0a2600c405082ad0842107c05d86210c7e182c53785810fee26ec26082970946293425384c71c7d0026007800912c628f401880a1045a02744d982990c86188c05d8031045a028404e89b30532190c311841d086e04a40dc8a41017e0e8c1d48a45144e260c021800b07250a6615685ab147106e6094822d01420274156859103720a6428984bf1b8a0c242a142999366361452241cf8dbe18ea0dcc9b3006202841d183b5148a148472c8642825308b4050809d136600c41568a3f096e071c31d86430cde186c524833f130a00c420e84270b460e9c39d8a41021204044778941041239b40948aee813b10e451c8a49013a28fc09fc3470b750276018841d12b235c41d1836f017e18843058619013a23bc10981c4813b0dbc20e8ce7070e290c52082150b0213aa007c009014206e404e813f0586291c4ee800f147104fe04e81b9014208b420e89e314ee29ec52681fb039e1c9c53788f5027e339c53341bf94be109c52a409d83720ab4004809d0142291c4ee89b3120207cc41d409d81420ab404e89d1136e26a4007c901099a003a04ec033053218ec2d5809d037d0a660508421084635ac148ce65046106e600480a1055a06e44b3896312e6259416189010532255a0dcc0090522028415681b9052e2aa452f89d512020a6633885aa852f0b0c53d41b980120a441168421083e107414b81b9058629bc26a821d097a04fc46e84a314ce25642998d5a8373002414b80310522028415682d10532240432b863f077606e44db43bb866a0ab421084230b5625dc4df8329066e0d2617f82aa866f0cec43043358842108c17382aa85330284210841f14ba274454e85ab09aa18ec6b582350a16143c25184b915450a5e21c8dc6839f129c53b8a4d120216840e74291814208b41568a47147a240432b863f0c1628e42d589b314920a4452181bb8992129c0dd42919492135410e84bd027e237451f82551ab5073e26481bb842a36f20dcc4b5038d02760f989de801300240de8dec801f35fc55340099bda06ec171800f00120f8414b800f001206ec17182ad013a0a44050822d037202e40e7805300be09cc4b488f9171a00c408c821315de18546b583350c050a4617182e1014225cc5448aa902320a4411a83bb0cad0a462878aa304aa0cdc376409d801e00240dd82e3013a09d41388a88813b0b8c4a882731291002614b800f055a02740fd829105320d243068d3f001204640f189710c9235f437543498c9a1964553848b1ca50a6614882ad12ea2a9408c86eb0cae19b43258299091a2a9a148c291059a0954243800b100225cc5f586cf1211027621c89f713f2027414d89f4813b08b420e84ad013a15fc2be89ed13e204fc4f583851ae1027605080d90cba1844287841d0921003e14b80a1055a240432b866d0c96003c1a4895b013a27e2248c31b0a5619a44f5434983f63732007c0a11202196c2a581bb05c6003c0ea81d3069213542434349814208b40dc80b908ba1164210841f083a108c25188dd0a660954513896714c6299c0188119067e183c029877b004d003e00780a11202196c32b8511045a20846ad821504260d2440088fd068e242a1a4c0a1037225b454680310232124454f400f83e2087405089010cae14440dc800f153e15dc733400f8cda167c739800f023225b425388ba852f028415682970692240432b866d12ca046469f8a5e8923167c19f84b30c1e1a942638d6687c3298c1398a76869306ec1718a5104e6297219ac49104690a5e4db81bb05c60b84050843913be294414b80d91202296c52e829b801616ea14bca4d0142195c32d865d0c9618a433c8987066a0a5c19285d90bd2297428884cd13e6153c47885770ae6296452d825510010a5e0c381931286016406e41bb814206ec4b2829b14bd073e22e8459083e108c26c827503de02dc0e741bb81420ab414b86a703750a5e05083490d4e25d42cf82ad07c20a5c4ad827312d10d261a4897301422aa414dc29b0d4f183432c82308b5700cc10381be8aaf085440343498142240432b83490cda0ab46dd89748693028448086570cda0ab40dd4347897a155c09f834703920d246d98a228693287c20e843b02e6257c47584270f0d0d1e09f8557097a0d1c1a481db1042004c02585ab084e236c4b282010ce6256a2d5c41d10c90d2612a8a22868f155c09f80b9068e11641e1841d08760d240b9895f143e28c447587928693155c09f8349017237aa1a4c4bd0876076c025817301ae257c164c0b9068e11641e1841d084e1dfc438815f0756296a06bc0b9068e11641e1841d120a035c46d413f8aae0d1c05c84bd08b2107409f83c305920d2448283ab0b56076c438804b084e236a2d5c905075602e400080a104c237ac16188db0da223ba1a4c0b90002107421d85ab04c237ac16181730d4e084c1a48971084e057c3bb4349806a02841a446a78142296c4b28a3907561b422d5c0b9068e))) (q (ReplayFast.packedGroup 6 0x15fc54b40d7954615e4549409d813a0b42007c3ab14cd002604e8009001e000204ec48701ae0274004800101720ab422c8421087606e40e883c3025a091c0ef880102e6071c0df897312d604fc2b9850d038a0a420dfc1bf11fa1b3c52a41bf883a0eac438877d084e06fc0af890a838f10ec0b980b903a210744b88905151e29145528a5b0062109c0af8d530eee18ac10e841713e904b605c81b908b207441e180d7083a04b41108a7312ce299c1d5884f084e29ea096c0b90372074406b809d025906f625781bc838b1844534412d94e623d44b38a7714ce00ac25783ab037a1adc35c8d5d0c32188c1a780bf018a001c0968072837312f406b8009000202e422c8421083e14640e7824b176206e427984f10b2a356c0ed83bf002a151c4a5830111ea299c5358375074e211a0dcc00900022b741d18ae9039e13545d880d7013a10742ea89e311ea259c53b8a7b005627cc02b86490c9e1a1c30d85a30371035e06b81f303f626dc06b81ff03fa07ec004800111e22934123880114b1035e0e280d70172116420e81c703ca25646b881d1078227c41c3821711c9079606b81c713ea256c04e89f713d612bc1d581bd0d6e35742d189f8838f071406b81f1013a002400084370872146412584c1039e076c26f80150b260914574830113c5071606b89a9040e277a0dec5730a1a0eac29540d7813a002400081c501ae071c0f481bd040e082411788f0837b13540de8267083a274449c82430d7227342b9850d03ca270c67388e1042626da0f2c1e5052312bc29541bd8842107c0de4243813e00c43118243138602fc0f2c3a3074e0eac4e289cd0b2a146412781e4848718a4311809f083a339c25d88e100aa037c1e380bf138a0e8c6d741e981ae07a4103820b14b107a64e48215136d071e06b81c709aa26ec1058a6e838f035c0f881ef00be26ec10488f481af07c40e381ab001200040e381cf03e207a447a890b048e356c06b88fc83d3002400081c7039e07140f8843b042629341238d5b14be05cc1648a5483a3116420e89591ae20e141e041cf8842107c28c84c10945071e26a81c70426085c52c41c789aa071c481821511e1071e24a81f10012000420f84230082017c39181da838b0ab40048001038a02740f881c711b6084c4b241c78172117422d8459083e108c21c843b0082017c013826704ca090c11d8d170bd606744b48d5b098204fc1e1886f10160c6443a41c58842107c20e848912ae082c104896d11b6099c26a8ce7126625ac04f84b7038e190c31180bf027e06f628c86dc813b0024000826f013904660ff872c813b0464244809d055a07140de41b780b206dc4318603091e244a0e2c9b7128607cc37d41bd813a0024000826913bd06e603a85a914cd046600480010a3e06e404e82ad0842259452c8a4d03be09bc1348a3914be250c4ef811903fe1cb46b48d3e8373108420f84cf097a128a04ec09d001200040dc824704d209b40de89e70652218419d897a837b0024000851f013a06e412384210872107c0fd882103a2128c26785ba837300240008269013a0024000851f0842107c0dc84a303a2075425e81c5104106e64f181bd099e0714263809d0012000428f81cf04de20844b38031128a06e404f89130b12192427d861f0d19073e0048239000106f6004800104da06f20dcc94514de06e453941bd8012000413784cf098e125404e845d0842107c21d819d037a0724559880914c506f60e28009000220840e989e31042107c21181bd047615220e2c1fb042a27c20dec1e910c6197c42e8a62837315f433b413f92e20eac4b5409d80120004168800f859e0bac51940098172002409f809d001e08b421c81b9037a0a6c13041bd92ce10e42dd841d0876163c40087b102e618c20dcc2d1001304fc0dc8009001e0ab416181bd0652028414586630cbe18fc6b585ab01b2273400589c9042a0a620dec335137e16ac1038424827f003c19f82ad001206e409f82c3045a02e412f8335037a0ca419b81c50b5625da0e2c0a10c7635ac06c899e837b02844df8a85039e16aa09fc2d1013a08b421c8a7b037a04fc53341bd883a25646b883b5070a29cc2be8a6e837300240dc8a4d058626da0dcca4d037a06e42b6803301420ab452f84b5038e18ec3218d6b0c4602fc06c83a31cb6296a0dec1bd001e08b405c84390536097a0dcc09d0012003c2108423037207144b28a5b0b16002c52c8349083a21dc41c81bf076a25820e2c009001e08b4156845d08b6071432b863f1cf607cc51982f704e6278a0e2c009014210842118290837300cc05082ad0962073c0e3409d8012003c11680b9055a116404e82c3068e0f0412f848907760f840e281b914ae0a5c52d43e1817211641e089cd138a0ea414bc57f0b1a21ca0e2c0a10b56081c31d86431ad6188c30d83e101b2028420e8971152602fc14b83f519ce071448243e18142107421d86eb12e22a4c2c680bf01760a5c3188ce702e50eee1dd8a9913922964548850f075215fc1038d58877708b405c825f0142108420f83e1042a0eec41084c5044a136419a84a30a16122c73a87f68917085405089cd138a26fc2bf8298891300cc018895687c306e433a8a5b136e143c1058d58877708b405c845d08b2107c211821510420894115805f0086009c13a80b6868f003c19fc4390535) (q (ReplayFast.packedGroup 6 0x226a0c4cae7024e23cc2148477115e1e2c44b831708a22b6416c8833031221aa0c2c5f70be210bc2418ae702820612149c0110bee0a4a172c091161d0a4e011859e83130bfc1a941858d3e1004207840b068e383449d8495092e12420c0c0110bee11c42ae416399c630f415b8cb0802310d42fa8010803f28a47244011804610d4238801f03b611b42f68ae7024e204428d869f009a0d0419388ab02c604dc0c08325181e19d439e808d0de21bcc43d8867110a390c2ee82e506aa18cc14982b3074626840c28b411612227c0158010830311d4433837b1131058e455851b024e1e240b182d510f5007e236801f0bda228c408851b114e22ac0c4873d050620c4215878915ce0604433830106a516de54a8346852f103414b45ab847218c20a7c14f0d95152618b86ca886b11b42d4412b8c1a2a1a011c12b0bee008c217c4770e7d0c762fa88a6825b05f4096424595e21832095c0230b6d00962d986db1a761b22011c0230256323432a81a5154217dc2fd8d47114e11dc44388a11136225c18a8e51004904ae23881db025611b434f8341048a1e22095c47100460c740954353827207242a488e9139d04ae23681db0b5204ac0c0cae7024e19c40b1818106a60d5623a889886a724fc433412b8ce204ac43d431d88da11c41a981db02ba03ac18e8d2d1c950d4e37a83270b56219a095c12b058b0b540b1c869065a10d421781628047008c16285f108ea2272162c2c50bda008c46a418185b220c2011c65508e206045ad8355004609165738137121906060c08245058b11b4455424588e2091434380eb064634b42f1846302f6392c2d883230bd60d4c20e80cf003203ac23f8ae70d121a7c0ac8ab308920e8403082c5058e043c1da82628d130064600468788e2076a122c1db0bc603ac1918d2d0b62118c0bd85eb0ac20914725841d0646293c2d880eb15ce05042148279003211fc6e584da8bc70c9c07583231a5a00642d8847f032e05642f181c50bd5178e20e85e308ca392c1cd8c00830311c40c0446f819e038c1cd823f0d2d0d5671788d883030c9c324801902ae05640c0802708de0d5434f467d8032390a33cce3d035e05c229ac5b30b5e14d233ac83105a621ea338c315110919be00c86d88cdb13ac35780768b570bfc2d5433385aa0cca334c0cf1be9135e26b8d3c87b7060401340d187f60f6a065c0cb01a2372c6fb465982fa0c7470f46538032214a326c40b133916ae11c817d01d62bdc18e86491a5a09e417b827f02b216ac26c8d3a8c9305f418e81968c7714ec425463193c22222279c3231c6e0064279428186460a02315c32102fa0bea1d8c3b108c9183e00e81511c15183600c8ab28c0729ac537857b14e516f60aa89bc8b6f11b439e45ab924221b22d4c477115102d61f780b48b4311b43c4459f88ee204a2c5c3a31195148e29b859a81cf039c036439d873a148a2c4c15502e9157623b88a48a93072447489ca898b17fc237448b8aea326a237ce2f1145100e2f48bf087fb117c1df43df811e241a0c0c0c9073606040728a7086f70c0c245436996b2365c4f2432f81a227f2121c533047a09820ecc5b10bd5068e1db826282cb0c842e4817d088a110c21b8c591ba903b619788690cfa10d42178164816b1144038837a815702ac07680b50032100c7208753021d02ae05a85490da6068c2ae840301da0da400c86c1015607642c98243038620921b4c143098a011408741d9926e0764020858a8487083c3aa8041126d02d62a486d30346090c2cf85a101da0064201810f0b5215741fe83df0d820da47258147038611bc4908589016911be12e885908de215a2d4c047189d168608184c50aa6098c2ae80ed0aa600642018aa107fa0e7c56d81c30fd6216a2cfc5050487100c4be41e5848607943af403d822600f408841a381da100c0d18589863a16220e7c1cf1051162e076810f019a248454d896e8b13157472341a3834617d4185454f96d6325415c8c7c8347068c2a4c55d01da100c1ef86c108c22b3a2a3c6e904f1150e02b84cb1c650cde1bb83368a5b087426a89da8a4300644714519857e2eba288c41d08c9142e62688fa89f70074009814889e703cc0cc44f1808a011c40b44e5899232ea26fc4df16ca31d415c8c7089bf137c5b382b118e5137e15f82b316c5137665f8ce105663462266c1230305132600a8b74898f0acc4d944c582da00fc0a144b596221192259cc8b19420acc63f44918ad62b42247c5670b6e2a1a0fccabd03f22afa246c2b317e5122e2e18a348913012c4a6849903b9107e0aa8a52882f102429e83c487c3040c0b843bb895e0cfc344852c863715f418d42cb828e2be4165434f869e0eec64382af184d0eee15e82b318390d3e64a8c1f056e31f21a4c43909da1b6a1a3c69f1b062b9a19fc4af006a0d2a19dc76907ee1daa19bc2050056137214fc29f07410cd626082551b650b3e16d834c8593392c0a342c3838625344cc429b977a2f5214cc0131bb10a5e29b8291819e0f02121c13102561e3a0f4c0151ba5079609787da82df1b640b741df89ae0d0a0e2c1c50be211dc23587ca83b711b445141cf85aa1dd20e3c04b189d07160e2846d0b7a17c445441c58b7a1f3a0dfc4231c2106e60d38df2827f1eb423b886a825b0c746fb409d832604040d740098012027206bc0d70ae6) (ReplayFast.packedGroup 6 0x150a1fac03f0a150d2621f834887770eac1dd430983fe36220f0c1e115a903ce00c80f2860f11a43e24305860e0c1418486f0860f0c14183830910c10c16182801107ea1f3a182c3f5060a224a2f9c537019e10346fe44938ca622421fac07908d61f2c23583f50925151e282859a860b17f41824475892611d21e4c81b00221e6a182c54708ea151c24983050792151e2a3830510bd151e03c86010be615142a3465380221f2a19dc33b0ec517ce2a380110bb311ac3e745478be601e4448846b1125151600884748927004403c889088eb01e43e543f5860a0f2603c8866867b0cf43ae4355824e2b9c0f2433d85aa1eca18ac01105090bfe373833c85e7151c3ef414f8e5e09fa0a0c05d00c2351203cc7cd0bee17c43a08355028201e40a782f300221be43ff879d154219543f987ed05fe32343ea42ff87d6153400883150b0a0f24370867b0d2a34e43f380910f560b646bd42f386aa0bcc32a870685e70d540088797028317c41aa814105fe0c341798706861b1bac1aa42f386aa00443e88355029e102c32380fd030e1cb451b854b05e50bfe03c86ed06a905061aa85f702821bec1aa801108e61c420a0c3550bfe01e40c381a90282265417f80110e250bfe00887010e31050600886fc822711dc3a340798bee044c2ff830b06aa053c3a0808d011e17c4468801105fe1ffc3f687ab0fce0a0c1fa84e300f205043f942ff91a20044646830d05fe11cc3cc430d80221c5a17fc1a711a20c5c462847300221ee43f487a30a9a0b4c14185da8227044c37584750227044c2ff85f10de62252089c74102260bfc0d38647029e02342ff88d10ea21f0449485cf0ada124c2a283e51249044e0d38e210ca617fc2e7830d029e069c03d8085011a176400c83250226006407f845188a2009a089ce4302251d4600888608e9300443df47418bfe1c3e38580110e711a463a080110e1d0d562ff83550f8102d6271869101691cfe6d38bd905822e820f3c80503ce20da0a7c73f029d11d62ff8474829f17dc2ff814f11251cfe2ff8477029e1f02118cb2718da03040508d7704611c9619180eb1b9203340cc472380221f0a37ac0110f65053e37580110bf617c439286f50fa2195446880110e461d7400887b3029e1e5a39bc54d0ec91c8e32a840b11a2004445387230b9e0044193830d019e043c077875d0e5b00443cb87010f8d1cae00882830e111c9638386ea8e470bfc3d6471788e61fba383c4730ded1c062a682f2829f0c5c0a746fb80221c5a375c5f70dd51be62fb876c8def00443e2410d81d604320d0c1a11bcd1bd6008870a8de700443e846f180221eb2376c0110eb91bae00887ce8dbb061c0d646378496356a1b9c3730db90fa61f4875687cf18dc46688d307ce235a36fc12105451b766828aff06ee33f236ccd73074234aa1f6c8c307d91b4e0ab8cbc8da3005c151403b8712010c284803b19d2388a004c00914451a1e0fd81ff19a908663438c9b19120864575420b84163084575821119351b3e27d8e0481a706b45f740a98152092406946cd80ba2b1a2cfc10317dd0256020858f0716106404a859f12551b2e42080110f511b2645f80110ff51b0625e8b0a8d7f2e2c52641f7976a10620fac1f515c231820fac1f503ee2dec61d41f595ae07d457a437386e633fc1bc8afc86e70dcc1ba8b008d730d8c66f416b82d6112200dc01b002a025a357cda51ae91a9e23f8ab88d4b372c0ce40c5808e013c1e140c18182000c062469781ea1a5c6d140098012247a04cc0951bf6026234bc06301e91a3653d8a67084e259a343c6871602084c66a4687842e085457a420b84162b5c10b8c488417082c1048b008ceb0dbc1ad45a986ee16a2338c36f06ea37846804633820e2fba318c05501bd18be2bc88a68b3f016c2cf462b8716017c26a8095081a14222c7c38b0b1d178e2bf88510512208c72f45dd83fa078a2dec121089116b61c28d748b1f163c2aa45a9805e12a409986af14210fa61f48750831300d41d581891abe03122cfc0ff01291556267822116250fce2aa83f707e515761b983a7095202f22aac75107f21d222a4c8631b15151e51587e08a371f0446387be87db0fb446483f5119d124e3d887af10d5124600888288913047c72b44758bee224a1cfc39f06aa17e42d444518476151c13f439f86aa0e7a21ac0cf13450d562fb8354885f1c940388740868334ec1a043fb87f63702214c3d30891105e008888288030064602439f802222421aac5ff08ee0044449435382ae05e40cb41139356044a0c8c19108910d0670d82f6867f00e4249430180320e7a0b0c0c902c1059623e81648527033c20b42418b9218aa0dcc2c7091106261d5833e830b13143ed4181809239ba03cc54d00f234e20b7cdb5004505862068d6282731554120839c8047054c0cf8aaf02dd004600885fb00220604011813902c2229c23b85f10bee22bc34086f7050620cc39f886b011a06e40d3891b02ea04f42de416188ee17dc4094141834e231209cc011052604e42fb85f108ee2704457887d0a921e2a09cc8a70302004457381390282008c2fb869f0be20a4c479818508ee270444388af0f161afc6b685dd05b216b431788330e7e21ac2dd8e431bb62b9c0938429112e11440b0806f0816033c08741858bee0c9c2f881850c8e06a40c4847708ea))))) (q (q (q (ReplayFast.packedGroup 6 0x175a148cde50b7504fe148813e8d931b2409f45238a4604fa17ac2f5027d1936326813e89b3136409f46c58d8a04fa14bc297027d068e0d1813e8be717cc09f46c38d8604fa228c451027d1a9e353813e827304e409f4435886a04fa2d5c5ab027d1e2e4c6813e8c6b18d409f46538ca604fa29ac535027d181e303813e8197032c09f46698cd204fa32cc659027d090e121813e86d30da409f432f865e04fa3c4c9a1027d0a4e149813e8acb159409f40db81b604fa3c3cb59027d1e0e6fa813e8f0337ac09f4779911204fa3b6c9e5027d1cfe71a813e8a33146409f425184a204fa16bc2d7027d14ce299813e8a6314c409f425584aa04fa12bc257027d072e0e5813e83a7074c09f425384a604fa181c303027d0926124813e849b093409f424b849604fa123c247027d08f611e813e847708ec09f41c9839204fa297c52f027d14de29b813e84bf097c09f453b8a7604fa29cc539027d07360e6813e83ab075409f425b84b604fa063c0c7027d0336066813e847f08fc09f4725946a04fa29ec53d027d033e067813e8e170a9c24c849d0b5e14242dd40f181e202da379c4fb0dcb17142dd46db8eda305c60d82b318311b6614c8e5c88ab147c15a401980321152364c0191c350bd600c82f482df00640b746c580322c32361c0190e49114600c84508d4f006436c46a580321a9a31dc0190d49008e00c80228c6b006450e4535803214d2303c0190c75032e00c80ca804b006401245c580321b6a1a4c019069116de00c85b68b6b00646e5455f803229f229fc0191459146600c892089f7006437244a38032375a248c0190c0d066600c8198891f00642af4471803235ca237c0191ac910ce00c8d2887b700642e24321803234ea187c0190d850b5e00c8d2a856b006425140278032009a131c151089109662228d9a8473098c09f41cf847204fa0b5c1cf05a60b5c3c2412d903200443cc406386de1422028c019088210ec03186071a92009a01ec051007a2b9a028c03d0bfe0c2c03c877908fa04b402883210f0210cc0a9890f02e616c42dd8aed00161b141ec816a80a30064096877908fa071401e85ff061e095412c830b00f20ad417382ed0b6216ec2f584b9099e002c2898dc5094636c41508051035e0ebe1d783db057614621edcbe905822e8a028c019099e12e41ef817300a205541ed42b5807a17fc1878255102d093e39f846e825b00f42ff830f04aa0c1403c812d035a093c23781e5056a0cf45d1446f96922d2c1578b42849f0c3c12a830b00f20b9c218412d8ef200f42ff830f04aa0c14096824f067a2fa45d182c1075d093e0f283ae825b17fc187824f061609040e2825504b201e40d9847d0b622bb400c851302fa16ec25c84cf0a7e002c2518db108de0a8409685090d7a009c0448050825b006422780511b9604b2218c1ad075e079421882c105762fa21d7c6f316ad08c62ff811389221e7a01ec03d0bfe01e43988600807b17fc03c86010032123c26783050972144c25185b51b8a0e8c2ff830b1a76249c005830f04aa093c12c8af105da36c434f8a8b007a0ebc713403d823e0c140a4803f028e13ec26782310a120d0c111844904ea059c01e870b0022044a118c6a906160b8403c84710e8a08c43bf863508ce27bc364477f8fba1df623381848e8b1f04169879e88e301e424984711c5d171e3a28742891f123c2ff830b00f218042e585b515e20b9c2f5448f803217fc187830b00f2171c31d848f0c01171e25c85ff00f21df430085b10b8d1df62ff830b063e1de23bdc4c7136e297c15b8a38898f1dec26389d48ef70abc15e8a488ef301e43bbc5ff0c011dd63ba8b2f056e2caa3bac2af057a2cb23b9c3050f651db63b68c75055e31ca3b6c2bd056e31c23b5c2b917d11d363a6876b196a0ae467a476b8e9a0afc1588ccc8e9f099c085474d97322ddc1598b808c2730c462982b3187d0fa61f486130e9a0fc43a7474d8c261d3212ec25d027d0dee1bd813e8d0719ec6a686828ebf13b424b475780323852130c261027d12362468bda8ea70c9417f8bc6827f1eb4236813f10cd066e0d9819a8e8f1d1c3a846eb80221fa22bdc0c91ac515d62ba8ca3195215c465545758dd615ec2ba8cac8dd71bac652475191ee15e42bf8d208e8f15dc2c08d1e8de71bcc5a54741856e2e8a227c0191c811136227844d0ec1148e20685228e7b0b5c3ae472f98ce32540f981fd03fe311c57d855319e117fe2fc85fe8e5b0e7c3e542e586a2102417245d98df6176238bc8a707f21f0a2ffc6fb0bfe17662ec87ca8e2713dc541445588b611547118d728e0f1ef423688808b4316843ae43418af6326a17acd3b0c0e009c17a82a10681162604085888e031bec38546fd8d8a3922368c6d11be11bee236839e89b311841df825707790fce1f9873c84ff29e413f827909b21ba46ab801d1cc1068e1da81a28df30fc438946f3857a2d0a378c41d0d3e28a42dd46c58b721b12375c56f194d18ae2d98dac846f143c6a88236803f12ec00f421f843e18aa373c305129d1b8603c8922867b004419e43e787da0f9a34ac02b05f916a610b85a88273173409c4653860a251a197c305065d183e18285d6859b0c1416642d1860a0b42187c305061d0c2e182830a8b7f16fc70145b79b02050a012c4390049125e24b85b68a87108c307450b840a) (q (ReplayFast.packedGroup 6 0x30d428684ad0bfe06ec35586990d62199c29485cf0aae0ca461682e906150b761d482dd051e004406086210c4a182c308841485bb198c330860b0d62105206ac34f014e035211bc999069e029c1898c350ae630dc06ac0d503f609a460540d584de2cdc1368269185a302c1948a06814f266415e82af06262c6c25880a7094600cc06a823718e60d3c10385731cd6333c321863d04de188c3308b39062a0bf211bc999062608b412f40d5814e128c4cc831316360abc15e8c87006612c41038e6b0c86188c42a80d500220bf459c40d58962081c73586430c4600cc2ff807910aa004419480c117b233041d4809d1989029e4cc8313163617fc15782bd102e09341a786db040e08dc053830b05c2035426382dd167203e45ec42dd85b60b72263cd23059e2ce206ac999102e17fc185834f09e2093403c82ad0ada15fc2b98601198a333c2e482410bd2158417d80c7020e04742db40a7857a0abc4cc831316360d3c12686db040e08dc274850f09e212c426385cf0a5215fc66285d3014e03540838bd889d312c435986b71ad618fc1a68e711672232c579423793320c4c58d824d0db6143c1a78207096217fc1d182370616173c2a284e8846f266403c82bd055e17fc067856107460c4c58d824d0db6143c1a7820709620b8418182410c0215b4001c52b046e1adc001863f15bd15860d78bd88a9b153415e82af149515364eb82b31369128e3ba84a2856f298415b89b88a8b1acc35b8d6b0c7e349400182348a6b17fc3c244f386061802260c4c109e6324464182b116dd13ce279852305622dc42b78b6c8a47323c2b78c9289e732142b78c80898313042b9857d172a33241588cee898324b426082b1172615dc5cb44c1998e15dc665409786de025a251cb2305662c9224dc16d0365124e1ed85ea890311b424043c98e52349219ec0790b8e095419e83c889031e5412a87a08363039c03c81b1075d109e0df877a830b2fa43a08bd2818700d42ff85a3084e1a3c31280c3002206121e7c47b079d118618282ed02460a8a227c44f16be314c15f8c3e889f113c5c882bd16fd113e15d82c119d50c4e1898593062614d42dd444d899e135413d44358bfe0c2a1fccbfd17520af45f043f788b629e417d439f873e1f721ebc31f02190cf638e83f90e410cce00887c6864f15b41fb83f10dd60c9a189c5d5007b00f407342e5914e0c9c17283eb06250c9e3a583f111610c4e03c881f04aa22e2172c079103a095445a429780f21c7c3a1825584aa17b42fa8545114e095414b833300220c9c073833d0fa20c4c65784690e2e1d1417287c4852f15140088296867b1514199818700220c9c0738079035e1c642348313195e1a046fc87110afe0acc29e8c0684ab0ccc17082548667004419987cf00f20c9c235849286670c0c3a44255864e0c2a0eec137004d06e6008876e821b16c470340e78bfe039c008877281cf0c1443c40db8b6a039c01340c9867a1f02062c02308fe03ac1918567018a032406d824b04f2159c30384210ac213042198d5681b7008c2b380c50192033c19180eb0ac21cfc130823b01b6013c261863b0c1a0f6c21984610b0e35c41d081b915cd036e06783c50046036c0848567018a032400d84090d820984134879b08da1d543cf40db89e6010436140c980460c8c0758d2d0ace07340e483db0cb20a8c12240c5860a008c19180eb0caa2d6c067824704aa09e43cc80c908c203141e185b5061e34dc6cb40c981d611fc0cb863b0876111c0e58d56816b1b4c33740238bfe0324023804100460694205810c8047077400d80db0192013c34f804715c6012c00b802309360c142ea86fb078a0f94453877f089a0ccc3b481cb01690cce37d84350d421b1c24083d70ec20ccc3db43d78df61a6c35086930d8e0f5c2a6844e8937006c06d80c9009e19a2240c76506661eea227c70706661dba226c283089a072c3d3444d8506072c196c4670f4902d619687f10fca1e9c09f80b4865b0cb43f883ef0fc90cb61fc83f10fc5077600d80db0192013c149413f8ffa15343f840c98036036c0648409003611fc29e82930f1204fc2bd84c3114e11641cc85b50b8a18ac514856b02c1036e32a86008193036c00d869f03ba14f4067878901920f0c1e28ddd08c20e6c2eb88a706061bec3bf83e501d61bec2da863b032a0c440cf832d0cf619fc47f869d086a1f4c3fe85850fe10cb619e832c886b113424040c9860a175c3718e3b1bba03ec08380c90b6a065214bc4670f9106160c2846d1179077e21086f283bb14f432640db81b60324071817982f608ec53240db803635c432a86010b6a036c0ee853d019e05e46d5860f1b2d077626183b502f2365c182860f0b6600642dd4179803a07243778e4a81b735c400d86550c022b9c20e84c308fe1a2401381dd02f2047c2df80db0de505862ba87470afa1d4206dc49b0732128a00dc47f081a03ac29b87870be6033c3c984c3021e006c0b0844f00fa024411085b508461abc6b8852309da077c3ce401b81d61034067810f086a067c3c384c30f2611fc06d801b1ae2025c2da8061052e0e643cec5c51a85036e29b80cf0f0e365c1828261047603ac20680cf0f0e0d4406d8537060a09843c985f304da18ea3cdc65509251e66064817b14c91e4e0238041021d08061008c568b6716bc2d9847105ae) (ReplayFast.packedGroup 6 0xacc5b440b381662cb41588b2e81670afc15c8b2a815f0b9c08640a5815e029412f40a98166352a04ac83f00221e9a041c2830e7101c63ef87d707d61f62036caad15560afc5584047846e1c0c348801100e21c2201cc2051735003e57582011911002e38d82550e71002616280e68003002421c8001071216ea000c0390012003c31b8001083a25642108607076a0d7c6cb8305086e0e4c00584d501a9003e01c80090bfe013c20e89590846003c067804719ce020c03681450366255446f8981130e057c10986fe80db020c004841d008e339c007824912b2108c36280cf0bfe013c261845d087605d40d78095084610dc21d80f300d9020e004841d008e339c01c800f0492256421186c5019e0edc6cb83050bfe013c261845d08b6108421b843b0bf612140418beb03420b1c17c8a73144623d4054806d13c607f436580d70afe1cac306827703ce29fa054c4d511ba17c445382730afe0bfc53f4083860a117420e8423087605140d482cd010602560de84d50d460672041c45d08b610842118437087601b40c988ec808f002401c800f083a256421186c5019e0edc6cb83050bfe0e8c32089c700be020c02381b30bf6180c453404788ba116c22c899712f624d44c0899f130e07ec2f1400f801e002201cc4390d51003e0e884868013011c1828a23008e0c145268009042a084c0fd8a6f13c608bc47a400981b602a404a8047039217fc01c8439001220f42938d871081002606d836f0072011c1828009039202a404a8a4d0a4a00441948a6714c612bc0788781001e247c05e809f04d62512078c98b0022092416980010f46251429382ce81b7011c1828009039202a452685ff01b6210c00887aa81b7084c47a8541131502a622d8047060a175c21082d709ea121a04ac047060a02a4000809504ae29ca054c047060a092c5394095808e0c145268039008e00240e480a9060a08b43c0836f086e025406d8391071a06ac2cb892e81b7002c296822f14ce247c47a8a77128a00d405082131202209c09940a9887216ec1168781001602a41c5830501ab288c526891f13c629dc53581fb05d102a61828a23123e278c47a8a77014207f43934095808e0c1451140098012011c182868d01520254083898a812b108c21b8095071d02a620e873a812b01fc28c4009808e0c14004400f801e247a023c0950bfe036c18980e70c5a02a440a84370722011c1b7850702d6205406a40db8c5a02a440a80da815318b421d81730152036e20e868d0d7e1312054c43707220e3c316804700f217fc18982470152039c1b7843b02e605ac06ac41d12ca247452d8a5503ca00440c440a98bfe117422c8423086e10ec0e5821d02e606b40d980db020202da023c047086e02541c8850716f102562a98486807300e4316845901520f0c06a824b00020ef420283a3083a24444c989a512aa0284061403981aa116405483c30842181c12585ff077a1014203840906de10dc21d832f012a05c427a80390721025620e8423087210ec0a28175012a16ea06ac45901520f0c21086070bfe0ef42028409086e035424d84f5072103561de84090bfe10140d7845901520f0c210824b062614f422d841d08460354078843f0cb20aa44b38a7b057228f2078c01108da230443f8e09117903562ff81af0366117422c8423065e107c078802681530ef4202840907460dbc211843b0d8a02a40418173049200041298257083a108c72b81c914e6299c25780d50d6e35741a5802f11e9035628785ff0a56288c39580d48153094c2ff83bd080a10240d9898a807306cc4c983a3083a108c0208095028a266c4aa84a900720d2c3428d6b0a72095c05489c7133e00041a689348a7311641e1831313150ef622c83bd04ae0efa262c4c50f1e00443b3452f985226d4053450d8e6e1dba274c6df0891131e08f8026895b108c08e8db089471be438a44558b72364221fc6f50f6910be2ca8238882b1bd443c43318dea17f443c42fd84d20972161c2ad0585075e0eb825a85d315e473342518bfe0942169c0f91a4504e62978138851714e4353409584420252012c43f00490a1e341833084eb01e40e189991c9a051a11bc42f0e0908d602d875683ef072c11c41e38a7a0f120dec0a500ca009a07dc4cf08a903563a1846d0e1902e61378110814f029c61c899900f2205c1898c35095a02e4251824d069e1b6c06a856d0afe15cc2be8613186e30cc0c08c2f037a2b4c01781e30cc6197c6ae8d6b069a2cdc07d83a507a20e8c0fb41e38afa30cc0c08c2f15a600bc1098573186e17fc5d08107036605740f18275166e20d41a641e38bfe088c39583150f4106f62ff8565037903564cc80b90946093436d834f014e30e41898c35095a0354169821315a60a2c287865f0cc235ac358834d0a56162c59b40d59332093436d834f18720c4c61a84ad03c6302c1898c3501aa1acc3088d6b0cce0d341438b37065209c461641e3862630d428780d50d66218c6b58235000e078a06ac313186a17fc69785cf06160a24170868b0cbd02e64cc83130172035412f41bd89362e8201dc4bb007506ee27682b481ab029c4cc8313186a30e41a7823701aa30dc0dd8c3305d206f43088667051506f62868c39095a205c29581bd07460ea46178c5d0c250ba64cc834f0bfe0ca461688a705d217d418541bb8626))) (q (ReplayFast.packedGroup 6 0x118404d80a50de2353c0c784e4814b054c192409b81ce026c0b381648137047422b845d086a039c18280790de228a47128d8f1a9e139472b81e3033e1bec1f4851b0e8a3372036c3051b26039c3bd8e03031206ea010c5ff00f20084279404782ae054c16440218b722a1c2f685ff0b72005404c85e900422c2c0be8305099e00a41fb86bd007a011c1f2824100f2097c03685190d8a243c35c83e880db0a84095404782fa0c141fb824108fa039c12f8031023e0484712844e8063039c03c85190d8a243c1d28d23089d00a636482eb15e100862f480990bda00f42dc801516160c1423e878b039e1834545824504fe108415080a50136146434b40158bfe0c1403c8553048e00c40108d97189e005c02582ef002a2fac0b981770882054c23086d1035e0c0c17380290e16180412c80af016209fa014c031060a008462786d105ce004c339858d0ef1005602383050042313c00b80150026365c1298313048e154c2ff809900f216e401481ad08fe01b42cc858d14da13bc055810f11ba0d0c0c8406d860a008462785b9002a00c42ff807908c229e4368830305ce180470380c5068900a618280211b2e313c025842d0052094c12385530bfe0c4c073807900da2d2c5dd8b1d17ca2f7c5f480a1018501b60368b57159a2f440f2821302be00443ad406d857e2c545a28b5516a2028428783ab017e18843128d5d0c223652023c3050042313c0258d970062094c18982470bfe026407380790366011c2f685ef085a0c2c0578b0b06de05ac5dd8b1d17ca2f7c5f4873b0a1e169c1dd404780f217fc0d983050042313c0258d9704a60c4c123855301ce05242b6859914da17d4023830b00da2b045658ac505c21b520a4c305004200c42ff80790c020c0c36840d5878a0e3c21e83631c5900862838305006229e423080d50396087412385530bfe01e42dc84f70a0a18042e983031c560a9436f82a302e6127c00e802101e605241a184490d4a19ac19281ad131d052623d844907aa09f2079c56b08f610a423240d5839608740188253048e0c142a985ff013203542c684cf0bca17a42f6850706160bb40798a7902920a840a583cf07a20f3405b802702aa2b94573863b00f206b4085873b08ce0a5a0a5c079083219f413c414994f211f424782a7003a048470540f388fa052c090814901e609e20a4c1490cfa01e419e81af17922fd45f083290e71052e1828a7908920f646ea8149821e002a06ac031015e17b421a40b381aa02ea018c5ff060a00c40258c4f01660c2c04c80790b721414300855f074204aa059c3050062012c627821d189a026418982470aa617fc2e985b91c0617d42f684f70a0e13ec059847f0176379c0a9844901aa13b41ec818f04f1035624b839d0a86052205dcc4d16221d7c0a340b3914e0c140258c4f1c0613ec2838303043a0c4c123855301ce0c9417f84dd096615cc2bf80b303363452059c2470626012c181832505fe02cc07384dd114e12cc2bf8305189a094c03c851d017635c427283c309da11ec2098a8081770c0c192831300f204dc1a383c1017606bc0808278817705d42c48441004e144405686350e0102ce1828c4d00f22c440a381ad092e2644276403184a60c4c12380e701aa10d42e780b30e9a137c050814b00222b9c0ce80d90cae196c6b586190c4600c405d419d81ce094c05983130e9a091c26f80a10a1e06840d4819d0363141c6b841a1806a06820d4c0e706261d3412384df0a1e094c05980a1060a365c6278029033a068625783ab1ac106766728b7d057232ca0cdc0790a0e13ec54a839d0825052e2ff807915ce0e7c236877c81ab0b8406a410d8022043206ac2530626091c182855301ce02cc3a684df0142143c6d086570cb619746b58d5d0c32188c308803101762adc5c2802b1b2a02fc5be83a3075216b45bf40bb81ce0c4c3a6824709be143c12980b301420c142a980d502960acc55a8213005602ea0a5cabb005602fc1d183a907562c642d68b8e8063039c12384df04a602cc05083130e9a0c142a986d70062052c06a82bf05622bcc661821302be365c039821d00ae317a0a5c0e704a602cc01883130e9a091c26f850f0142052c67280bf07460ea42d68b18829700c4050830501ce0ae463e8cb31b2e07c405dc0bb0022052a0c9c0d50a9d02ce0598b16831315340c94185835a05960c280d7175e0abc2a680a68227039c03c81ad075d043612a8796813317fc27c80e7097a0c1424c80991a4e0d3c25c84950b72140427f810d02ca06240894193856e28ea0c4c77b069e07cc611822f05be36420b2c0e7069e04343bd83051372310c6ab8c230226078467486cd0db20fd445383430ae615fc62283cf182104363bd80d70a9a029c3a28d57055e00443228c1481e30c9417f8162813312f424c8495060a039c40b80f1054a0a9c175801d0132163427e8cb68133126425e80f1060a039c40b82a514f20a9c04c84b905d6097c09084bb0b7210b408683e102e50436073881705d6097c1828a790606005c01080e700f217fc06784310c0205943524099897a039c40b8121002e01e42ff83030c0211f408685b90a0213fc04c8173089206c41ec819a81e3039c18285df01e1051603c832d0f4d03c6152881681870eac06140db819a07da06bc2bd056614ba06ac0d5057e0ac464340d596e6) (q (ReplayFast.packedGroup 6 0x2e00180470016047c572400b8006091c0418003006e0cd40e6800b0106022c07381ed002a025403882ff048a0f6c0ec40958116367c192400b8006094c04181cd006e086c025808b008e0c14588809504e2042c00540958106157c17d407197ae2fec1598bdc806f020c00181cd066a0054453825303e2022c00685ef006e16442908e030b960bfc192875317ee2c7c5fa8bf9094a0b7201bc003048e09f419a8083039a0054453854704f6011c182808b001a0c9414c81e904521b9407f813901e90056004800d00f215b456882450c01000e001808b008e039c18280150135000e0048435039e01c418980e700062d541608c068007002421a82e10156003425880030afa2d4c5df850f006d000e004843505c2020c0f880e7014e0254258850f000502ae0738b4705762f0a053c0a70962002421a82e10a1e1ad432e861108e614a201bc08303e200dc1198d24814f025407340718626020c0f8800d173e2eac5d6857d014e01c417082eb173a0b6c35a40a7849e039a052c267021d026e6c9816481070c1404d8d970105026e023808b01aa01e40d6800d16c1020e0048435039e011c04580d500f206b400683130106094c5b0408380f2026c023808b035a0034041409b808e05ac073408381362f0a00ac313060a044c00a86050105026e5f18be5163a2eec18d8bde81330afc5e1409597820b045a2408b808e0024006843500f2377c324408385d6097a038c0090869011e00480470022224c23b80478f820434004843515ee1c02004c6fb0bf21f0408686fb0012091c18185f90baa003407383050bda146c04183e3008e01c4151834f09ba15f418e40838df60024123800d04ca011a038c2671a59011e10782250f3d002637d85f90f82002438080110bf2033c1838474801317b40388047060617e404180110a361f44004875c81070434380815301d6067c55780b5021501c637d8082808f17e4073804700e20d52041c5f90f8101c6073807900e204bc2d04071824e004457387c8808f049c57380470f9201e40ed404781ce04c418285f5114e17b402381270baa097c18185f9001a146c04181cd052216ec03884c11bfe0c940c783488107039c09885f90bda0c0c28d83050bea229c0938ae7008e175412f800d0da201c4192816f028a020c0c94071824e245c2be8ca1057231fa036c0eb0e01011e09385d501ce1d34181800d060a0a42022c59b114d00f65e9876b169500c61328d2c805304f40ee40218362365a00ac0e700f20612006c0150bfe026418280e70b7200342c685930a0613bc2fa830b0642008440b81891c060ad436480b3008a097a010c5ff001a17d427785050b1a0c2c17385aa801b0084014800d060602aa006c0210052048400685070b7200542ff809900f20c2c01e86010abe0bac1768031088210ec12f804700da146403e8069044501b60738079035e01c2023c0e700f2033c1d881af067a0fe2018c12102b22a2c05782e705da01e43c580cb07ce00c2014c021001a141c2dc80150bfe026403c80470616203430082e7015e00a46ea83d9089210840954029861602bc036802880e30cf420d83f880db0b9c17682eb0a0e0c1453c8e2708920f4c1ec84db04f1011e010800d0b7200542ff83050baa174c18180471b2600a2023c303060a364c18180bf08fe112428384f7008e38140b986ef0686022c036812302f6009a036c0e700f2119451783cb07e6113a023cae700f2011c0388461032e03ac0ca824d008e2b9c132822319ce04240f1806c80e3011c12f80cf00db1fac23a404781ce01e40d983ae805301e433c8112804300342dc80150bfe026402380210baa174c2f68305004216fc27d80e70ef6062422488170a0e13dc18180290df6146c0388163047a097c27880bb016601b42b1818f0b120d0a038c0e700520c1406486ef0e0100a60c483250129008607381890ef6205c28384f700f20c2c300803d0abe00a4578824109f600840d6816d0446136c247839c808f039c00a8817060a011c0738015102e17fc03c802102ce06b2010c16501cd003600a85ff01ce0c1401084350bda01c400684410236011c16480a50546025607882ff01ae029c1578c50801b005401080bf00e210d445385ff0b720264073830500f2030c0628189013602c437e84490a1205d41b1837d070206bc14980e700f20d3c04a80e705060b9400682090c2503160618015004202fc03884350ba617fc1898099060a047c4a682c9093a031406a80f307be0b7a079c0e700f206bc4d38979057a262206ac079012b120404a40c5929a1274284849f0b721bf43788a291c4a1324272848901a9030e00a802100e202642dc830508fe026c058850918561c0205fc0e7060a109a058c0e7060a1274711894d0ef5026e164814708461bc47244071813217fc00a85b9004210d42e985ed0136229c073830500f22b9c40b81bf016202fc23f86fb0dfa388c0b985091b1e28a4712844f09460a4c193833b0fea04fc0978b8305aa01c205fc5ff002a0084058830501ce205c0df843515ce229c04c8079022605c40b981af19ce040c37e81091a62078c23d83ed089d02c6073881701570c1436f409b81ce0c14267809b102e06fc05580b10dbe03ca058c0e7102e0c1424f82a48157039c230881681372c2c267830500da117422b811d0592) (ReplayFast.packedGroup 6 0xc58240f98006343a07ac00319b103ce0018bf081e3000c56b40eb800630ea073c003197103860018cf681bb000c5c340db8006293206cc00305ed035e0018b0081ab000c64d40d380063352065c00319b503160018c568187000c61040bf8006326205dc003166102e60018c60816b000c5e240b380062b0a058c00319a502be0018b288157000c57540a780062cf2052c00305f1028e00182f08107000c63b4077800631e203ac00318dd01ce0018b3a80d3000c644406580062bd202cc00319a101160b0804480af000c12d40538006341201ac00304b60ee412e402f882e1efa016c00317b500ae5738ce6802b000c0fa40078bfe001c387400b80060972003c003000e344464e800b0472014c2bc86331a0d002e001800b193a001c00a8c6b04fa02fc001800b167e016464e80071a222454327861b0c52014c2bc8d07049200d40018b0300162cfc59a810b013e2bbc2ff86e101ba057436e4015805e000c003801500a5001e001800718d600ac016802f843a000c5398a7508a900b60018d0d000e31ac05d826904c2041c6838c9d0b02014a015c003000e0bf463540078006001c5f7401b8242046c1664007800600b40838b3502122c0c0158c9d03fa002c59f809f04c208e400d8059000e015c099807306de057436081c901b6335c0af8b89005e0a1432f81b7022e050a017c003005d015e30b861b0c3e199418a8694805b000c00d800b000e29cc53a802d021e08e413080410aa6155425e851f055a0dbc047807f07060e2407d85c50b3a1124041823b0b6a38a2016c0031a0e006c0058b3f193a040c58181fd019e015c0168c4b049231ec35686150cbe01dc142801119ae0b5437a81c90f3d00b60fe8059005a01d430a861710c618f472a4057800619c2029c007114d006e0018bef0006343400d8b03193a002c59f811910c6197c0ff810906da341a017c32904da33ea00dc003193a002c59f81190c9e18a430d81ff00b201bc5f7801b166a043c11c809f18820cdc57780dd06de34040ae81871aea102c057401b8006002c59f81190ca21a640ff84cb020e341c2c0837909ce129c689400b8006014c00180bb01f209846838c9d000e09bc3178d10800f000c64e800300162c0c00d8d0100ae341c1ba802f000e02c40328b3f021e01a40018b0300aa34046838375005e15b468683950b36085c099827304d2156c30a8cfb18f6213430480a3016a0c5c06e4069800601542b6858d1a220f1c05c81330c2a186c30486270cca03843188551051a028c6578329015631ea032c00300ae002c00380b30149015e001801b1a02002c58185991a1a164464e8d110b522cfc029c10117dd006e001800b1606014c02b80070162006c53a806500d601a406180c51896029c12e40c59aea25646c68d428187000c319805680cb012437481ef0b361254208835a80a7001c05886730006166402b8049193a16346888d0700162c0c00380b1003a014c0328301167e0f1c41680b98006082462582491a3631ea02bc00b000e015c052c003014a098202bc003003610446ba82388017000c005803582122fba005c00b0e6a001a005c003000e09a42cf8260800f000c00d8c6b00ae2c0c0038d01179e343464e81ff099615b442880b8800f000c63580070006343402b8b03193a00d459f80f701fa03fc0058260806b12a42b68308800f000c2cc8c6b00ae2c0c64e80070b3e2cd2003c0031a0e15b41d380350b1a344400380bf83f6335a003cd9d0512001c424866280af000c02b81fd1939015e2b6800300ae283464e40b1800602c42828d0c8177000c5f740b1800602c411c859f00062c0c00180b1189600b464e81f10ada10946dc40b1800632742b680b11606086c1108c6b1a1a19dc05ccb3f01fa2fba058c003039a036c64e81f1003615b405c828f0cc6182c05d80b11a1902e600180db193a006c66b800303920cc40e681f10ada0b540588d0d017219b205dc4eb0173000c1b7837706b6340205ac28d1d0204ca059c0f917dd02ae1328cfa8037000c00d876c814f000c0168d070ada34342cd83790956142c053401b800617ec00d80ab193a02cc05740ab8006006c2fd8787015602d46868ce7085602ba05ac003193a033c130840d0ada13842cd826f167e19dc05340ab800632740678261081a2c0c70b8a19000602ac2b6858d04ce3444635854913e502ae00181fd015502ce001815d081a341c1d1856d019e0da459a81f1011a2c0c0588d0d06f201dc30b861b0c3e19940608011051d02c600181f10ada08746358057141902be00185ff01a502ae1338c6a814f09a4635409b80060dca04cc00317d9025600182388117000c130408380062e24689833f1a0101e66d88a26806700cc1e44023835a008c0d94071893a12642388724808f32642458c9e807b0aac153823f03a6009a01bc0370afe0d0201bcd050afa326200acc9d1a1a15dc688400d858e2892005c0b90b3500262c48028800717fc03c8047011606b40058003010607c400680e70626094c1238009002a00dc04c8bd0806f00dc15f8be317ca15f458e81c1177500de6018c070afa00da00acb53168e2d545a78b15168a2d2c2be8014806f2f446038bc117d22c845fd801581420ca470c80d88013002400580e7002a0b9c21a4015807a00545ab82b117b1005615982bf1691)))) (q (q (ReplayFast.packedGroup 6 0x5240f240038a7a05bc2e08003019e05c404a84c30de506ae29e819d819e022a0cdc00306f60a9205fc0bf000d063613480c4819b03340ce418592b2089c066809482d3033c11e8251021d058e0cd81d082bb0694323415b8b2a1354031413b9c42009c09d808502ed051e7108027030a163c0ea83d70476087c0c684508033000c0b786e70b82075400c86e481b70554127406582ba01a403280db0b7207f46c880b881ef08ec32940e3876a19d2059c4cf00c500ee10186cd032900ae01d802a80b708c401ec0b503ea00f4059805b01160414071805b045e2edc5e681fb17c9038e07b88a7045e02d42bf8bb303f62f8202dc1f100b621140b1405b816a0854059803d00ae154c0028041097203dc11781f102d2081c2c784cf0a26044403185c500b60824047844901c606ac0a340e38242009c071815a840f08bc07b88a7040e08d40fd8bb90af22eca11aca0517cd081e059803d045e03fc13e416982d225ea0d5c58f04ee044207bc0b3042a00f42c9808b0b1a08bc07b827c807b06ac01e8163845e058a01ec22f007a25ec4c0816983f6261a01ec21503e201042a984bd000a081c12f8e21046a018c24e84d11c461b340b4803d059908d610a82490082154c002820704be388411a85990221097e10a81f11b52025a103c2150aa600141248041097a081c088823504c2046c12f4261842a154c0208249040e044411a826102420b32130c2150aa6001425e825f842a07c410686fc84bb1b3404b41ab84ba02d2061c21503e213540d580c2842b085405a422f816a08bc12ec1f5016508be1178215813208540164147828e028c017425b812a05ec25c806284b307bc29b859a84ab14dc6d54253811201fc187425181ca03a4237415f82be08f4323424f84061122126c1750c8d0456087811500da06b2123c23901de043a121c1e1032909060c785ba822b0454380421384261c02044c0890e0107b60f6870081230244380407f80fe1c02047c08f0e01033e0678700847f1034380423d88161c0211cc3ff0e0104060808700820f041c38040ff81fe1c02084c1090e0104160828700810f021c38040ef81de1c020d2c1a50e0101f603e870081ef03dc38040e981d21c02071c0e30e01031e0638700819b0334380407b80f61c02042c0850e010396072870081fb03f43804237887a135a01cc06f007108ce1568274845b0dbc1ab422986de0d72113c36f06b106561c98194844b0e3c0ca421d870a065210cc3870329085e1a88194842710240ca408981120652108c37f0329083e1be8194841b140c0ca409181220652105c4f5032908261c18194840f0e2c0ca407f80fe0652101c3670329075e1b2819483a31bdc09a41bd8dda14d20d9c203036500460eb80110fdd06e60dc81bc831f141c0ca4175832a103c380408d811a1c0201bc037000d045e0e8804f022e376c6cb411792b2130c57381d11aea0b1c0c7811702ea13d4145418f9aea0744261818e83a3130c0e841f3925a148c2b9857d19dd043e087870083a305d42dd41bb8ba236aa03cc04f092201e20c6ce010361062e0c5818c831f13d423840f181e206a20c6c18d031e0c3a0d3c1d107e206ea0c9c7cf0022064a0afc1a70e0103160f980c502be03520e1c3330385081611581590461080e0088758833f08940cf41038206001a100c7310eed07060e080110fe107be2038194822715f400341038226040c2be80f8815702ac0f780d48223044438041ff8b2e1dda0fbce450e01042e085870081e31d3c38040eb8b621dda05fc0bf0afe15c408140bf817e15cc08640c381d603c4055820d018503c6109820701e103ae03280eb041201a20fac2130059057e0af8130818b085410180c483e7034c03481ff017107be1bb811e822715cc2b780d481f703ec089837701f107b6208819483d30254498805683c30d8c0ca405983c201620dac26f00ad00ce0da84b70c7a00cc3308314837f1d8c00881be804717fc01141e78bfe10520f2c5ff087d04b62ff812c819317fc06441e38bfe0bca0f0c5ff05fd07762ff8352813b17fc04e41db8bfe20320d6c5ff035907662ff889483af17fc45b41d18bfe1f620e1c5ff111d07062ff88b8837f17fc3c641bd8bfe1e420ddc5ff0fb906de2ff880e836717fc3b841b18bfe0c920d7c5ff112106a614a8227046100e65648211007100a609b80290d8a358a0d1c55909de166a000c41d000235c2047c08f0329026e04d83950329024e0498194834312140ca419f841e08c20cec1d3012900be2ff802e8337149c00341958e4606520cbcde3063218e20cac5ff1115064e2ff8892832317fc3a24189833e1c020c3c5ff0f81061611d8056826b17fc446407182a204d40b94003800601c2023c003008d00de0018036801f000c007417b800610ba0bac0030b6505c6001878282df000c392416d8006100a0b5c0030919059e00182c282cb000c17a416380062e920b0c0030345057e001868682bb000c10c41598006082a0abc0030485054e00182ca8297000c0eb4149800626620a3c003053505160018b4c8287000c0e1413f80061cfa09ec00313d104e600182508267000c5994131800631a2097c003189104ae0018d0a824f000c67c411f8006325a08ec00319fd04660018cfc822f000c2eb41138006340a086c0031a11040e0018c9e81f7) (q (ReplayFast.packedGroup 6 0x407e84c3009e00446cb80910cea000c6a085fb114e002406481c307de02c2001c0111b2e00041108d988003001c0088d97009e11e400480010006376c0c780210b7213dc0678e4b0032007408d8449048e38e2001c4c3009e000c1218675019e091a001c003018e03940874003800e191c0d284c3009e002400181950cea08a4067810f004a17142d78533004500966a2880315cd000e00385fb114e191c2f881a50022130c02784790006000422180250052043c13b86bb008a145c0e181b10922145429f81d707de0432014c029114d009600385fb114e191c0d280111b2e130c027800900020094087802984ae00da012c4430be211e435d871302ca032402c40078012001c01280290022365c00187770a0a045402784c30002033c33a8195088a110c21e802a8053013c26180111b2e16c40e2847d004a00242dd8ddb00422b9c7258e4f019e12b45788022804b002400880c903ce013c01281ad02d605143998bd2804b013c00480110006365c000847f004a1ddc0e285b10b76376c0c783ad096a0062012c00900220324001819303ce365c0f8856d0b3216440698069019603d42d281291b7d006602784c315ce08a2003c0110012365c0278221000e39a41da83b70116032400c81ad0059006611f810901fe229c0cc826d03e5001e0088009000e032405840078022002406484c30022365c10d8221000607c402780910cea080406783a30a6e022c0228007017201a42f1826f00e500260088d97003200a41db84c3001214140ab86e4801300446cb801900520eb41db83b5004a000c00082010042022c57381370eee076c0e280a908ca00240c481cf030500a60088d970052024c0c7824108860652014c0111b2e006402d84c3009e08a45738029010200f4028849f0075014626180010b8a1aec028405b804a006400884c3009e000c6cb800104ae14dc29983b300b608a457385c50402154c0ed8777021e1aec0e2840108c9016e2e2824080a3033c087403d88a6033c1e0403b819e008a012c15f0031008e05f83c107320ad200cc0111b2e013c6ed80230022365c261804f0cea024c2dd80190886120c0ca40238022365c261804f0cea000c0c782010022365c261804f0cea063c04985bb088607b40ca40198126063c6f485ba8007000c08b4011803225642158019022e176400c81c90462130c02786750be217ec453824d034a008c0128135037e00440968283062e0a1a012c019022e11cc0c94023837a061a00fc1ad0079006600f85fb114e0064012802f039200ec01182310be20144141805d05b206cc45681b880a317ec29a81b703b2016c028405d8bf6229c141806880b7065c0f083fa8077007c2fd84c3009e006401281c9000a000401d806309aa134c26784d10be2034412e82310bf6229c017802300a20a0c00740518a6a06dc0f1819703b100ee01d801f0392013c00c80cf047a08c4087809700be031201dc4c3009e08a41288ae6804708f40ae401f803200ec0d6806d003200ec01185b1003200ec0d680cf02f2013c000801903920014028825d007606b411880cf0b6a1a9402d818b00d6043c3aa823f003d016e0278019007606b42da8dcf0045014600c803b035a008c0e4806d0426085c11880cf009e00040878ce700fe08440c58051073602dc31b818d0089014635285e70c75007e000801e8077072402d402b8b76083c2244019803200ac047401982be0144231845f005600ec0128019088e05540a886c5098601740dd821d0b7501763bb85bb04160f6a00cc0010032067c107820080a3033c015803b009e0014000805101b605bc0754051800a01c4013839b08ca02b4109810e8057130c027802a8077130c0278005000214dc092803b0452017403886c5004e02a4045403b8a6e07bc01d819d0492066a01dc20d04b100ae2158228804b014406780250392001402784c3000200ac10983ad047a00ec114846502fa124402e81ad03ed01760aa8d348057033c015810e80a307241188051020200f2028c0cf004a001402784c3000201bc0bf84911bfa014403385330b8a112201dc10900b500ae0e482310056042401e402b8056001402784c300de124402e8061007501be0678005000200946d8813e8077033c6fe85330f3900ae0678025000a013c2618001045201fc03c813e804b0724002804f0986000423185c9064200ac10b81d7019e04941098dab049605a40d0815f046200941058449032a00ec0a6806f01fa29946a08027053a028c18880ed03d6061c0d181bd85b206f20d1c5db0372068c225832a83d708c44538283030d03b645381f503c60a0c16c832b01da112c0d141698b861724092877680570494261804f045200ac2e185c915ce05a43bb402b8986013c11481eb024a073c0154125819e08fc12a402b819e00ac1da808a8057118c26183210b9a072406780050056130c027822904620854067800501fa2994092836b00ba1e72092c097004e11bc09241a78df6069a0fac6fb0a19032637d80c883231bec0c841e58df61cf20f1c6fb03c502f637d80bc83ab1bec2ae40c18df603020d5c6fb0f91061e37d818683471bec3fc410d808e014c2bb810c833f17843bb419b84de043a05fc1a3114e02fc2678036817f068c05f88a6829309a40cf40038356000c0a482491b2e05c20a4c6fb0336) (ReplayFast.packedGroup 5 0x4e001814900ad001e002801d0a6e229c00180cf039e015c067801d0496000426c802300360ff429d81570b8a14f429b80d9014a09dc18f810f00821ddc23c8a2f046e1b342248121004d001601480cf000a001c0098115010e001c01480cf000a004c08a807d003a015c27b8533047614dc25c853d004e005408881ad1a5a0c8c3bb4015836a09ac00887768027023400c8222800f033c00280570476007425c85330b8a14dc1188013002a001c047807b00c6009c26984d50672108c1314015802608c4067800500ae08ec014801d0a6e12e408a801f00da16d400b801500be00c4013401780da09b40598252802b00a4118801f00da007429b853d0029004e11880050052007429b80cf097214f40098115003e022403680630166135400ac2810eed004e042800780320052002c0cf003a12e40148537000e092c01580050026005c025804103a60454339802d016600ca016c11504f600b403180339bde0892016c1e7032208c424e82a702720192002c0cf003a092c014800709b2008c0158004804703945324005819e12e429985c50496001c00d83fd0009006e22c83be800b033c0a580050046006a015c0cf003a12e429985c5005214f40e58221031e13dc27d810f048e045421080e901ca009c71c815103b61122014c0cf003a14dc29984b908f2057c014800104960efc1fe845907360e5c2e285f10046191c6bc802b021e00b40e5818f09ee13ec0138e390b7a380a016c0010d3e12e429985c5049611e429e801b03a614b40f382310326079439785a70355006e0a58027053e181c00d8e228057088407e8d9104f900a6067801d0a6612e402b823b005217140af800b046600fc0f3802b02821a22015c153001500a60678019002a088c118401d819e00741e240259af2133c031807d098e0912011c6cd0d76043a010c09f0065006602b8267021d00462198492801300840048219043a0044000801904622b2401c81f88043006411880110002030a00cc0090432000410e822a802300040838095001207b41098011097e14c410e86e4801300040048161020e025400c804d0041002e0a182d103cd002600080090016012402b400b8032002a010c095097e2b9c1164009800200840248043001205ec07840098042010c02480090002058408580ef094100860108001003205845738184804300040108181020a0812010c04d003200760008094803312fc07140098bee00243e64011820e025425f81e88013064c004856d02c6000425f8675009207a2004c1610003130c02780070002002411e8674801300040ba80068007043402385810af203e2000c0070c8e))) (q (ReplayFast.packedGroup 4 0xd412d84b9047609a4111800b010e0092006c0070326000c2a580cf09c2000411f88a7047a08e410983e5001a022c292846b03820d842c1400d800208fc00381930006084c25e80b30392163c11c80cf02ae35e4004823d039e09b4137810b0d3e091436f800d054605cc0ee81ac800f0004002c009019e05c2001c0cf02ae00040048239047e084c11e80031bba025404584bd039e001423e84330bd60c8c132826b0d3e001c00781e70aa6042c0d680110e2613ec0ef86cf074238e4274401184620644032400f819e0254000823f114e08f40e480cd0462007c141800f021201ec0a3400788d606ba002c5cf0eed000e2e78001047a07fc25c80cf02ae000411f8213047a11f41eb800309ee13ec0ef801107b62bc46aa83230246133407b82a2800712e40ad8063093a000c0b386e703cd000e118824b089a09f4191809d01d2039407f801f0276071c0bb4001800a0e8c067801d0a6e14f44538003000e00bc00980010496026c02080150eee17a42b480170232014c04180e1017612a417180a1018202f4073862109c63574118869f0256168c0468af901b9005e0d3801701aa049c19480d2802f160408f80af00ea02840ea4015800a033c00e8537114e001c00980010136092c26c801b07fa055c2f88647034a28bc07e81b1029d) (q (ReplayFast.packedGroup 3 0x400280070006000411f88a70012026405a857701e500260048193000e000411e854b02da11ac09e81ae8013000411f823d0eed001e0038001042608fc453800b09c608c40e680030212002400685330dc900360558113114d002e00380010012041c0808109000608fc10983e50746229c05580d70266029c08e83710182027c02a86210c3a192c6b586090016022c03b852507ba160c06f400b80aa229c125810304d217740984007800200240808109020e000c11f88a7042606a401a8269000e02ac0ac8133014e04bc010811c800f02ac2bb80fa8007001c0678157000208e411f82130326000c267800d012a) (ReplayFast.packedGroup 0 0x80030e59000618684730001000e234800183a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21897 : (runProg 6 (evenMask 217) (s21897,get4 s21897 0) p21897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h46 h64 h78 h81 h87 h88 h91 h92 h108 h122 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5196 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,(R Z6410 u92 92),Z997,Z997⟩,⟨Z2084,(R Z7389 u16 16),Z2084,Z2084⟩,(R u128 Z3314 128)⟩,⟨⟨Z175,Z5646,Z175,Z175⟩,⟨(R (R u87 Z1199 87) u88 88),Z6608,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7638 u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3619⟩,⟨⟨Z388,Z6008,Z388,Z388⟩,⟨Z1552,(R Z6851 u30 30),Z1552,Z1552⟩,⟨(R u124 Z2669 124),(R Z7778 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R (R Z4736 u8 8) u22 22)⟩,⟨⟨(R u109 Z664 109),(R (R Z6246 u16 16) u88 88),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1869,(R Z7253 u92 92),Z1869,Z1869⟩,Z2859,(R Z4962 u22 22)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R (R Z6456 u88 88) u92 92),Z1031,Z1031⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7425 u30 30) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3375⟩,⟨⟨(R u1 Z200 1),(R (R Z5691 u27 27) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1299,(R Z6684 u122 122),Z1299,Z1299⟩,⟨(R u113 Z2518 113),(R (R Z7665 u88 88) u122 122),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3764⟩,⟨⟨(R u65 Z446 65),(R Z6068 u30 30),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1614,(R (R Z6930 u16 16) u122 122),Z1614,Z1614⟩,⟨(R u113 Z2726 113),Z7843,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4780 u8 8)⟩,⟨⟨Z810,(R Z6280 u16 16),Z810,Z810⟩,⟨Z1939,(R Z7296 u16 16),Z1939,Z1939⟩,(R u113 Z2937 113),(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z6510,Z1077,Z1077⟩,⟨(R u107 Z2237 107),(R Z7448 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3493⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z5781,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1327,(R Z6766 u16 16),Z1327,Z1327⟩,⟨(R u113 Z2555 113),(R Z7710 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3823⟩,⟨⟨Z505,Z6126,Z505,Z505⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7150 u122 122),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2782,(R Z4859 u8 8)⟩,⟨⟨(R Z905 u22 22),Z6320,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1993 u110 110),(R (R Z7330 u16 16) u122 122),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u109 Z3139 109),(R (R (R Z5128 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),(R (R Z6564 u92 92) u122 122),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2326 109),(R (R Z7522 u30 30) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3546⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z5970,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1466,(R Z6797 u30 30),Z1466,Z1466⟩,⟨Z2628,(R Z7744 u92 92),Z2628,Z2628⟩,Z3884⟩,⟨⟨(R Z587 u16 16),(R Z6188 u88 88),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1789 43),(R Z7200 u122 122),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2828 87),(R Z4912 u78 78)⟩,⟨⟨Z936,(R Z6364 u92 92),Z936,Z936⟩,⟨Z2047,(R (R Z7356 u16 16) u92 92),Z2047,Z2047⟩,(R u128 Z3238 128),(R Z5156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1001,Z6422,Z1001,Z1001⟩,⟨Z2088,(R Z7399 u88 88),Z2088,Z2088⟩,Z3321⟩,⟨⟨Z180,(R (R Z5662 u27 27) u91 91),Z180,Z180⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z6618,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u49 Z2491 49),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3635⟩,⟨⟨Z397,Z6018,Z397,Z397⟩,⟨Z1563,(R Z6861 u122 122),Z1563,Z1563⟩,⟨Z2677,(R Z7784 u30 30),Z2677,Z2677⟩,(R (R Z4752 u8 8) u78 78)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z6256 u16 16) u92 92),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1879,(R Z7261 u30 30),Z1879,Z1879⟩,(R u128 Z2868 128),(R (R Z4997 u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,(R (R Z5353 u27 27) u91 91),Z35,Z35⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z6466 u88 88),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R (R Z2202 u108 108) u110 110) u122 122),(R Z7434 u92 92),(R (R (R Z2202 u108 108) u110 110) u122 122),(R (R (R Z2202 u108 108) u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u65 Z226 65),(R (R Z5700 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1305 u81 81),(R Z6702 u122 122),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u49 Z2525 49),(R Z7678 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3793⟩,⟨⟨Z460,Z6080,Z460,Z460⟩,⟨Z1630,(R (R Z6973 u30 30) u88 88),Z1630,Z1630⟩,(R Z2756 u22 22),(R Z4792 u8 8)⟩,⟨⟨(R Z824 u78 78),Z6294,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1959,(R Z7301 u16 16),Z1959,Z1959⟩,(R Z2970 u60 60),(R Z5084 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5383,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R Z6526 u122 122),Z1127,Z1127⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z7456 u30 30),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,Z3500⟩,⟨⟨Z277,Z5797,Z277,Z277⟩,⟨Z1350,(R Z6774 u16 16),Z1350,Z1350⟩,⟨(R u49 Z2576 49),Z7724,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3831⟩,⟨⟨(R Z510 u78 78),Z6138,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1742,(R Z7177 u16 16),Z1742,Z1742⟩,Z2786,(R Z4868 u8 8)⟩,⟨⟨Z920,Z6330,Z920,Z920⟩,⟨(R (R Z2017 u37 37) u47 47),(R (R Z7337 u16 16) u88 88),(R (R Z2017 u37 37) u47 47),(R (R Z2017 u37 37) u47 47)⟩,(R u109 Z3147 109),(R (R (R Z5132 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5450 u22 22) u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1187 87),(R Z6576 u30 30),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z7534 u30 30),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3553⟩,⟨⟨(R u87 Z332 87),Z5980,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1494,(R (R Z6819 u88 88) u92 92),Z1494,Z1494⟩,⟨(R Z2652 u60 60),(R Z7755 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R Z4268 u27 27) u91 91)⟩,⟨⟨Z593,Z6202,Z593,Z593⟩,⟨(R u107 Z1828 107),(R Z7227 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u87 Z2833 87),(R Z4916 u78 78)⟩,⟨⟨(R Z960 u27 27),Z6372,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2051,(R (R (R Z7360 u16 16) u92 92) u122 122),Z2051,Z2051⟩,(R u128 Z3246 128),(R Z5165 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5253 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z6432,Z1005,Z1005⟩,⟨Z2094,Z7405,Z2094,Z2094⟩,Z3328⟩,⟨⟨Z186,(R (R Z5667 u27 27) u91 91),Z186,Z186⟩,⟨Z1254,Z6654,Z1254,Z1254⟩,⟨(R u49 Z2500 49),(R (R Z7648 u88 88) u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3654⟩,⟨⟨(R Z403 u88 88),(R Z6038 u16 16),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1572,Z6871,Z1572,Z1572⟩,⟨(R u49 Z2694 49),(R Z7791 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R (R Z4760 u8 8) u78 78)⟩,⟨⟨Z755,(R Z6264 u16 16),Z755,Z755⟩,⟨(R Z1887 u108 108),(R Z7281 u122 122),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u128 Z2874 128),Z5020⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5358 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z6478 u88 88),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u43 Z2214 43),Z7438,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3434⟩,⟨⟨(R u65 Z233 65),Z5761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,(R Z6729 u122 122),Z1310,Z1310⟩,⟨(R u49 Z2529 49),(R Z7689 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3800⟩,⟨⟨Z478,(R Z6096 u122 122),Z478,Z478⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7003 u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2769,(R (R Z4800 u8 8) u22 22)⟩,⟨⟨Z828,(R Z6304 u88 88),Z828,Z828⟩,⟨Z1973,(R (R Z7311 u16 16) u30 30),Z1973,Z1973⟩,(R u124 (R u107 Z3031 107) 124),(R (R Z5098 u22 22) u78 78)⟩⟩,⟨⟨⟨Z87,Z5398,Z87,Z87⟩,⟨Z1131,(R Z6538 u92 92),Z1131,Z1131⟩,⟨(R u43 Z2251 43),(R Z7466 u122 122),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3506⟩,⟨⟨Z292,Z5819,Z292,Z292⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z6781 u88 88),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u113 Z2603 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3854⟩,⟨⟨(R u107 Z542 107),Z6158,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1768,(R Z7181 u16 16),Z1768,Z1768⟩,(R Z2811 u23 23),(R Z4879 u8 8)⟩,⟨⟨Z924,Z6338,Z924,Z924⟩,⟨Z2032,(R (R (R Z7341 u16 16) u88 88) u122 122),Z2032,Z2032⟩,(R u128 Z3186 128),(R (R (R Z5137 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z161,(R Z5482 u22 22),Z161,Z161⟩,⟨(R u87 Z1191 87),(R Z6584 u30 30),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z7578 u92 92),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3581⟩,⟨⟨(R u87 Z340 87),(R Z5990 u92 92),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1513,Z6833,Z1513,Z1513⟩,⟨Z2660,(R (R Z7761 u92 92) u122 122),Z2660,Z2660⟩,(R (R Z4493 u27 27) u91 91)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z6218,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1841,(R Z7235 u88 88),Z1841,Z1841⟩,Z2843,Z4927⟩,⟨⟨Z989,Z6382,Z989,Z989⟩,⟨Z2057,(R (R Z7367 u16 16) u30 30),Z2057,Z2057⟩,(R u128 (R u124 Z3296 124) 128),(R Z5173 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5269,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R Z6444 u122 122),Z1009,Z1009⟩,⟨Z2100,(R Z7413 u92 92),Z2100,Z2100⟩,Z3353⟩,⟨⟨Z192,(R (R Z5682 u27 27) u91 91),Z192,Z192⟩,⟨(R Z1278 u27 27),Z6674,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u113 Z2508 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨(R u1 Z414 1),Z6050,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1588,(R Z6907 u92 92),Z1588,Z1588⟩,⟨(R u113 Z2714 113),(R Z7813 u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4767 u8 8) u78 78)⟩,⟨⟨Z774,(R Z6272 u16 16),Z774,Z774⟩,⟨(R u109 Z1924 109),(R Z7288 u122 122),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u128 Z2883 128),(R Z5065 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5372,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1070 87),(R Z6494 u92 92),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z2233 107),(R Z7442 u122 122),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3467⟩,⟨⟨Z247,Z5769,Z247,Z247⟩,⟨Z1317,Z6758,Z1317,Z1317⟩,⟨(R u113 Z2549 113),(R Z7699 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3816⟩,⟨⟨Z495,Z6110,Z495,Z495⟩,⟨(R u128 Z1661 128),(R Z7126 u122 122),(R u128 Z1661 128),(R u128 Z1661 128)⟩,Z2778,(R (R (R Z4839 u8 8) u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6312 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1985,(R Z7317 u16 16),Z1985,Z1985⟩,(R u128 (R u124 Z3083 124) 128),(R Z5119 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5437 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1141,(R Z6550 u92 92),Z1141,Z1141⟩,⟨(R u109 Z2322 109),(R Z7506 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3522⟩,⟨⟨(R Z299 u78 78),Z5856,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1430,Z6787,Z1430,Z1430⟩,⟨(R u113 Z2614 113),(R (R Z7738 u30 30) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3875⟩,⟨⟨(R u107 Z556 107),Z6176,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1779,Z7191,Z1779,Z1779⟩,(R u87 Z2820 87),(R Z4904 u78 78)⟩,⟨⟨(R Z931 u81 81),Z6350,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2041,(R (R Z7351 u16 16) u122 122),Z2041,Z2041⟩,Z3211,(R Z5150 u78 78)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5588 u27 27) u91 91),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z6592 u30 30),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7600 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3613⟩,⟨⟨Z381,Z5998,Z381,Z381⟩,⟨Z1517,(R Z6843 u92 92),Z1517,Z1517⟩,⟨(R u124 Z2665 124),(R Z7771 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z4676⟩,⟨⟨(R u109 Z657 109),(R Z6236 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1856,(R Z7246 u122 122),Z1856,Z1856⟩,Z2850,(R Z4953 u22 22)⟩,⟨⟨Z993,(R Z6394 u122 122),Z993,Z993⟩,⟨Z2066,(R Z7373 u16 16),Z2066,Z2066⟩,(R u128 (R u124 Z3303 124) 128),(R Z5182 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5197,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z998,(R Z6414 u30 30),Z998,Z998⟩,⟨Z2085,(R (R Z7390 u16 16) u122 122),Z2085,Z2085⟩,Z3317⟩,⟨⟨Z176,(R (R Z5653 u27 27) u91 91),Z176,Z176⟩,⟨Z1219,Z6612,Z1219,Z1219⟩,⟨(R u128 Z2481 128),(R Z7639 u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3620⟩,⟨⟨Z390,Z6010,Z390,Z390⟩,⟨Z1554,(R Z6852 u30 30),Z1554,Z1554⟩,⟨(R u124 Z2671 124),(R Z7779 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(R (R (R Z4739 u8 8) u27 27) u91 91)⟩,⟨⟨(R Z665 u78 78),(R (R Z6248 u16 16) u88 88),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1873,(R Z7254 u92 92),Z1873,Z1873⟩,(R Z2861 u64 64),Z4985⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5321 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z6458 u30 30) u88 88),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7428 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3378⟩,⟨⟨(R u1 Z206 1),(R (R Z5693 u27 27) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1301 u81 81) u91 91),Z6690,(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7673 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3765⟩,⟨⟨(R u65 Z449 65),Z6070,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1618 87),Z6935,(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2731,(R (R (R Z4787 u8 8) u27 27) u91 91)⟩,⟨⟨Z811,(R Z6284 u16 16),Z811,Z811⟩,⟨Z1943,(R (R Z7297 u16 16) u92 92),Z1943,Z1943⟩,(R Z2942 u122 122),(R Z5080 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1082 87),Z6514,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z2238 107),(R Z7449 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3495⟩,⟨⟨(R Z272 u22 22),Z5789,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1338,(R (R Z6770 u16 16) u30 30),Z1338,Z1338⟩,⟨(R u113 Z2558 113),(R Z7716 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3825⟩,⟨⟨(R Z506 u78 78),(R Z6130 u92 92),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7173 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2783,(R Z4863 u8 8)⟩,⟨⟨(R Z906 u22 22),Z6322,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1994 u110 110),(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u109 Z3141 109),(R (R (R Z5129 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R Z6570 u30 30),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2327 109),(R Z7525 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3547⟩,⟨⟨Z328,Z5972,Z328,Z328⟩,⟨Z1477,Z6800,Z1477,Z1477⟩,⟨Z2647,(R (R Z7746 u92 92) u122 122),Z2647,Z2647⟩,Z3885⟩,⟨⟨(R Z588 u16 16),Z6190,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u107 Z1815 107),Z7216,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u87 Z2829 87),(R Z4913 u78 78)⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z6366 u30 30),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2048,(R (R Z7357 u16 16) u92 92),Z2048,Z2048⟩,(R u128 Z3239 128),(R Z5158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5214 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1002,Z6426,Z1002,Z1002⟩,⟨Z2090,Z7400,Z2090,Z2090⟩,Z3322⟩,⟨⟨Z181,(R (R Z5663 u27 27) u91 91),Z181,Z181⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z6624 u122 122),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u49 Z2495 49),(R (R Z7644 u88 88) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3637⟩,⟨⟨(R Z400 u88 88),(R Z6022 u122 122),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1568 u78 78),Z6863,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨Z2681,(R (R Z7785 u30 30) u122 122),Z2681,Z2681⟩,(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91)⟩,⟨⟨Z751,(R (R Z6258 u16 16) u30 30),Z751,Z751⟩,⟨Z1882,(R (R Z7263 u30 30) u122 122),Z1882,Z1882⟩,Z2869,(R (R Z5000 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5355 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z6468 u88 88),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R (R Z2204 u108 108) u110 110) u122 122),(R Z7435 u30 30),(R (R (R Z2204 u108 108) u110 110) u122 122),(R (R (R Z2204 u108 108) u110 110) u122 122)⟩,Z3412⟩,⟨⟨(R u65 Z227 65),(R (R Z5701 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1306 u81 81) u91 91),Z6714,(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,⟨(R u49 Z2526 49),(R Z7679 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3794⟩,⟨⟨Z471,Z6084,Z471,Z471⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6982 u92 92),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R Z2757 u22 22),(R Z4794 u8 8)⟩,⟨⟨(R Z825 u78 78),Z6296,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1962,(R Z7302 u16 16),Z1962,Z1962⟩,(R Z2972 u60 60),(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5385,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z6528 u122 122),Z1128,Z1128⟩,⟨(R u43 Z2246 43),(R Z7457 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3501⟩,⟨⟨Z283,Z5798,Z283,Z283⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z6775 u16 16),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u49 Z2579 49),Z7727,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3842⟩,⟨⟨(R Z511 u78 78),Z6148,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1754,(R (R Z7178 u16 16) u92 92),Z1754,Z1754⟩,Z2787,(R Z4872 u8 8)⟩,⟨⟨Z921,Z6332,Z921,Z921⟩,⟨Z2023,(R (R Z7338 u16 16) u88 88),Z2023,Z2023⟩,(R u109 Z3150 109),(R (R (R Z5133 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1188 87),(R Z6578 u30 30),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z7535 u30 30),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3555⟩,⟨⟨(R u87 Z334 87),(R Z5982 u88 88),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1497,(R (R Z6820 u30 30) u88 88),Z1497,Z1497⟩,⟨(R Z2653 u60 60),(R (R Z7757 u92 92) u122 122),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z4284⟩,⟨⟨Z596,Z6206,Z596,Z596⟩,⟨(R u107 Z1830 107),(R (R Z7228 u88 88) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2834,(R Z4917 u78 78)⟩,⟨⟨(R u87 Z968 87),Z6374,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2052,(R (R Z7362 u16 16) u30 30),Z2052,Z2052⟩,Z3263,(R Z5166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5256 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,Z6434,Z1006,Z1006⟩,⟨Z2096,Z7406,Z2096,Z2096⟩,Z3337⟩,⟨⟨Z187,(R (R Z5670 u27 27) u91 91),Z187,Z187⟩,⟨Z1260,Z6658,Z1260,Z1260⟩,⟨(R u49 Z2505 49),(R (R Z7649 u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩,⟨⟨(R Z404 u88 88),(R Z6040 u16 16),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1575,(R Z6872 u122 122),Z1575,Z1575⟩,⟨(R u113 Z2708 113),(R (R Z7792 u30 30) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4761 u8 8) u78 78)⟩,⟨⟨Z758,(R Z6266 u16 16),Z758,Z758⟩,⟨(R Z1888 u108 108),Z7283,(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R u128 Z2877 128),Z5030⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5361 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z6480 u88 88),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u43 Z2222 43),Z7439,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3451⟩,⟨⟨(R u65 Z237 65),Z5762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,Z6742,Z1311,Z1311⟩,⟨(R u49 Z2530 49),(R Z7690 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3810⟩,⟨⟨Z483,Z6102,Z483,Z483⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7004 u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,Z2770,(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91)⟩,⟨⟨(R Z829 u78 78),Z6306,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1975,(R Z7314 u16 16),Z1975,Z1975⟩,(R u124 (R u107 Z3033 107) 124),(R (R (R Z5115 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5431 u22 22) u27 27) u91 91),Z88,Z88⟩,⟨Z1138,(R Z6540 u92 92),Z1138,Z1138⟩,⟨(R u109 Z2319 109),(R Z7477 u122 122),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3517⟩,⟨⟨(R Z294 u78 78),Z5828,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1424,Z6782,Z1424,Z1424⟩,⟨(R u113 Z2604 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩,⟨⟨(R u107 Z545 107),Z6160,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1774,(R Z7183 u16 16),Z1774,Z1774⟩,(R Z2812 u23 23),(R Z4884 u8 8)⟩,⟨⟨Z926,Z6340,Z926,Z926⟩,⟨Z2034,(R (R Z7343 u16 16) u92 92),Z2034,Z2034⟩,(R u128 Z3188 128),(R Z5143 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5484 u22 22),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1192 87),(R Z6586 u30 30),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z7586 u122 122),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,Z3585⟩,⟨⟨(R u87 Z343 87),(R Z5992 u92 92),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1514,(R Z6837 u122 122),Z1514,Z1514⟩,⟨Z2661,(R Z7763 u92 92),Z2661,Z2661⟩,(R (R Z4495 u27 27) u91 91)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z6222,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1849,(R (R Z7236 u88 88) u122 122),Z1849,Z1849⟩,Z2844,Z4939⟩,⟨⟨Z990,Z6384,Z990,Z990⟩,⟨Z2060,(R (R (R Z7368 u16 16) u30 30) u122 122),Z2060,Z2060⟩,(R u128 (R u124 Z3297 124) 128),(R Z5176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5272,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R Z6450 u88 88),Z1018,Z1018⟩,⟨Z2101,(R Z7421 u122 122),Z2101,Z2101⟩,Z3357⟩,⟨⟨Z193,(R (R Z5685 u27 27) u91 91),Z193,Z193⟩,⟨Z1279,Z6676,Z1279,Z1279⟩,⟨(R u113 Z2511 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩,⟨⟨(R u65 Z434 65),(R Z6056 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1600 87),(R Z6915 u122 122),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2718 113),Z7833,(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R (R (R Z4772 u8 8) u27 27) u91 91)⟩,⟨⟨Z775,(R Z6274 u16 16),Z775,Z775⟩,⟨(R u109 Z1925 109),(R Z7293 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2889 u88 88),(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5373,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),(R Z6496 u92 92),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z2234 107),(R (R Z7444 u30 30) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3488⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z5770,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1321,(R Z6762 u122 122),Z1321,Z1321⟩,⟨(R u113 Z2551 113),(R (R Z7703 u30 30) u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3817⟩,⟨⟨Z499,Z6112,Z499,Z499⟩,⟨(R u128 Z1667 128),(R (R Z7128 u30 30) u92 92),(R u128 Z1667 128),(R u128 Z1667 128)⟩,Z2779,(R (R (R Z4843 u8 8) u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6314 u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1988,(R (R Z7322 u16 16) u92 92),Z1988,Z1988⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R Z5120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5438 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),(R Z6554 u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2323 109),(R Z7507 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3524⟩,⟨⟨Z318,Z5962,Z318,Z318⟩,⟨(R (R Z1435 u27 27) u60 60),Z6788,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u113 Z2616 113),(R (R (R Z7739 u30 30) u92 92) u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3880⟩,⟨⟨(R Z559 u91 91),Z6178,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1780,(R Z7192 u92 92),Z1780,Z1780⟩,(R u87 Z2822 87),(R Z4905 u78 78)⟩,⟨⟨(R Z932 u81 81),(R Z6356 u88 88),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z2043,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2043,Z2043⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5151 u78 78)⟩⟩,⟨⟨⟨Z172,(R (R Z5593 u27 27) u91 91),Z172,Z172⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z6594 u30 30) u122 122),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7601 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3614⟩,⟨⟨Z383,Z6000,Z383,Z383⟩,⟨Z1518,(R (R Z6846 u92 92) u122 122),Z1518,Z1518⟩,⟨Z2666,(R Z7772 u30 30),Z2666,Z2666⟩,Z4692⟩,⟨⟨(R u109 Z659 109),(R Z6238 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1862,(R (R Z7248 u30 30) u92 92),Z1862,Z1862⟩,Z2852,(R (R (R Z4954 u22 22) u27 27) u91 91)⟩,⟨⟨Z994,(R Z6402 u88 88),Z994,Z994⟩,⟨Z2077,(R (R Z7375 u16 16) u122 122),Z2077,Z2077⟩,(R u128 (R u124 Z3307 124) 128),(R Z5183 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5198,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,(R Z6416 u30 30),Z999,Z999⟩,⟨Z2086,(R Z7392 u16 16),Z2086,Z2086⟩,Z3318⟩,⟨⟨Z178,(R (R Z5658 u27 27) u91 91),Z178,Z178⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z6614,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R (R Z2483 u108 108) u110 110),(R Z7640 u88 88),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,Z3632⟩,⟨⟨Z392,Z6014,Z392,Z392⟩,⟨Z1556,(R Z6853 u30 30),Z1556,Z1556⟩,⟨(R u124 Z2672 124),(R Z7782 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩,(R Z4741 u8 8)⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),(R Z6250 u16 16),(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨Z1875,(R (R Z7255 u92 92) u122 122),Z1875,Z1875⟩,(R Z2865 u64 64),(R (R Z4992 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5340 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z6460 u30 30) u88 88),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2155,(R Z7429 u88 88),Z2155,Z2155⟩,Z3380⟩,⟨⟨(R u65 Z221 65),(R (R Z5696 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1302 u81 81) u91 91),(R Z6694 u122 122),(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,⟨(R u49 Z2523 49),(R Z7674 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3769⟩,⟨⟨Z455,Z6072,Z455,Z455⟩,⟨(R Z1621 u91 91),(R Z6944 u122 122),(R Z1621 u91 91),(R Z1621 u91 91)⟩,Z2734,(R Z4789 u8 8)⟩,⟨⟨Z812,(R (R Z6286 u16 16) u122 122),Z812,Z812⟩,⟨Z1955,(R (R Z7298 u16 16) u30 30),Z1955,Z1955⟩,Z2964,(R Z5082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5381,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1093 u81 81),Z6518,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u107 Z2239 107),(R Z7450 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3496⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z5791,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1339,(R Z6772 u16 16),Z1339,Z1339⟩,⟨(R Z2574 u122 122),(R Z7721 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3828⟩,⟨⟨(R Z507 u78 78),(R Z6134 u30 30),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7175 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2784,(R Z4864 u8 8)⟩,⟨⟨Z907,Z6326,Z907,Z907⟩,⟨(R Z1995 u110 110),(R (R (R Z7334 u16 16) u30 30) u88 88),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u109 Z3143 109),(R (R (R Z5130 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1185 87),(R Z6572 u30 30),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7526 u92 92),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3550⟩,⟨⟨(R u87 Z329 87),Z5974,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R Z1489 u13 13) u30 30) u61 61),Z6801,(R (R (R Z1489 u13 13) u30 30) u61 61),(R (R (R Z1489 u13 13) u30 30) u61 61)⟩,⟨(R Z2650 u60 60),(R (R Z7752 u92 92) u122 122),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3886⟩,⟨⟨(R Z590 u16 16),(R Z6194 u92 92),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1818 107),(R Z7217 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2830,(R Z4914 u78 78)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z6368 u30 30),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2049,(R (R Z7358 u16 16) u92 92),Z2049,Z2049⟩,(R u128 Z3242 128),(R Z5160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5247 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1003,Z6428,Z1003,Z1003⟩,⟨Z2091,(R Z7401 u92 92),Z2091,Z2091⟩,Z3324⟩,⟨⟨Z184,(R (R Z5664 u27 27) u91 91),Z184,Z184⟩,⟨(R (R Z1226 u8 8) u23 23),Z6634,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u49 Z2496 49),(R (R Z7646 u88 88) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3639⟩,⟨⟨Z401,(R Z6024 u122 122),Z401,Z401⟩,⟨(R Z1569 u78 78),Z6869,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2682 49),(R Z7787 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4758 u8 8) u78 78)⟩,⟨⟨Z752,(R (R Z6260 u16 16) u30 30),Z752,Z752⟩,⟨(R Z1884 u108 108),Z7267,(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u128 Z2871 128),Z5013⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5356 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z6472 u88 88),Z1042,Z1042⟩,⟨(R (R Z2205 u108 108) u122 122),Z7436,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,Z3417⟩,⟨⟨(R u65 Z231 65),(R (R Z5703 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,(R Z6721 u92 92),Z1307,Z1307⟩,⟨(R u49 Z2527 49),(R Z7682 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3795⟩,⟨⟨Z472,Z6088,Z472,Z472⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6990 u122 122),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R Z2759 u22 22),(R Z4795 u8 8)⟩,⟨⟨(R Z826 u78 78),Z6298,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1970,(R Z7303 u16 16),Z1970,Z1970⟩,Z2999,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5389,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R (R Z6534 u30 30) u92 92),Z1129,Z1129⟩,⟨(R u43 Z2247 43),(R (R Z7459 u30 30) u122 122),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3503⟩,⟨⟨Z285,Z5807,Z285,Z285⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z6777 u16 16) u122 122),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u49 Z2588 49),(R Z7728 u122 122),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3845⟩,⟨⟨Z512,Z6152,Z512,Z512⟩,⟨Z1755,(R (R Z7179 u16 16) u30 30),Z1755,Z1755⟩,Z2795,(R Z4876 u8 8)⟩,⟨⟨Z922,Z6334,Z922,Z922⟩,⟨Z2025,(R (R Z7339 u16 16) u88 88),Z2025,Z2025⟩,(R u109 Z3151 109),(R (R (R Z5134 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5453 u22 22) u27 27) u91 91),Z139,Z139⟩,⟨(R u87 Z1189 87),(R Z6580 u30 30),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R (R Z7568 u88 88) u92 92),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3557⟩,⟨⟨Z335,(R Z5984 u88 88),Z335,Z335⟩,⟨Z1498,(R Z6823 u88 88),Z1498,Z1498⟩,⟨(R Z2654 u60 60),(R Z7759 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩,(R (R (R Z4324 u22 22) u27 27) u91 91)⟩,⟨⟨Z602,Z6214,Z602,Z602⟩,⟨Z1833,(R Z7233 u88 88),Z1833,Z1833⟩,Z2840,(R Z4919 u78 78)⟩,⟨⟨(R u87 Z969 87),Z6378,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2054,(R (R Z7365 u16 16) u30 30),Z2054,Z2054⟩,(R u128 (R u124 Z3291 124) 128),(R Z5170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5257 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1007,Z6438,Z1007,Z1007⟩,⟨Z2097,(R Z7409 u122 122),Z2097,Z2097⟩,Z3351⟩,⟨⟨Z190,(R (R Z5671 u27 27) u91 91),Z190,Z190⟩,⟨(R Z1275 u27 27),Z6660,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u113 Z2506 113),(R (R (R Z7650 u88 88) u92 92) u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3684⟩,⟨⟨(R Z405 u88 88),Z6044,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1576,(R Z6901 u16 16),Z1576,Z1576⟩,⟨(R u113 Z2712 113),Z7805,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R (R Z4763 u8 8) u78 78)⟩,⟨⟨Z772,(R Z6268 u16 16),Z772,Z772⟩,⟨(R Z1889 u108 108),Z7284,(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2878,(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5362 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z6484 u88 88),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u43 Z2224 43),Z7440,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3460⟩,⟨⟨(R u65 Z239 65),Z5763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,Z6753,Z1315,Z1315⟩,⟨(R u49 Z2531 49),(R Z7693 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3811⟩,⟨⟨Z488,(R Z6106 u16 16),Z488,Z488⟩,⟨Z1654,(R Z7005 u30 30),Z1654,Z1654⟩,Z2773,(R (R Z4805 u8 8) u22 22)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6308,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1981,(R Z7315 u16 16),Z1981,Z1981⟩,(R u107 Z3037 107),(R Z5117 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5433 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R Z6542 u92 92),Z1139,Z1139⟩,⟨(R u109 Z2320 109),(R (R Z7502 u88 88) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3519⟩,⟨⟨(R Z295 u78 78),Z5830,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1425,(R Z6783 u92 92),Z1425,Z1425⟩,⟨(R u113 Z2605 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩,⟨⟨(R u107 Z547 107),(R Z6170 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1775,(R Z7184 u16 16),Z1775,Z1775⟩,Z2816,(R Z4885 u8 8)⟩,⟨⟨Z927,(R Z6342 u122 122),Z927,Z927⟩,⟨Z2035,(R (R Z7344 u16 16) u30 30),Z2035,Z2035⟩,(R u128 Z3199 128),(R Z5146 u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5487 u22 22),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1193 87),(R Z6588 u30 30),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u46 (R u45 Z2338 45) 46),(R (R Z7595 u92 92) u122 122),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3591⟩,⟨⟨Z348,(R Z5994 u30 30),Z348,Z348⟩,⟨Z1515,(R (R Z6839 u30 30) u92 92),Z1515,Z1515⟩,⟨(R u124 Z2662 124),(R (R Z7764 u92 92) u122 122),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R (R Z4496 u27 27) u91 91)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z6226 u122 122),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1850,(R Z7238 u92 92),Z1850,Z1850⟩,Z2846,(R (R Z4940 u27 27) u91 91)⟩,⟨⟨Z991,Z6386,Z991,Z991⟩,⟨Z2061,(R Z7371 u16 16),Z2061,Z2061⟩,(R u128 (R u124 Z3301 124) 128),(R Z5178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5287,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R Z6452 u88 88),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7423 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3372⟩,⟨⟨Z194,(R (R Z5686 u27 27) u91 91),Z194,Z194⟩,⟨Z1286,Z6678,Z1286,Z1286⟩,⟨(R u113 Z2512 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3762⟩,⟨⟨(R u65 Z437 65),(R Z6062 u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1612 87),(R (R Z6922 u16 16) u92 92),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2719 113),Z7834,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4775 u8 8)⟩,⟨⟨Z776,(R Z6276 u16 16),Z776,Z776⟩,⟨(R u109 Z1930 109),(R Z7294 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2893,(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5374,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1072 87),(R Z6498 u30 30),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z2235 107),(R Z7445 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3489⟩,⟨⟨(R Z269 u8 8),Z5774,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1322,(R Z6764 u16 16),Z1322,Z1322⟩,⟨(R u113 Z2552 113),Z7707,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3818⟩,⟨⟨Z500,Z6118,Z500,Z500⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z7140 u30 30),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,Z2780,(R (R (R Z4844 u8 8) u27 27) u91 91)⟩,⟨⟨Z883,(R Z6316 u30 30),Z883,Z883⟩,⟨(R Z1990 u110 110),(R (R Z7323 u16 16) u30 30),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u109 Z3134 109),(R Z5126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5439 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R Z6558 u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2324 109),(R Z7512 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3525⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z5964,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R Z1438 u27 27) u60 60),(R Z6794 u88 88),(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u113 Z2617 113),(R Z7742 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3881⟩,⟨⟨Z565,Z6182,Z565,Z565⟩,⟨Z1781,(R Z7193 u30 30),Z1781,Z1781⟩,(R u87 Z2823 87),(R (R (R Z4909 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z933 u81 81),Z6358,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z2044,(R (R Z7354 u16 16) u92 92),Z2044,Z2044⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5152 u78 78)⟩⟩,⟨⟨⟨Z173,(R (R Z5596 u27 27) u91 91),Z173,Z173⟩,⟨(R (R u87 Z1197 87) u88 88),Z6604,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7633 u88 88) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3616⟩,⟨⟨Z384,Z6002,Z384,Z384⟩,⟨Z1546,(R Z6849 u30 30),Z1546,Z1546⟩,⟨Z2667,(R Z7776 u30 30),Z2667,Z2667⟩,(R (R Z4733 u8 8) u78 78)⟩,⟨⟨(R u109 Z660 109),(R Z6240 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1866,(R Z7250 u92 92),Z1866,Z1866⟩,Z2853,(R Z4958 u22 22)⟩,⟨⟨Z995,(R Z6404 u88 88),Z995,Z995⟩,⟨Z2078,(R (R Z7386 u16 16) u122 122),Z2078,Z2078⟩,(R u128 (R u124 Z3308 124) 128),(R Z5186 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5207,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1000,Z6420,Z1000,Z1000⟩,⟨Z2087,(R (R Z7393 u16 16) u122 122),Z2087,Z2087⟩,Z3320⟩,⟨⟨Z179,(R (R Z5661 u27 27) u91 91),Z179,Z179⟩,⟨(R (R Z1223 u22 22) u23 23),Z6616,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u49 Z2490 49),(R (R Z7641 u88 88) u122 122),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3633⟩,⟨⟨Z394,Z6016,Z394,Z394⟩,⟨Z1558,Z6857,Z1558,Z1558⟩,⟨(R u124 Z2674 124),(R Z7783 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(R Z4743 u8 8)⟩,⟨⟨Z724,(R (R Z6254 u16 16) u92 92),Z724,Z724⟩,⟨Z1876,(R Z7259 u30 30),Z1876,Z1876⟩,Z2867,(R (R Z4996 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5352 u27 27) u91 91),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1038 u88 88),(R Z6464 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2175,(R (R Z7432 u88 88) u122 122),Z2175,Z2175⟩,Z3382⟩,⟨⟨(R u65 Z225 65),(R (R Z5698 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1304 u81 81) u91 91),(R Z6696 u122 122),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u49 Z2524 49),(R Z7675 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3774⟩,⟨⟨Z459,Z6076,Z459,Z459⟩,⟨Z1625,(R (R Z6972 u88 88) u92 92),Z1625,Z1625⟩,Z2748,(R Z4791 u8 8)⟩,⟨⟨Z821,(R (R Z6288 u16 16) u122 122),Z821,Z821⟩,⟨Z1956,(R Z7299 u16 16),Z1956,Z1956⟩,Z2965,(R Z5083 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z6522,Z1126,Z1126⟩,⟨(R u107 Z2240 107),(R (R Z7451 u92 92) u122 122),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3498⟩,⟨⟨Z276,Z5792,Z276,Z276⟩,⟨Z1341,(R Z6773 u16 16),Z1341,Z1341⟩,⟨Z2575,Z7723,Z2575,Z2575⟩,Z3830⟩,⟨⟨(R Z508 u78 78),(R Z6136 u30 30),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1731,(R (R Z7176 u16 16) u88 88),Z1731,Z1731⟩,Z2785,(R Z4866 u8 8)⟩,⟨⟨(R Z908 u22 22),Z6328,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2006,(R (R Z7335 u16 16) u88 88),Z2006,Z2006⟩,(R u109 Z3145 109),(R (R (R Z5131 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1186 87),(R Z6574 u30 30),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R (R Z7529 u92 92) u122 122),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3551⟩,⟨⟨Z331,Z5978,Z331,Z331⟩,⟨Z1493,Z6812,Z1493,Z1493⟩,⟨Z2651,(R Z7754 u92 92),Z2651,Z2651⟩,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨Z592,(R Z6198 u30 30),Z592,Z592⟩,⟨(R u107 Z1819 107),(R Z7225 u122 122),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u87 Z2831 87),(R Z4915 u78 78)⟩,⟨⟨(R Z959 u23 23),Z6370,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2050,(R (R Z7359 u16 16) u92 92),Z2050,Z2050⟩,(R u128 Z3244 128),(R Z5163 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5248 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1004,Z6430,Z1004,Z1004⟩,⟨Z2093,(R Z7402 u30 30),Z2093,Z2093⟩,Z3325⟩,⟨⟨Z185,(R (R Z5665 u27 27) u91 91),Z185,Z185⟩,⟨(R (R Z1227 u8 8) u22 22),Z6638,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u49 Z2497 49),(R (R Z7647 u88 88) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3641⟩,⟨⟨(R Z402 u88 88),Z6032,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1571 u78 78),Z6870,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2688 49),(R Z7788 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R Z4759 u8 8) u78 78)⟩,⟨⟨Z753,(R Z6262 u16 16),Z753,Z753⟩,⟨(R Z1885 u108 108),(R Z7276 u122 122),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2872,Z5015⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5357 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1062,(R Z6476 u88 88),Z1062,Z1062⟩,⟨(R u43 Z2213 43),Z7437,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3432⟩,⟨⟨(R u65 Z232 65),(R (R Z5707 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,Z6725,Z1309,Z1309⟩,⟨(R u49 Z2528 49),(R (R Z7688 u30 30) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3799⟩,⟨⟨Z475,Z6092,Z475,Z475⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6999 u92 92) u122 122),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2764,(R Z4797 u8 8)⟩,⟨⟨(R Z827 u78 78),Z6300,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1972,(R (R Z7305 u16 16) u122 122),Z1972,Z1972⟩,(R u124 (R u107 Z3028 107) 124),(R (R Z5094 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5391,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,(R (R Z6536 u30 30) u92 92),Z1130,Z1130⟩,⟨(R u43 Z2249 43),Z7463,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3505⟩,⟨⟨Z289,Z5818,Z289,Z289⟩,⟨(R (R Z1357 u92 92) u122 122),Z6779,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u113 Z2602 113),(R Z7730 u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3847⟩,⟨⟨(R u43 Z519 43),Z6156,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1756,(R Z7180 u16 16),Z1756,Z1756⟩,(R Z2809 u23 23),(R Z4878 u8 8)⟩,⟨⟨Z923,Z6336,Z923,Z923⟩,⟨Z2028,(R (R Z7340 u16 16) u88 88),Z2028,Z2028⟩,Z3158,(R (R (R Z5136 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z5456 u22 22),Z141,Z141⟩,⟨(R u87 Z1190 87),(R Z6582 u30 30),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u46 (R u45 Z2334 45) 46),(R (R Z7569 u30 30) u88 88),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3559⟩,⟨⟨(R u87 Z336 87),Z5986,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1499,(R Z6824 u88 88),Z1499,Z1499⟩,⟨(R u124 Z2659 124),(R Z7760 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(R (R Z4492 u27 27) u91 91)⟩,⟨⟨(R Z613 u108 108),Z6216,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1837,(R Z7234 u88 88),Z1837,Z1837⟩,Z2841,(R Z4920 u78 78)⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z6380,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z2055,(R (R Z7366 u16 16) u30 30),Z2055,Z2055⟩,(R u128 (R u124 Z3295 124) 128),(R Z5171 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5267,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,(R Z6442 u122 122),Z1008,Z1008⟩,⟨Z2099,Z7412,Z2099,Z2099⟩,Z3352⟩,⟨⟨Z191,(R (R Z5678 u27 27) u91 91),Z191,Z191⟩,⟨(R Z1276 u27 27),Z6662,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u113 Z2507 113),(R (R Z7653 u30 30) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3686⟩,⟨⟨Z406,Z6048,Z406,Z406⟩,⟨Z1582,Z6906,Z1582,Z1582⟩,⟨(R u113 Z2713 113),(R Z7810 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4766 u8 8) u78 78)⟩,⟨⟨Z773,(R Z6270 u16 16),Z773,Z773⟩,⟨(R u109 Z1918 109),Z7287,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u128 Z2880 128),(R (R (R Z5061 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5363,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1067 u22 22),(R (R Z6488 u88 88) u122 122),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z2232 107),Z7441,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3465⟩,⟨⟨Z244,Z5767,Z244,Z244⟩,⟨Z1316,(R Z6754 u92 92),Z1316,Z1316⟩,⟨(R u49 Z2532 49),(R (R Z7695 u92 92) u122 122),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3813⟩,⟨⟨Z489,(R Z6108 u16 16),Z489,Z489⟩,⟨(R u128 Z1655 128),Z7071,(R u128 Z1655 128),(R u128 Z1655 128)⟩,Z2776,(R (R Z4809 u8 8) u22 22)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6310 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1982,(R Z7316 u16 16),Z1982,Z1982⟩,(R u107 Z3042 107),(R Z5118 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5435 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R Z6546 u92 92),Z1140,Z1140⟩,⟨(R u109 Z2321 109),(R (R Z7503 u30 30) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3521⟩,⟨⟨(R Z297 u78 78),Z5843,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1427,(R Z6784 u30 30),Z1427,Z1427⟩,⟨(R u113 Z2613 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3868⟩,⟨⟨(R u107 Z551 107),Z6174,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1778,(R (R Z7186 u16 16) u122 122),Z1778,Z1778⟩,(R u87 Z2817 87),(R Z4894 u8 8)⟩,⟨⟨(R Z930 u81 81),(R Z6344 u122 122),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z2038,(R Z7345 u16 16),Z2038,Z2038⟩,(R (R Z3209 u110 110) u122 122),(R Z5149 u78 78)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5495 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1194 87),(R Z6590 u30 30),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z7599 u30 30),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,Z3595⟩,⟨⟨Z380,(R Z5996 u30 30),Z380,Z380⟩,⟨Z1516,(R Z6842 u92 92),Z1516,Z1516⟩,⟨(R u124 Z2663 124),(R Z7770 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(R (R Z4508 u27 27) u91 91)⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z6234 u16 16),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1853,Z7244,Z1853,Z1853⟩,Z2847,Z4946⟩,⟨⟨Z992,Z6390,Z992,Z992⟩,⟨Z2063,(R Z7372 u16 16),Z2063,Z2063⟩,(R u128 (R u124 Z3302 124) 128),(R Z5179 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5293,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z6454 u88 88) u92 92),Z1025,Z1025⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7424 u88 88) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3373⟩,⟨⟨(R u1 Z195 1),(R (R Z5688 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1290,(R Z6682 u122 122),Z1290,Z1290⟩,⟨(R u113 Z2515 113),(R (R Z7657 u30 30) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩,⟨⟨(R u65 Z440 65),(R Z6066 u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1613 87),(R Z6924 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2720 113),Z7837,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4779 u8 8)⟩,⟨⟨Z808,(R Z6278 u16 16),Z808,Z808⟩,⟨(R u109 Z1931 109),(R (R Z7295 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2902 49),(R (R (R Z5076 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5377,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z6506,Z1076,Z1076⟩,⟨(R u107 Z2236 107),(R Z7447 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3491⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z5779,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1323,(R Z6765 u16 16),Z1323,Z1323⟩,⟨(R u113 Z2554 113),Z7708,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3820⟩,⟨⟨Z501,(R Z6124 u88 88),Z501,Z501⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7141 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2781,(R (R (R Z4847 u8 8) u27 27) u91 91)⟩,⟨⟨(R Z904 u22 22),Z6318,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1991 u110 110),(R Z7327 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u109 Z3137 109),(R (R (R Z5127 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),(R (R Z6562 u92 92) u122 122),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2325 109),(R Z7520 u122 122),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3545⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z5966 u16 16),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1439 u60 60),(R Z6796 u92 92),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2626,(R Z7743 u92 92),Z2626,Z2626⟩,Z3882⟩,⟨⟨Z579,(R Z6186 u88 88),Z579,Z579⟩,⟨Z1782,Z7196,Z1782,Z1782⟩,Z2827,(R Z4911 u78 78)⟩,⟨⟨(R Z934 u81 81),(R Z6362 u92 92),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z2046,(R (R Z7355 u16 16) u92 92),Z2046,Z2046⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5153 u78 78)⟩⟩,⟨⟨⟨Z174,Z5612,Z174,Z174⟩,⟨(R (R u87 Z1198 87) u88 88),Z6606,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7635 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3618⟩,⟨⟨Z386,Z6006,Z386,Z386⟩,⟨Z1550,(R Z6850 u30 30),Z1550,Z1550⟩,⟨(R u124 Z2668 124),(R Z7777 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R Z4735 u8 8)⟩,⟨⟨(R u109 Z663 109),(R Z6242 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1867,(R Z7251 u92 92),Z1867,Z1867⟩,Z2856,(R Z4960 u22 22)⟩,⟨⟨Z996,Z6406,Z996,Z996⟩,⟨Z2079,(R Z7388 u16 16),Z2079,Z2079⟩,(R u128 (R u124 Z3309 124) 128),(R Z5192 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21897 ok21897)
