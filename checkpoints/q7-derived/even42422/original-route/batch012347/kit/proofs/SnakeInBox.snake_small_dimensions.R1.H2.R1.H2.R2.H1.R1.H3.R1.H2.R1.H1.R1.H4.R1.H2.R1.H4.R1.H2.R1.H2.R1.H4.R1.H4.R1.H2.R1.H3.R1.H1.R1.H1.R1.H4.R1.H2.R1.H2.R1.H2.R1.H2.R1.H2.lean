import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s17988 : Store4 := (N (N (N (N (N (L 69253 7472853348814888 69253 69253) (lf 6588487205) (lf 16934037458070) (lf 13421544225816)) (N (L 7118946179815563 25537051656 7118946179815563 7118946179815563) (lf 92725) (lf 26511909) (lf 7047339124469776)) (N (L 11422415381 23665860646 11422415381 11422415381) (lf 33324575) (lf 25303290257456) (lf 5921852599843864)) (N (L 87715 8599304093605936 87715 87715) (lf 8318658068976780) (lf 212283) (lf 13768073439260))) (N (N (L 18094597 7191378906877996 18094597 18094597) (lf 31855040165) (lf 42571) (lf 26221245468)) (N (L 14041896524426 22853735436 14041896524426 14041896524426) (lf 32932981397) (lf 62770855) (lf 6062589015505936)) (N (L 41759383 49903678 41759383 41759383) (lf 28642218693) (lf 16868812368052) (lf 6556133374842904)) (N (L 44387975 8390129521055848 44387975 44387975) (lf 21274189) (lf 221519) (lf 14596199980060))) (N (N (L 43851399 7473129837336628 43851399 43851399) (lf 29123115) (lf 24422989) (lf 13425307579436)) (N (L 7258857692533894 15968188289036 7258857692533894 7258857692533894) (lf 33064307862) (lf 65918635) (lf 6556132301101072)) (N (L 29031214216 31736256616 29031214216 29031214216) (lf 5912387943877871624) (lf 26129806186588) (lf 7261744967225368)) (L 6587435529 14390073069712 216433 6556683935967262)) (N (N (L 27017945737 7473269960645704 27017945737 27017945737) (lf 25129) (lf 120549) (lf 14595423774792)) (N (L 28097979023 8390117441460238 28097979023 28097979023) (lf 25145726619) (lf 56911) (lf 7262018771392528)) (N (L 9998687764228108 16243072489508 9998687764228108 9998687764228108) (lf 105037) (lf 212253) (lf 21239446556)) (L 31319216777 8600133718083732 215423 6345029288220712))) (N (N (N (L 99973 14041354901544 99973 99973) (lf 14641550885) (lf 23374361) (lf 13765812719640)) (N (L 10346570253 31979527176 10346570253 10346570253) (lf 7126927893) (lf 61196965) (lf 10464720859152)) (N (L 24333593221 23666909226 24333593221 24333593221) (lf 97981) (lf 65922739) (lf 7047752515075096)) (N (L 23264053893 15968469307454 23264053893 23264053893) (lf 6020685853485732934) (lf 209221) (lf 24192247836))) (N (N (L 43324037 7262022529488940 43324037 43324037) (lf 31856089765) (lf 63003) (lf 28496930844)) (N (L 8135183 31712139276 8135183 8135183) (lf 16792832795796) (lf 53833) (lf 7188488930737168)) (N (L 77459 61962348 77459 77459) (lf 8036082504795268) (lf 126707) (lf 7470927055968280)) (L 86569 21273161 217429 6344753068134430)) (N (N (L 70153 14592721332276 70153 70153) (lf 16537127) (lf 24418845) (lf 23128243244)) (N (L 14177456166022 8601223407130636 14177456166022 14177456166022) (lf 27161) (lf 55853) (lf 7470925982226448)) (N (L 15481371 32811051116 15481371 15481371) (lf 31325522569) (lf 51033200732) (lf 7473126079240216)) (L 14103628297 124627 214393 7471477617092638)) (N (N (L 7048438653193348 14596210993230 7048438653193348 7048438653193348) (lf 46488233) (lf 120551) (lf 27431599180)) (N (L 12114126772360 32787982356 12114126772360 12114126772360) (lf 8809175004832922) (lf 62770382) (lf 14175572630544)) (N (L 10069198377858070 15968195104806 10069198377858070 10069198377858070) (lf 5984586550283113540) (lf 220445) (lf 13766462820380)) (L 15966585309320 36375 13420736819216 7259822969346088))) (N (N (N (L 99975 7190004517333036 99975 99975) (lf 14642600461) (lf 111317) (lf 14594741413912)) (N (L 27560057483 8174062599686152 27560057483 27560057483) (lf 30698005) (lf 64342725) (lf 12388846811152)) (N (L 12389946041476 49373232 12389946041476 12389946041476) (lf 35395) (lf 59957) (lf 10878111464472)) (N (L 24338844293 16383202090064 24338844293 24338844293) (lf 32132931215) (lf 211277) (lf 14593515615260))) (N (N (L 51714693 14179330726956 51714693 51714693) (lf 31859235469) (lf 128733) (lf 13770109259806)) (N (L 21378702987 12941310052364 21378702987 21378702987) (lf 50161303) (lf 31333140648) (lf 6063276210278416)) (N (L 78361 31725246526 78361 78361) (lf 54366919) (lf 25854391406680) (lf 7190001832978456)) (L 14103629349 54894285 214359 11566111543326)) (N (N (L 9808654857 7473130642643002 9808654857 9808654857) (lf 29130279) (lf 58043085) (lf 14592731031604)) (N (L 6581132809 49355790 6581132809 6581132809) (lf 11056284949046298) (lf 31871060140) (lf 12388866222096)) (N (L 49102491 6204153822991396 49102491 49102491) (lf 8177644761352328) (lf 13449173378055230) (lf 11566088993820)) (L 27546121 6128983214411523140 213919 7261745772531742)) (N (N (L 37558923 16248990390376 37558923 37558923) (lf 23801712784) (lf 124651) (lf 28496952404)) (N (L 40708755 8601224480872468 40708755 40708755) (lf 49641133) (lf 29151825) (lf 11840162641944)) (N (L 21381065870 16243074062378 21381065870 21381065870) (lf 31864494789) (lf 217375) (lf 12392604915740)) (L 31590275755 111303 13423421184016 7190003980462120))) (N (N (N (L 83603 7049679344792620 83603 83603) (lf 23801976485) (lf 111257) (lf 23128201244)) (N (L 27560057477 16380504103944 27560057477 27560057477) (lf 32930883237) (lf 62771943) (lf 14175560022032)) (N (L 14592728181380 31721576496 14592728181380 14592728181380) (lf 100933) (lf 32943483573) (lf 7048439709847576)) (N (L 8033879178167428 16386960186476 8033879178167428 8033879178167428) (lf 16383207115918) (lf 210255) (lf 14595394670620))) (N (N (L 37556871 7191379980619828 37556871 37556871) (lf 8316454742348940) (lf 104091) (lf 26213940254)) (N (L 27824824975 8315212942824460 27824824975 27824824975) (lf 64847527) (lf 65919723) (lf 7189176125509648)) (N (L 20574972553 31193092176 20574972553 20574972553) (lf 102985) (lf 33355323) (lf 7049676660438040)) (L 10767881 54893257 207763 7189452882466846)) (N (N (L 27022135943 14593526638650 27022135943 27022135943) (lf 90673) (lf 113361) (lf 14182433463354)) (N (L 9575653213214728 12942921195534 9575653213214728 9575653213214728) (lf 25416259227) (lf 31869474988) (lf 7191375148781584)) (N (L 19520230533132 8174890991509540 19520230533132 19520230533132) (lf 54368971) (lf 216337) (lf 13765120637980)) (L 23800925833 8600134121530564 221565 14040012724254)) (N (N (L 40705675 19094576136 40705675 40705675) (lf 63793843) (lf 124579) (lf 5921439209238544)) (N (L 76309 49367076 76309 76309) (lf 97855) (lf 27566641) (lf 14039194286104)) (N (L 13078081645710 16792831453232 13078081645710 13078081645710) (lf 31867640461) (lf 208165) (lf 14179318126620)) (L 16103487915146 108183 14590444349456 7190416297325608)))) (N (N (N (N (L 71301 13766476992552 71301 71301) (lf 6588487181) (lf 111193) (lf 12391423174680)) (N (L 72205 27952979976 72205 72205) (lf 13919781) (lf 62247653) (lf 7188076613873680)) (N (L 24333593235 49368102 24333593235 24333593235) (lf 97979) (lf 64875251) (lf 6062590089247768)) (N (L 91811 8319478382252080 91811 91811) (lf 8318657665534092) (lf 209815) (lf 14042952394780))) (N (N (L 18106885 7261747651579948 18106885 18106885) (lf 25412589197) (lf 63059) (lf 26894700572)) (N (L 14041895736452 23659044876 14041895736452 14041895736452) (lf 32930876053) (lf 64868007) (lf 6344063994313744)) (N (L 40185479 51476548 40185479 40185479) (lf 30791801541) (lf 32943220916) (lf 7048714587756568)) (N (L 60641959 8601235755161704 60641959 60641959) (lf 21274185) (lf 211285) (lf 27681922076))) (N (N (L 43855495 14042965514292 43855495 43855495) (lf 12865039) (lf 47701) (lf 13767023562796)) (N (L 14175577117830 16243066198028 14175577117830 14175577117830) (lf 33067453590) (lf 61707947) (lf 7048713514014736)) (N (L 29031213192 32004693096 29031213192 29031213192) (lf 27030030985) (lf 51034777708) (lf 7472851201331224)) (L 14105727525 43603 218023 7049265148880926)) (N (N (L 27022140041 14595405686856 27022140041 27022140041) (lf 25105) (lf 124645) (lf 26894728264)) (N (L 28089588361 23661142036 28089588361 28089588361) (lf 33737762475) (lf 32139496654) (lf 7473125005498384)) (N (L 19528687036428 16792828307492 19528687036428 19528687036428) (lf 14649955909) (lf 215325) (lf 11842310131740)) (L 12117354301576 42567 217471 6556135522326568))) (N (N (N (L 71303 14178793856040 71303 71303) (lf 14641550861) (lf 45641) (lf 13770107686936)) (N (L 10346576397 32784836616 10346576397 10346576397) (lf 15717393957) (lf 64346853) (lf 10877012555792)) (N (L 28628560517 49370154 28628560517 28628560517) (lf 97969) (lf 8813030826419378) (lf 7188490004479000)) (N (L 30781297317 16380786170942 30781297317 30781297317) (lf 6020121941324106766) (lf 214345) (lf 13768878748700))) (N (N (L 51712645 7473128763594796 51712645 51712645) (lf 31856089741) (lf 6237280849675981850) (lf 28505319452)) (N (L 10611335695 31980575756 10611335695 10611335695) (lf 16791892478100) (lf 53801) (lf 7258857675439120)) (N (L 41758343 62486638 41758343 41758343) (lf 8036632260609156) (lf 126695) (lf 11840184145944)) (L 6587436581 21273105 218453 6555859302240286)) (N (N (L 5509489161 7261749530628154 5509489161 5509489161) (lf 16537103) (lf 47645) (lf 26217610284)) (N (L 74257 22048950286 74257 74257) (lf 21017) (lf 28613165) (lf 11839110404112)) (N (L 15482395 32811575406 15482395 15482395) (lf 31327621769) (lf 13449173917031518) (lf 14039207417880)) (L 12866057 108179 215971 12390745270302)) (N (N (L 7048439726935172 9776441072648 7048439726935172 7048439726935172) (lf 23801975441) (lf 124647) (lf 14596220692558)) (N (L 14317311564940 12941312149524 14317311564940 14317311564940) (lf 8809175004828826) (lf 29153897) (lf 14587889494032)) (N (L 10069198377858062 16380511968294 10069198377858062 10069198377858062) (lf 5984586550283113484) (lf 210207) (lf 14041341775900)) (L 87595 60951 26210220048 7470929203451944))) (N (N (N (L 75403 7260373262034988 75403 75403) (lf 14641547789) (lf 56994505) (lf 21917400088)) (N (L 23257750149 6203875186985992 23257750149 23257750149) (lf 25414690453) (lf 64342693) (lf 12801165244432)) (N (L 14588969297028 25547537456 14588969297028 14588969297028) (lf 101059) (lf 30714421) (lf 6063277284020248)) (N (L 30783396517 16248984361064 30783396517 30783396517) (lf 32132404879) (lf 212301) (lf 24997557276))) (N (N (L 43330181 14591647590444 43330181 43330181) (lf 6626779844921484) (lf 113307) (lf 14044987168798)) (N (L 27821153931 8314800625960972 27821153931 27821153931) (lf 64847539) (lf 31333126312) (lf 6344751189086224)) (N (L 6565385 31993683006 6565385 6565385) (lf 52792967) (lf 128635) (lf 7260370577680408)) (L 12866087 54894281 210267 6345027946043422)) (N (N (L 20573393543 14043770820666 20573393543 20573393543) (lf 29117967) (lf 48719) (lf 26219707444)) (N (L 6581131785 25538624526 6581131785 6581131785) (lf 11056284949042202) (lf 16317982808236) (lf 7190413076100112)) (N (L 49100435 12942121653284 49100435 49100435) (lf 8177645701663880) (lf 220075) (lf 11840967949340)) (L 23800925861 6128983214411523092 215421 7472852006637598)) (N (N (L 40704651 16386402865235 40704651 40704651) (lf 91699) (lf 120515) (lf 28505341012)) (N (L 47000211 22323153956 47000211 47000211) (lf 25416264365) (lf 29151793) (lf 12389920552984)) (N (L 25543128214 8315767530480688 25543128214 25543128214) (lf 28105345677) (lf 218399) (lf 12804923349020)) (L 31590274699 126681 13425300239376 7260372725164072))) (N (N (N (L 99987 7190416834196524 99987 99987) (lf 23801976461) (lf 56988313) (lf 26217568284)) (N (L 11839114384516 8319473013542920 11839114384516 11839114384516) (lf 32930883221) (lf 64869095) (lf 14587878455312)) (N (L 77335 31990012976 77335 77335) (lf 11428729413) (lf 32946899156) (lf 7470652178059288)) (N (L 8034428933981316 16799277049964 8034428933981316 8034428933981316) (lf 16383071587470) (lf 215375) (lf 26876612636))) (N (N (L 39654023 7472854959427636 39654023 39654023) (lf 8316454338906252) (lf 128667) (lf 11842341328936)) (N (L 27824823947 12942920671244 27824823947 27824823947) (lf 25548115094) (lf 62248651) (lf 7470651104317456)) (N (L 29165431433 31729965136 29165431433 29165431433) (lf 14112034313) (lf 65922747) (lf 7471889128649752)) (L 27546151 28105347729 220075 7259821627168798)) (N (N (L 20573393541 7262026287585352 20573393541 20573393541) (lf 12868113) (lf 111313) (lf 14593536337978)) (N (L 19499129481 8174888038719502 19499129481 19499129481) (lf 33738290859) (lf 122479) (lf 7261743893483536)) (N (L 9998687764228108 8315628480913444 9998687764228108 9998687764228108) (lf 61709003) (lf 213273) (lf 14039999593500)) (L 31317118601 7755433910044820 210303 7473264323501086)) (N (N (L 44899979 22047377416 44899979 44899979) (lf 49112723) (lf 8530729332999330) (lf 6062176698642448)) (N (L 7121154581 31181557796 7121154581 7121154581) (lf 16545311) (lf 25303559753808) (lf 14176633763864)) (N (L 18979 8316592164207664 18979 18979) (lf 8318658068976836) (lf 216365) (lf 14591636559900)) (L 8245948021818506 126663 14594739316752 12804404311080)))) (N (N (N (N (L 75397 7262021992618024 75397 75397) (lf 14642600491) (lf 23374409) (lf 13424497027096)) (N (L 6047408653 31174217736 6047408653 6047408653) (lf 13919765) (lf 64344805) (lf 7258445358575632)) (N (L 28628560531 31182082086 28628560531 28628560531) (lf 97951) (lf 65923827) (lf 6344065068055576)) (N (L 5263725831013024772 8601228238968880 5263725831013024772 5263725831013024772) (lf 8318658068973708) (lf 222127) (lf 14180391872540))) (N (N (L 37032581 7472853885685804 37032581 37032581) (lf 31855040141) (lf 63051) (lf 27431573532)) (N (L 14041896524420 49354764 14041896524420 14041896524420) (lf 12943601780884) (lf 60657319) (lf 6555170228419600)) (N (L 78487 54622288 78487 78487) (lf 28642216581) (lf 126583) (lf 7189452077160472)) (L 60640903 10892382737 212309 28487231516)) (N (N (L 52252295 7473267276291124 52252295 52252295) (lf 29123111) (lf 24422941) (lf 13770112929836)) (N (L 14177456430730 8317824282959884 14177456430730 14177456430730) (lf 16930539392150) (lf 121453) (lf 7189451003418640)) (N (L 79387 32810002536 79387 79387) (lf 31327621829) (lf 51034777692) (lf 13764329508888)) (L 10766857 109267 219505 7190002638284830)) (N (N (L 27022144137 7473270497516620 27022144137 27022144137) (lf 12868113) (lf 117443) (lf 14595952257100)) (N (L 28097979021 49358868 28097979021 28097979021) (lf 6697975103968410) (lf 62772454) (lf 14038133676048)) (N (L 81439 8319476771639332 81439 81439) (lf 10891856397) (lf 217373) (lf 12392068042780)) (L 15966585310372 42519 219519 7048716735240232))) (N (N (N (L 75399 14591110719528 75399 75399) (lf 6588484109) (lf 23368217) (lf 14044985595928)) (N (L 23257750155 5851894024521736 23257750155 23257750155) (lf 13912597) (lf 62245573) (lf 11564209944592)) (N (L 28635902613 25545964586 28635902613 28635902613) (lf 96945) (lf 125557) (lf 7258858749180952)) (N (L 24337795717 15970885226576 24337795717 24337795717) (lf 6020685853485732878) (lf 216393) (lf 14043757704220))) (N (N (L 39131781 14041891772460 39131781 39131781) (lf 25412586125) (lf 113363) (lf 42794012)) (N (L 20718095 5992632050796556 20718095 20718095) (lf 16792832788628) (lf 27562537) (lf 7469963909544976)) (N (L 81559 64059508 81559 81559) (lf 8036632797480068) (lf 61033) (lf 6556683130660888)) (L 10767909 21271057 221525 7048440515153950)) (N (N (L 9804456457 7472855764734010 9804456457 9804456457) (lf 29130283) (lf 113365) (lf 13425309676596)) (N (L 2285640201 22317386766 2285640201 2285640201) (lf 95803) (lf 28613165) (lf 6556682056919056)) (N (L 41760403 6203878945082404 41760403 41760403) (lf 8177645701663940) (lf 13449173917023294) (lf 14176646372376)) (L 27550249 109141 211325 7471889933956126)) (N (N (L 7048439728771718 55396388 7048439728771718 7048439728771718) (lf 46488209) (lf 118467) (lf 14596229081166)) (N (L 14317311564936 8597101312237588 14317311564936 14317311564936) (lf 8809174868251802) (lf 29153873) (lf 10878086297624)) (N (L 10069198377856014 12942928535594 10069198377856014 10069198377856014) (lf 28105348805) (lf 213279) (lf 14178781253660)) (L 15489579 6165082517612825622 13421542128656 11842331629608))) (N (N (N (L 83595 7471479496140844 83595 83595) (lf 10562739784406028) (lf 56994457) (lf 26212367384)) (N (L 27552717445 8174200038640648 27552717445 27552717445) (lf 32932981427) (lf 60132005) (lf 13763241588752)) (N (L 14592728181394 27963465776 14592728181394 14592728181394) (lf 102083) (lf 30714421) (lf 6344752262828056)) (N (L 6345029317903492 16386423315560 6345029317903492 6345029317903492) (lf 16383207118022) (lf 216397) (lf 14045636759580))) (N (N (L 51718789 7471892886746164 51718789 51718789) (lf 8316454742348964) (lf 108187) (lf 14182426123294)) (N (L 21378702983 6204150601765900 21378702983 21378702983) (lf 47009431) (lf 31332602024) (lf 6555857423192080)) (N (L 6564361 32798992446 6564361 6564361) (lf 60661447) (lf 65147) (lf 7471476811786264)) (L 6587436553 28105872017 212315 6556134180149278)) (N (N (L 22722974343 7473268081597498 22722974343 22722974343) (lf 10633247847371790) (lf 65119) (lf 13770116599866)) (N (L 9575653213215756 31712663566 9575653213215756 9575653213215756) (lf 11056284544029722) (lf 31871047852) (lf 7471888054907920)) (N (L 49100427 8315216164049956 49100427 49100427) (lf 104011) (lf 211217) (lf 12390725860380)) (L 22726658697 32941386389 217469 13765134815262)) (N (N (L 44898955 16386966215788 44898955 44898955) (lf 49113779) (lf 120483) (lf 10464695169040)) (N (L 47003283 22860026916 47003283 47003283) (lf 49638061) (lf 28627537) (lf 12802238986264)) (N (L 25543128206 15968197726256 25543128206 25543128206) (lf 31864494733) (lf 220447) (lf 13766999693340)) (L 12804953031818 111255 13770105589776 12392087447592))) (N (N (N (L 6836920372497540 7471891813004332 6836920372497540 6836920372497540) (lf 31856089771) (lf 63069) (lf 24201947164)) (N (L 14038137640068 6202638773266444 14038137640068 14038137640068) (lf 25414683285) (lf 61198023) (lf 19360397328)) (N (L 8139287 32795322416 8139287 8139287) (lf 5840188786643076100) (lf 32946899124) (lf 11565306236952)) (N (L 8034429470852228 8319480261300286 8034429470852228 8034429470852228) (lf 107089) (lf 216399) (lf 14595931543580))) (N (N (L 43848327 13768087605300 43848327 43848327) (lf 8316454742345868) (lf 17209452237978) (lf 13423427475496)) (N (L 27824823943 8315625259687948 27824823943 27824823943) (lf 33067459750) (lf 62248619) (lf 11564232495120)) (N (L 20574709896 31998401616 20574709896 20574709896) (lf 5912387943877872708) (lf 65918651) (lf 12802256827416)) (L 14103629321 54893201 211313 7470927861274654)) (N (N (L 22722974341 7473132521691208 22722974341 22722974341) (lf 25133) (lf 57782480) (lf 14594750326842)) (N (L 28089589389 14318921359374 28089589389 28089589389) (lf 25684694683) (lf 33349199) (lf 7472850127589392)) (N (L 19528687039508 8315765919867940 19528687039508 19528687039508) (lf 54367883) (lf 214297) (lf 14177439071260)) (L 23800924809 8600134121530516 211867 14177451678750)) (N (N (L 44906123 23657996296 44906123 44906123) (lf 63796915) (lf 28625477) (lf 6343651677450256)) (N (L 11416121877 31718430756 11416121877 11416121877) (lf 33324603) (lf 25303559741488) (lf 14588952197144)) (N (L 84643 8386960908909616 84643 84643) (lf 7754883078391948) (lf 216367) (lf 23118501916)) (L 16105366963338 102039 26210270224 7191378370007080)))) (N (N (N (N (L 83589 7473128226723880 83589 83589) (lf 6051088909) (lf 45653) (lf 13425302336536)) (N (L 10342375949 31711090696 10342375949 10342375949) (lf 30698035) (lf 61196997) (lf 7469551592681488)) (N (L 28635900563 31987391526 28635900563 28635900563) (lf 50165407) (lf 64349875) (lf 6555171302161432)) (N (L 24338846373 16243076159538 24338846373 24338846373) (lf 106063) (lf 206149) (lf 14592710305820))) (N (N (L 39129733 13767013863468 39129733 39129733) (lf 23801973389) (lf 38427) (lf 27700010012)) (N (L 73231 25538100236 73231 73231) (lf 16792832795812) (lf 119401) (lf 7047751441333264)) (N (L 41758355 60913768 41758355 41758355) (lf 7473132551373956) (lf 65143) (lf 7259820821862424)) (L 15828072088710 21274129 214357 6063278089326622)) (N (N (L 6977933276680327 14180404468788 6977933276680327 6977933276680327) (lf 29123087) (lf 47693) (lf 14044990838828)) (N (L 14177456430726 8388193027661836 14177456430726 14177456430726) (lf 27177) (lf 55885) (lf 7259819748120592)) (N (L 8141339 32005741676 8141339 8141339) (lf 28104297097) (lf 51034773596) (lf 7262019845134360)) (L 27546149 108227 213369 7260371382986782)) (N (N (L 7047339141565572 14595942557772 7047339141565572 7047339141565572) (lf 12866065) (lf 117411) (lf 14595960645708)) (N (L 28097979017 31714236436 28097979017 28097979017) (lf 8809175004832938) (lf 62772430) (lf 7473262444452880)) (N (L 10069194215795726 8174891259944998 10069194215795726 10069194215795726) (lf 14649952781) (lf 218397) (lf 12804386476060)) (L 15966585310344 60999 221567 7189454224644136))) (N (N (N (L 83591 7049267027929132 83591 83591) (lf 14642600485) (lf 45593) (lf 14182424550424)) (N (L 27552717451 6203737748031496 27552717451 27552717451) (lf 30698021) (lf 62245541) (lf 11839088900112)) (N (L 28635900549 31720003626 28635900549 28635900549) (lf 49903792) (lf 59989) (lf 7469964983286808)) (N (L 30783394469 16245763135568 30783394469 30783394469) (lf 6020685853485730830) (lf 218441) (lf 14181197181980))) (N (N (L 43326085 7473266202549292 43326085 43326085) (lf 31855037069) (lf 113355) (lf 51182620)) (N (L 20725263 6203738284902412 20725263 20725263) (lf 50161319) (lf 31333140680) (lf 10877037722640)) (N (L 77447 31188373566 77447 77447) (lf 20746823) (lf 60009) (lf 7049264343574552)) (L 5513169417 28105874121 210263 7189178004557854)) (N (N (L 9808650761 13768892911674 9808650761 9808650761) (lf 16535055) (lf 113357) (lf 14182431890484)) (N (L 6581132813 23659569166 6581132813 6581132813) (lf 8471209515) (lf 31871060172) (lf 7471475738044432)) (N (L 41760395 8174203796737060 41760395 41760395) (lf 7614145052117128) (lf 13449173914926142) (lf 14588963235864)) (L 14105727497 15725791765 212349 12803062133790)) (N (N (L 7048439728771716 16246162642992 7048439728771716 7048439728771716) (lf 46486161) (lf 118435) (lf 27700034638)) (N (L 14317311563912 16792824113172 14317311563912 14317311563912) (lf 49641141) (lf 29153841) (lf 11565283686424)) (N (L 5155429569463331854 8315629286219818 5155429569463331854 5155429569463331854) (lf 31863445133) (lf 215327) (lf 22581628956)) (L 25144153739 111315 11841665259536 7049266491058216))) (N (N (N (L 99979 12392624318508 99979 99979) (lf 10562739784402956) (lf 111305) (lf 26213891100)) (N (L 27560059533 8174887233413128 27560059533 27560059533) (lf 24340417173) (lf 8601235784829092) (lf 14038120544272)) (N (L 14592727393412 31184703536 14592727393412 14592727393412) (lf 104131) (lf 32947153589) (lf 6555858496933912)) (N (L 8034429471640226 16798740179048 8034429471640226 8034429471640226) (lf 14321487285390) (lf 218445) (lf 14183076237340))) (N (N (L 51726981 12806014923828 51726981 51726981) (lf 8315629705185420) (lf 128715) (lf 14594742986782)) (N (L 27821153927 12942115361804 27821153927 27821153927) (lf 50155159) (lf 62773995) (lf 7048438636105744)) (N (L 9857674860046344 31726819396 9857674860046344 9857674860046344) (lf 8106588688450694) (lf 63035) (lf 12389939963928)) (L 14105727527 54894225 218459 7048715393062942)) (N (N (L 27017941639 14181209775162 27017941639 27017941639) (lf 10633247845796878) (lf 48671) (lf 14044994508858)) (N (L 9575653213215752 31981100046 9575653213215752 9575653213215752) (lf 25416263339) (lf 16317982808236) (lf 12801183085584)) (N (L 12803069781130 12942926962724 12803069781130 12803069781130) (lf 20748875) (lf 213265) (lf 12803044293660)) (L 31317118629 32939281045 219517 7473126884546590)) (N (N (L 53287563 16799551514734 53287563 53287563) (lf 47539859) (lf 124611) (lf 5569595485728784)) (N (L 7400970914441363 23665336356 7400970914441363 7400970914441363) (lf 25416001708) (lf 28627505) (lf 13764315330584)) (N (L 25543126158 16243075635248 25543126158 25543126158) (lf 31863442061) (lf 207141) (lf 14041878648860)) (L 16105367230114 126675 14044983498768 7049678807921704))) (N (N (N (L 9705989 12804941181996 9705989 9705989) (lf 23264578189) (lf 47643) (lf 26219669532)) (N (L 7189451020506244 22048425996 7189451020506244 7189451020506244) (lf 32932981413) (lf 61197991) (lf 5921851526102032)) (N (L 40185491 49374258 40185491 40185491) (lf 5840189336935760900) (lf 32946890932) (lf 6345027140737048)) (N (L 85543 8319482677219408 85543 85543) (lf 10892384841) (lf 218447) (lf 27413485596))) (N (N (L 52236935 7262023603230772 52236935 52236935) (lf 12867111) (lf 113245) (lf 13425306530856)) (N (L 10877042234502 8597100238495756 10877042234502 10877042234502) (lf 33067459734) (lf 62772907) (lf 6345026066995216)) (N (L 29031214228 32803711056 29031214228 29031214228) (lf 5912387943877872648) (lf 33752208570) (lf 7191376222523416)) (L 12866085 54891153 215409 11840989452318)) (N (N (L 22722978441 14045649868872 22722978441 22722978441) (lf 12866065) (lf 118501) (lf 26221280314)) (N (L 28089589385 8388193296097294 28089589385 28089589385) (lf 33738815147) (lf 65135) (lf 13763255767056)) (N (L 19528687039500 15968194580516 19528687039500 19528687039500) (lf 8247326714725514) (lf 211229) (lf 14589757504540)) (L 31319216805 8599858840176788 213375 14589768542238)) (N (N (L 53302923 49352712 53302923 53302923) (lf 8527424074368146) (lf 28625445) (lf 6554757911556112)) (N (L 11422413333 31986867236 11422413333 11422413333) (lf 17062196767) (lf 25303558692912) (lf 20434139160)) (N (L 85667 8317829114798128 85667 85667) (lf 8317833031813260) (lf 210235) (lf 12805997094940)) (L 88621 126615 26212317208 7261747114709032)))))
set_option maxRecDepth 524288 in
private def p17988 : Prog := (q (q (q (q (packedGroup 6 0x8e8ec531ec60231e54e72e38a61538c21a53254df22b823a0b44b0b2e58b152b4cb0a2b44bb72ee8bb6536ca725365413222880a50454db17e944722a94452d2ca7222a8b49535c12a00e54bb04382bd529c65e19f549b163857950cc73a26c42b722482b54fecb962df53a71d989654e4c3024e44aaf2b08aad2d5cb762d54b332ee8b314d9c04a04d4fd722a8a4e3f54fdb0c093a53f5c9be27f8aa23f2d4522de4fc7214883a0ae4fc31e1880e0808a2622287a51ecc78a1ec494b1e289492e0cb862e04f4f2f18afb2e18af93b1ca6e2938d61389c78a5264d6317f8c7b22a936531dc78607e94b92e7c21e08380390bcc25a0a882f12d2c5fa2a64ae7254867d2b5c7fa1fd857d0adc10e0ad47bb2218b4915ecc7631e8ec615e8fc60a48fc22b985ee2258a6e50c93fa3898fce3f589b2226873a3f28d621868fda29387ba3d385fe2b5936a4898bba0678abe0af47bb1e2825a0bb814e2e78a1a1ee821e149948602085752e7ca4e22a881e2258a8a2e78bae2e88b762e38aae2ef8ace2988a960ae89e609a81ad4fecec615e8fc60a48fc250c889631d8c7a09294a609f8f4e07c93fa3f6543320888323f58fce3894fd3080888a28994113f0cec615e8fc62b98fda17e92412b9c57a3f1829217c860a3f68f4e22a8a4e29c8ad64da8a9a2ee81520578bca2af8d623f48b761db8ae626c82d23f5823608e888a3898832530827d15ed44a3d3828e225857a1778fc22888fda29a8a8a2eb8b762b382ba52381f20808e265328fd515ec60650c8fd626c889a3f284e2187457715d87fe15e54335128f4e50c8e2622588ae07e8b4a3f65433225944a3d3828e22b824a20c827e07c8fda29a8b4a3f5821a3f08a2250c54d32b38b762eb4b4b29a8a4e1e1880e2878b49533ca6e2888a89524d49229853674d982d1532c24a20a827d2b5ca722b554c7218886617454c307c82b952fc78652eca1e1e94fcf225881e28794613f2d38a1de8fca2598fce26a94b7254898e4a054b309294af20c827d505c8665054b4b1e98b4a2d58ba22dd8b8e2ef8bae2988a962758a8152acb3e2e340a702d80a600e54a7096935a20c828209f85ee0849489508ca4e5084b032e88b012d7cbba2d787d9528cbc62cecb862ce549f0439151526c21a1ee549722a86025114ad717f82962b554931f3867d523c1f60ae53fb0a38a6a17f82ba4fe8ad5522c60a52180720bb548718294564fd829a00e548326f89fd4f7c78a4f74aeb2c28ae951fd25a14791f151ec89e1de88b94d6c60e4d64abb2e58ab951dcba22e78a8d51cc026051546f1e288a21ee546b1e287b91ecc6421ec54671e287b14ffc2920ae40df0a3823a4ff82d1036c0da00080dd518c1fa504c786504545f13a85c9516ca6e2a24ad722a8ad5515c60a505c25a0b94ad72b58bb6505541b5068b49514cbba2ed526f4db926d513c4ea15f544b183825a4d654330ae94322b3544726f8a9d510c6621a9543f2e88b9d50ecba62d387a550dcb5650ccb762eb8a8950bc9aa50ac10e509c98e4544b4f2e58b4d508c8aa29a94022a6941f2e7941b2e88bbd2adcb4a2e88ab5505c2d21f58a99504c7a62d38b962b182b9503c24a09f540b2868a89501cb762b94ac32e88ac1500ca6a2a253ff0ae8ad64fecbba2af53f70a782e50c2c0460c2494b22886421ed4947252894620053f325f89c94fbc7fa1a744470c080ea11183f51b7c6de119414b03e8879050c14200181494fac97a0fb53e30c193e14f9c92228e496f25b84754f8c1e614d93994f7c89a1ee4b7303d83f12c3c6221b3863d1bccb722c346df1b786f221e53db23588c625853d701a87ae08b536f01a936d4f4c96e26853cf0aa82a600e53cb07982214f1c91e26853c32608879196c62619653bf02288014eec0820d353b70be806e24a83354ecc9322584977267897325c897621e53af25b89c90d2c8f600e834a23d803a295825e161539f2838a390e9c3a60be93aa0cc88be230939d4eac002001834e23483f14e9c97a0fc53a3189806e24a86514e7c34e00583f11c2c7ea16146ff1c2885e1bf539b28384fd4e5c98603f83f54e4c97e0fc49b3226882222e446311889ab26a88c226c538f2aa90b72ee8ad5370c90e257418f21c86f9062c18a005818d36ccdc21d6875236c4dc33708db21d08db5370c7561d390b536ccdc21d18db1244c3ce0f189122574f5b25489563d64b1b2e18b194e2c82e1df88b94e1c952384496b2548f85259c96a22f89654e0c78a20888010d5c36e0d591214dfc7621ac872d4dec9820fc537729e8a7623d53730a780394dbc6261eb89221964e1b054815a386483720d82812cfcba22d24aa70ad8b4e2e58ac5274caa62cf47331d986621cc49cf27488d2273536b22b829629c82d64d9ca9a4d8cae62dd8bc921dc2921684287261887909ec2861fa8279173c5b203e83f5172c5ce21d85c94d7c90a257535b0a882e54d5c9e227693254d4c0e603b88794d3c2f60c2534b0168139) (packedGroup 6 0x8848632188866175494b2098949121c48648356d7234895d4dcc05a01887b5058c24e058825709382ee0ba82564dc56d303881855b3c4ca48c56cb48f91ca14491f1093c29a09382e52bccaf2188471b1ab871906ac15213181a95b1c80e2058e855b0c9c243456bf22a88a637456bb25490795adc28e53756b32638a8d5abc98e29b8a8d5aac6be21e558305795820b748572158bad24ec65e24e543750d87a55a9c1921db817d5a8c99a2a356975a596a65a892d95a9c402106916d5a8c40e45d56974ab96964a9569f100841e4b8569b10492ed5a5c40645855af019833b249833924ec09a56b493724e8936200451714592595a4d43a500568f174937a172568b00183f1145d23e14591f1112c44a3f6568713484795a0c29222582bd59fc0ca0928835597d65e1a6567b29a85fe546941e2a6423318185de13a94c508ac232002822959dc23a59cc28e31e4b5f29386022d7566f00180cd59ac05e04d56672539483131948102cc0b200e42a318285de0a8566329a81694f1c97a4f15583560871d597c056196565b18b8879595c92628d56531e886321be564f08e964b29a8a4e5585647131815206b564326180fe0fc544f1fa87e6181944d574c1565748719522ca6a522563f05582cd58ec29617d94dd2c1c98e3bb4af32c18af105dc29e05d82e158dc98e58cc9aa49447cb205865e229828e055871e2cd8b4257e8aea1f282cd573cb1e2eb4a9f26e8a6a51495ce2a7814e17c82ed58bd3ea09e562b0a382d1589c66e20056232e68a812e8cba21b54b2f2cb8bc952ad4aa298561f29b8b1157ecb0a1f6867e08d95f9586c24209f561728a820247755db57682cd584c90a4d7960f2358a39582ca0a28e560709180d1580c0e204d55ff09295fb024828157dc6621ca55f309282813f1cac250f8fc551bc8a251b87b6286863219e55ef21286d557acb662c286791ffc7fe09f416f05b8039579c0be0a055e31c781a227f4a1713e8a1554fcb0a2d9953d577c2420a055db1f48715575c9ba1c7871a1f495d321382cd573d4522cc95cb29a89ba2a587ce1c755c701e83c9570c632286946556fc9ce455542f050942d56ed43a2a055b71c494a22a555b34fa83d156bc23a055826e2ae8b9556ac82e22e55a719781565698b952adcab61e955a72c2867d568c81a28687c218c8a5e1a0559f21b8705566c1061c155971b58b2a2b2559301c80cd563ca6a55eca4e55e558b03395870068221560cb3a2b8557f29a8a9555ec9ba2a555771bd80621955573016813529eca5213c8a150bccbbe50f95190a8c2a213a82f217485ca29e8b7155bcb3a1c6556b29a95672938a95558c15218082da4d88a99557c04e033555b0098221555c04a1be5553242935e553c8d628d4b972b78b362e5554b29c9445551c65e1c55543015864d54fca1e54ec952524553713181ad54cc9162684ec70388145097c25e3b14aa722581fa2a98c7554bc23a0a382cd2e2c71227d89d32748b892b9c65e2b9552b2938aa13f1cfc62a2552726389f9548cba62a2551f2488651291c6b21ca4a3f29188c628f4b5f53794062f28aa326f8aa119dc6762d7551b22594592adcab609b551703a814519ec67a29855132b082b931eca4e29a8c7924ac06e24a833919ec7ce19e550f1ab8711542c52e0eb858153fc4ea15d548f01a8651522c9be2a547032628701521ca6a525546319886994fac04e01587b54eac25e01f88014dac98e49d4ec709480392eec6d21c48ba32cc8b212e5c8a653f4b9309694852e1c25a52240df22b80dd2ddc88a5184b6f0a58ec52dac8965234b0f17f93690c2c9020c248fb0c093e90dac8fa2c343570da835518ec3024ea42d722b82d5188c62218e463f188863d1c5c8a61c547a71e187a51e8c7861e84a9b22a8a990b7c8ae0b742cf22b82cd0b6c8ae0b64a9f22a8a9d2a5c8aa2a5471f229871d1c4c8a61c4471b2298719215cb762154acf2dd8acd2c7cb762c74b2b2e18b292bdcb862bd4ab32e18ab11f6cb961f64b672e58b912d8cba22d84b272e88b252c4cbba2d94aff2ee8afd2c1cb062c448572db88552d9cb662154b632da88551f6cb621f64d6329c829635855072428a390b4c8ae0b447b320988a21ec550309082e52a8c8aa2a84b730c08b714eec2fe4ee539b0c193994dec3024de433b0be83390cdc2fa0cd46571898655285c79228545cf0c085cd07bc79607b432f0be832d0ccc2fa0cc432b0be83290fac3020fa434f0bf834d1f0c78a1f047b71e287b51efc78a1ef46bf18b86bd193c62619354eb0399349194c626194466f18a866d0fec3020fe43ef0c083ed0fdc3020fd43f30c083f113fc30613f460f20b94e90bcc60e0bc53970c093950e9c4320e954ff0b3884e1c554fb1ac870153dc90a28d88d625854f3198880105aca2a05a53fb22593fd2c5d3fa2c554ef2eb8b2f2dd8b2d05ac786225816950ecb562eb416b2a2820250e4163058816a00e4c77207889631d54eb227877222e4ec7)) (q (packedGroup 6 0x263889604387560af86a72b28ad22ca8bb21a9527f49d976649f56532558e2d52fc88652f46ab2d586aa594581f25589523fe581b04b81dd5d5c89e1d8975629158171d888b9604c77e26c46471919745274c9fe274871d603c95249353e71ed93e651a580b2e08ba919ec75219e528b2549289565c10e56594b9438c81625485a10e1c9520e14b5318d8b5119ec88218d895219e4b5320388821e8413f10f813d2c6c15218090e119ec81619e45a3293829617f8a725118bbe2f08b022d98a6214385a119ec7a22d48b3e2c68b8e19e46bf26186bd601c9524a0580328797515ffc7d60b353df20893dd5fec82e19887661a757db50f8a85597ca225f64aab2aa81ad2d8c766198882e59788391f1c7c62d857f718c8a1a5d155ef22395ed5fcca1e2a257ef0f584652c4c6ae2cc8b121f1950d5fac8ce23c8a395f9c3fa11b560f22f960d5f8c8ca236895d24dc93625757df236834d5f6ca1e424435f236862a239862e0d748df23388de0bf82fa25783c95f5c07205f57d3161857629484fd38dc5fe39c409f38d809e34357cf01983351a5c69625957cb07984fd5f1c9525ee57c34e89745558c23a558551f20893de54795ad021c34e021857d194c68e4fa86515efc4ca04491794e5c0fe0fe535f4e5887924fc3d20f1893e4d757bb1318fd55edcfca28057b30c396850dbc9560db57af40684ce37554bf20394bd5eac97a26757a7242960e2584907241895e234899d5e8c97a0fe579f1f987ea15f579b2828a7d5e5c8c22388a395e4d7765b8578f2828a7e23096095d4ca6a5d4578b26392915e1c8c22388a355e0d1ce09a910d5dfc37e4c157675dd9765588c23a58f561f29b961e58857535d495295dec45626a577723188e2267561f22b961d05bc092076413f03a813d059c16605b577326284715dbc9260cd576b1b18bbd5d9c91628d56a328684e615455c757183d157bca6e5a8470b1f98709571d5c6033544317f95491aec6621ae46c750f8b3e223880e28787a21b1976545fc92628e46c71b18a8144ec3da1694d6308e8d6135bc9522558d6d1c6c756270871a27495251c6c9c21c6483b20b876651046a72a3883a57b40b320b8766198869a1a9805602c50eb288898e2a150e342d94520b5885251150df3df90620558d951e7d0de43889e643a4127046812600e423f45f879e44e41ef08f81ed1ffc7e61ff465b1a9869e24386595d9c7862208b61314cc5231580390dec9520de561f0a5961d579c24a579512b20391295d8ca4e29c89ba56d4b8b26389521d486ae1978b895d7c82e1d988b95d6c2ee0ba87ea21988b95d5c7e222e57371db88ba1f887ea1cb88720b85717255895238c56c70bf97155abc88e5ab54bb22494b94b1c5224b1569b10096991ebc9221eb414703a81450dac81e5b1430b03d83e90bdc2f60c2404301083691eec8aa1ee535b090935956bc8225cd53cf15195ad3f4c80e05a431f13a831e0c693cd1a1c07e1a1866d2eec6ae2ee416b3f4885205a5537026953550dca2a50d4c8f263899232357532ef974f50f8a812cbc7422cb574b2ef943e5005747208889a519436318b88e618a88da1db83615d0c62618b889e1de86f55cfc62618a88da232882e1df869a1a780c6258573b18988ee232882a1ed94660868a3956ed43a2a1512b28795b92a6c272200436327287290d7c9ca1cd43570d8835e0d5929e0e091290b4c5fe2a687d60b445bb16e8879447d11e11a435f0d8912e4ac835e4b353cf15d83420d193ce4dd85d12c5c7465298b1628046bb05986ba1cb55bb22195ba1e955271d595255cdc89a1ed5733042810e3dc47af1eb86552ddc8122dd4a9313297312a1ca8620e8a915ccc99227e572f15689161528a0e28d572b17d8f7d0ccc3ea0fb80060cc444b03a84495bec05e5be433323083315c9c0ea0fa54df0a594dd5c8cb0a529571f01380d15c6c07a0d357170d3802223d571325093b94b1c51a4b1570f17e86023da570b02280821cb570725e843a2dc534f00f934d5bdc83251e52bb146850a4ae46931a4890e015865503cc1e203c803957ac25a18282ed4bbc81625495e9449d1764ab84264bb511f0fb83fa03a8479446c056243869219449a725e891e11089a527bd28e48d89ee4a1414710f805e051439f2548c450e4c3fa119438725590010dec9563b4436f2548fdd0d8c3620e1836e0e791190d8c37a0e48362449437b0de911d4b8c95615e516f4b896f645b841245856f710596f54b8d1864b0840e4b85703001802608956ff000801a08956fb2478331369c1160428da55bdc4264a9437b0de92995bcc02608b56ef4d4937204d483f519822d0b1c80e3f442b30ac883e0b156eb03a813901bc06601b87b55b9c8ce00388f20888a3a51a55c3264898e4084b272238b251c4c84a1c44b2729a898e208889a26c873a1ab958e2ef8b2650f86d25708a812cbc6ae26e86d62cb8a955b8c91628e56df208889a483d46648394695b6d46a51981e6483c06a) (packedGroup 6 0x297928147aca22348514347a9142100913d47ac41a10191e9548c406485550f0ff89a953bc3fe050549753493f94d8caea2f38ae22ce815657242d70b5936252554df48994371869241507c65e1d2871d4e7d4ee2a3482722288254d5cb4e2149521099d5a207c826e29782654d3d4d20b042d705482d544ec5fa2ef8b0244e47030af87022a3532361f8abd1c8c722273531b4c685f617e8f614c6cf561808ff5249c92617285324e752db09088354b0c92657652af0c182fe15d52a73b38ede180944a3a852a318094964d89629484c4ea18194fe172854e480c3a618751af039813900ac01e00a8185375c1f250d427f09285860a0827e01e971d274c15a2744dbb36e91ed105c4164a84dcf22f985d36ed212103914536ad78654c4d9f2878a223e444631ba8461364c83257949eb27a93564c689d64c749eb4c8932a27a933135dcd765a7969a4b64d774ab92c210292a5356ca1e546943a52f4d37293985a5104d0f23f84264d34a5b205874a2c28a5a5294bf726e97365634bf326e874e29a95262de8afb2cc945254387ce2a5465722798150c7c89662942130c78d9e195831e3678d3628882124d68d5a2258dd65d294850c7c21218185de51384ea53f831e092873315f833f29583b10c7c212177860613a8bf6343833e153831e2fc433f0cf84af22f954d0cfcd0e28682120cf944a356433f207821218194fe0cf85de13a85ca3758a4e0f593f2180948626f8bc22f18b662be8a6212b8952053815e36e873237346ff013822d084cd361bf8d7636a8dd636485fa0848596343519f536941e5ab46ff34d86fe36485ea3758daa29c84d2187860a35694962ef8b022b085f20c382925a085a604197ed466c65e5604dc717d889629b82925378ada2b08b0250f968216984162a34d933648daa29b8dd634d8292225919a2668dc5466ca4e36a8a6e62a8b9a5148a9656389b65d58dcd2fcc59635d4aff2bf9199122c93212289c9258ca0e02146ff1bf8d5a36a8d9e3758a22293967a34d46ff2fd8bf2096860a20d8d9e195c592343421336a8292225919e29b8dd654a8bbe2f18ac22c0943e2e0887616994ce5468a8e13983d63678a1a262855215381f2084830e0c982c235d810625884b226f89565ab89fe371873a1bf860e195519f36a85ea34d8d9e2258a6e5338b9a5149446375513b0a49139466ca6e44e487729b8875258c47214e846d20dc83220d98b5022c08a0d3483703c82e502bc24602b88351dac89a4fa951d148c12204c8039129d1ca1489259027c09e1da80a20258db9027c09e3a1448b2308961121c48a48d848646b448b122848e1299201122d19e122919962bc1f252c589b01c96d161fcb3242d828e62641731db8171581c27e5818279078c1e20ab57cf5ab86ae1e18855502d40a4f740f30a0827e01c804e03c47971e5878a08b47ff23b801213f822e1ff857d5cdd4a21c7562704a81dd576c5465f3512703d83f9400d126400426720687d2099867d389c82a3894b9f559898e28bcbc62e098ad0f9c60657684ea1728576152854e0d183422e78a3228b83e623d55db181831d45dcabe2e693fa54681f261f512745d9126106918545dc4261079175400d2c24009125518c94658947fb2cc90b6576475f1d794611cbc1e2088417305c973621788661cb87fa0b858b709082ed595d65615443b30a0861e01e83b20d358b356d96ef21095f95b9c142527408715d88d62948085037c1fa03753972cc90b657441ef0a981ed285ca52285498726193951f2c74a1f255fb20595f951bc81651b55e31d395e10c7c2fa0c7565b1e296ed54fc0325b95163202953d2adc8122ad42d30a5945242d8a720b4500310891611dacd7602690011aeca6a2a3413f1da86b9017c05e04f478f1e39659595d65615258af25489f507bc4f607b58ab29b98a72648a8d192c64a1ed58a305595d512ac4c6054860226f84a9574c156574553b0269539574d5d21f4871d1c0c1061c055370549535280c9921328a0146dc4ce25591b5627ca1e298589b1ab95db05595d9625d8962ef54ab52a87a53f5c4c23f5465b1fe865a01a869d606ca6214882b9209c1fa1e944d703184d660647c351a87c220993a1625cb0216958931049215623c09219f47af01a87ad622c42648c550b0f3950a0f1588707c87fd620c3060bf858961fca1a4f7587b0c18302172581b1dd98190b5c6020b5587720c80c257c57db29897da2e3587304182c1246c91a245946561bc746197815e274586b0168225619c992494499b225899a60f98635348a8d617c8d2268585b2f098572d98a61506d52a50694bd614d3b61c14a7b28b8a79199c4de18741931998191613c4da187467b2878679612c95237b584702e821209e58431de89b160fc89204582bd05bc14e05b562f20c889a086962e547583b08689b2226883256b946a248865209e58374df8e99274c9c2274583304282bd60bc9922a1582b020817d609d37204e46d31b497f62a05823))) (q (q (packedGroup 6 0x411c99248c5043310810e32b4c8b2238c89256c95a529501f189862e1de889e1be4c53134861d1b1cc1e004803600b8022410904e411881e1b18c521899746286889a2088c5e293958e2f08b6622e8b262988c4a1dc839d199c60a09682ee19981851b1cc1e4108a6e0a4862640788962298ce656387c62ef8cce22786c5413c8a63368c560a4889633989ba56387c62f08bc63338b0a2ce8b825bd860e084887e33050471898c224078bfd410cc1e4108a6e28790462ff951a2e6945255e8c29411c79a23b88ca28d8a1e30788e62368eea41150431e688ee2328a364108a1e30788e623690472718c5e26e9295410d8ae356503704b89a11b1c896189862e2b0943e0af86c62a350332878c9d407d5ae5d18f7307c8a1a3dbd496546485729b88a61ab88553bac1fa3564dd729c9579337d5ae4f39745327ca8a50f94e531ac9c246f487f1d38816254865e21f4c4f31296f62f542af22682ad307cc4e3758c1e327944a31a96763374dd732788ee2328cda28d8dcb004803652c902a08b4cdb226973932cc5ea5ec465b20a8659327cdd63278cb237294b231394e207c8d5a3364dcb3078cb23138eea3368dca3564eeb3138cb21899746286951a3378bb62e64dd723b88ca1408dd63368a3a1899745375c80e32c888629b8dd616494b23074e4756891f1372c62607c81fa56b8cd9362c58e1648e39361c23a5a64c8717889a92aac1160428dc92a7c80a254989d21fd5e252942f354a8a1e0bc485b51285fa3b947bf26e8af91c4c65e1d189ba1c495651ccc8162b9470f25492851b1c98a566465b08687bd07fc4ea1cc94fd067c1fe1b1860e61d89aa1968eee347898e1d5927622c819e3be465b183987605089aa1968d961b2d42a416465b183987622a86ca3628892196935a350828e1f18d8e52c876607c89b21ee82111b2c60e61d81422169212090935a21f86ca40d874e2a78abe4fe81f252b46cb1c3810e1b2487f18392124d689aa50a860e41490361d989b2321485b18388320a3824a59f94b20a0857a07c80922aa8d861d9975e216885e21f8a6a53c95f629289b62a595122ef4aab05589ba133874e2aa4d8726a94264144d8320c95f1322c7422638a6a1ae89ba2be8b991f1ca6a29387421ab958e26e87c656d42df05585fe0a593622fd87d20b74c8718389aa20c87665d7885a3218f724158242356988653c4c8704387562639189196d8763608d1e183829232187665d789b2217865a57d8d8a365821226d88aa29c976a55a4c871838c866048d8a3658b263634c870a4860e1968d8a3658d8e5af82122248a725f3485721596ad196c60e20c877e030828219682792cfc1f235648375d887c71f18bbd1b1c1fe3ba8c8632286c63db82424d6904e40c8b3e2e6945254a85f220d4b3f225951a53396ae2868a1e4079042412889e38946c741381fe20c8b3e41186c61ce874222e889e4104b3f3ba81fe2cf8d8652c81f21ee904a26c876250b90412cfc1fe29a96f61db904226c898e41298ae44a46c729a8eea0a388ae07f958e26e8bbe2f18bca2ce94065748d865bd90421b18b264124aa7016947208941ff07f8e451b2c9ba56f41ff2a98b3e224860e26a81fe26386ca3958a6a29391ce0508cf604387562cb918a1d98e4d473c98e1df8172393874249d46cb18389aa47386ca4e251cf263860e050949e3659542084889a2c9975e3634b3f2a981fe1838e4a183905a2cf8bf326f95692cfc60e2ef94522cf8c76415917651290352a9c60e3bb81fe3be819e1b2c866515419f293898e29a888e20b975e22e938a3bc873a347958e1ab89ba2cb8bf22f1819e55b41ff1b28ea61838eee378888e2a98d1e4e298123bd8efa28787ba263975207f85fe08c8ee52a9c60e26a8efa1d5898e49d87663bc815656393622f18b3a57546cb18386ca3928e062a9942e33d4aa74e298123948e561ee8a1e293820259e8e3e08c8e411b2d58a3df860e0a3964a26a905a2638d961df981249d906607e8aa628791ce1b2926e4a4564b18389aa5099059562d58a59d8d4260495423de558b183964e484542f26a94272639589484c19605097323dc89aa509502b1779211391ce4640a8d8650b8f6e08e964a413542f3ba904e50b904a550c1fa1ee542f4138eea40a8d8626c954256390461d8942e41055433ba945245d944a40c502b3ba902a3db817241390465638bbe2cf8c764128b26610904140ad04e59d8ee907fd02a07f53230a382b74c882b5193c64e5508279569c74a569433b01b83395a6c81a5a0c09a56954632548f6d4efd3be518558b06596e54e5c036004822254742870a185d9482d20a0e391e513fc8d629584fe15f519b01395891e3c746466464f01a864d07fc1fe3b842af00b80360ab878d40ac1f640a4aab4e58aa9037c88a037502b07e902907fc1fe07d8ef558ac6e605055db08b822220a9465572c0ce0058135568d8924945583485840e47c411356081120458ce9560cd060428df1553d292) (packedGroup 6 0x418bae2b382b1174c61a11dd6e211d4533312861a13494c6172843a10c84365b2851614c80861a885d221b870624887ae1908a411a8c8720a993d61c145331868c4a13484da17284320f78532174887214596ca4db843602185762b5982a25b873628f960e28e882226c971a1e0890a1a8496f250896d14cc61a14596ca4db85762b5982a21b960a28f960e242817e20889b25c687361a887810cdc336129939a00285310cdc0665f288c60cd4c4b13494364c684ff093825a0bb82e213f93b91c6d0060268719311c47a11989165ea43970e283964ac4c2f17e9315308c98e2239751307c75626386d5306d57e3f289f5103c4064ad92de103917924ec22a24e854d0aac3f259083ee0aa8879173c5ce4d74c172258fc5213d74652393dd14cc5325db46d721388524e786d5123c29260844834899266120848e48691264694c0f208920d300d60200096d12ffc0025614bef259862d2bfd8aa2bf8b992fac3461614be700195592f6d17e5f0458b09293be1624bd725185892f4c58e3b3490f243890a519415b05684c646c4bcf20893e52e5c82a4f94b7322582924d395192d4d3b65194b431d886b255d94f92cad05e26e90652c4d70e5ca903d1fcc7ee1fc857d1e4c7921e28a352bcc3ca0d985792bac3aa5c6446f07381c611b4a975bf834d102c7de21e4407102841a10884064aa440b10291661009171102c40a1079159296d3a24b09465285c28e27bca6a0b5417f22f88c2272402f008802e05f451f4b191d614791dd1fdc7f6160496f27293f225b45bb16f85b924ec1e608949034508db923bca1e2d4471b2549109196c4c61c6404701186591dac8221da463f240863d110c4424f1482720488251afca06541435f0d7815d0d8c362057445f11796f903fc0fe1af48d34ee88d22dc47db20595390d2d2ae0d247d31d398a11edc80e52a474b2298b111c6c15a1c6463f011863d1c7ca96528941d1c5c8921c5884e212986252e4717224810e1b595962ca88522ea8a8d1c3c10e2238ac250f94ba0ac885207c94091b1c28e60c466729d8a15196c9022bc82f5192c41e108913d0e6c8a219243670e6835a0d983764ac439b0e6837e0e392cd0e6d29a0e6929d0bac30a0ba431b0c6855518bc9ee189c62627789e64a0462748c89d648b42eb0ba829e0fa42e309697d10adc77a5d642af1778bd9057cc1e23988ee23688ca0ab8a36057981218b97e227189c223288e6267928e27b84da323415f23b88ca0ab862628d95ae07c8cda28682e205782ca30788e600b88da008818227182b619681561d38c69196cbd259d8bf90e7c23a4a842b705782e20a38c1e1ce82b61dc839e2fa8bfa20589522cd8a4e615439f0b68cc630a881619942db0558bf64d887d258f42b71ce815e0b8828e30782b608e82da58f93222ba86c63348bce55a42db2298bee2fe88961f142b70a38bd20ad8c190abcc1e0b882ae05782da0e78a1e23988da23289c6183929619686c50e7d73e18997460a382121d38dca3398c224d896210b6c6265d182e205782ae3078dca1899746004803608982da3058c0233081fa47442db18997460b6839e0da89521d18a1e3338c2208e862e5a0821118bc8e6232901d0e7d7e24a242db1b088e6232899e5f894b5057c6260578a1a2879746315415f1c38c1e0b882ae0e7862e1c7815e3128c461cf865e2ff823a1ab862600b8b961c58b4e2d08b522ba8c560b382da56b97464e5828a17c8c2d1c7c39e3128c1e1c38c461cf865e0b8862e2ff823a20782ca229801200b80220608bd603381560268b9629690d61f6470f0e78c4a0b882ca30788e600b88ca008899e5cf898e0608bd605591a918bcc4a23988ee2328cda18b8a36196c99e5e2462f1898a1a2888a1e30f865a315439f1b082e2307839e313860e055870d0e7c2e230788e62368bfe207823a31789c629a957a0e78bc62f2973e2ce94062f5874e18b46c726e8cd1199c74a24e462f6288bd50e7d7e2229839e3178c4626e8a4e1978b3643987d90abc8ee2398a7e1b18cbe0b882ca30788da27189ba0ab88ee2328cba28d8a1e4a542e31c786c60b88cbe3108c0e18b954232e462f1b1871e0b88c0e1648c9a18986c61c795ae5d185420b88c0e18b802e00885961998c7d1c7d44a18b470f3178c4626e865e55a8bc62ce87461c742e318b944a18b86c632f8c1e0b8889e3228cad0b8cc1e1b18cbe26e88e623689c620c88ba0b8870e50342e3090883200b80220b8818606f95dd1c3c7b632a97e21c34b372cd8bc21c447b74e2860e2f994ea4109155151d46615187b5318d00215e4c2f1778536613968d300ca1e3304bdb13a965518bd03631b8c2e2258c1e23988da31c89c626e862e2f68c662e28c6118bccda300881e1899746286889a18b8a4e29a958e2ef8bc250f8b662a08a6226289521bd87723185037307903626e8c7140dc79a23b88ca28d8a1e23988da27192952f6cc6630b801200b973e2f6813a0439155407d74240d901d)) (q (packedGroup 6 0x208889a610846e15184de26c876e56b9746150893e18781be192c8221e289ce121856f15b85724ef45474e8854511bd81222684de0db89b21db9842208878a1b3806e547846e1bc463f582837511bd8126108822226804213786ce01b951e14c836e26c876e1e281c618f8be61cb871a192846e03f93c20fe471b226853226c873a10386a3408902e1a8902518fc9b26049842208889a13786ce01b951e0db876e1e2863d1bcc3d218fd3a218f8bd90dbc8225799812610889a26c876e010962e14c86ce20886221bc88aa1ce836e607907241f8a4e29a87072cd89ba19798b11bec84256d436f604984222689b21db804258b85321b3882218886f20db8b263f9898e57c92ca073977d1bcd08e5ae908641e8fea26388164b2837e0e28b1501bc06e56c404326c876e1ce9842604804229a8a2229386f21be858e1c1888e1a88a823ff8ba620589526154707293981e40289ba30646fb1bc804228889b21db873a610882260485921c689521c18b261be471b2938a6a30689ba1be888e2a08ba62d98a6220587075798e811bed5e60e046f30108a22604984226c876e208898e1bc95e616483832938e8e39f881625483811bcc98e2938a22607858e4028ffa20583836158b35010d8420e0898e1bc858e01046f3610882257985923a54383604984226c876e208838257985921bc438360489b2288876e1ce8382024858e4019016205895252995ce2a1438360488222269842140862226c85321b386fa0e0980640146fb13781ce57c8d890e0c9564c191360e092c91bcce963a2851a3a646d34fa8b851b3c89a2089612243884d1b0d4762ef46a326e8a6a223898e1ab8afa2c88b9a1b4465b20680a2256464b1379842192889a604853226c876e1e285e211a80fe16e861d192c9b21db889a20898121e293a201b8bda56b863f5d188e22828375188c06e296976e1f045d723397ea21345d337586ae20d45332089792246884d13fd45621c860a505825a05c815e51e877a1f99882058812a1be805607784de13f451b2708b89143d6961198579142c35635d8579040c85e2198101100d216100922109dc2761e58a99141c992142850648c450b264921d141c40247e440f103864a47e841a454440f47b988a4514407101840d127c2920f6441729383db29c83da17e98962d2441340e85fe3de41f708081f63a7440f10384121098415104d15e1049169009c0260028135125c0065bc449301d93810ddcbe61cb96a90d6c61a48c416b00f861d01cd20a0dd835a47d404707c96a100fc03e17a8072098804613684d2098816901cc61600f85ea490861600f85ea134849201c81ff51381fd01cc61613684d201c41ff09281fd124ce3a17e860238b944a38040734c6941601c44770868279114c9465c6443717a924110cd25e297926905ac16a10c843618389be495843b05f93b2273817e2d8443705a8432036896626f843644291121858a5e05f91162588a3510dc09e09a87b910cc432183901a4048042287875619690161d9927d05ac4b218589b205a84321838766404865a405443303689661c6416b26f956a26f89b21ce8bc62f28b3a2e09406520895205a952626f981e1d989ce40292661f485fa3d7944a3fc416b26f860e1d889ce3ff92661f485fa3d6944a3fb404713684d212c8cf205a89b21ce8d7a26f956a2f18b8227f89fa35b860e011416b13484da05a407320c95de09094ae22e861662d801201c802905acd7a346954208440134b68832008801205795de05a88b90cdc22a28f84a50bdc2f60cd947e4f884310cdc3360bdd23e141850e142925a47c92c2472403f185803d01cc04e01c816b1d980d100fc4d2312803e05a944a3d4416b134803e1368d6605a8ec907acb1a26f8b7a27e416b2858fe904cca2229a89be55988965d240472638d7100fcc4a512803d010c98e404403f312861a134853205a81ea10c803e1ea8a3d00fc4d21868c4a14c816a04c81ea10c936e079924228684da0ff845210e84360f785c6170914a010982a00f91a20118d3e0438ea1011c6020548d1a0438d7900fc03e3b5404310c81f201090da479887a03f849e12891961c991fd010d24649482f61b38aee3b58f5e01186f20a394120104453134861a4909216126925612492065c48496468443347c851a47241eb134861a174816b129947e07984324ed806621895d904ccc4a18684d204c947e113845210c93b6188886256785d504ccc4a14c861a283816a170917e11d861a05a84d214c8a0e45f924207a8c4a16684da041845604c88720a2886628692a622591f20af851a2b28ad24728ab22ec93d61cb822e50086f6092882a0a08d7a3d8873a0249645188c872219844e614416b312861a05a85d310c892505ac61a31285d2175843610e92421b0853216684d24a984f600fd1f245292521468d0e00f88fe4728aee4f586f2491862218f880a05a45d3186924214c8a0e2868c4a16684d229985c64a991f214685d22258a8a) (q (packedGroup 6 0x196877a01090190acc31e6028a91007c01e22783c25bd883208488ba29b860e1ce876205380a602790c60c789522ea8b8228041b3132810a20c94b257c81f202482b22ab81b10fbc60a4ab81cd029c83206790662ca905e2548a4e22a865e02943c30fb801e0f0860e1058356084877a3a790c604a90d21d19249105c3ee007809e0f0437f0df92410f0c60e0678e5225490660f08b6e3de43c3067860a18783c208481722738b2a30b43c3026924e43f83c225943570a483550fbc01e3bd83eb0e594563d2828a10543a326e871d0e5c3a23d243870a488962bf437f18592210d5ca6e0cdc8960c794d260c409f29c913a536401f027889e5bd883222e860e1d8801d0c0c9520b5c65e13189d1056cfa63ed89ba21f414f3d28f323d088aa29389522cd865e5bb9761007c15e29b821200784d2237861e07385f2062814e05690d1053c37e0fa401f084883257c94b2057873a0e1971e00781ce05390c643497ae61b8fbd053c5fa5ee409f02784da18785f2182814e3d28e9e06e8fbe0a4823a18390d2270878e431414f0cd809e136861e182812e1de81d605383a201182d61f58b0d0b5ca724a840470c08bbe2258045027c60e084809e3d28e9e04a90c61d689520d58395027c60e29c821202785f218283a20a482d60facfa60f6c75a5f1409f18784d2036809e17e91010e8cdfa2db8ebd0e5ce9e43190d23618fbd0e3d4423d2438b1648e1d0dbc59a4248e6a13f8b6e3e443370cd836d0dfc2960b5436f4248e6a2db8f920d5c60a1658169011cb0201142bf0a493fe60681f21f3988e09e404750f8ac229b93fa2a280460a482be16a430b0a498310c0d4da3ef42bf0f582bd095c2562e642bf2b0943e0af8a8e04197710bfc5923c342575148bf1074c592424411f04794d5059c6e611e41031649069002d0ce293800a3eb81023a485924209456182944a0a290a217e83da10d9055040c00a0748fad02dc35a494400b00282123ce8a16433400b433800a3ce40a762c8b35002c2563a4883257c94b2579987640390ba163981e420800a432876e22e81f202d88960a38a6a3338cca08c820642880a605985fe5528bbe2b08b020b085a604183d6040425708e90ce29a92a23ce422321186f9074ccca33381cf20c95f22e1804e52c41c31d6815254d81bf4e3952d06ec12a433876e06e975e43187522549272241936906ec0d642c859208c909104ac89e1d888ba1f8937e053860e43186b2254812605c8fbe0a3952e2b68ac20358b6a42c944e42440d70a48a6e22580d6433860e22786b21d890c622e89521f8937e053812605c8fbe54b8ada2b0943e1c041270988212026875a4419272564869255540d75ab848e01e821205c8fbd01ec8960a38b9a2eb90b62b382ba07c94b258e8e9d010c092026821213781de07681060538042433898e22386ae2e89545010cce6338812a1208f4a54b8fbd002c74619788a62938a6a26e8b3656d8b8a2c2884219695fa3a440036048822226984206f80021518621000d81206f8966010836226c876e610800a18581c207381ca18684da26a800201e82fe09580d606e8f5a04988ae607837a254888e0a38ffe1f1900506ed3264af842646041270e383a243d40d7259857a4b8910a0e291f501ed81206f800a13680d6604984201081be26c876e01e81263f78fe23fa8fe626f8b89049c9b200281ca186889a61084da26a916e604804206f8002547878a049853621388c20fb85c60aa4127002861615d407b2598071000c9aa26c876e1ce889a604878a0018002035916e03f83ea0fc937a21e88c223885c2213807a28e40d7259807215e400300089aa208878a18e834e45b89461a8856a01ec21e152400b604889a06f9842208846e01e80064fa9372074800a04980d6046c47a0468465049c89a03585e217a85325e597e5035c96626a88d2101857a4b8839644b837e448400b226882201e93ea4dc81d2002846e60481be25998420d580d6184812626a8af2101830a16b8575049c61217885ea4e68575035c50e035847a046c91a5ea40d726a8c6101ec46e60481be259836e610951e01e801e23382fe0c088ea5fa80d6267854211a8af21429516400408f03f85b901ed812610951e11b836e226836226c876e1e28482088807a5e5863d01ec362120822201e9812610951e11b81be25989b21db88221e2820e14d8542187860615b848631181ba046812609787f6023448726a8af21429726400407b6049842547846e06f89660db89b2208878a07180d6005807a4ea8a5228e853615085760d98c4614386060fa422326c876e22f88c2271846e28c9812610951e06f836e2f9822200696a60d38485120c60a058446f20889b21db889a610981221388be23089c624698122fb81bf226836226c876e610882260484de237846e15186ce19493de213806a22f88c224389c60f481c606f902a2468482192c5ea44744832e189aa0fb84061928b1212046531518a32194893d1b3d812) (packedGroup 6 0x208878a5b68c0e19986460a982520a18a562f5441722594025468f9d104c9521d6946d0fac92a33743c3149852a4f743b728c86450e7c90e2574397087839907bc20a07b438f11f92050a1d3760a188f50dbc896421830b0438c1e60842ff27090ad0b6c78a24689750afc94a3dc87b10a0c972268424726f928508cc4ea51785765e787f20f889465b14213109914907fccfa340880a59841eb2278b41074c7621ac970a0d3866a2508a45073c762291408b200894602241bf2228b764d5882506ed6921e94033227876253e400f0c1800e00c82fa089855506ac9464ee417b5348a8505dc8563a0416f05d817a00e404729c88aa174401f1d68b362c2881e0268ae5006c01a011801e3af8c560fb401f00681aa007800a084875605b41b3186917906ac1aa06c8046006801e002898e1819876049861e3cc8f0e28f84de1368952288896626a934506cc01a007800a26385de1788c863c38a3e3bd8a2218684ba4c241ab0068f220068a6e007800a263888e2a38b9a514838d04eca5215f412b18081032558fd5035d6ea11a407b0918281006c04601e935a007800a09286064ab812628f866620c94b237295f2125804e08b879600684f60a985762b58946035821204e810e5f5834e0ec8aea59f83b61788c86193892e4dd88f617682864e4964222c873636c812a46340d7181857620c95f2364971901ec0d632e8cb601e81ce01140d7007800a04080d5056c6a60b04103011807a18281724ab815e4b640d7123821101ec07a007800a22480d63e68a6a2638101035c15a01e4047035944a0118f4a007800a4678f21035c01e002804603582121d58ebe05bc98e3d284c607a40d701180d63c88ebe011801e002898e2238f4a05b8f324e286025d48a2208c8f0d05bc0463d2801e002898e1d489be28b9485035c396011c04651280d504ac9be5b040d700780d6387800a26388923a78a6a040c6c252140d70358212007800a0408fbe26f8a6a13195262de945255941030848756043815206f81a9035c04603581023e9812a08c9389040c01e035800a08e810259d81b9040d67227390c643496c21df874249e40d719c801e00280d6002875226f8a6a2e740d706e80d5011c01e002804639d919e3a740d7434851a431404701194560a2860a505801e002889203588aa29a899a056903a1648a4e1f1898e41a90aa040975e084909a1d589be2548c19056c01e4678009040c5ea03440d7515828a22490b22638a6e0358a8e4348b9a1d089c21d240470118e1e39d801e00296ae2e694525108079011c01e002807a01182121238a163e64047007807a0408a6a056816e13680460e78f99011cb6e011416f58d8009056c01e04085ea1848159040c12a2db8101056c00a26a889229a898e2a392622eb84122b3899a056828e3e6407b007800a42c8fbe01e96ad05ac98e1d58715056c29260f40d31368041007c89e007860e034815a5bd88324d6821222e8fbe3e9875a1d8895222a8a4e29a87063ed415b034860e007889e5128fbe3e9812a254944e51e88ba26f82121ce814f5208fca55a40d3183801e227814e5bd883208488ba1ce87620348f4a3cc8f420568a6a29381561c740d3084883252c824a18195f2013812628f822e1e5801a13d80d2162857629583b60ec85e205a860210c416b06c9065053c60e007814e37e8f4a3cc881e2548a4e056956a2f08b661648a623c38a1a40a415b26d89ba5d58f41053c60e0da801e0538e9e3a18a6a2548a4e0e28e6a513947a2858211053c28e183801e227816a51e88ba084876205690c605390c1056c15a084809a18182ca177945e13a861e06294fe0e9854a5bf955e05490f105ad44e056c28e2d781d23a7414f1d382d9007c89e007814e20c88ba18390b21ce876242688aa29a8a4e42a89521c1414f0078e763c881020538f9a18290b229a89be55a8bbe50f831e40e859617a8169053c23a59c90b1049c5de18181fd029c55211c81f261c4043182861d007c042227801e04996f620c821222e861229b860e1ce8762029814e17a816e0af8a4e057889628894ce59e8b9a2eb8baa2cc94522c78b82375815a33581cd0afca4e057883241d8ca242289524b689ba1f28f9105bd0c6424965e2058952225951a2eb8ba62b38b1e2d982bd049c042007812637e8ef617a82fd049c01e010860e0498e523a185ea0da89520f08e69049c01e1868612010860e0da816e17a81d2293830a358812a164801e184824e183889e166907609694560b889520bb93f621c80820498762061430b164836d05bc60e227904a41989522db8f7a09694560bb887205b82121d681261d8830905bc60e412877a05c905e2548b3619787462c28bf605b94a50f0ce9e2938a6e0e2c8962888c9d0c2d04a4179066254809a5c88b3504ac38a3e4404322780425bd883208488ba183873a1d8835605340430fa8a6e0c78b9a2eb90b65148ace2c794da225860e3a790c604a90d20c2836a254874608494a6))))) (q (q (q (packedGroup 6 0x10b813255e8d5504cca6a0c78baa2e082b228089ba2548fa102cc132006888a08a83fe28f81c226a82023018c0a3828e625708a6a2938a1e203856a045867a3278b2e17c9192397894e2558e66093814204f80b238a42030ff89aa0808a2226491e107fd43a23b41c3006888a18381c23978a6a2938a1e20381f72548c9d070c01a1838a3e08a820228891de18691da13281fe51e8806598413300083fe070814204489aa12e813257081b1070c002208813233e8a6a183865639781a2399417b28881570c2847d011c01e01182ba05581c207d965e05e8da1070c1c2055c8320a3800226c873a0558da211f836e0cd8abe195884a1fe908d055c89a20c828e0ff84322888896264982e2eb8ace0b081f20558b964f788e20ce95324ae443326c873a00088320428aaa1838656288982e36f8dd22eb88162548b1e57f94a50aece6e28881c2000817a34440470118e6e3e58ca60fb404700781c201182ba0ff85ee2268002208842e3e78d5e288853204289921328b722ea81f22bd8b964f7842a23188e2282833a0f589a214d916d10bccda0fb42bb000882222680460ff8e7a344810a17b8a2214c8b722ea81f22bd899213293de4f9842e5e58a0e14495324c3404701181c30068a2a08094be2d38ba660b404700088220ff80464d68d5e04284b6264858a26a814206cc1b246140475128e21007c01e0119676007804610c828e3f3801a0008da2225828e054952e2b68ac21c382ba42181f225281c241e443316480450afc5fe0bc415720a81550a9c4d2155415710c946904ec78a0a94047007813a0af804600694b207c81550cfc24a20c85e2181857e0cf8575011c0020078a6a011819e52c85ae35f8a4e11b404700085ba17080461668d99170c9b21ce855604a803d16ed4b216bc1f2225828e16b82b9155c5e2104c60618742bf01182be0b5c01a287860215a42bf0a3800227b8cf9094c01a080815722281b904ec01e04e8e6e22588320a381f652c81f20ae8ac62d394be055801907dd6f60009876421801a19e9079055c9b21ce82d504ec01e055883207d813a0948d965799499094c01a0808a3e20c94b257c804e08b81e609482be5bd98760e8cd5a0b2d09e19e90a50afcd5a36b42531788606145861e17283a615d413b0008a2236594b207c8f6e36b813a0e841f7007828e0b1801e26c873a20c94b257c81f2024828e22582ba2b28ab2591418342d97fd055ce560558d12000801a28f822a07d961635685e239e415728881963f4801a20885560558e7a14c82be3db8bae2e98e8a07c8b1e2d98411055c8223098c2a1788606094865606582ca3a681561d385ba25287722f98bfe06091b916ece8a584980d16bcb1a2af459b0b491750c2d4d2105404718085b900dc742011401f007803504ecd961788dad007c13a1648f96225859a2938a6a225881e2088002351801e0c28f8a1ec86422528a1a07c8c163278bbe253958e1d78f8d007c00235188222258f860c2801e3e286563e341bf28781bd04ed4560a2813a3f3801904ed4560a2860a0939416512825a16482623038a1a4e689b21ce800220888960b584162eb8ace0ae81f204e8bcd0b5cda20b5836d166c01a07e81b9142cbb645d43a318186390b1c2c600641a325488161d68a4e0e88b36197850a2c281a219f422329389ba166865e088459b29388aa2548b3619795f90a6c9521ed40370a6859a16b80363d98f7e2c485b916bce4239585c238f459b166935a0678f663df86722058a4e29a94620e2459b5128e05056c756307815911bc8162548389105c89650040f320a973a03c429b176829a10594b200d81f23e08f9635685fa006800211b8599105d4b207c803616b8a22095841516bcf9e20c8a223568b720068002357810e1884037092860a0fb8cda00d429b17685d23828e5a39b945617e88660a685ae1918569174c5da174813218f46472868c0e006463f5158866096860a0bb829a30a8c2639e85322eb8b563f0801a2088c0e4e6858e00f8e3a0b8857e02086be01b8b91176c5da512863e3e5889618185e252c861e07c803e1368d4626f956a06e89562f1801a2e089b21ce948118fc606178863b187858e00f46231628fb1176c5da5128e09176d44a174c13238845c317e85bb288856916bc2f239645ab3ec867a3ea459b2258a6a54a856a2ef8a2250f96b23e2446f20c889e18388ba1ce952a15a8bc63678a222e0846e25a9481162c60e1958faa0c08fb915ac8965084557344816a3a545532958be9151ca1a2878e26006453705088a2596453322594cd149ca6a0c7451b05f81e9143c746142c95214242d718386565ae907a0b5908d06ec80e28781b905ec99205e847d0c0c74e0c0450b26e89fe2de8b32514871113fc9523ea44974668769121c9161e44267205826500dc0361ff44831d687d911fc8961b1446f2868a223898d4511ac60e19593bd10dc89a208847a11a80ea60944332838b950a9d352609428729d8a79094c89a) (packedGroup 6 0x17a826a1ee81d509ac26a43e406f093819e30d8c3216e857a19c801a09694160a788220bb855205b839e01b42c317a85de33a8dea37f8de226484ca29c810e075c01a0ae8359043c8865fc880e0948b9a253984a514883a5638df5027c09e17a803618686120b081be00683c20ae810e3658bfa26481d608797810b0c896027859620785ea177803618686122938a6a550801a26c83c20ae810e0b089925e0853a15082ea5d1962a10142c30678be215e89520758c9e0878319043c89a208810e0cd819d043c672254809a43e910e44289de0e78932444409f17a85de00d84b60278e56344835639e409f29385ea177803612d861a02782ba0438cf61278cfd05ac2ea101410f0cd882229a8896293819e25488160688c9e3938a1a19593de0438e49027ca6a22585ea00697f22038a1e2e68baa16e825215a94522bd89922538952255956a56389e60278d0220e8d09027c5ea177810a0b0842a14a853e36a92e60f4859e38b4037186861200d85ca027801e1628a4e26c873a29a816a178850a1648d225588ea9142c58a3798de2288982e2e694520c7956905ac58a17b816a1648efe116cb6e3aa416b3798cea3768dea16385fe5108dde0698bc61168b8259983d1027c03617a82ba17785ca186861202780b6142816a34e85ce3be450b3458ea60cdc9925b3416b2db8ee61738d2502dccea3768dea37f8de217f899213292f5027c59a02780b63578f9e0d58f7d02dc0b63658dc636b40b705a833602d903d0cdc28e2088a6e45d833642d905a54b8656437409f59d850a350809e352450b1428f6a173c9921328359166c59a3958d1202dc99213280b5166c59a381809e38345cb00d882257c4037006803636085c300788862038a1e1628252500894e0558b9a20e945256385bf37d85923c2458b3c4859237f415761289521648f0100dc01a18685de17a85be162880e26a88860558a1e16e89925b38a862eb8b5652f87a207c86325e097fa34181123448cfe34280361d086d516fc5ea177801a183858a055c36a28785ba2648a862eb8b5652f81f2055826a5e08daa445415728789922a18b9a51481563768dfe5108de9055ca1e2648a862eb8ace22181562548252388847e34441573408e8a0558e1116ec886067895209485b739581be3be458b09e81f217a85de2218a1e16294be2d38ba62a1945a264903d16cc8c25b541a7489914e06991010f1c5fa37a43470f183460e745af56e8c750b0c4ca48e42bb26a82c215082b9166c28e29a859a33f8336390458b09e81f2086857f1ee80190d0c77a589429f515825a154829e0bb89120d08185043c1f2043453726481b114cce7219e8e75144c9ba1d38a910cec98e0ce41ff39e8e8a3958e9e07f95ed002c88e002450707e820112dc832577431b286831911bc8865fc44632038251072c6ea072445706d9899037c0de0064017005966d111d582452443f281917d052c14a43f432f0ff83f10cac642370419b03a843e59a414b452819a4684053014976d04dc3fe04d40ff0cb832a2309689023c0fe023814910cca0a16f8281072c1ca1158141064c82e5fe81921a7442726f89c23d1441b0f68ded0fdcf3e18d8f350dbc97a261814b05283f90cec88e1ae431f26f8dfd0c2c9922c142d726193c1075c25a15d92ae2e480820bb40f75e1979a0fd85ce03d88b207542bf042811636982be35442c714f853a1f0402b20c802a195815d0aec2ba5d1402b20c92da62d865600a42c356b82bb1b889b107dc80e293888a287825207d967a4e142b323188e226842832608a7d094ca4e29a903107dca4e39c8a6a07d421314f97861418446103420322294be2d68b4e2b48ba60b088525fc41c307c8e5640f815b0868d5a006410f225898e043815905ec832586413f10691f104cd25208491f1011c04a572401f007804602c826204c800204f4133098813204fc22a00681fa47241330ff826204c8be655c83ea208889a0ff91f24528426560925225e891a26841330ff83ea208889a1e293de4f99796282953259682aa45b40b3011801e02c861a00681fa098822a12e91c502cc01e0ff861a17b889a20880020fa89b202c853611885b614140b31e283fe240840e16c891a0a04047011801e02c81320a3889629a831e2eb8ace53094b104cc13229a82d60a380020cd8cf904cc13e04c801a08a8a3e080413304f83fe226800205089aa26481b204c8d065d78b26342413f0a382c6000860e05e81333408a4e29a846d02cc0b204f813207083fe26a95c20068a3e0948d9e3e2811619e91923e1987605042530ff89aa570935a17b8a1e4cd41c304f825104cc13e20c889e5bd860e19588ba1ce825204c815e0fb413f0ff80020fa813e05089aa07082b235195c206c42b30ff83ea000813e05089aa07089b229a89920c78b9a51481b2293846e55e8d4e1d98d5506cc10a13281b1070c3fe4d685ee400916e18582e904cc132351413f00089b21ce860e20c865629a831e2e69452)) (q (packedGroup 6 0x2e6819e514899255a957a26d89e627880ae26a879e4c292fe14f81c603d840502bc60e07d409f17a8036184802a177809e26a8002006888a1868a6a203825211b894e2e694521899569027c00200683625bd947a183800e01588062229542287825215a895238d9385015d47a1fa877a22781720ad81620b98456015818d00ac03602480b602c802a3c48d3a1638a221628ede0328f3620589521d6809e3cf90ea2eb8ba62c78b66524409f00a80b602c858a00d8f121638ede0328f3620c8d3a19583023d1402b02d80b2186861200d8a6a00a809e17880ae075801a28f88862038a1e11b82522e6945255a89e648e40af02b80e23498d1647a8d2e17f8c2102bc832540817a09098b60938866013822e22e80ae03c876617540e302480e2032810a0ce8b9a514810e5108eaa1638ea1043cbd23bf410b3c1858e3b540e32938a6a03887560ce8b9a2eb94522c7810a3c594423ac410b2238816254867a32786825fd8019038cf063c68eb64388f29027c02a29a80b602c861a18485ee26a81420c28a4e02780e208f85923c197be34840e30c281424d680e234591ea34b888e1809751038c30a26a84ca5ef92f61808eb5027cee20678eee2888816254888e327402b29a80b602c861a1848036183809e178802a46681a6042402b183889e20c802a19588ba1ce80e2349810e34a40e329a80e23c58eb20b78f2d038c10e0688f1d027c60e29a809e03880da4668192042c01a221880e2878a4e0558c9d038c992183889e20c865622e873a29380e23c28f2e288881625497d9027cee2027859237840b7186803602485ea02d810a3be8d3a264816a26a81425ef8f3d05ac4ca264860e3cd8816254875a2808b162df8f4645886562088019042c0b617a85de04289aa050816a2648aaa454416b40f8d961239059042c0b617a85de186861200d8092183810a05d801a16d899206f8a1e3448e8a2a1875a4588ba5042c60e227883200a865622e873a04289921518a862eb8baa2b38b1e2e0816a374873236f416b11f84fe280410b098819e36581c23df9062205895252b823656940b704285ea177861a184803606c81fe26a81420c281de02d823e084816908fccea5ef8df102dc5ea0c2814217780b6084801a22682c61034213207879a2218252253821255341df3b98c3230d8de20778b6e0068ea6208889a1b441ff184861a17785ea04281b229a80361838176006888607789922a38b9a2e994522d98a4e55a957a2a789b607dd7563cb41df0678de220685b906cc1b260e801a076d8ae1ee41b320c889e183802a19588ba1ce809e26480e234c8f1e3cb8eba132944225497b5027c83222788ba1ce8656027410b0428256149416b006889a0b18169042c89629a81b204285ea186803606786720368a4e205895216e8c9e0068a1a208889a0b193ea5d1911a57141b317a810a177861a60e801a05089aa22581b206787ba07681f205e41db1498b9a514956a264889620382520af89e645e41b319c8816254962e0948019042c5ea186803618381da00581764d9801a222860e29a9542293836a28787ba11b85ba32781f22eb89922548b5634087a2132810a06c8daa08f41db227883222e873a195861200a860e17a85de29a889615181da105801a2e68ba608682ba51495ae55e86321b992ee067853636d41db29a880e11b82522e68952514957a3e8944242541d71e28496208889a26c93ea5d7868e5d195ae5e5978e0dd41a7183889e208839a4f795ae2f38656033960e1a18a061244193208839a0fa93de58495c505dc0da1e288220ed8396033807624d95c614f853a4f740af26c87821a380ca02b974656b960e09c820a0d397d1047c19e19e9059043c81608889523c285a23ae40e3088958e34a8bc62e08511027c83206782223bc406f29b87862218a1e11b961e1aa8bad00dc06e00d861218680020068d8203885c217785ea027830a26a978207c810d027c3621de947a07781da04b809e17b410f1ee810744a8a6e3c940e337f8a6a043400f23388f228d800d01bc06e00785ea1778036000801a18680e226a81fa069826219c877e06781de2648aa65e040e31de81de041850501bc036186861203884b605c8002006888a1e1801e17a85de01b880e287811e06e945609483820a2895205d8531047c82e1df938a07781da2198ec60b980624fb406f12d836251e83421838162309806e30440e300785ea00d861218685de04780020068d82075877e07781da0388ec60188191075c1f606ec1fe3a541a722281ba0e8411f0d8801e1de947a07781da027c7ea1f992ae5e7858613b8082047406f20189520944037184861a00d806e12d801e093809e162859230f8c3a348944a09682e250585c23bf82ee4fd8082006803a20885fa4dc81a5027c4b60078cea37f85c2006944a09689b20bb831e1c883c613192f901bc61a00d809e18484b60b085ea177881e165806e26484ba09a81d634e8f2629b912a00682ba5b341d7) (q (packedGroup 6 0x20c89a208878a00380ae4f788e22829776023813a11c4007226882200380820018179021c78a003894a1ec8be65e5978e07883fa1b7911d020c89a0038436031811901ec906035407301c865650681a501cd41a071405302a807900fcc52004402b03881e6033402353d92f1004c00e008803e155801218785f2182802a06d807204396b642d805245d80dd00ac1ba37740230048022512860a096941651582ee4fd886a21c80821f98a4a22e81aa1ce802a02188ba1ce895626f94823f2957d021c722165800e255808a27080863a693a64c4408b4b5932a0dc869644c408700384a227092d24e98e9900ac0b2165808a33f40230248012008809e00a859612f8a16383816217e8bc626f8b825498e1618383da384402b0038086025802a3e7848e43f8fb218380d900ac23a02584be054952e2b78ae22ae8ab200a823e06b40873888e7a12f8085027c0120248022165800e0408a6a2258cfe33b85fe26f94860078bbe2b08b0250f8876027951a2a3833a1398a1a2628d06033860e1138d6e25980322739329040cd5e36b84c2021c5f60df402302480120078606021802240a94fe0ab84ae2a540b31658d11024c01202c944a024408b17e8101020c5865c480824ee808a061866a22d872902cc0b2024c092130859637f8dea0c785fa5368bc62e0952637c860e10640b31818092165800e37f8dda06386020f583da040886237b873a56a40931658ce901cc1c235a815635e4013004803e01c816a17c860a52c810e094809a35a80532858ff5004d4b201c8012014801a0248b3e024801218285f252c81f2003941a02c8f9d024c01218294b207b85f207c941a0248ec1014cd8220c824a1e282421148616014409307c812a29b88320038152060809206c860e1958966062861646d418318581f5004d4b2077809a077801200394b207c81823e787ba00689b2086873a099418302c801e538857d02cc28e2258dae054895602c906e538801a28794be1ed81822d141df00481de07b40134ab941600441df52c81f207782563b0873a1ee8269077d4b207c81de17f941a00689b2086873a09841df29b94b207c8832255858e3c494e2024801a06c8886287860e1ed8a4a09f412b3458d3a077812a506823d09ac9b200641ef52c81f23c98c420fb87ba3ab801a18081ed043cf563a88f62225810d026c09a007423f50c801907bd432040410f043801d055c896043407308f878a20a824a53881ee532855657c803e2268242055845201c4267007825734582563b0426304a858e3c44257255814f26f814d014c89a20a82560d980522d4425720a821a60e81fe2529605094cd1a3b7952a13183da26f8bc63b48b8218395263b5424322689b220a93da25986961a2890e11d8a3a519423f0498d820cf94b213d86fd08dc88a118400b3b78ed60028a1e263975108cca4e287985a54a421f2558d35084c9f2493420f1df843a57d41ff0c880060038822226839605e41f707d84ce34e41f70d48f1228889564bc97a64ba41df17e8d39075cea23778b5e3b741c741e867a42141c31648d6506ecede346964e3a841b73778cf238e8a1638041671b88165063c18e37f41b32638f3d069d08e368830241e4193223974d063cdda5218f4e12a417b609811900bc02e0d740c746b82d9021c4fa021402313a857603180225f740c703c83e20f784ea0a180c603280ce087820e28c8349031c0f20f7800e61e83220c9825e0314177126925505ac00e187416338394da38840534b0805209e415b31d8e41035c0d611e41574b093b6019883d047c30623382fa23c8a36033410f29b94462ef8ac22c0943e027410b1d087bd03dc00e49440771cf8075010c00e01040f3003945d038c00e15640cf003854d032c00e15240c71798231030c04e09d40bf00383e502dc00e5cb40b314082f502bc89a2f340a70038322156805a119409f29a800e0a4887650086ba16984e6286898a0f580a5026c1f2056409307c821a44a801901fc75a0268b662c28aba099848101dc636220865e2ee400b2218009015d3ea25280ce01d807e4e0403728785ad00ac81207e826d003c61a00d802a000801a00380b20158f1216280be1638edd015ca3e2038a6a2218a1e094846e2548b9a514956a55e89e627893021db877e3cb400f00a80020068362184803617785ea027800e3c98efa2218a1e20398aa2648bae2e98b561e880560fd80c661d8ede01bc59637f40572038c5a024889e1de947a18380561f88f363b0916201b874606d937e3d1400f02785ea177802a000801a0d8861200d800e203888a1e18002287811e2648a862eb8b561e880ae31d863239e8e9606e829221580c620b877e4e28e9a21786621ca848a1a640af03098ae0e8400f5bd947a183800e1f880565bd877a227880e0248a1e02b89922a18bae2e98b5631d8e7a3a28e22458806e1d181b660d40af3958eea40f409f00a800200685de17a809e203861a00d8a6a2218a1e094846e2538952) (packedGroup 6 0x222802a3a581fa028823a2878ab5010c01200084de002801a020804201b954238c406f2548235010c95608d402b1d489964cf400b00484de001804200a800a01b80761db8172259807e0c289aa4cf86164ce86023ad87523ac4077004806e002802a01084de001830a26a89ce259807e26f934101bc00a00a804200484de0008006259807e01389ce091404f5d5817e4f481e9002c02a00484de12c800a51e87e61fa804e18581d2161400b010801213789be00a8ed2000801a001802e3b5899601d8eda05c8ea2180800900ac04200484de000801a0208006183830a008802a00285fa4a9402b1658df237d8a6a2558029010c0121378ede020806d004c00e18785f2000801a020800600b801218180862648041021c99200d838639e40432219801004c002006800e18785f2001802e01086060218f263b08886004408726f800600b84ba48d800600b84ba05f93d24114083001802e00396f626a986501fc3520de407b001899200b407300189a901ac06a0018c8e23288e626b80f501ac15e239862a23689ca073405700184ba00b403f1ad89721bd402f01a801e01a802e00f819e015879a0478072182807a40f8c824b69542390407b0158a1e3ba8d5a54681f22e994b22d98e562938a9d01cc0563da8eea35698ae381403f01a802e067805600f903e29381da287878620588ae2258e42056823a07e8ab62d186761ed403f0158a1e3ba8d5a54681f22e694b20b48e5500bc60653f800e61e84ea03c82a2049861e40a83a60328072000802e00f40735e197020fc406b01a80723a9885a3be40733be860201ac19e015895220582323be4057006807200080563658a4e29a819e2548be22f7881634788963278a1a182825a01097464f7824e0bb84b201a816e1438d8d01cc01a015819e20580023508d1e365895229a8a4e0e28d7e01e807233d407b000805636589b21ce819e19c8822088962e1958d8d01cc0560008d1e0a3823a31e8d95015c07201f8ea601f807a01c88223df819e29a8a4e2548672205838a0688f660158f7501fc42e01ec19e254875a01e814e395407b01e807e065814226a86ca3be407f1d68952053407b208889a19583024188a4e01f8bc2522407301c807a52c821a007407b01c828e01e8c963248e5608e859240b81520b390b645d859640f80be15e407b28580733be8a6a29380725588de101cca4e29a882252c821a06789523b888160688a223bc8a621958b8e0c281923bb4057195962d013ced23b6850e3b7403f02f84e1004c2962bf40070038006034801100ac74204289ba2de89f5008d38a217820d004c01200f80061368002187801a17c8606013802200184da00a402320380220bc823250681fa59440230088e3a3ba8ff5008ca1e130895600892e9013c006136861e1818012000801a17c98765bd94b207c809a50682c9004c03e00184da000861e17c805601c801200ac30e00a978644780b65d9970204b8391004c006000801a287804e1658011013c80e0138dea37f821e3764073001800200696f652c81f250681b2041405700184da104404f37796f6002403f001800200684da18785f200f801e2038f122218a1e08c975225589522638eca3c084d63c1403f0078006000801a28984da18785f200f858a2938aa2221974900fc006000801a136861e17c96f6364858e00240130758ea20a58ecd001c01200f830e134804201388221e281fe00183b60158606538802e26c860e01c88de571825e24d40570038c5100fc0121348042013889a208878a0038012134802e022807a54f803e0158be602181e20c5831209780824d282da11c82d60fe408318386564668936024405726c80ae2358a52023831201580821d9951d015d5ae22688221e2894a195832a015809315b83cd00fc00e00f40872268822001808646683460f4408f4f7889a2088006021805624f407b022804e208800e00484d236094b20928052085820a59f861e26c88de00e80720c583aa01e93e210f858101ec9b222688221e2800e5d1884e1b886da195812211c80fa21e82822358a5219b80c101cc04e226878a00380121348006048816611996865d184320db404f00484d2010807a013402b0c384d2038802a5c0893a61a80a65e88cb1013c01201c830e022800e134861e013978619280b65d996fe183955e24f404f03880ce24e8566158855e013950901ec02e01c811e004830e022801a00384d220c94b26118052081967e18781f217c80920f2955201e808e033889e195852213c8cb211982820db941a2738b3e28782fe43b4093003861e092883215c855e033978619297661218469023c00e00484d218785f252c81f259f80720818832014984600b811e0c3808a006807a1488cb2262941a041407328f808a0038012134861e17c860a01c801e08a800e16284a63bf845a379407328f801a221800e20c8d8252c824a59f80ba07c822e01c81e628a801e14583aa1608a4a506829a3cd408b0a98011)))) (q (q (packedGroup 4 0x6802a0018036111402b001801a1868131006c006006861618684b26199216537802e05d401b001801a00180220ee802a01789a60e9861615d870a57c807a00c9782044915100cc06614b93c900ac0060008442008819a0ef8032273809d006c4de00a801a020409f186925249389d6495409b001860e543404b012805a09e401b0038019023ca1202340970cb8005024c00e147851608a81e65b7408f1718281022d22204f914900bc91e0ff93d1001c00600b40470ff8045021c3fe37340830ff80fd01fc3fe0ac40770ff8fd901bc3fe59a406b0ff82a9009c3fe009404f0ff8c01010c3fe36a403b0ff953100dc3fe23e402b0ff8331008c3fe138401b18180f248094fd004d25247c841e488400b01a8039000c00a000801a06f802a004802227384de000801a003808200180361de896627a8daa5c58a1e4cb4037001802e264800e58c402b008800a000801a0038082001802e1df860e26a802a26480364c78e961d08e9900dc99200d402b0038022183800626a89ce00b899226f9331008c012137800200a860e008402b1db8172002801213780020068082001802e259804e26a804216a8076254802a01b901101dce8a42f81fa045820101bc956) (packedGroup 3 0x2c61a185801a005800a273800653b804e109860e011802e018805a56b802257a89925e091c23868ce9008c0b601080923c080223c2402f002800653b860e227842600989ce04d80e603b89924cc807e00a81ca1bb87de208840a00f80420898a7e40a851e16f8f02008c302348400b00180220128832014802a4ab824a52c85520ec8576079800a03a8e4500ad77a22786ea22e40170068616186802a005800620c950e227808609283b215d85861fb844625e808e01a401700a809a001801a186802e00c897a01d803a005902a024801e34897060524033111800500bc61a)) (q (packedGroup 2 0x488840247c9216117800e492838e00383ae08440130008006003801245295224884013003800600080121108089004d2524888422452400b1128011000c002005801a1868006008800a009986600a8832208986a02d801d008c00600894ee18387625d589b214640235de80864eb9755) (q (packedGroup 1 0x48016002844a48c80ea001814601b809625f923618b89da16c877648a400b000801200580060038009005c0120008006003986601c86ea) (packedGroup 0 0x8056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17988 : (runProg 6 (evenMask 217) (s17988,get4 s17988 0) p17988).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s32700 : Store4 := (N (N (N (N (N (L 3589 219517 3589 3589) (L 91811 7260782894543896 91811 91811) (L 38467 12938356202504 38467 38467) (lf 120483)) (N (L 22720877189 13424498599966 22720877189 22720877189) (L 31590275755 14183613110300 31590275755 31590275755) (L 105037 49355790 105037 105037) (lf 31871060140)) (N (L 21378702983 15419385626688 21378702983 21378702983) (L 12868113 7261197358891048 12868113 12868113) (L 21271057 32793749546 21271057 21271057) (lf 51033200732)) (N (L 7471476828873860 7893688206256144 7471476828873860 7471476828873860) (L 17066537 7895343110854714 17066537 17066537) (L 45593 8315629286219818 45593 45593) (lf 219457))) (N (N (L 6836920372497540 15419373043728 6836920372497540 6836920372497540) (L 8034429470852228 7895475986406424 8034429470852228 8034429470852228) (L 28642216581 12941577440264 28642216581 28642216581) (lf 62245573)) (N (L 3938827 15415754145832 3938827 3938827) (L 14642600485 6556134180149278 14642600485 14642600485) (L 28105345677 16792822540302 28105345677 28105345677) (lf 29151825)) (N (L 6581131785 6062176698642448 6581131785 6581131785) (L 25950509713 7049679344792620 25950509713 25950509713) (L 43603 62486638 43603 43603) (lf 198921)) (N (L 78361 7895337473710096 78361 78361) (L 25685227179 7895895551027278 25685227179 25685227179) (L 113355 14318930272304 113355 113355) (lf 218445))) (N (N (L 51718789 13764315334168 51718789 51718789) (L 27546151 13766462820380 27546151 27546151) (L 9816541705 49354764 9816541705 9816541705) (lf 53833)) (N (L 3896777221 12805997094947 3896777221 3896777221) (L 31859237549 7260783699850270 31859237549 31859237549) (L 6020121941324106766 6274932737073172 6020121941324106766 6020121941324106766) (lf 125557)) (N (L 28097979017 14175560022032 28097979017 28097979017) (L 92725 7895890987624492 92725 92725) (L 8600134121530564 32810002536 8600134121530564 8600134121530564) (lf 212253)) (N (L 41760403 6555171302161432 41760403 41760403) (L 25953662637 55402544 25953662637 25953662637) (L 47701 13494568126526 47701 47701) (lf 218459))) (N (N (L 70153 26219669532 70153 70153) (L 31319216807 14592710305820 31319216807 31319216807) (L 8177645701663940 6274931663331340 8177645701663940 8177645701663940) (lf 65920747)) (N (L 14038137640068 14182433463354 14038137640068 14038137640068) (L 16540175 7259822969346088 16540175 16540175) (L 13040393805 31181557796 13040393805 13040393805) (lf 61031)) (N (L 7121154581 7259544870211600 7121154581 7121154581) (L 25414683285 7473129837336628 25414683285 25414683285) (L 111303 8315765919867940 111303 111303) (lf 203051)) (N (L 10069198377856014 6767239608948760 10069198377856014 10069198377856014) (L 50691771 28374562896 50691771 50691771) (L 24202299619408 16799277049964 24202299619408 24202299619408) (lf 215409)))) (N (N (N (L 75397 10464705392656 75397 75397) (L 5263726380768838660 7190826466705432 5263726380768838660 5263726380768838660) (L 100933 49352712 100933 100933) (lf 117349)) (N (L 27022135941 13426109218846 27022135941 27022135941) (L 16105367230114 15420836846620 16105367230114 16105367230114) (L 14649952781 31981100046 14649952781 14649952781) (lf 31869474988)) (N (L 27824823943 15420057501768 27824823943 27824823943) (L 25129 7473128226723880 25129 25129) (L 28105874065 27963465776 28105874065 28105874065) (lf 65658046)) (N (L 8139287 7260781820802064 8139287 8139287) (L 27161 7261750335934528 27161 27161) (L 59093705 15968196153386 59093705 59093705) (lf 206149))) (N (N (L 9705989 13422886408216 9705989 9705989) (L 60641959 12390725860380 60641959 60641959) (L 8036632260609156 7330462296989704 8036632260609156 8036632260609156) (lf 60132005)) (N (L 37558923 12804950881324 37558923 37558923) (L 23801976485 7470927861274654 23801976485 23801976485) (L 31867640517 22050523156 31867640517 31867640517) (lf 28627505)) (N (L 9575653213215756 7047339124469776 9575653213215756 9575653213215756) (L 25816291472 7894104281216044 25816291472 25816291472) (L 109267 31725246526 109267 109267) (lf 211217)) (N (L 9857674860046344 11840162641944 9857674860046344 9857674860046344) (L 25416259227 28369295372 25416259227 25416259227) (L 128723 7331429738380336 128723 128723) (lf 216399))) (N (N (L 3936775 14039194306072 3936775 3936775) (L 14105727525 12392604915740 14105727525 14105727525) (L 14114132489 31712139276 14114132489 14114132489) (lf 31333388969)) (N (L 10346576397 13426114986036 10346576397 10346576397) (L 31859235469 7190827272011806 31859235469 31859235469) (L 28105870991 16243068295188 28105870991 28105870991) (lf 59957)) (N (L 14317311564940 6062589015505936 14317311564940 14317311564940) (L 7126927893 7260786652640308 7126927893 7126927893) (L 8600133718083732 6203878945082404 8600133718083732 8600133718083732) (lf 220445)) (N (L 49100427 7258858749180952 49100427 49100427) (L 13219555535020 51422788 13219555535020 13219555535020) (L 47645 16793103034430 47645 47645) (lf 215393))) (N (N (L 9808650761 25786598940 9808650761 9808650761) (L 31317117577 14043757704220 31317117577 31317117577) (L 8177645701663880 13081970244620 8177645701663880 8177645701663880) (lf 61707947)) (N (L 14041896524420 14594750326842 14041896524420 14041896524420) (L 11292175 6767791512250408 11292175 11292175) (L 21274185 23665860646 21274185 21274185) (lf 25854391406680)) (N (L 11422415381 6556132301101072 11422415381 11422415381) (L 12943601780884 7895892061366324 12943601780884 12943601780884) (L 102039 16243072489508 102039 102039) (lf 207155)) (N (L 21381065870 7470927055968280 21381065870 21381065870) (L 50165407 31999228014 50165407 50165407) (L 6381115388755739682 8600957656027216 6381115388755739682 6381115388755739682) (lf 203659)))) (N (N (N (L 75399 13422884311056 75399 75399) (L 24337795717 7191376222523416 24337795717 24337795717) (L 5840189336398889988 31711090696 5840189336398889988 5840189336398889988) (lf 28625445)) (N (L 27022144137 12392068042787 27022144137 27022144137) (L 88621 6555859302240286 88621 88621) (L 5984586550283113484 12942921195534 5984586550283113484 5984586550283113484) (lf 56935)) (N (L 14177456430726 15420594372684 14177456430726 14177456430726) (L 12868137 7895890450753576 12868137 12868137) (L 30253882057 32795322416 30253882057 30253882057) (lf 201987)) (N (L 41759383 7190825392963600 41759383 41759383) (L 21017 7473131447949376 21017 21017) (L 47691 7331841249937450 47691 47691) (lf 214345))) (N (N (L 37032581 12391423174680 37032581 37032581) (L 6587436581 14039999593500 6587436581 6587436581) (L 27038279 15968187240456 27038279 27038279) (lf 61197991)) (N (L 40705675 13426112888876 40705675 40705675) (L 31855040165 7049265148880926 31855040165 31855040165) (L 8318658068976836 27956125716 8318658068976836 8318658068976836) (lf 25303559753776)) (N (L 23794622093 7891764060893200 23794622093 23794622093) (L 10774258872239122 7472304129867820 10774258872239122 10774258872239122) (L 109141 31726819396 109141 109141) (lf 218385)) (N (L 29031214228 13764315330584 29031214228 29031214228) (L 25145726619 16795909548046 25145726619 25145726619) (L 128667 8598067143015472 128667 128667) (lf 212309))) (N (N (L 43848327 14594741413912 43848327 43848327) (L 12866057 14041878648860 12866057 12866057) (L 27030030985 6274107029604364 27030030985 27030030985) (lf 16042568028328)) (N (L 23257750155 14592710313524 23257750155 23257750155) (L 8316454742348940 7472852006637598 8316454742348940 8316454742348940) (L 32132404879 8601224480872468 32132404879 32132404879) (lf 32943483573)) (N (L 40708755 7047751441333264 40708755 40708755) (L 30698021 7190830224801844 30698021 30698021) (L 61011 12942121653284 61011 61011) (lf 217375)) (N (L 19528687039508 6344752262828056 19528687039508 19528687039508) (L 25819441324 28369313840 25819441324 25819441324) (L 30122813644 16381591477316 30122813644 30122813644) (lf 221537))) (N (N (L 4758337233298133510 26894700572 4758337233298133510 4758337233298133510) (L 8174891678910600 13769684058140 8174891678910600 8174891678910600) (L 28089931 16243066198028 28089931 28089931) (lf 55909)) (N (L 20718095 13770118172736 20718095 20718095) (L 29120015 6768203829113896 29120015 29120015) (L 21274129 31987391526 21274129 21274129) (lf 128747)) (N (L 28635900563 7470925982226448 28635900563 28635900563) (L 16792832788628 7472306008916026 16792832788628 16792832788628) (L 23374409 8600951750447140 23374409 23374409) (lf 210235)) (N (L 13078081645710 7049264343574552 13078081645710 13078081645710) (L 98881 15971293122640 98881 98881) (lf 117443) (lf 217465)))) (N (N (N (L 83595 13216054804496 83595 83595) (L 6345029317903492 7262019845134360 6345029317903492 6345029317903492) (L 27567426181 12941309003784 27567426181 27567426181) (lf 64344805)) (N (L 7048439726935172 13770111881256 7048439726935172 7048439726935172) (L 6051088909 7259546749259806 6051088909 6051088909) (L 31864494795 13081970768910 31864494795 31864494795) (lf 32139496654)) (N (L 6581132813 15421668114516 6581132813 6581132813) (L 12866065 7190004517333036 12866065 12866065) (L 14390073069712 51476548 14390073069712 14390073069712) (lf 207763)) (N (L 77459 7191375148781584 77459 77459) (L 11056284949046298 7895893671979072 11056284949046298 11056284949046298) (L 38427 8601227433662506 38427 38427) (lf 211277))) (N (N (L 39131781 13214557423128 39131781 39131781) (L 12866087 11842310131740 12866087 12866087) (L 60661447 12939162560524 60661447 60661447) (lf 16386434632870)) (N (L 53302923 14182429793324 53302923 53302923) (L 25413638821 7893690085304350 25413638821 25413638821) (L 8318657665534092 12941312149524 8318657665534092 8318657665534092) (lf 30729779)) (N (L 28097979023 12388846811152 28097979023 28097979023) (L 49112723 7895066353897516 49112723 49112723) (L 6128983214411523092 31998401616 6128983214411523092 6128983214411523092) (lf 213273)) (N (L 79387 15413589063704 79387 79387) (L 8809175004832922 16795911120916 8809175004832922 8809175004832922) (L 25475661 8319478382252080 25475661 25475661) (lf 221525))) (N (N (L 52240007 26216517660 52240007 52240007) (L 23800925861 12805997094940 23800925861 23800925861) (L 31325522569 12941578488844 31325522569 31325522569) (lf 62773995)) (N (L 27552717445 13426116558906 27552717445 27552717445) (L 16540203 6556135522326568 16540203 16540203) (L 16383207117966 23933772836 16383207117966 16383207117966) (lf 16868812368052)) (N (L 76309 6555857423192080 76309 76309) (L 32932981427 7191379980619828 32932981427 32932981427) (L 36375 12942926962724 36375 36375) (lf 202021)) (N (L 81439 7470652178059288 81439 81439) (L 17071647 16791205094960 17071647 17071647) (L 115297 16248984361064 115297 115297) (lf 209251))) (N (N (L 22722974343 28496930844 22722974343 22722974343) (L 15489579 15418957791260 15489579 15489579) (L 53843595 22048950286 53843595 53843595) (lf 28613165)) (N (L 10611334663 14594320924707 10611334663 10611334663) (L 29130255 7471891276133416 29130255 29130255) (L 13040392721 27961892906 13040392721 13040392721) (lf 26129806186588)) (N (L 28635900549 7049263269832720 28635900549 28635900549) (L 49898646 7472855764734010 49898646 49898646) (L 49753 13494293923878 49753 49753) (lf 209815)) (N (L 26147 7893689279997976 26147 26147) (L 50691761 16798746208360 50691761 50691761) (lf 118467) (lf 212349))))) (N (N (N (N (L 4650039322884967428 221565 4650039322884967428 4650039322884967428) (L 84517 7471889128649752 84517 84517) (L 101059 22315813896 101059 101059) (lf 124611)) (N (L 27015844485 12803741611038 27015844485 27015844485) (L 31586604683 14595931543580 31586604683 31586604683) (L 14649955909 25538624526 14649955909 14649955909) (lf 16317982808236)) (N (L 27821153927 14045667956808 27821153927 27821153927) (L 25133 7472303592996904 25133 25133) (L 25469457 49373232 25469457 25469457) (lf 128751)) (N (L 14592727393412 6768200607888400 14592727393412 14592727393412) (L 17066521 7473268081597498 17066521 17066521) (L 59093717 8597104265027626 59093717 59093717) (lf 220481))) (N (N (L 3412485 21917349912 3412485 3412485) (L 85543 7895888303269912 85543 85543) (L 8036632798268098 8174200038640648 8036632798268098 8036632798268098) (lf 62245541)) (N (L 11278859 15419379335208 11278859 11278859) (L 14642600461 6767240414255134 14642600461 14642600461) (L 31867642573 8177087061991438 31867642573 31867642573) (lf 29151793)) (N (L 10876099081 6343651677450256 10876099081 10876099081) (L 25950507665 7190416834196524 25950507665 25950507665) (L 42563 64059508 42563 42563) (lf 208137)) (N (L 6565397 7895887229528080 6565397 6565397) (L 25685227163 28369293320 25685227163 25685227163) (L 128733 15968197726256 128733 128733) (lf 210255))) (N (N (L 51726981 13764315350552 51726981 51726981) (L 14103629321 14041341775900 14103629321 14103629321) (L 14114132549 25538100236 14114132549 14114132549) (lf 53801)) (N (L 6047408653 13425309676596 6047408653 6047408653) (L 31856089741 7471889933956126 31856089741 31856089741) (L 6020685853485732878 12942922768404 6020685853485732878 6020685853485732878) (lf 60019)) (N (L 12114126772360 14587878455312 12114126772360 12114126772360) (L 13919781 6768205439726644 13919781 13919781) (L 7755433910044820 32005741676 7755433910044820 7755433910044820) (lf 215325)) (N (L 41760395 6766277536267288 41760395 41760395) (L 25416264365 96339 25416264365 25416264365) (L 24422941 14319201853502 24422941 24422941) (lf 207763))) (N (N (L 3359904263 24979719708 3359904263 3359904263) (L 31317118601 15417347172380 31317118601 31317118601) (L 7614145052117128 12942920671244 7614145052117128 7614145052117128) (lf 62772939)) (N (L 7189451020506244 14593515615267 7189451020506244 7189451020506244) (L 29130289 7470929203451944 29130289 29130289) (L 21274189 31718430756 21274189 21274189) (lf 61045)) (N (L 11416121877 7470651104317456 11416121877 11416121877) (L 32932981413 7895342305548340 32932981413 32932981413) (L 111255 13494293399588 111255 111255) (lf 212269)) (N (L 5155429569463331854 7048714587756568 5155429569463331854 5155429569463331854) (L 50691743 31187849299 50691743 50691743) (L 24202299617360 8317830993846334 24202299617360 24202299617360) (lf 216433)))) (N (N (N (L 83589 13420736819216 83589 83589) (L 24338846373 7261195211407384 24338846373 24338846373) (L 11428729413 25537051656 11428729413 11428729413) (lf 27576901)) (N (L 22722978441 15419376713758 22722978441 22722978441) (L 16103487915146 15421642156060 16103487915146 16103487915146) (L 5984586550283113540 32786409486 5984586550283113540 5984586550283113540) (lf 122479)) (N (L 10877042234502 14183643782220 10877042234502 10877042234502) (L 17064465 7895340694935592 17064465 17064465) (L 30253883081 31184703536 30253883081 30253883081) (lf 115393)) (N (L 8138259 7471888054907920 8138259 8138259) (L 17060377 7472856570040384 17060377 17060377) (L 59093657 16243074062378 59093657 59093657) (lf 209221))) (N (N (L 18094597 11840162645528 18094597 18094597) (L 60640903 12803044293660 60640903 60640903) (L 8036632797480068 8174887233413128 8036632797480068 8036632797480068) (lf 27577895)) (N (L 40704651 12804925715500 40704651 40704651) (L 23801976461 7893140329486366 23801976461 23801976461) (L 29715958413 23661142036 29715958413 29715958413) (lf 28615217)) (N (L 9575653213215752 7188076613873680 9575653213215752 9575653213215752) (L 25816289424 7050091661656108 25816289424 25816289424) (L 108227 31993683006 108227 108227) (lf 213265)) (N (L 29165431433 12389920552984 29165431433 29165431433) (L 33738290859 16236615345676 33738290859 33738290859) (L 108187 8175854674803760 108187 108187) (lf 218447))) (N (N (L 10228231 14044985595928 10228231 10228231) (L 10766857 12804923349020 10766857 10766857) (L 5912387943877872708 32785885196 5912387943877872708 5912387943877872708) (lf 31332864681)) (N (L 4830535838627795972 14044992935988 4830535838627795972 4830535838627795972) (L 6626779844921484 7261196016713758 6626779844921484 6626779844921484) (L 32132931215 16792824113172 32132931215 32132931215) (lf 30714421)) (N (L 14317311564936 6344063994313744 14317311564936 14317311564936) (L 15717393957 7471892886746164 15717393957 15717393957) (L 45651 12941584780324 45651 45651) (lf 210207)) (N (L 12803069781130 7469964983286808 12803069781130 12803069781130) (L 25819444404 61921363 25819444404 25819444404) (L 59095765 14320007159876 59095765 59095765) (lf 217441))) (N (N (L 9808654857 25812566044 9808654857 9808654857) (L 31319216777 14181197181980 31319216777 31319216777) (L 8177645701662856 13494287108108 8177645701662856 8177645701662856) (lf 8812479994762410)) (N (L 73231 15418170064954 73231 73231) (L 29120039 7049266491058216 29120039 29120039) (L 10892382737 49368102 10892382737 10892382737) (lf 128635)) (N (L 4974933052512019460 6767238535206928 4974933052512019460 4974933052512019460) (L 16792832795812 7050093540704314 16792832795812 16792832795812) (L 29046181014 16792828307492 29046181014 29046181014) (lf 198969)) (N (L 25543128214 7893139524179992 25543128214 25543128214) (L 97979 32804534388 97979 97979) (L 118501 8601235755161704 118501 118501) (lf 213369)))) (N (N (N (L 83591 12388846814736 83591 83591) (L 30783394469 7261744967225368 30783394469 30783394469) (L 5840189336935760900 32784836616 5840189336935760900 5840189336935760900) (lf 30722629)) (N (L 5921439234722948 12392071981096 5921439234722948 5921439234722948) (L 6588487205 6766965536346142 6588487205 6588487205) (L 5984586549879670796 6697144399978510 5984586549879670796 5984586549879670796) (lf 56911)) (N (L 14177456166022 14596229081166 14177456166022 14177456166022) (L 17064493 6556685815015468 17064493 17064493) (L 28105347729 49374258 28105347729 28105347729) (lf 203659)) (N (L 40185479 7261194137665552 40185479 40185479) (L 21449080328216 7895343916161088 21449080328216 21449080328216) (L 63069 8176266186360874 63069 63069) (lf 216393))) (N (N (L 39129733 13424497027096 39129733 39129733) (L 10767909 14177439071260 10767909 10767909) (L 54366919 16380504103944 54366919 54366919) (lf 62770887)) (N (L 44899979 13767023562796 44899979 44899979) (L 25412589197 7190002638284830 25412589197 25412589197) (L 7754883078391948 31714236436 7754883078391948 7754883078391948) (lf 25303559741488)) (N (L 28089589389 10877012555792 28089589389 28089589389) (L 49113779 7894516598079532 49113779 49113779) (L 15725791765 32800565316 15725791765 15725791765) (lf 220433)) (N (L 14863981684872 14039194286104 14863981684872 14863981684872) (L 33737762475 14523470733332 33737762475 33737762475) (L 17209452237978 8177091625394224 17209452237978 17209452237978) (lf 214357))) (N (N (L 52236935 15419375140888 52236935 52236935) (L 27550249 14179318126620 27550249 27550249) (L 28104298121 12941310052364 28104298121 28104298121) (lf 31333126312)) (N (L 27552717451 14594748753972 27552717451 27552717451) (L 8316454338906252 7473126884546590 8316454338906252 8316454338906252) (L 32132402831 22323153956 32132402831 32132402831) (lf 32946899156)) (N (L 47000211 7469963909544976 47000211 47000211) (L 30698005 7261198969503796 30698005 30698005) (L 42519 8315216164049956 42519 42519) (lf 218399)) (N (L 19528687039500 6555858496933912 19528687039500 19528687039500) (L 97855 14526162438192 97855 97855) (L 49759 15970885226576 49759 49759) (lf 197987))) (N (N (L 4758337233298133508 27423184924 4758337233298133508 4758337233298133508) (L 15966585310344 14044563013660 15966585310344 15966585310344) (L 5948486421909898250 16380505152524 5948486421909898250 5948486421909898250) (lf 55885)) (N (L 8134155 14044585826368 8134155 8134155) (L 16535055 7049678807921704 16535055 16535055) (L 13040392777 23666909226 13040392777 13040392777) (lf 128699)) (N (L 24333593221 7893138450438160 24333593221 24333593221) (L 50161319 7894518477127738 50161319 50161319) (L 45653 8601226628356132 45653 45653) (lf 212283)) (N (L 18979 7190001832978456 18979 18979) (L 17071665 16246171031632 17071665 17071665) (lf 117411) (lf 219513)))) (N (N (N (L 99979 13426105548816 99979 99979) (L 8034429471640226 7473126079240216 8034429471640226 8034429471640226) (L 30791799493 8174062599686152 30791799493 30791799493) (lf 61196997)) (N (L 7048439728771718 14044989790248 7048439728771718 7048439728771718) (L 14641550885 7470652983365662 14641550885 14641550885) (L 31863445189 13494287632398 31863445189 31863445189) (lf 29153897)) (N (L 10876100109 10464695169040 10876100109 10876100109) (L 17064465 7471479496140844 17064465 17064465) (L 15421268400272 54622288 15421268400272 15421268400272) (lf 208131)) (N (L 41758343 7472850127589392 41758343 41758343) (L 11056284949042202 7473132521691208 11056284949042202 11056284949042202) (L 63003 8315767530480688 63003 63003) (lf 212301))) (N (N (L 43326085 13216056901656 43326085 43326085) (L 6587436553 12392068042780 6587436553 6587436553) (L 54365831 22048425996 54365831 54365831) (lf 119401)) (N (L 7118946179815563 14594746656812 7118946179815563 7118946179815563) (L 23801973389 6768202486936606 23801973389 23801973389) (L 8318658068973708 8596276678510612 8318658068973708 8318658068973708) (lf 64349875)) (N (L 23794621065 12801165244432 23794621065 23794621065) (L 63796915 7473128763594796 63796915 63796915) (L 32940337813 32803711056 32940337813 32940337813) (lf 214297)) (N (L 8141339 5921852599843864 8141339 8141339) (L 8809175004828826 55396388 8809175004828826 8809175004828826) (L 49757 8600953361059888 49757 49757) (lf 210263))) (N (N (L 43855495 23128201244 43855495 43855495) (L 22726658697 13218315528220 22726658697 22726658697) (L 31329723081 6204150601765900 31329723081 31329723081) (lf 65919723)) (N (L 27560059533 13768878748707 27560059533 27560059533) (L 12867087 6767241756432424 12867087 12867087) (L 16383071587470 49367076 16383071587470 16383071587470) (lf 16868812368052)) (N (L 3898878483 6766963657297936 3898878483 3898878483) (L 24340417173 7472854959427636 24340417173 24340417173) (L 60951 8174890991509540 60951 60951) (lf 207141)) (N (L 10069194215795726 7892864646271000 10069194215795726 10069194215795726) (L 16545311 16795918460976 16545311 16545311) (L 12391577405141072 16386423315560 12391577405141072 12391577405141072) (lf 205711))) (N (N (L 27017941639 28505319452 27017941639 27017941639) (L 15488523 14183076237340 15488523 15488523) (L 61710027 22317386766 61710027 61710027) (lf 31871310509)) (N (L 20725263 14594341644352 20725263 20725263) (L 10633245966748686 7894103744345128 10633245966748686 10633245966748686) (L 21273105 31183130666 21273105 21273105) (lf 51034777708)) (N (L 12389946041476 7190000759236624 12389946041476 12389946041476) (L 46746774 7895068232945722 46746774 46746774) (L 25473561 14318927650854 25473561 25473561) (lf 211265)) (N (L 84643 6768201681630232 84643 84643) (L 50690737 16386966215788 50690737 50690737) (lf 118435) (lf 213919))))) (N (N (N (N (L 69253 211867 69253 69253) (L 5263726381306497570 7894101596861464 5263726381306497570 5263726381306497570) (L 102083 22852686856 102083 102083) (lf 124579)) (N (L 22722974341 13425303909406 22722974341 22722974341) (L 31590274699 15420568410140 31590274699 31590274699) (L 14649955853 27954552846 14649955853 14649955853) (lf 31871047852)) (N (L 27824824975 14183106911304 27824824975 27824824975) (L 17064489 7472853348814888 17064489 17064489) (L 28105874121 25547537456 28105874121 28105874121) (lf 128703)) (N (L 14592728181380 7049675586696208 14592728181380 14592728181380) (L 33333 7895892866672698 33333 33333) (L 56994505 13081978108970 56994505 56994505) (lf 222127))) (N (N (L 18092549 26212317208 18092549 18092549) (L 10351220159693830 11566088993820 10351220159693830 10351220159693830) (L 7473132551373956 12942114313224 7473132551373956 7473132551373956) (lf 64342725)) (N (L 19667467 12392608852012 19667467 19667467) (L 14641547789 7048715393062942 14641547789 14641547789) (L 29717011085 8388193296097294 29717011085 29717011085) (lf 29139505)) (N (L 10884489741 6554757911556112 10884489741 10884489741) (L 25816291496 7260785578898476 25816291496 25816291496) (L 58963 26356516926 58963 58963) (lf 203021)) (N (L 6565385 10878086297624 6565385 6565385) (L 25416263339 14527762571272 25416263339 25416263339) (L 113307 16243075635248 113307 113307) (lf 213327))) (N (N (L 6907426824589445 13770107686936 6907426824589445 6907426824589445) (L 12866085 14591099686940 12866085 12866085) (L 10890807817 26343409676 10890807817 10890807817) (lf 27562537)) (N (L 10342375949 13218315528227 10342375949 10342375949) (L 25412586125 7894102402167838 25412586125 25412586125) (L 6020685853485730830 8597101312237588 6020685853485730830 6020685853485730830) (lf 60005)) (N (L 14313150027912 15412515321872 14313150027912 14313150027912) (L 13919765 7049680418534452 13919765 13919765) (L 8600134121530516 32811051116 8600134121530516 8600134121530516) (lf 217373)) (N (L 49102491 7047752515075096 49102491 49102491) (L 25953659565 108220 25953659565 25953659565) (L 47693 15968469307454 47693 47693) (lf 211297))) (N (N (L 5509489161 25007256604 5509489161 5509489161) (L 23800924809 13219120837660 23800924809 23800924809) (L 8177095005538440 8315625259687948 8177095005538440 8177095005538440) (lf 62772907)) (N (L 14041896524426 14593536337978 14041896524426 14041896524426) (L 29123087 7893141671663656 29123087 29123087) (L 10892384785 31986867236 10892384785 10892384785) (lf 60009)) (N (L 11422413333 7892863572529168 11422413333 11422413333) (L 32932981397 7473267276291124 32932981397 32932981397) (L 108231 14318927126564 108231 108231) (lf 210223)) (N (L 21381328527 7189452077160472 21381328527 21381328527) (L 99007 31193921640 99007 99007) (L 59093713 8600955240108094 59093713 59093713) (lf 218023)))) (N (N (N (L 99973 26210220048 99973 99973) (L 23264053893 7472301445513240 23264053893 23264053893) (L 13578310213 27952979976 13578310213 13578310213) (lf 27576869)) (N (L 27017945737 11842341328936 27017945737 27017945737) (L 8245948021818506 6063278089326622 8245948021818506 8245948021818506) (L 5984022775292528652 12941310576654 5984022775292528652 5984022775292528652) (lf 29152847)) (N (L 14175577117830 14595952257100 14175577117830 14175577117830) (L 33329 7473265665678376 33329 33329) (L 28105872017 31721576496 28105872017 28105872017) (lf 114880)) (N (L 8138247 7894100523119632 8138247 8138247) (L 33321 7895069038252096 33321 33321) (L 56988313 16380513016874 56988313 56988313) (lf 211273))) (N (N (L 18098693 11841667356696 18098693 18098693) (L 15828072088710 13215362726940 15828072088710 15828072088710) (L 101959 13494286059528 101959 101959) (lf 62771943)) (N (L 44898955 13425307579436 44898955 44898955) (L 31856089771 6556683935967262 31856089771 31856089771) (L 31863442061 49358868 31863442061 31863442061) (lf 27566641)) (N (L 9575653213214728 7258445358575632 9575653213214728 9575653213214728) (L 13217941246096 7190829151060012 13217941246096 13217941246096) (L 124627 32798992446 124627 124627) (lf 215313)) (N (L 20574709896 12802238986264 20574709896 20574709896) (L 25684694683 16246153205772 25684694683 25684694683) (L 128715 8316592164207664 128715 128715) (lf 221519))) (N (N (L 37556871 14182424550424 37556871 37556871) (L 27546149 13217241782300 27546149 27546149) (L 5912387943877872648 5992632050796556 5912387943877872648 5912387943877872648) (lf 31333140680)) (N (L 4830535840238408708 14182431890484 4830535840238408708 4830535840238408708) (L 8316454742348964 7472302250819614 8316454742348964 8316454742348964) (L 32132404935 8598063384919060 32132404935 32132404935) (lf 30714421)) (N (L 14317311563912 6555170228419600 14317311563912 14317311563912) (L 15717393941 7894105354957876 15717393941 15717393941) (L 45591 8174203796737060 45591 45591) (lf 213279)) (N (L 19520230533132 7892177451498520 19520230533132 19520230533132) (L 25819444396 64071284 25819444396 25819444396) (L 59095757 15969274613828 59095757 59095757) (lf 218465))) (N (N (L 4758337232222555140 25787400220 4758337232222555140 4758337232222555140) (L 12117354301576 14593515615260 12117354301576 12117354301576) (L 104011 14318920835084 104011 104011) (lf 121453)) (N (L 8135183 15419384053818 8135183 8135183) (L 16537103 7471478959269928 16537103 16537103) (L 25469519 25544916006 25469519 25469519) (lf 63035)) (N (L 24333593235 7048713514014736 24333593235 24333593235) (L 16792832795796 7190831030108218 16792832795796 16792832795796) (L 111193 7331840444631076 111193 111193) (lf 205113)) (N (L 25543128206 6556683130660888 25543128206 25543128206) (L 50165407 14319174328382 50165407 50165407) (lf 120549) (lf 214393)))) (N (N (N (L 99975 12388850755600 99975 99975) (L 24338844293 7472851201331224 24338844293 24338844293) (L 28642218693 5851894024521736 28642218693 28642218693) (lf 26511909)) (N (L 7047339141565572 13216730873896 7047339141565572 7047339141565572) (L 6588487181 7048440515153950 6588487181 6588487181) (L 5984586550283110412 8315625528123406 5984586550283110412 5984586550283110412) (lf 62772943)) (N (L 74257 15420862808142 74257 74257) (L 12868113 6767792049121324 12868113 12868113) (L 30253882001 25548061746 30253882001 30253882001) (lf 204035)) (N (L 78487 7472300371771408 78487 78487) (L 95803 7473268886903872 95803 95803) (L 47643 8317828309491754 47643 47643) (lf 218441))) (N (N (L 43324037 12803740038168 43324037 43324037) (L 5513169417 14589757504540 5513169417 5513169417) (L 60658375 19095624716 60658375 60658375) (lf 62770855)) (N (L 53288587 13770112929836 53288587 53288587) (L 31859235499 7260371382986782 31859235499 31859235499) (L 8317833031813260 32787982356 8317833031813260 8317833031813260) (lf 25303558692912)) (N (L 23794622089 11564209944592 23794622089 23794622089) (L 47539859 7191378906877996 47539859 47539859) (L 6128983214411523140 31193092176 6128983214411523140 6128983214411523140) (lf 198933)) (N (L 29031214216 14176633763864 29031214216 29031214216) (L 6697975103968410 28369299476 6697975103968410 6697975103968410) (L 113245 8317829114798128 113245 113245) (lf 217429))) (N (N (L 39657095 26213891100 39657095 39657095) (L 14105727497 14591636559900 14105727497 14105727497) (L 31327621829 8314800625960972 31327621829 31327621829) (lf 31332602024)) (N (L 27560057483 15419382480948 27560057483 27560057483) (L 8316454742345868 7895889108576286 8316454742345868 8316454742345868) (L 16383207118022 22860026916 16383207118022 16383207118022) (lf 32946899124)) (N (L 47003283 6063276210278416 47003283 47003283) (L 25414690469 7472305203609652 25414690469 25414690469) (L 61023 8596691142857764 61023 61023) (lf 220447)) (N (L 9998687764228108 6766964731039768 9998687764228108 9998687764228108) (L 17071675 14527773057072 17071675 17071675) (L 48719 16245763135568 48719 48719) (lf 202083))) (N (N (L 20573393543 27431573532 20573393543 20573393543) (L 15966585309320 14182002491420 15966585309320 15966585309320) (L 54368971 16792822016012 54368971 54368971) (lf 55853)) (N (L 10611334667 14044996081728 10611334667 10611334667) (L 29130279 7190416297325608 29130279 29130279) (L 21273161 49370154 21273161 21273161) (lf 65922747)) (N (L 28628560517 6556682056919056 28628560517 28628560517) (L 47009431 7191380785926202 47009431 47009431) (L 23374361 8174891259944998 23374361 23374361) (lf 219451)) (N (L 20003 7260370577680408 20003 20003) (L 42966744112 16383609986128 42966744112 42966744112) (lf 120551) (lf 199555)))) (N (N (N (L 83603 14590444349456 83603 83603) (L 8033879178167428 7895338547451928 8033879178167428 8033879178167428) (L 28641168005 8596275067897864 28641168005 28641168005) (lf 61196965)) (N (L 7048439728771716 14182428744744 7048439728771716 7048439728771716) (L 14641550861 7892865451577374 14641550861 14641550861) (L 31863445133 14318921359374 31863445133 31863445133) (lf 29153873)) (N (L 6581132809 5569595485728784 6581132809 6581132809) (L 25950509737 7893691964352556 25950509737 25950509737) (L 15421268398224 60913768 15421268398224 15421268398224) (lf 209815)) (N (L 81559 7895062595801104 81559 81559) (L 11056284544029722 7473269960645704 11056284544029722 11056284544029722) (L 6237280849675981850 13081979681840 6237280849675981850 6237280849675981850) (lf 215373))) (N (N (L 51714693 13214558224408 51714693 51714693) (L 14105727527 12804386476060 14105727527 14105727527) (L 8106588688450694 22853735436 8106588688450694 8106588688450694) (lf 53863)) (N (L 72205 15416291016748 72205 72205) (L 31856089765 7049677465744414 31856089765 31856089765) (L 106063 8174476527162388 106063 106063) (lf 65922739)) (N (L 28089588361 13213483677712 28089588361 28089588361) (L 63792787 7895341231806508 63792787 63792787) (L 32941386389 31736256616 32941386389 32941386389) (lf 218393)) (N (L 15481371 6062590089247768 15481371 15481371) (L 8809174868251802 55397414 8809174868251802 8809174868251802) (L 25475613 8601228238968880 25475613 25475613) (lf 210267))) (N (N (L 52252295 26217568284 52252295 52252295) (L 31317118629 13768073439260 31317118629 31317118629) (L 31327621769 12942115361804 31327621769 31327621769) (lf 62248651)) (N (L 27560057477 13768878753338 27560057477 27560057477) (L 29123115 7048716735240232 29123115 29123115) (L 107089 25544391716 107089 107089) (lf 32943220916)) (N (L 11416119827 7048438636105744 11416119827 11416119827) (L 32930883237 7895067427639348 32930883237 32930883237) (L 6165082517612825622 8315628480913444 6165082517612825622 6165082517612825622) (lf 208165)) (N (L 10069198377858070 6345027140737048 10069198377858070 10069198377858070) (L 50691771 16791205101104 50691771 50691771) (L 12391577405141072 16798740179048 12391577405141072 12391577405141072) (lf 211313))) (N (N (L 27022135943 30107549724 27022135943 27022135943) (L 5372024290913567754 14595394670620 5372024290913567754 5372024290913567754) (L 54367883 22854259726 54367883 54367883) (lf 31869737645)) (N (L 21378702987 14594320926272 21378702987 21378702987) (L 10633247847369742 7050091124785192 10633247847369742 10633247847369742) (L 25469513 31720003626 25469513 25469513) (lf 51034777692)) (N (L 14588969297028 7260369503938576 14588969297028 14588969297028) (L 49892502 7262024408537146 49892502 49892502) (L 45641 8317827772620838 45641 45641) (lf 213313)) (N (L 85667 7049676660438040 85667 85667) (L 25953925296 16799283079276 25953925296 25953925296) (lf 124651) (lf 215421))))) (N (N (N (N (L 71301 10464697004048 71301 71301) (L 5263725831013024772 7050088977301528 5263725831013024772 5263725831013024772) (L 104131 23657996296 104131 104131) (lf 8530729332999330)) (N (L 27017941637 13216058474526 27017941637 27017941637) (L 12804953031818 14596199980060 12804953031818 12804953031818) (L 10891856397 31175790606 10891856397 10891856397) (lf 16317982808236)) (N (L 27824823947 14595423774792 27824823947 27824823947) (L 12866065 7895065817026600 12866065 12866065) (L 30253883085 26352846896 30253883085 30253883085) (lf 122559)) (N (L 77335 7190413076100112 77335 77335) (L 27177 7191381591232576 27177 27177) (L 56994457 14318928699434 56994457 56994457) (lf 202053))) (N (N (L 5511685 13421544225816 5511685 5511685) (L 44387975 11840967949340 44387975 44387975) (L 8036082504795268 12942919622664 8036082504795268 8036082504795268) (lf 64342693)) (N (L 19682827 12804923349027 19682827 19682827) (L 10562739784402956 7189452882466846 10562739784402956 10562739784402956) (L 31864494733 8599299530203150 31864494733 31864494733) (lf 28627537)) (N (L 10884489737 6765864145661968 10884489737 10884489737) (L 23801712784 7471891813004332 23801712784 23801712784) (L 42515 31188373566 42515 42515) (lf 206093)) (N (L 6564361 11565283686424 6564361 6564361) (L 25416263323 14519710525452 25416263323 25416263323) (L 108235 16792831453232 108235 108235) (lf 215375))) (N (N (L 69127 14039194289688 69127 69127) (L 6587435529 15415736553500 6587435529 6587435529) (L 14112033289 27954028556 14112033289 14112033289) (lf 27562537)) (N (L 10346570253 13218341486644 10346570253 10346570253) (L 31855037069 7050089782607902 31855037069 31855037069) (L 32132931271 8315763772384276 32132931271 32132931271) (lf 59989)) (N (L 7330463521249416 5921851526102032 7330463521249416 7330463521249416) (L 30698035 7190417907938356 30698035 30698035) (L 8599858840176788 32811575406 8599858840176788 8599858840176788) (lf 218397)) (N (L 49100435 7188490004479000 49100435 49100435) (L 13219555535020 55409726 13219555535020 13219555535020) (L 24418845 16380786170942 24418845 24418845) (lf 213345))) (N (N (L 9804456457 26221245468 9804456457 9804456457) (L 31319216805 13768878748700 31319216805 31319216805) (L 8177644761352328 8315762698642444 8177644761352328 8177644761352328) (lf 65918635)) (N (L 14041895736452 14593515619898 14041895736452 14041895736452) (L 16537127 6556685278144552 16537127 16537127) (L 13040393801 32792176676 13040393801 13040393801) (lf 59993)) (N (L 11416119813 6345026066995216 11416119813 11416119813) (L 32930876053 7895479744502836 32930876053 32930876053) (L 108183 15968194580516 108183 108183) (lf 216367)) (N (L 25677346447 7259820821862424 25677346447 25677346447) (L 50691743 31730792556 50691743 50691743) (L 30256771280 8319482677219408 30256771280 30256771280) (lf 219505)))) (N (N (N (L 71303 11566787350544 71303 71303) (L 30781297317 7894513913724952 30781297317 30781297317) (L 5840188786643076100 31174217736 5840188786643076100 5840188786643076100) (lf 28625477)) (N (L 27022140041 13423427475496 27022140041 27022140041) (L 16105366963338 6344753068134430 16105366963338 16105366963338) (L 5984585725245949964 12941579013134 5984585725245949964 5984585725245949964) (lf 29150799)) (N (L 14177456430730 14595960645708 14177456430730 14177456430730) (L 25105 7895478133890088 25105 25105) (L 30253883025 31990012976 30253883025 30253883025) (lf 197891)) (N (L 40185491 7050087903559696 40185491 40185491) (L 33305 7262025213843520 33305 33305) (L 15422343712920 7331428933073962 15422343712920 15422343712920) (lf 213321))) (N (N (L 18106885 13423423281176 18106885 18106885) (L 86569 13765120637980 86569 86569) (L 20746823 14318919786504 20746823 20746823) (lf 61198023)) (N (L 53287563 13217267744812 53287563 53287563) (L 23264578189 6767790170073118 23264578189 23264578189) (L 31867640461 25540197396 31867640461 31867640461) (lf 25303559753808)) (N (L 19499129481 7469551592681488 19499129481 19499129481) (L 91699 7261197895761964 91699 91699) (L 108179 27968708676 108179 108179) (lf 216337)) (N (L 14863981684872 13214557419544 14863981684872 14863981684872) (L 33738815147 16795909023756 33738815147 33738815147) (L 104091 8386960908909616 104091 104091) (lf 211285))) (N (N (L 39654023 14590446446616 39654023 39654023) (L 14103628297 13766999693340 14103628297 14103628297) (L 5912387943877871624 6203738284902412 5912387943877871624 5912387943877871624) (lf 31333140648)) (N (L 4830535840239196676 14592710305827 4830535840239196676 4830535840239196676) (L 8315629705185420 7261745772531742 8315629705185420 8315629705185420) (L 27836386959 8599300335509524 27836386959 27836386959) (lf 32947153589)) (N (L 13380115 6766276462525456 13380115 13380115) (L 13912597 7050092735397940 13912597 13912597) (L 42567 6204153822991396 42567 42567) (lf 215327)) (N (L 9998687764228108 6063277284020248 9998687764228108 9998687764228108) (L 25416001708 12117466701866 25416001708 25416001708) (L 58043085 16244152522820 58043085 58043085) (lf 220075))) (N (N (L 4758337233296296964 26222821404 4758337233296296964 4758337233296296964) (L 15966585310372 15418152481820 15966585310372 15966585310372) (L 20748875 15968188289036 20748875 20748875) (lf 55915)) (N (L 10611335695 13769707917376 10611335695 10611335695) (L 29130283 7893691427481640 29130283 29130283) (L 13040393745 31182082086 13040393745 13040393745) (lf 128755)) (N (L 28628560531 7189451003418640 28628560531 28628560531) (L 16791892478100 7261199774810170 16791892478100 16791892478100) (L 25473621 8176265381054500 25473621 25473621) (lf 208185)) (N (L 25543126158 6767789364766744 25543126158 25543126158) (L 97951 16246167885892 97951 97951) (lf 124645) (lf 215971)))) (N (N (N (L 75403 13425300239376 75403 75403) (L 30783396517 7895063669542936 30783396517 30783396517) (L 30789702341 6203737748031496 30789702341 30789702341) (lf 62247653)) (N (L 7048438653193348 13426111840296 7048438653193348 7048438653193348) (L 14642600491 7189178004557854 14642600491 14642600491) (L 28105348805 8597100506931214 28105348805 28105348805) (lf 62770895)) (N (L 2285640201 15421659725908 2285640201 2285640201) (L 17064489 7049267027929132 17064489 17064489) (L 30253879953 49903678 30253879953 30253879953) (lf 206083)) (N (L 41758355 7894512839983120 41758355 41758355) (L 8471209515 7895481355115584 8471209515 8471209515) (L 63051 8600952555753514 63051 63051) (lf 203083))) (N (N (L 51712645 13425302336536 51712645 51712645) (L 14103629349 15414394371100 14103629349 14103629349) (L 52792967 12938357251084 52792967 52792967) (lf 60657319)) (N (L 44906123 14044990838828 44906123 44906123) (L 31855040141 7471477617092638 31855040141 31855040141) (L 8318658068976780 6203739358644244 8318658068976780 8318658068976780) (lf 25303290257456)) (N (L 28089589385 11839088900112 28089589385 28089589385) (L 63793843 7472853885685804 63793843 63793843) (L 6128138514200037396 31729965136 6128138514200037396 6128138514200037396) (lf 206101)) (N (L 29031213192 14588952197144 29031213192 29031213192) (L 8809175004832938 16246155302932 8809175004832938 8809175004832938) (L 25475669 8599304093605936 25475669 25475669) (lf 218453))) (N (N (L 43851399 22591328284 43851399 43851399) (L 27546121 15416273426460 27546121 27546121) (L 28104297097 8596275604768780 28104297097 28104297097) (lf 28628523)) (N (L 23257750149 13219146793018 23257750149 23257750149) (L 12867111 6345029288220712 12867111 12867111) (L 14321487285390 23665336356 14321487285390 14321487285390) (lf 32946890932)) (N (L 7400970914441363 6344751189086224 7400970914441363 7400970914441363) (L 25414690453 7894517671821364 25414690453 25414690453) (L 60999 6274934884556836 60999 60999) (lf 198949)) (N (L 19528687036428 7048439709847576 19528687036428 19528687036428) (L 8740697631 16246162642992 8740697631 8740697631) (L 48671 16383202090064 48671 48671) (lf 207203))) (N (N (L 22720877191 27700010012 22720877191 22720877191) (L 87595 14594320924700 87595 87595) (L 61709003 8319473550413836 61709003 61709003) (lf 28613165)) (N (L 8134151 14182435036224 8134151 8134151) (L 29117967 7260785042027560 29117967 29117967) (L 25469517 25545964586 25469517 25469517) (lf 65918651)) (N (L 28635902613 6767788291024912 28635902613 28635902613) (L 49898662 7261749530628154 49898662 49898662) (L 25473609 13081977060390 25473609 25473609) (lf 220475)) (N (L 22051 7471476811786264 22051 22051) (L 50691773 16795926849616 50691773 50691773) (lf 124647) (lf 211325)))) (N (N (N (L 99987 14594739316752 99987 99987) (L 8034428933981316 7473263518194712 8034428933981316 8034428933981316) (L 30791801541 6203875186985992 30791801541 30791801541) (lf 64346853)) (N (L 71179 14594745608232 71179 71179) (L 6588484109 6345027946043422 6588484109 6588484109) (L 31864494789 15968188813326 31864494789 31864494789) (lf 29153841)) (N (L 10884489743 5921439209238544 10884489743 10884489743) (L 23801975441 6768204365984812 23801975441 23801975441) (L 15421267873936 61962348 15421267873936 15421267873936) (lf 220075)) (N (L 77447 7473125005498384 77447 77447) (L 25685227187 7895895282591820 25685227187 25685227187) (L 113363 13494296545328 113363 113363) (lf 216397))) (N (N (L 43330181 13426107645976 43330181 43330181) (L 10767881 13216704909340 10767881 10767881) (L 102985 23659044876 102985 102985) (lf 53861)) (N (L 3896777227 15419380383788 3896777227 3896777227) (L 25413638797 7190414955148318 25413638797 25413638797) (L 6020685853485732934 8596688995374100 6020685853485732934 6020685853485732934) (lf 17212682118322)) (N (L 28097979021 13763241588752 28097979021 28097979021) (L 8527424074368146 7895478670761004 8527424074368146 8527424074368146) (L 32939281045 32004693096 32939281045 32939281045) (lf 211229)) (N (L 15482395 6344065068055576 15482395 15482395) (L 25953662645 55399466 25953662645 25953662645) (L 24422989 8601228507404338 24422989 24422989) (lf 212315))) (N (N (L 6977933276680327 24201947164 6977933276680327 6977933276680327) (L 23800925833 14180391872540 23800925833 23800925833) (L 31329718921 8315212942824460 31329718921 31329718921) (lf 62248619)) (N (L 11839114384516 14044994508858 11839114384516 11839114384516) (L 16540199 7189454224644136 16540199 16540199) (L 10892384841 27960320036 10892384841 10892384841) (lf 61043)) (N (L 3898878469 7189176125509648 3898878469 3898878469) (L 32930883221 7262023603230772 32930883221 32930883221) (L 111315 8597103459721252 111315 111315) (lf 197927)) (N (L 10069198377858062 6556133374842904 10069198377858062 10069198377858062) (L 25954186911 28371417156 25954186911 25954186911) (L 24202299619416 16386960186476 24202299619416 24202299619416) (lf 213361))) (N (N (L 20573393541 30115938332 20573393541 20573393541) (L 25144153739 15420031537180 25144153739 25144153739) (L 8247326714725514 23659569166 8247326714725514 8247326714725514) (lf 31871060172)) (N (L 27821153931 14594751899712 27821153931 27821153931) (L 90673 7190828614189096 90673 90673) (L 13040390673 31988440106 13040390673 13040390673) (lf 51034773596)) (N (L 14592728181394 7471475738044432 14592728181394 14592728181394) (L 25548115094 7473130642643002 25548115094 25548115094) (L 23368217 12942928535594 23368217 23368217) (lf 217409)) (N (L 87715 7190414149841944 87715 87715) (L 35395 12938087766024 35395 35395) (lf 120515) (lf 217469))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (q (packedGroup 6 0x2e4870a56b9eaf0d882b20bb95c62b98d8e761435b56d9eb251c95ca0d6951a0dd832a2e99e863e38ff63fc8e822de9ead7b0c6661f59d5d7afcb0e78f435b51c832a79495b22e99e863e38ff63a08b7a78982b21f783de75383d60e09ebe3e88f0a39992aa075832a56d835a0d880c22c695ba27f86360955ebf446911e08080427aec0fe0db5e8f2da94727a39e922e5951a57183762b98d8e7619e060ac939e7adc32a2c583617a3d5b67a39eb31c7939d77bcb4a77b5e8f51c95ca2e99e863e38ff63fc8e822da832a7a3951a0dd9eaf0e882b20d88b0e5718d8e0b49dfe56b95b27aac7d67775ea70469c3d7a8c0fe03a80417a7cdda76d5e9b3399c7d7a5c36a0d880667995e930ce9e8f2d29d7f1f783d53ddcba62bc8b7675f4ee73fd8ee52aed00a3dd8ab93c1cf0a3c14f533f28f517a2c18a6245e872bc8b7a2ef5c9f72787757a0cc823399bb179fc2ee2a24bb72bb89fa2ed5e7b0829c1d79dca5a2d95e732ab889979bc2c20e85e6b30e8435799c7c6798809a0f75e631f19df275383820105e5f2bb89fe2ee47bf1ef9bf5774cb7a7745e133bd8f024028f9e3a58f9a78483b9744ca527444eab77483123e883ba3c28ea9796da461a899b5795cb9a28a8bcd794c7d26fd4e773f78e75793cff63fc8dfd77dcba60df8bba3e2900a0c487b677d5dfb77e8e95792c99634c5e473788dde3035de301c82f600b81cd3a9cea677887e9790cde61f68e1178fca522e78a8978eca522a24a8320a8a8175acf0275a83bd78dcc2e3405e33236897178bca522a05e2b3e78f99789c37a0e85e230e88e737588e71787c3760c49d5a0ee413b0c49dc104dc1360028139786c6161fa5e173458d69784ca9a2ef5e0f2eb9e0b1ed83b9781c2c6761ca427615e03199876977fcdda37e5dfb4028f8977dce960ee5df31f19def0ce83d577ac65a18d9a05779c38607e83d1778cf9e3c05ddf19986f1776c22e0e75d970b49d95775c7d20ce9bf576cddb23a35dd32bd8bbd773c61a1fa5dcb21988d1771cff63fc5dc32eb87ae0df83b976fcffa3d98a7176ecf8e6fb5db73db9db33e7900237e5daf3429dab0628ce66245da72279da33d89d9f3fd8f1d766cf566fb4f673f78f65765cb86764ca422b78a7270e9bed763cf623fd8e71762cf623fd8e99761ca72760cf663f78e860e85d7f37e8bbe3d5cf563fc5d7b0ca836175dc6661e85d73077825575bcd8237e5d6b3e78ea5759dc260e85d633fd8e813f9cf9a3e78fe5757c32a1bc5d5b0e89d573a5900a39f5d530c89bf5753c3860f5440f017840d752cb9e20a8a85751c8fa7065d430569c9974fcc6e2b55d3b2fe8c020aa867d74dcc022fa80a21165d3301c81cd39ecf9e39e4a7f3128a7e36e5d2f30b8c9d74acc3232741d305b8b65072c1ca00381d1749ccbe1445d2330b8c621308c9d745c4027455d1f3128da9746cdca35a40ab08580aa2b55d170a986be7285d132e58a89743c1661455d0b1ff89122094f133e18f113afcc2e3ec4eaf3af8ead24ec93a2578b65741c86e0105d032c28ad573fc08229f8305331c0823315cfb32c8d0173dc3920e3804173cc2a60bd4e1f387800573bc38e1dc5ceb3118d01215c8062568855309c7fe3098a662095ce72018855738c0ba2b55cdf02b84593afcfea3af5cdb0fd8086314843d3eccc5a3274e3b2f48e3a3ec5cd720280b22698c6621e5cd332d8cba2d95ccf30380421158042732c33e1be5cc700b84fe19f5cc335d8da972ac4b20fd9cc210e8bd62f69ca9730c00a003845a2fa851572fcc623275cbb32f851572dc8060218c522134e6f2018086314885138cc2d638c8e6d72cccbe3415caf2e7896172ac45a007851525dcac61be496b25d8b4225a5ca723c896d393cf863934f0f3928fd23c35ca335d867d3eac3f60218c5210e4eb33f48eb1389ce263ea8bd1727c166726ccca1455c972e58b062f34d131648d0b3428bda3445c933949c8f4028e95722cc5a6fe5c873168c99088cc36326421f087801e0885c8335d86ba36c5c7f27a8c826f35c7b05c8b6571dcd7671ccc323695c6f2af816205a8b6571ac16632f851d719cc8232195293c9cfca3c95c632c48a2e2f34cab3209389329ccaa2f58ca5717ca522c18ad5716c47a1189835715ca0e23a89ad714ccca34c5c4f3338515712cdee37a8c0d711dc020f888d70e18041232c8d62b088c9331c80629f8c4a2154cc33318cc22d95c432c6836570fcb1a0da5c3b3e39c373fd8f6170cc39e70bcf663f78e8570acb7a0e78bba709ce823d5cff63e34e3f38f8f55708c2ee0d95c1f21988ea28289ad706c86628589ad705cde635e867d704d83e1209855703ccca1475c0b0de8731701ccd22d9436f0db8ac60d6476f1d4816e146476b1db8b621da5c030cb83820f85bff34a82196fecc323265bf70e283d56fccd4234e9bb16fbcba62b78b6e2ef5beb0f583820bd5be72dc89f22465be32e98a062bd8bc5057c1560578b656f7c3e61035bdb01c81c1) (packedGroup 6 0x3f4cb867814fcb2e99e113edcba670a4faf2bd9df53e9cb6e7644f9f2e49e6d3e0cba6797440f30a840d3dfcba67a14f7b0ff9d253cfcc1e742447711d9c593c2c0327314bc72c39c210efcbae0ef46632e98bc50fcc3f219844fb0fb84f9207c7fe20748231ff8821209c7fe209440b0f98409260cbaa2604a732908a7129aca4229a4bc32e98bc10f1cbae0f143b72eb83b50f0cbae0f0498b2ea898925fcbaa25f49872ea8985104c3e61044eef3c28eed2cecf9e2ce4e633e78e613a3cf9e3a34f2b3e78f29112cfd21124f373f28f3d397cfca3974f2f3f78fd9388cff63884f173fd8f353b1cff63b14e2b4028e293b8d00a3b84ecb4028ec93bccef23c54edb3ed8ed92f4cfea2f44e1f3fa8e1d2f4cfa62f44e373eb8bd12cecf822ce4e2b3de8b39388cf7e2ce48e73cb88e5001ce360014c5738a8005112ce2200143eb31583ea1124bb72e98bb57f3cc3236a43bb2eb83b97f2caf62eecba62ee4a832c28b9e2a05fc70c883d57d3cb1a7d34c270168c25743c3fe7435cdf0fe9cdd750c3fe7505c6b0ff9c69720cc4e7205ca31009ca17f0cc6a7145c4f0ff9c4d705c4027055c0f0ff9c0d110c3f6110443f0fd843d211c8062114853201885135fca5a35f476f0ff876d0abca5e0ab44370fd843510ec3f610e44330fd8431143c3fe143445b0fe84592a4ca522a44a872948a852a3ca522a348ff20388fd212c8062125fbf0559bd9213c806213487b2028879147c3fe14745130ff8511146c3fe14645170ff851519fc40219f5eef2c49eed7eec7d25715cab1549ca97edc31e0d75fb321a8ad57ebc3b62cc89817eac86628688d17cfc9da7cf9f0d7e9c8ea25b5fa32198ad57e7cee63a65f9b0d8836a0b79ea17e5ca665ed5dbf3669dbd7e4c63235a5f232e49e253c8cd6a7c88f217e3d0023d0cf9e3d05dbf2908b9276f5f8b3db9001767dd9e3cd5f873458d5d76fcdfa0b49dbd774cba67745bb36ec93c27e0c7220d65efb07e820201055b72c08b9256d5bb36ec9ecf2c58e196ecc35a3868c867b3879a6ec92d619686326d19efa3299eef2e68a222f35bb37b3879a0d68c863869e565968d0a3399bb23298a2e1929eed7bed2d65968d0a0728ce606298c97b3c35a3218e1a7be8b967259ece4b5865a18c9a163298a225968d0a3399a197b3c35a3219e56718965a3428ca67b35efb75495460dd96622b98d8e7be9f172e49f152efcba62ef5f7f3768f757dec8ea7ddcb9a28389617dccfd63745f6f0bb911d7dacbae0c483b97d9cb860b19e257d8c9fa35a5e6b0fd9e697d7c7aa1fa5f5b0ac9e397d5ca122585f533f78f213a4cf0a3a45f4f0c8811a0d75d872e18ae27615f4b062988d7d1ca5e2b55f430e088d578ccd5e25f8cda78c5f3f082965d7cec1b20104a6f2908a6d7cdc18a0e95f337588ef97cbcfba35a5f2b21788997c9c70e0d6551b2e395197c8cfde3f05f1f2e19d857c6c3f61b55f170b49d857c4c2d20e85f0f27b89fa276965a5959c1e5975ef71b59ef61b6469b1a683a13e1ced238bc0063e18e2d7c2cb7a0dd8eab2eb8ea97c1c392726c3fe7265f030e488f22d95eff29082b229c5efb7b096297bdc07e10e5ef30ca8ad57bbcb1a046829a0a58152073807a01c88c67bacad20d74f6f3e78f6d399cf0a3995ee702c82193d1d00a3d15ee303280d24f15cbb0ff9cb97b7cb362c983a17b6ca422b982d23658b8629c4a832948a81752ca527525ed73238afa034885e27588993f1cfca3f15c9f7279e41754c7da7545ed32818d697acc3220f4836a0d881fa7ac5c136ba84ae7045eb30b69ea13b3cfca3b35e7f0b183a14aaca5279f4ff34aa8ff175acbae18581da75a87e9782ddc63be5c9f37987d60e29c9e57155b729082c656d55cb0bc82e201055c70ce95c30e283e156fcd923dd55bb320889956cc37a79b55af2b486f1546c18a0e7547323a8b653e6c7aa3e68f9e3c09dcd4e7c2d22e18d9676152ab3fd8fd52a2c64e1fe435b0d68e162a24f633a38f9e4004e973768d9237e4e8379c8dd12a2d4725728af22e98b7a2ef8f8a3e3900a3fd8e963a08ff23d895b20de8a8a5468dda37e83a236382b2571911e4e78312782511f0ca911b2c383612a2c37a0d68af22e98b7a2ef8f8e3fd8ff23a08f8a4028f7a3d1911a447833a1f19df20f79dee2d581d63768dfe37e83a20e98d8236382b25718a8a2a48b0a1be95ba02b9e6221095be06289e624292aa2ce820a2a789825704f630d695ca2bc8ba62de8bbe3e38ff63d88e824469dd654683767ac939e79b95ae19987ba3798e121bc86ee31a833e1165ec72d18b4a1dc5eb3775951a0dd835a1ee832a7ab83622c386f257186662908d8e56b82d229c5eaf0ac83a17a3ca4256dcd8e29c435b56d835a7ac5deb2e48b023639e050d6c35a51c832a2c59ec654683762e49eae7a3835a2c58bce7b492aa56d87a277a5ed37188a2a56e8ca656f8d0a3209ecf3399a797b2c9960875ec70d68b160ca947256d9e5256c837a)) (q (packedGroup 6 0x488866231a096234588b59688de80a8ae6622602b2719659622cb7e6229656339a029622d3c23868b160489c3e2b395472b49ef14b5cfee37c51633a7965a59893c25269bb20db8116048810a4b581ca595884a0628816622515f3768e293a7ce1a7bb96564f096622b88b8285982b23a795460c8a162457962a366949a76f8b367c5515f4f08e1a2c5915e45882da0b9949a0109bb203c8369858d3c20c88e1a7bb96562c58b9a2f38a0e597885e2b889ba79592d623c83860f481d6054861e349898a3d28f4670d8fba29ba1623594e9f85982b25988b823869eee59593c22c58b9a2f38a0e597885e2b889ba79592d60778d8e3208a7270d8f663f58e9e2ad8dd1859d6624f08e1a2c5a166551a16f0c8836185acd9a0b49995859ce1a7bb96564f08b162e68bce283965e2178ae226e9e564b581de0db8362030830e8118e9d858ccda2048971820e0820ed615f05781bd856c1da0ef615730c9bfa854cbee36a4eef1cc8eee401614f8499c262ef614b05481bd851cde638461433179bf984fc86626a613b0ca836984dcf8e805dd62771a01584ccb9e78f8a8636088127e6612f2cb892184acf2e7d49f99837cce68378915849c3760e861232378e29809cb6e2b789e6205a025847c206010602f80b8a71846c85e4024c8f0348c8e3a0611777e8bb9844c1160db610f3368971842c0c20db61070458369840c67635f5eeb2b09ee9811df523cba04583fc8ea26d4dbb2178db983ecc527395c771b49c761b860b33d48f95826c3220da60832ac89817fccb320ed5e672198a35658ccb2341563f02884dd4f0d63e65892d64f08a0227d96567bb965976bdd620e753c358f93c265892d676b9eee59580ce2bf9e665989c96283965e2178c822268f1a7238f4682c95461f7833a0f781d636e5e674f0963e7bb96562bf99624b580ce52695b63209fda3da8ab28205667062a09958fd3c252699624b596662819e663e49f523cb9ff25988af676b8b9e83f96560338c822268aae83e963d83fd3c252696667999ff25988b0a75282b258f5daf65892d6526965a0729dad7fcd49a4f082c65998af665892d62819ff1246c8122465da72058b7e7698a6d83ecdd20aca0d183dc07a21360f329aa0ef7e28df183add9213a60e721781de8398e9d763dd8e29c60e77d48899838c922837cb2e37c60db2e082ca3668a71835c33a1f786f1834cafe3608a922048dca22760cf2d68971832c06e04a60c705e8971830c7de38460bf07683b582ec92282dcf363a260b30c4900b077900982bc12a82ac0220bd60a73d48ea17bfcd827bf60a31878d69827c06e0188969826cb8e7588f160e78b3224660973259ce5824c07206f48ef23b8c0d823c66e35f608b044a08720e88c5820cf26226607f7719fdd37bc38a1999fba1dc876a37b9d0d81ec02e0bd604b749a04981dc062259607330c9bfa81bcbee369600f0cca00d81acf4626260670599c993a7ce9e3d39009818c81225a5f5b3609f59817ccc226888fd816c86626b60570789949814c8f22594c7331c9e45813c06e212604b7648129811cd8e80dcc823a05f0f1878255784cc3e34059637c3996226e9c96598a0365969e124f08d0a27a89c633996565978b1204788667ea88c6325949a73982c602099657fddc8e7fd5c5b0cf9c59751c1fe75160377c399624f09e5626e9c965988b9a2b08abe7bb9656274965e23a9c5626a81d608295460c48e062d98372811a0363d7604756d949970ccb920b19c3256d60430c483760ed603f7238f8a2ef5f3f2db8d8e6fb9c3a29a5f0f4f096662bd99627c39f3e07595460c4949a80ecb7a2ef83763e2a03772383b580cdd560ed602f70d8f8e2ef602b2058a6e2458f363da5fef2db8d967fb602729b9c36808cf8e2ee59636588e1a28b96563208a1e597885e28a965a2378ce6807cd26767c97e3578e3f38f8fcd759c896767891558fcf8e7589f2258f9dd67599545806c32e01060177b78df9804cce63595c233499c217ffcffa37e59633869c965989ffe65893c21c4949a58aa01236395b669d8f721b286be3a49f2258f87d67b160133868bce2b18e1a72596627ff99624f08712526962a36395b669d8f721af8e921bc9f221f5963d803c66a0ab600b312884d801c8ea26a6003217898936ecd262624daf36e8bde36b5fff4f082c65265ffb2cc89817fdc1d60ed5ff32db8d8e7fbcbba70e8a717fac32e0ab5fe738b8e357f8cc362135fdf2e49dfd7f6cb020b195b6763dd8e0d45ccb1139cc97f5c3925725fd356b88c57e6df9a3745d670dd8b927595fcb0218c521105faf21888957e6caae2255e87237897d79bdd623e75e672de9fc9798c6661bb5e5f020884d78cccda25b493324c8b65787cc362115e136ec9499781c8662305df70ac9e3d764c06601b8a85749c33e742c0a62b55cc701f8a8d716c3320105c2b2718ce6245897e3d18f31708cbaa78c500b2ea9fad3fdcb0e7e64feb0ce9e613f7c33a7994fdb2eb9e1d) (packedGroup 6 0x909ccea35964232f09dfa0ef641f2c98b363aa641b1b88c3e905c6d235d8da5215c07a3108855904cd8e581425b0308259903c00a0038225902c50e144800e8ff6203056a201901c0a2049640330e84398cfc0768cf63ff2f684398fec15a14363f730e807610e63f30df9f698fbcc3a134a3eb01a84398f9c06604b63e302884598f7c0a2318845954cc1e207695318f6c66a1bc63d7116802a30363d312f80a28f3cc6a11663cb02682258f1c22a07063c333d8c0d8efc16670363bb2bc866185dcade85d63b731a9cdd6b5c69e6b5599b0b499998ecc0ba02b89ad8ebccbe1569d0d792ccb231a9e496f7c0526f763ab01b84e98e9cef239162db2c59e55261cd262768985097c062097a2d98e8c69e1a29aad8e7c69e1a29ac18e6ccb233f639720f89618e4c2a205880418e3caee198638b1e198898e1c33a1f183dd8e0cafa320a1298dfd8c66ac854a6d2637b144851e05685a922cc06e30d88b2213637732f8c461588d058dcda866878d5269f636f1578076073636b32090e18c4c51e165583f2bc983e19862bf3f18f9560fe2be3e5582f21f8c99575cc8658244ab3219481127cc82575447b127849211e84aa60a449f60b849e11b983d60be31260b63676c49ace1499b458d8dace637853e6d1635f60799de11a99c18d6cc860d65acb6b2853263663278d6a32662e8536629632714ea3258d6d8e26b485326c5635711b84098d4c26209f89ad8d3c00a00882f98d2c03600681cd8d1d2d2525818a591634332092118cfcc4610e633b48489d248a63373998fa18cccc4e10d632f8cb8192061930d8cbd27606394d18cadaca636853e6d063271529aa18c8c07610c631f84583b5808c15e8245ae770983a56afdd628085aab6aa9ae614b9abd62bd8ae6b985466af631b33285118c5c10a03c80418c4c4866a4630f1a199b98c2c4ca10c630700b83058c0c15e7be81bd8bfc20a34c62fb31184358bdc0720c143af2e381920ea439b0e68b2a0eb62f32bc8bbd8bbc2b275262eb2dc8bb98b9c7ce23562e32dc89ee2ee62df084820e01062db05481c18b5c15a07062d301f8a9187dcb4a87d8a8d8b3c07e0218a858b2cbf22ff8d318b1cc5a326a2c32f68d318afcfc635962bb33a8ce658c5daf76b8e998adcc3e36a62a778ba2a678e62b32e78a918abcdaa3128a858aade3a78b82a68a9c0820bd62a32d18b4a1dd629f28e8a36752cb0a752629b58a84118a5cbea3265efb01c807a2a148d789e9efa0cde27a0f783da0cd88d5040c10203b8041882c076882629305482198a3caf62ef628b2b18ad2233628721d820626b628304788c51a4da26656869266d627f7e7873189ec3820cb83d580bcb6e80b627758a881d7fac3827fa4007060800589cc9c289bc8de261626b076861e094601b0cda019899cae62be942971adc6a16562633368dfd897c3767da5f873369f85896cce637f62573398dda37f61ab86a83c5666cd9a66662533649f7d893cb3a400624b2e08d8e76dddb629c62470898a1e08562433788e113acceb23925e9f2ba8b823669e9e836623f33c8dfd88ec59671a85a988dcd9236396d188ae22a88ea2366bf623b149853e62e623714c98c588adab288a9aa188cc5261509b1588bc5366d2622b14a98a5889c07e888cc4e110621f04788c9886caf22b98b0251162173178ad5884cb6e29c620f1a59a45882cc461638441881c00e1454697689869666d620315b9cb987fc63a16a61fb1408c0d87dcac60f561f30de8b920e961ef2818bc187acb7a3df9c2684961e7048a1e30ca9c3d866e19a23061df1ee877e1999ec5788de220d45dbb70e9ed90c2dd6276e42ff0c280120bf61db27c818a3ed61d782c8989874dfde7718e99776c3120dd8aea0b18b867638a723d78f727238e9277683b5873ddc637e4007062817e2078ef200161cb01d81bd871c16601061c303e8041239ce2623940c738e80c600161bf3379fe537bc7c61df8ded86edbee3e39c3656d5f071998de6622876a7c18e1173accbe73a61b7318833e11661b37c8a1af7099dd186ae0a626261a70568515868c9f227f9669867c8ea4f089a9866c06e73961972038b65864cf46800618f07d83b5862c0d209561870c386f1860ca6a85fc812259617b3e88e6609561772db8bb985ccd26261616718781da09561633669dfd850ccd205c8515825c37e80ac7b60ef5ff301d8441325cc923258c0d6ecce363c4881d698cc9620b88c1622c66637987713c3cf0e20756630779ff2261565b0df87b67da562b3bc8eb94f0cd2e34a8c0d458c38608383d13a7d3c23a791620bb87a258a965a597cce6595cd0a68f562b3869eee5958e9e32093c245882ee58a8d921e88b162949a4668ea1427bc55470dd83b9526c87a2b551634f08e1a3a78b1629495460d84e9f3a7965a59891620ac949a58a8ae63668b7e29c8f663fe8ce6380549b5988e9e458949a6ec82b238693c20b9988a597a02a595884a59688163398d0a698602b2c58a16))) (q (q (packedGroup 6 0x997c85e23789ea3fb90023ff8f463d08f2a3f189822489f2a35b81d605e80c217f8285996cb0674466572c4886628588c5741c80a74166537718df5838cf16771a0e1993c9f6187a4fd992c81224766470aca429866ca162198b128669dc9990cc4230b88c1787cc825a7565772396591e4c7925954cef27d818e33b8921697da5e7879a69837cf3a3fea0dd98fca1e8a1663b37c8ff24008aae3ca8899706c1d670666372048d8291866332879c9598bcc2e3265ccf105863e73365372e2a53598acd8e37e66273be8b3679340ef03b8041988c33e96f661f32089ea35a661b27181f693d40ef716844e03b820621d80bd985c8de3d18e2a2a79e85984c29a2658285953c07695361532f5a151983ceee77f660b2f88c0636a660701e8a91980cc0636965932f5a59197fcbe62fd8c9997ecbe22fc8c9997de21632644df2f98bf60fe83f632684dd97ccb1a04b65ef026821583ec08683e65eb2f68bea3275c6b1059c6a96c65e722e8ca5978c60668665df01fa559976c4161b865d70548215974c2a619f65cf7f8a15691865cb2c19d12802a42902dc45a02d86f1971c8ae764884d970c17214765bf21b89cd733c0ee11384d92c8c4ea325a5b924ac40219c9ccd247c91e2c8892996ec4ea1368c626fe5d037408ffd96dc7c21fe65b3105a1fd127cc861275fe322a9fe196bc2a61dc65ab2b99e8d969cdda83b4cbb3108cba33f65a31c893b9967cc4610f4e832be8c8227a8e81966ccbe33f659730b8c9a964cbea33f658f2b186f194fcac61bda4ca94f658b21b80fa23365872f68bfa36a6583959a2b595fcbda2fe8da5659d9660d39821952e54a4fc870e4ed657b1bb86fa0cc867d95de566951598f1a1998d4b5cdda45792d595cc586342656f35da52995acc3e3108a91959cbde2fe8cfd958c7ca1fe515f2eb915d957c86e234655b3118441847c15a07141ff07fa11d955c4fe1dd655333685a1953cc4e10f654b1c48722577654730f8da5950c866273653f113804158fd63e13a653b3d59dfd94dcdda88f563f58f8129180c1da1808251799c8ce79988c994cc1d626d652f3b884f21ce64c321988f9241ddc670d8b8a2b98d8e29a8906930652b3138da9949cc3e948e39a8908cfd947cde671e8775241c90637c651b30fa379945c3f61b4651331d88c9943c4f21cd650b10986e1941dd920d765030df9d6993fcd2693d8e3e35964fb27d8d2693d8e3e80464f7349a26d93ccb8a8959e0b78287e993bc00a0038215772cb122859dc993ac2b2939cd821b864e308b83b584bcdfe2c9cb2684b64df19f86fd936c87271761c32c48a1621988c2234806e87064d7364a4d33398df53fccdd23fc8df1933cd9236396a97edc4161365b3306881ae0105b072c382de7ed5aab6aa9b0615085266cc5b076de85366c142af0c782ad932c4020fe86f5661db3e6d38a6666164c721b80bd739cc3673964c32908b7e38844ab43c90f601040e732084a9038c2ee844400303880020395da727a8c82769515f0df915d841c32a84160ef2b9a0ed92fc1220db64bb286a05992bc9c62378ce6320a4ad92dcce632089ea237885e76764b32c48a162f364af2be8b8a363881684a8f3a24564ab0f783da2b18b4a2f364a72e28d8e2059dfe928df8a29a649f2b08bcd926ca1e2f38ac22b189ae2d783d18f5cc8632093ad8d1c3fa8f5632f8cba345925cb8a8955f372e39f357fbcaf27fb5da72b89da575ac7b275a4d0732f8d05924cc323ec432f0cb83d18d5cc1a8d55ad71a99ad58e2c7d68e2622f149a22d822cb0a8225f3f2b79f3d622c7d662261272dea1258dbc15a8db630b01aa309899cb02899648f059850d75fc33a75f60db2baa0d9103c3e61034f3f0158f3d35ecbfa2fb8d3235e8e111efc3221ef642b2c1a429889c6ce889648b197873a13b85a21aa859d921cae691c64830b4a14d91fcea60ef64332ed89fa3e59d033f18d6d108c666109842290c49cf2949d0125fc9ce217897d91edc8e2eb8dda770837e2a98e29817cb6605aa05d2f1c32a0488bc591dc0a6228887970ac8de2e29c29905e4161b864734e78b3676f5f0f0339f0d7a8c3220da9de67a8614f2db8ade8536457201880a2fc8be22c2a45591bcd9236391a591acbf22f88c9d76dcd9a76d624b2b7a249919cce633a916d7ddc8062039f75918cb062e59e2d917c8062038b9a28a8961916c8062028bf22f88b1228ba45723088c6914c11e3276443289a441913c8063018be22c38a8678b82ee36a644b7e28df583bcd8e83b508b048a44911ec4ca10e4477320908911ac47a11a84766a6848e611644b201880a2c688cd6b2daca6c3475b1d68b658dee37a1666447295880a7bc6443201880a0468b1a231446b11e98566ad846a6ba643f133a3f590ec33a1be4d071568d0590dc7ca75764331bb844e1149cf6712877190bc78610586d523ec1fe23e89ad83bcb8283b8a71804c9f6804642b2e58a853f4caea3f44e0318aa42537dcdf62c98e01) (packedGroup 6 0x68e500f7be81c1022c83a7649efa8b380893a9c1ea9be8a4f4d6861a93c41eb1c781ea77394363638ea629393fd3a9c3761eb8dda7f78fee4019c8e3b88f069aa4a4f0dd87927aa830e1ec861a07ccea60ee41eb1c79dce2e483761e48a4e420900e404925e8378d8e9ba924a07c81ea49650833398b9206289f60e98e8a3a48f36401a12d293c71e77383769be8a4e28b9c622d09086420a4ba07587b29bc50872e48376421508333994065008d8e2719a6e95d9a75293cb920dd90822878a4e421c7ae93ca25617f8fee4009c8e3a383be0e981d605e8291420e266929a12a4219082509942a36381e9929e4a64fe66fb1e4a6eb1f587b29ba5dcf0dd9c96773871e75aa6f64958a1e50c66f71ec81f69bcc61a91f66eb68b87869ba66ef199988a1da83fe73d5dcf1ec9c9626e8ce698d8efa77366cb237885e339a6c99bacd0a3399a519b9caf26a2647b0dda4799b6c2b29a9cb8296a5da32e0885e2be83620da82b2030a5aa7688899860cb822909dfe3fb90024578f6e236a18187ac1b625a5fe32e09dfd6a3c1b60a647931e4a6754bec2b287a47931e4870a7f887b24bea6da6a38d8e5a5871e4fba2da9a95a8f1e4870a7f887b24be8dae9b69a5a3839a8e1868d2692796ca5a48b829b8cdda7828df9927cb9a283a49e80166db5a396c23768b823638dfa4018f0677352fb72589ba1e4870a7f887b29b69eee28a8a0e186a6e20dfa5024bea47d9b8d68a4ba9692320a6df0768d2621797859b6d68e0dfa50218692f691f8a1e07d96bd7f8dfe299d66d72c3a1059b0ca0e2f366af28b9c957f8c7b21c287921f5a1469ab8d823639fe27bb8b9a1c78dca6938c5a3268bda9738d324fb8a0e9aecb162f35fe336096c27258b06744a4620209fe23729a4d9abc7d685187b21c287926968dae854a5867258d322838a1e265a6d64bd65cf20fa46191ecb920e85a8b2dd8bbd5e1cd6a38f898952fc32a851890b2638ad51e4c70a2e2879224294c62bc8bbe3e28fa27238ee23c1a6ae1c2a6de242c7922e2a6ba1c294be1f88bae0dda6da1e59786376890a94093011e4e6ba1c294be1e4927252c863693c479352f87e21e59a8a72589ba2e2a6ba1c289020dd87921eba47a1fa871e2c19c969b0832a0da911e71780660ac88a697383a268e8e9237290067f766c3185924591ec3762e28ef63bea47a758a6c298d479324087e24ba818a3398636620879268f858668166df52f94b1242caf22ef8f8a3e39d62771890a0e966bb1f8a6ba38666db52f870a6a2969a87a82b21ec9f0a44793d9242cb8a38a890a37f66bb52f87e21e59a8a7258a2e2c1870a1c789029ae9a3a339a59668f5d1f2a19d1e78e66c324283a54bec1f64be54bf99d870a9b094be6a266d7076990552fcce672589ba52f927218da6363be87b21fa66373c59dc69b1a63637d54bf3399c9626e8b962879c6252f94ba9b4c8de217a6cb320a01d9b0c70a6a2a6760dd8b8a7258b0626ea6c23609d1291882b220483a23a28e923cd9006339a6c72e28dfe2cb89159b0dc962c1871a1c7a6c29b2a6c59b3cf620e966cb0dd8b8a3398df64008e8e0e983a206282b24aba4be49166c70dd890228c87d6851898e717832a75a92459b0c9ba28b87d69aea1463458ce637d8d5e9afcfc63ff66bb320849e84193e19ade1529ace58634c669b7358ad599cc37675a5a8b6a2a69a2e2a6722bc8bbe3e28fa27238ee23c1870a5a5a6af0df87ae376a6ab0ef87ea9a7c5b61cd66739a69a8a36b87e21e5a69e5b4969699c871e4fb8b16841a6a794092fd9a8ddc6925669f3649a459a6da8a36b87e21e5a6873639a4599dc7e23865a8b99d9a8a2e2a69e0dd870a5ad87d685189ea3398c823458d5e9a68fbe4bf9d620e882b299ca1129a1669f1c294c19a6cb8e06286360e9a61e9a5cfc63a266831c2a6819a4c9ea706668f2b9a67f365a67d6a2da8a99da68b1c2a6871c793ed82ec18a82e9f3599dcd8e36ba6759a0c71e4d55a8b6a2a1e699c5a8b3638dae1f89a461e88ce66a285821869a2199fc3767c5667b2ec8e1999dc7d61ec9a59575cc8257566731c6870a57665a7580870e5a965335a7870e57e611f3218c8257e4e372058e357e6c2b29695c1b2df88163208a49697c41616a4e372b98b7e29a49832608b6538bc55e8474d1b236a5312a8c7d685148a30ca89ce2289c41292cafa29243670ca83652a5c17a1654a4f24093fa5018c8227a9a5d292ca6a3da9c363c98fd67e64983379a51e1dd88ff33488fd07cc37e1eb9dfe3fb9c8e91e88da70683bd07ac9c633988de2e28bae0df8dda77f92d63fb90023fe8a962a78aa22928a4e3d1a6163d08f2e37489823478d1a245892231f81ea07c8e360158e2d93cc7ae93c64af35ba6523ef64a7501a4ae500612b3208ce62e2a256929a65e50f60df8998b8a49792522058d8e32089ea84aa0dd697c816697666f3fe8f2e3fb9c8e99acdd22ad9dc1999cd1685164a39288df5998cfbe35b492798d8925)) (q (packedGroup 6 0x95d85aa06b9e0f1f5a6ed744c3760c496e27f5a495494c7221c489060dd8e1a07a9c9626e8a2e2879252783a07298da12e47a91e65a89d1257f612f320871284b96a61f588de217a1463459d9d98dd69e84bc78619987d61da86ee7f0a14581cce9e342a7025c396a257f8c8219987d669e86ee130a5e1783ccda3398cea47a91e65a895fe3a78786105863e8e29cce16a81ae73d52533869c962878a2e26e89060dd831207a9252339a0723208e825b7a6363a69e0d3a0cce672589ba3a060733399c962878a2e26e971298d8f4a98652532c0970e5b6971e320885e4949fde4008e8e3ca9f220d38899816c3769c09da626e89c627a8e7e5ca9716723886671883b62d081d626b5fd73fb9c8e7835d13199a38a73387861059fd61b452532c18d823729d1291882b22049f224948895807c7d67c15ff73368cea25a81b63a74fd73108d01241ce1a0c481ea0ec89062e69e567bb8a2a2af8ac22c18fd636394e2320a07227494ea23aa49e7158e060758b660dc83b63a69c3683694b6743e12e93c5c1b0308f5e7fd82893f5de562c194ed241ce1a07a8fd653b8d8e5399c1a28b81ea3f594ee3638e1a24194ca1c494b61c8947e1999c1a718811e2d18b4a1f5877a8e2a1467508cca7438289706dc1a27a94e13f5c1ea3869c9626e8a2e2878fd65395c1b70694e1241ce1a2418a1e28b89ba07a94e607a8fd733994e29b494e93a0c8de217a01d241c1ea3869c9653b94e63638b822908dda0df83122eb8ce6241a0ee4b58e9a3f58f1e0d388da23783b63a094ea075a05a538670733a9a3d9c0c19233ca0b79c09da682d8b259c0cb9233c9da69bfcf6237f66fb05e83a59bdcd822a3491b237891986be1ae87c66eb2fa8d019b7c9fa27696ed5cec9fa27697391dbccbe1db64a33368812928666f33a9bc199ad00278aa6e5402ccea4028bb5300cc0234061ab1ed8d2686a66537368971971c84225965ab4009e2a2ed608f367a08d91ec6461fe4eab2dd8ea98ffc6421fe6267236896d895cfc63586183026804184ac06e0a65f33363a6913abc7ea7cc83a50fae3563ab83e9786c10a773c2e60db5dc328a9c95769cb8e06483a5768c076056855e8ff851575ccb82586cd8e77f48830a78881584cda220f8a914cfc8ea284896d402e6523e341eb1f881ea386479318b948907ad33e40281ea1e48d8e2e08b1684e832a75e82b296a8f663fe9dfe58494d27bb8b9a8b694ce2f392763208a022839da253556132e08d8e96a8f663fe9dfe0309da6533a1e6582c71a51e47934cf900a07a87927db94da582a5024a1560b2c5a1061c694894cfd00a0dd81ea2c587924cf960a2c58b9a2f38a0e26ea2da7bb8b927dba13a75e80c20aca47a39f8e863a29d623a49c8e7d48e5e3be900658487ae77f9dc21fa8dce3728ab218d889a4cd56134c5970618d9d714cfc37607a8b164cf960b2b98d8e773533f07a8b161e49f6e84e9d7a0aca47a3a19d623a49f523be90065828bce2cf96120dd961a5bfa5024cf561384e9d2675e832a7dba1060468ca65759a3a1ab86f674f8459582c376582a1e628b961a1c69611582e12a0dd960a58696fe4cf87ae786561b2e4a2564209315582c9ba0308b168418a1e0a08ca65759a1618b8dce5829f2a586612b2e49dfe37d8ce65bf60df2b4836981fcb160dd9dcf7c79d6b0ac9d7950accea624525b33a9a79494cf263a2500b07a9ec21e44e330bb9c962e58b1690a9e3a312a5c60db488338c8ed107ac1ea1c78882402a0de50a8b823639eee8998b9a4948bce2b09d6a0df87ae77f925a3fb88ea26b9c8e07583bd75ad3fa9ba9249494cb823639eee26e8a0e773837e77f9d6a3fb8ffa4949c8e3cb8c8299a5dcf4fe924a5008c8218da6dd71bcd265e1542b501a502497500b1c7a0de50a888228a9eee8998b9a1e483b24d8935a93c837e4da89d2860488350aa0de1e4871e9299eee8998b9a1f5936e4d892368518b823638c8228086363458a4a35a8fba3f09c8e3d18f2e8118dd22208ab64029eaa4da8ac69b0542b1c79dce837942a7bb83762e683b281f8bce2af8ac249688ea92789ae3819c6e2d98216008839581fe2660dd8a0e81f8d8e75a924a4949fde320a66d81fd40650fa12a497542b2e6a0de7bba2667738a2a7958ac60dd87920eca4f2860942a363a6fa1e9861a9bd87ea500a07e3be66fb1bc87b268b86b269661831f89a361e681b69be8d8e860a6f650066fb9bd943d93cde562b18ac22af8a2a2e688ea92788fa3838e062d9a3da0e5542b50a89d250f5dcf1c78b9a1e4a4f2773a12e2f366eb2808c8281c5dcf2839dcd9aac1860e964f31e4a4a784b9e5581cda7681c9a6984bcac67aa60df1c79c962838a2a26e9eee84ba4a64da92364d681de18d837e83764a74da936248d81de2178636320978691fcd162a8612f7258a0e28a9dcd84ac636077a0df1eba47d773c376496dd6a9bd92593a9ccea37d41eb3a981ea1c793653a9c71e3a9508702b8215404cc86) (packedGroup 6 0x2d2a5069138fe9941cb0e0baa505a03c1b20a6680b2e2818a6afa1f1024c092011822e0366807059851da00d5ca996637f0038219629e37e62967ff1f6838a260cde626067fb2a68ab2226434b2bf8ab20d288994aacb0e4aa408b2c280899fde4b232967f31359a399fbd00637e450b1eea7ea199876a1bb86d21b5845211395ca3688d9e1428c0d9fac7ba108507b2e49d627719f2241e9dfd9f9ce7e3fb9f227f7907b0ac90798abcb0e2e7a2ae78f67e326a89b221d82159f7cc6a19086469f6dc9a00784599f5c14206567d366b84a6670637f9f4a37e14f98e19f4c54a15098c5629dad2629a37d9f3c48a1269a159f2dd3e5264ccf33385119f1c2c23f667c31e087f99efc32270f5e072829e059eecb7227c8bc19edcbaa2dca1219ecc2a20bd5f0f2809f0d9ebc122772670f27fa70d926c20a9268b422d289ae2b483d17c5c3220f75eb30de9f157a8deb20e09ea19eacd8e7df67a70da87fa02884be11667a30ca9c3e0438fdd9e7cb7a2ef679b0aca7970d3a0d19e4c6ee2fb80b59e3c2c63f6678b3d19c8e9ca6787009803208567472dda74193dc9c693d62132b7a2110abc38e0ab65c32b7a74532ec93632e432f0e0832d334ccd297061332bea131108c3f61086303294a301323cafa32360472b8a045846c9d68465d8f2ba9d8d3f5cfd6259653b2dda53a6a25ffb059908517ec7b218581da17e566307789de7fe8bc21e98f8a3849c8e3d18d16598678313086557fec9de2f09ffa3e2677f3138db59decc8a90c659f168a59e16558a715198a51cfc73e1be6777203880625c492b19d89297fecf4672381de0f083be2ac9ff99dcdc8e80a64c3286a4c138bc07638b603f80fa0299dbc60e095676b2dd8e95785cc8618c9e15865ca56865676778f883e2b19d0e79167633ea8c5292f88519d7ca06198425b05e82599d6cc82357675725c896a23a8a390abc6720ab6517100a5159d4c5ca0f0674f23a89b19d2cf5637f67472db8a699d0cdda9cfccea37f60833d19c8e2cd8b2e820673b2108a859cddd4a7458a819c9cd1635956639c989de598672b077a7297f9cd863629fe59ccc0ce80d672f0768d269cad6629c9cab226267230769f0d9c7ccea9c6c62a35b67173638dd13aac7b63aa602b0dfa0299c4c8ea282a13d9c3c0ce0955e773039c4a79d670b23781de820602b076a029494c9d24946703320a4319bec11a0db66ef1178725365cd969a466d321c8ad576eddba6fb66cb31d8d5d997c31e0b6835d98ec2c629c66371c496a9969c7b67c24bd3047863e2f4657778e8a922c29cb594cc71252d5253181925193cc8422a464c793193aa1c393dd931c7121c895d18afc53667a61e301f830586ac6261fa612f1529a193f2cfca1fa5f633209f61802ca868029e394e8c70a1c6871e4e84fb70ac8fb57fdcb1a0ba808978cdeae78e5d4719c8305743c4020fe86fd6a3e2be35a507b360a65941cc7e66814ff3113a4c518bcc8618b8d693b5d3c23844e8310083fe1da4bd32899a8d206ce8284b8819241c11a878481b7518d8e2988e8224181ea4d78e1a2e69eee28a940e2068dae4f782fe0b49eda66799963d989d21e88ffa50581b637d88ea78c481b1a0890607a8e823869eee5039e562b18a2a2e6935e41c907a75183b274394162069eaa4fd481b3208b8236389d229288127fd881a0dd8ae62908bae37692d686aa63a3fc88e23ef8dc236f8d6e2f484a23b58725743dd0e79561ab2b98d8e2e08a427589c363888a6a23688129be8965751ce82751a12f8b68e197e6c2b27c85d473a0890607a941a7708e193a0c90607a8e1a3a09d4650497222c5a10657f94e67e68ae63638b8275e9ec20ac96da7a3de8e7e29fdd81ccb16046a1397e6c70e5a85d477e69f327e68afa21f8e1a7518b168418e8207a9606575a0721c396a981cc9ea33991f647f8b162e29ec284e9d7a5b880c203f80ea0b68dda0108dfe400a65e3ca972a2268a1e21688f97e6ce1a75181ea81c8b16841832a7a995fa3399f9a1c3969d7e6dec275e9f9a5b56073751832a3a081ea7a997157f5cf267ca5d473a0890607a935e5069d464f79fd6816df8a7b65d473868e8207a89065068d8e9a4940e7188b4a2d18ce6290907641f8b8a751941623792d64fd87d6199a1461de9fc21bb5d477188b422cf8a2e2c488667519fa226a8d2e7168e0e0419dca2318c3601e8c9e4f0829a19b84c21bb4e83386890607a8e825049f6e5a88b06841870e57f4e8307a8906386a05a2c19f6e8419c9628ba5323208a1e3a0a5a5816dc9626e8a2e287940e9b294157f5d41293593dd70ccc4230f9e2d706c9d2494c85e07d9c6d241c31207a8e1a24183764949e5628a8ac62c187127f5a05a70c9fda56d817a706605b7aa96a97f5c3760c49dea7958b067bb83b25c596aa5b8a4f25ca9d13274885e07da1a9733e62e30ba6e9494c9060dd9dea2418e1a0c481ea1c48722494972247f96aa581a05a3a79cce105863e74486661e1a42e)))) (q (q (q (packedGroup 6 0xa3ec522a3c81caa3b68f71b1a221a3ce8f2151853a67968f367e852a68668ef61f989214b9879a3ade1a0104fcb0dd8b7a3f268e73ea8a8da38cf627c85ae70bba65958acb7a0de81866b98bc1208cc2a208962a10362d3021a2d135ecd7a19f68df682a8db1fd9a2d9fedd7e2d8a0c1396e01a2b543c3280a1660768e523969c8e7d4a7fa0f068d719181160a1623f2e4a23d29bc2c629b68d3363a02d817c7da379a05e0f65f8f7e38dfd249ce8a3a48f364018dfe37d8b2e249663b2e1a6397ffcf662cd9ffda33c2f202268cb0ac8089a31c01e0705667204966582fdc8e82f60d32e68a0e259439f2e182c60e7434b83482b20d48dca0d268c30ac95197f8e7ce2f04b3b3768a423638b3a4009fe1a2fe70a39f68bb13c99e9a2dcd827df68b30c38361a2bdd62849615b1eca1597e7df9ea1d68a70639891a28cb5e2d28a2620c81b22595cc3313876a1ae9cc17b9c3227b9689710083fa1bb688f0e28de61f68775a22cc2e33f68872e7882a25867bf19987ba798876a1b5a73f72a87f97e4cc867e466eb08b83519b0ca362a08a396dfc6866df655732092a18f9c4020ff87798bcca5a19f5db70ac9db571bc32a1be836a0d880a28f95b5f0789c6d05ac16a0865b576d59b5e34d9b593b5de463b55d0b0c99d0988be22e66b5a9f14e9a9d88ccbd69ba622f679853261f5f8b95f9e116fccd8e40e5bbf22980a621e5bab3638d9255b4d132538d116b4cb168415ab36ac9bf26e98d366ea5ab36eb9bb63539bbd6a8daa288ca22e6bf5aa36ac9ad214b9aa17c4c20a8e15bdf3639fde6a5df8a9a95347048a7bd4cac3860f45317125847e6a5410f1339e6903dc0f604392ff0109cf695552e32e19f114b1c9e29e252a7269821d4a1cc221529bdd497cb9a9b0503f2e4a73d40ed25e4bfa88a49792fe4a1a2f24ca903a385934540ecb928bc932a4c587be4a9837636487ba40f903a2bc8bbe3e39d627719d5e0e98df619c817a3368cea1c392e24b1878218e85aa10685a273284fe010525f8bc932a4c587ba1999d5e4c5a2f24ca877e1ee866640f925ea2186d6108a8a1a21e88681bcbd681b68874c586668bc932a1ee86f20cf877e1da9e6295f988a0e4845a1fe863a14553371ed8b92376837a8fc8e9a7588ee6771a1f21cd853a37f5317a2393162dd93364b8a66a9d053378bc932aa25878a4cd925ea21863aa28c7224b16887a28a2f21fe93294cde8864a9a2f24caa8a22dda8964c5903e40e9fc60c88b620f7a8122c68e124cd8d1627e8bb63208f8e3e59dc63f1a74635a92e217f878a1fe68872bc93160dfa8a649787b64a1a8866a292e23e2a8ab3b8a875a29e89a4c568a38bc87ca4ca689f1ed873194dcaee279a5368bacf568ba689b0df8ea986cc2c286c68974c592fe894a88da24cd921eda60da23d3468bc8e164ca688b1c4925da21d316a21837a2e4a2f24ca832a1f29d5e1be865e3859c0a98393463ba8dca78a9b8a2ed8c624cd8b1a9e968874c5a2f24ca878a4a192fe2e4837a364a60e197a435a20c37a9436877376a50d702cdda70262f38bc8fa23c1871e1c2925e4bf9ec2a1b93158bce882a1da2f24d16883a1d93462de9285a1fc7b20dd81f1a1de87607a92a5817e05e3846877264a87d7b9cb16a1d9f15264cb160ce87de75f9e927c59d4e2d58bce2b589927b9687f1c7925da1ec0ba1166877a0483d5a1cc4ee167686f1869f5d983cdda983686b0c980f670f6867764a009972cb96764a5c9a18c42e33e859e06ac1aa06e80419edc9c28baa7b63e2685f3a08de61dd9cca73d5bb31ff9bb141cd07268b60f795a8a9278e895a2c2a0f5a16d95a1a99a451cbda2e1cb99e9192c52219268570ca8b1a7ec44fb32b84f972fcc3a72f415706f81560f4685308d987d35cc01e00381250fccd720fc4c1b3068411a13c33a3848b620f8684b2c69d0601080f62316847339861a93f68430cea0c21be8d2e737670b3d19c8e0dda709926ca1e926683f0468b1a2e7882a7528a267fd88c60b79d06069a05123dc8f626d683b008802e08668379649d2da0ccce654b5eb33669eb1136c3f60fe84d910fdcda10f8c3a233631f0dd8af22dea31d6afcaf22de9abe849682f2bca039908c376908682b1e0a5b59f4e7ba9f3e3360945d6f75ba6598e9e7ce9f44003305888e000a3a620768277099f213f9caf23208bb63f98dd1a07d00278aa175a04c36a0d8809a019a3919a8c06a30e843d809ca5e29483057a3ddf20e087be0c887c60e183de1be80ae0fea812a068042a0780660da8b162b682b27a387be77c83221f183860e083de1be80ae0fea812a068042a0780660da8ada02080720aca7a22d88b5e2d2a822a0aa0265ada8265a26027279a2ea8098f8e9a89695a0ad6c25a3a827376a249a08c96625c9e4a3845e8f5a694c65b48b8688d9e8da07ddf20e183820c887c60f787be1be80ae0fea81a010836e1bc810a19f8bee737681b301a81719f86f1a04c3221f183de77c86fa02b83fa) (packedGroup 6 0x43a88de2df8b3a0dc9d7e47b522b72b89867d990f643f913a48a5f6772b8476261909a0068bfe00d8be27d9903a48c86362789756070921d5d5cb12201801a203880a00d8b9a288896623088c625881be91a84d61649b41070cb920de89020628ce648581c233f97557d9ce1a201a42a9189ed70ac8d8276ce8e27f75caf11d898672b9db22de8f7e3e39d6278982b23e88f067719ed67d790397b5c8062c28a8e3609fdd76ccaf243d901a9d78f8e771a4962dd9dfe3608a8243a5caf4268b6e2768bc23e39dc6586566f3c19f5d470c71e4294f9b3e68f7d11dce1a97e89864268806006803e470966e298a42a91882f61b386ca1a0922a1c7837a20184766b39b9a5f18b920178c2a1c692168a6882559be5fa3018be2369871e11d90a23639a8148ac71e41252173768baa237966d414d22a41452032e48dda201880e7f78dfe3638cda72b923144bcb9e91349df295880a485498776c92022bc909a94d9036277898644ba1162ee8fa23999ed67d9907d7b5e53640d898644b909a76c92022bc89de8458bba3e49f527b591e2a64ca56202a98b2c69ef194de536a34cbfe2fc8d329fe519b36391fd261d19a40d898641f9ad238662cb0b19bdd261c9864268bfe2fca2ca21fa5fa34ca84f3499a7d9dbe42a889a461744c37e74462cb4669036478a2ca94dc81a44462cb0ce919a40da45a480880a273a7aa47f4987466903642688062ff880a2fc8c7632091e2916811e48088ce23289da2c28a2647f91ea2dba1762378f8a3d18d323eb898644481d6815c7dea13519b4669db3470907e4378dda201837a2e49dea47fa42a91882b23609db27c851c3295880a4705f7337e9dc67dc519b815907e42689e208a8bfe295880a00d8bf200a9ef22c6821a34c9199815d20242689e24378b7a08aa055845cb7a437605700d802a0868fae44487de0ce83dd7d9c0ca078a76d48ac0ce0329131466cd264665227845954547bc37e0de90a9466ca3a81550ef78a8e8e7d99bee43f509b466909a43b871e47b519b2028a56466922a470cb167bc519b295880a46691c27bc8b0e9ea9225466d0ee47b9ec21c29199865cb0e2a15db70e2a195485cb0e7bc50ef43b920b8b28aa145ccaf2a34513b2e5a44d43bce1648aa98a42690ee2de9db646691c22018dda9b99f7e9ea8f8e36092267589dc67c8a1f237f82b205e8cda2a38a922c28b9e48292161c8a53644e9172a63c78a96c698b385922a76d919a47088069ea9f7e4898d827c1cb0e7c15db74708c062f8868276d922636a8806918a25248a5db72b991c22e08dda76d90ee0b4a24a1c4922a7ad90999a8c4d29a862bf8af99b5a61c7b69e369831918459a5fcb522b5697b06c81060a658ef06298ed9c3e7ce2ee63378cda70d9f2c3129f269771e08d09a5cdcd278d681f01f86c210c4817217881670a613777482c284d6717959a37958acb76a07a161239ca0658a48632178862239637f2b88c829c55f1b0c1800a8df511b0bb91197bddf1a7bd696f656834e604696b1c29491a59ce9ea58c71e4d4483323488ca20c9d05a57c6526ce52937ee838a2a88de64a4695b8e1a3b69fe6953320a0a17d7c6167d760c719d86f181cccda8315f27a54a7b9709c18a9ee9c260e65f070bb8a8d7a1c2b28449f2575dc77e1f09f0538fc1da80e49bf21789be1868d269878e3e7a1565f3858e9d4a4dc9e8199d761de51673859166a56a072459a95a7bba962a59a95e4a49d521e6965da57deeea58a9660729eee3429daaa57879a3399a3da59ce9e55392de754879a18d8652681696307a8e9d8c3e30e68a695f775944d893cb1684e566f893a49559acfee925516b0ac9bdd459ce163a7949e459916aa5681ea5529d52590966e4018f06a57966a8b692da18d87ea1e99ee5a57e95a3858e9e07a954a754879a240965d59bcb927f78e969258d82363962e59a966e2e692a9a56e95aa5793c5a56ce163a7a95e7bb93ca3428ce6a58a95a7a49c61a58d3524f281ca7a29241a57ce161c78e9da56c1ea4de67bf1dfa7bda2fc376a2f9519a53c312076a94e0f1695736b9a81839c9d683960eb83a963d8b3e2ce88867cb2bf80ce83961a32e19e7d738dce29f25d570dd8fd1279e1a24b789e64b643bb0dda12675583b9a54dc267cd5c077018779677d9de12699a539cce720d468172fba81582bc06682b694f7249f0da52c7ca1be6947002800e0a682862658225a50cae229c693f4c59841a4eca9a2ee69370aca6f99f1c7b62e4a7c57b8c612685439700d803e0e5a1956fadee2607483b2c29e2e78e883a6fa678f2e1a78da4cccb278443cf0f38162a4be7e2087692b3729a15a49c3060bd8b0e78b692304aa91f00781bda46c27e194690fa4398818afe2be68f447b01a8479a45c74e74e691367a853266d418fa44818e0649235a44d2560619365a43da3e14e99e966acd9249c587b66a987a149987566ac53e14a99a9a42c52a67a68fba3ea9071488d09a40c52207268ff21f8129)) (q (packedGroup 6 0x631853a6bf589b626853e151852a6a9589b62698aa14998bd626c52e1509899858c5221945b7f1a89b7d0f3c9aa0f3899d10bc42e169614b00a80360855dfb77ea029267caca2678b6584dcb4e26a59736b599721a899951d7c02200b82151d6c75e1d661170a982f9198c6622dda74961ed87a88b610f2f68bd62d688ea34c8e11842c5821944e373638e35426c62a426404b186861e40d4003012800127cc9f2a025c131879c115d5c05e5d5510b2b79109840ca26a5e4823017882182ec32a1be4a6f2ba8a6d81ccb06972482730a882573ac56273a602f32c9e357e7caea98e4ff30cf8ff17ddc57690f476f15a876d23fc58e8cf417305c88fd7d9df7604e5e7f201a7651ffcafa9cc40071ff800579bc9e29cb54bf1f594bd72bcbaa9855c23271a4fd704c1e293e5aeb021a7616acc1e299348a30bb88a16a6c3929475a932e0a1614e8d3a29314ff303e8ff11b0c6c201f82f5209c05e20952272de9225697c37e80a98fb1ed9f9d61dc9f29f44f372e38f362cc8b2e9bf9f353cdcb8e062892282e8f362cd8ffe37f58470dda6a95e7c41a13a5797018a1495e4cdea840575730aa27610342ab1ac874e0aa9ca159ae9163305347150854661d525b12299a548acb9e9ce52134849c1212984a2611521311c848211f9855483d20e11984721209ab5483d20e122849a6ba520f6a484a66a6520b2d98ace0f543370ff800e00d81660cd52079239205351e3724828d3e3519a79482da1a34d9a15481c3da0e1850d480cb7a90851ef28aa4a93fdc30601083263fd413b4828139469c77e2ff8c0600d8bf22f887ba798a1de199a44e1da8da68d19197199a42e14551872dea135430c2b61124a372ff8be228d509b061825104ec13a42690c24658e1643391da2768af22dd8bba3e39dc63e291a640b918607da081461d1da56f903e461915a470c78a46cc64295851a72768af22dd8bba3e28f46723a72d465c13a43081ea46c51472748989430e8d243046cf78b86ce2a1513f1ad86ba2a4513798291330bd8a91445c806006803e0bda60a2a3510b0b1a02d430c13a482910928de45e44d8a35414d05240850b30dd83bd425ccea686501338591e9327ddfa8ee4abb3229f2928dc8062038a2a2e68965146de6e3e341c30c48376863413b04e909a0068c0600f80362f8802a14681c22768a36277a44612a8da62c68d8e97ea36a6a04a374128af22dd8bba3e39dc69d090ba9da90c211d872242c44771e2863a95843472de9e7d070c51a2de909a04e8af22768bba3e39dc67588bf22f881c2376a7429da9fde3638dfe45d91a6336878a87c817a96c8c9e4048475070d09a146813a0708b7a2bc89da2ee8f8e7718bb22ff8bf22f88aba33fa7429daa49645b9196425878a0d1864218e8d3228d8c9e6ac501718e87f92aec9da2e78b7a2bc8bba3e39dc60de8dda9d08aba4708dfe417901633681b69dd41c3295880aa6281c111de7aa44f41c3426813a14689da44581c211d912e2eca5fa28e9a6a320a7aa4834477910a5fa371847668e4dc7191a561070d09a1468dc61468b7a4268af22768bba3e39d6207051171468b7a426813a2bc89da2ee8f8e75891160708dc72de8af22768bba3e3880647b8dc5445d12e2de8af22768bba3e39dc69d09fde44c878a91b4dc79ea921d070cb0e2de837a0e882b20704abb7748aba3e3451b1468e1604e451b4268d2643f8b92376851a0de909a2ea8dc648c912e48889c69859669371d0fe2e4851a0de909a2908ae63639bde4859fde0ac92223fb90023ff9c8e3d18f2a3f18dc68d0a33a484a10a7ca50433639231371e44241089e29ca9f924459346451451b426851a42990fe201880e376a2ca48c8b9e37192024008e8e87c9f2205e82b28a78965480d0fe2e48dda37e9202360a6c1371c8062038bfe2f88dc6258896644dc1b63404dc72e489ba289a5fa8d0921237181b6253925a45f4dc7217880620389723368dfe3fb8ffe3d18fc67084abb2e488062039d6277183a681c8dfd146d0fe0de8bfe2f892222e38cfe339979648543472de8f8e75895b27718f8a2bc872a2ea88062ff80364658dda7dfa7aa87c9f223608dfe487817a0ac8a8e3368b0a481885e1c8913648a851a45b854614e979e37183462ae522b1e29a5d47bddc67588b7a0de8dda87ca7b637f89125e451c32de8af22ee8f8e7719d62201880e376a80a87c909637f817a2e7a10d44ce7aa45d50ef63d90ab63e85d664449871f39fc511dcc823219131070c806a2d8a8d04ec4762618a5620281c23e6813aa62904904ec01a00f909a26184760708f9a00d802a2768af220286623e28f8e7239dc604e90aa0ce89ce12a8b6e5864b3b3c1a86d070c98611d81c29168b3a48c89de4704b3b2ce8b1a42990ee3c0a86d2cec71e91190a5070c476261909a72b922a07090422c4a4461c79015070c1c21c7a99242941c32c48b3a18d89e25d5871e0068bfe00d8be2070a4464254b3b43f901a27886362ea9756) (packedGroup 6 0x689a52a169851e3c291921a45a27691a85a974868e689469796c8dde379817a15da63a3608696974997198ed9966b5a6170de8b929b39fdd97cd972974a20d96ce4fe1cc87e66659ad696c8de63788512a2e9ad596ce5b294d953e86ca5cb385955596cd37a94dc7b668b401300487e618e8de27848de61448dde94aa2be117a52a36b8daa2988c32312a57a12f981268e99b668c888e2085c172c1a2a5004cde637887e618e851219187326b58dde95e84be12c872e705a5d200b801265c81be6209812656a912947c34e4ee64ff1f99ad63778de23798b621f387f689e83da19fa4fd863e18e32964ffa01872f1cb9a2544dc03e006880644d64fb05ea871917cd9a3f460ab002a0a9910e07a0de9dea1ed9f0a5b4607b4fca7aa4fb4eeb28489a91ccd9966b587e61cc8eea9108e162d889863758b0e2b68ac60de8b921f286f21979dbea2495a93badad689487336659ad61f98e0a91787321ed8b463858b62261837a2bc8eea81e9f7e3609e2e8ba956620a956227e99318bac9ee8baa49581ee7aa55b4eeb2e48b1a2c395626eaa0791ccc37a375832a91086f22b6865e1cc8eea78aa79d917c7e63858b6226195726b587b61f98e1638299966b5837a2e4832a91086f22c3865e88da60d90be742a2a8fed81ee5aa7f7593337595728ee8f763e399326ea5f6b2b7939d740c4521be5b930c28345507c2d20b09419464c00e81e47e737987966659ad60de8b921f98dde3788b522d18e0a5079b92464918e7409b8e2c399320aca5d23e383a27da8e924019fde9258d825a8a5ce0caa42d740e4ce36b9a456e4ce0a2e48dde2d88b467f18d923a5a4864008e8e7c882b26e38dae56687b66e4541f6659ad60de8b921f98dd69179d02507a1ce0e85d0391799966b587e63778b462e48e9692190023a395b27c8941a0ac9d01917ce0a6659ad60de8b921f98dde3788de62d48b464f791924639dea5aa8e1a2c19d020aca5d20e88e924019fde9258d825a8a2a6973833290bcc0e8cddd3e1bf541f0b095be50761cf3a490063a55f6b9b996ad6b5d9962e487e63778de63758b466b596863648dfa4008e8e3db9eda5b89f6a58695757dad6862e487120dda1ce4fd5ad76658b923798dd66b58e165a68af27daa79e3e39dc68cda62a5a5633737987ca3778b466e3a5d27575f6b3799ad67da961a5565f6b3799ad66658e165a693da7748f8e70d95b65a58f8a7238dde2d68b460dd83127daa82e1e981d6381a42e747a5d256ba33590bc312a0b81d67748f8a7238de62d68ac28cdc9b6070969182fe0be39f5ad76658b923778de62d88dd62d19a926b58986385958a364837637e90023a38f6e7b6970a873deae6e35ad76a48de61c48e165025a9337595bd665cde66a494b2665a3364d69ad65378dde37587ca757a5d287394ce92f870e51e61cf3648b762eda1ce3e35a938cd9a926b5a42d6d5c9fa58a5a9366587ca6d59ad63778de62d6832a9108e061bc8ac22b68b1a2c3a5d20db80c2917951653f9a923fea04626e89d226a9511917cb76917a4c72ee8f8e771a769917c9ba27e89da26a94f56d5e3364d59b56917a1e652e645f6b594c62dd8bb63e28ee26658b628cd935626194520df8dd61f29d5e197a89d6d5cb62665a3364d5898651487b66d594ba2c6a4433778de61f2832a757a5d20d85b5751d86123219ad653199968cd93562dd887e27e8bb690c8ca63e58cda33a8fc65248d6a34587ca6d587f68bc643f77ea6e590bd35689493716b5ce16665c7e66658e0a8cd9d5e4d7599738287e652d8de6532a3364d787963778b469749b8e6658dae90b832a2c5870e51f83666b584b61be642f89494f18cdc7e68cd871252d8e1653142cb0b294ed8cdcde61c494b2586a89a51462f33778de60ca9d5e1fe9c16974863a1908022004836297c836d856cc3630c9e2d7d6c61e648599736b879693399953e0e3363e05e27004812d3e0cb7a3e05e0b7828dfd1f9c7e6586cb6275f47e71c287e27d6a2f258694520df87e63bd9c8e206a15a49c47e737987e21e587e5586e2f22e49f5a1c28dd690b9d623b99dc6702961a37ea43e0d09e2687c88830a7804e22083f190fc1ea1c7937d90bdf5a37987e21e58efa1f9c7e61fa62f3379870a8bc5f5b379870a7d662f307a95597d6c7b21ea9559740cb067475b8f2c39d1d64ccb923758b467589dc60e89f5a37e47e73788de61f98e063829b8e16e85ca64c4fd73f58d0964cd932a019b095fdca5e8bc57eb3399d0292557e75f98d3e35597e95f9d7f635297e5908cace1bc456b15a8f79813c8ae813637315197cd5f7d76e5fe8a665f757d334f97d13b4dcea5df4a570ff8a5a2958cbe3118c0d393ce4e3b4633f3168c3a303633b12da3e171cca5a2949c71328c87e328629b21f8ca588bca522b28abe23388d2250a0f9878ca52297a1e1309ceb63c48c25863cc36231618336396356d2ccb234c5aff01ca0256a9c0622958a5e054a18162fd76a0d3974562adb4a))) (q (q (packedGroup 6 0xbb836d115c63a05c87f238581261158c3e2078da6a2586ee38486fa94986be2d18ac62b49d4a2a18ca62018c71115cc3e2078da6156858605c878a190863a7db840e0fe8c3e2078da636085fe9fe8e122a8a5262d68b62378a3462fc845631b872605d81d608786921d9883e1cb86bea5b483f7df93b51d9d5f64e995e63e094791c9c3fa4219ad626d8a3a587981a623822e64241271fc8172190863a1c9812630f881e36987660fea3e20289f6e2fca59204d8d726b547671fc8726156864218e876682e8d729fea5ed1d9c76620f99da17c98f520fc76617b90ed207cdde38441271c9857a1fc81721e2864218e81251d9d9fe67885d264441271b88e122d481260d5e0ba0ca835674fa3e11c9c57a1fc81721e2864218ea3d282e8cb238187f204d8d72049a52630f8726707a84297b472704e8d322fb8bf621a8da66b5809e273412735c81361b886d60a980661009d06049809e273a34d17ada4e3729a59173ca0660f440f190863a48f863a190840e38592c9103c64218e926a2bd864218e902240781722de840e4af89da27e92c24ae9c1e0758bbe3e28f8e7239c36810928e084820e6b595b640e440f2de8af6190863a408901e05c8bba3e29c8e103928e3eb81c289792b24b087a61999e629e480b62a88bd64f0440f2bd8b7a2ee8f8e7719d62190863a408901e05c878a77592b27c89fde0ac8d821b8834e10a8fde60441731fc863a32781721039dd6547440f18e817219092ae17f9476076912644887e22e48e165778a067f8a82e060817e0c4831a0c58c563b6872505ccc9e7758c9e1fd863a8bc8daa3a2928605c8a7a36b417318e87f6327a2f236a883e3a2928633182a60ac9a2e360864214885ce156855613f87661d8988205c9086103990217a928e062944917ac1da49a818a38592ca4af9abd103c81e52141734a182b210397766698b6605c85e617a98f226899c9103da3268f840e2448eb6521952e5d58f120dd9d863cf45cf18e87f668b99ea1779a4217399d68ed85da640528766d869e6564e8b18e87f67308daba169e5a0a98552736807e8a8a92520fcc9e1fd863a20f9e5a15d857a1549cda73fa2a2833877520fcc9e8bc87f635d92861d8a52a9b087f64a18b4a18ea2f235d8c9e0e48b5e2d583723a0864205e858606e8e162a8a60a36ba15236aa58634c9cf6716883e21d89622b589ba2c38e8a1c4934d3a2cb920e98e8a7588e5e3e38bc24b2a26a54e5cff2d78b4a15da651730c55273052878bc8d769b38dae36a8a522e7a10e2d9481f66d988268f869e4a18052308995a3ad9cfe3c49a3220788262b8a4719b3cde632766c38ad85a58bcc7f6327876a154a20e18ea15202d86ed4afca0627b92bd327c63a1908c9e4aba2f25739ab65478e165778a060ef62f357387b66ad951d327c63a190a8da1fd8c9e4ac9ab65488e1607695f6364a6e62818fa2399a16603087124e9a0ba757a2f20db8e12745a3b66454c9f6ad8e161eda25254e43bf076837e32783bd737c37a9835ab789e833a0f7a43aa059cdd128c4961289ab57bdc6661b58c461da84221589ef5993c2d229c663b01c9d4273da4fd7eacb1a7ea65b31fea7a61918b0e329a9557c6e83a7c6650f27d8ce644d5f5723a9f558c5e3160db4e533948e5e7238f96a4e83b593fcde61de5abb6269aba6c08532632645f2e489f60628ce644d9f35910cc822808d698e5cd3a3529a19873c2fe84586d5805c51685085120e48b657e3e8f2a3b5e5f1449a9a145561f281960e275961d6b5d5ca7525a932e4a015689e462797a659307cc1e015881d666c1660865997684981a090988d64cc99628c5907311857a11e893e15e8e6e3ea84ce234561b349936956ccb9e51c51372cc8b367e389211f9c37a42046932c28866377a71228293c299086911cccda278e46932d68b468e540131f9801216ec7caa254013641873200482fe16e87e66b599961a4a7c61f28e1651187b636b99991a4c7321f98b621a48e1675f93991a4c7e6385999616e80126b5837a2d8a45e75f95a9004c7321f9961a56c99060048e164e6401364195b216e80121cc87e66659ad60de8b923778de63758b461f291361a487b63648e963fba60e7238ee2197a02a94387361c392624f584ee4ed9cca95e86f21148ac60cc9e466cc9c32107859d641da9216e55b36659ad616e8b9287395b13c2d3f28b296d116ed61a16e48b70ac92f227ea79516ece0a00487326b58de237988b64df8e0616e4e4f0658e4e0fc48b738280121f999966b5837a2e48de23798dd62d18e0638585ba55c8b028b2a2ea3dda6e655b95663608f8e3e48a827589f5255883a21a5c9fa9e645bb1ed85ba682469338587e516eda5616e85ca67ba80664140131f987f6382a5b2004855a3819a2e69085de67a40131f9801293f87326659ad60de8dde2d186923818e1668f9a421a59a463729a3a3298d3a68d88b622a993278ba4411a5cdaa30c8d3668e469396c86961cc8dde3788de6) (packedGroup 6 0x3e6d52a50d8f9a1c496c13e6d5325c88f9a5bf87c226895325c8845e3e696fe1df87c21fe817275d552b3e696fe54a9ec25b0552b54c97223e696fe54a973e9b98f8e77186823648dae3a996761e09a45486c37e1eda27e5964f9b54a973e3e695a69b98f8a723921a5969435541ccda92286d9486cf9a569952a5cfa6e63e28f8e7719d623b8834254187b61a64f9b54a973e77596fe48697223e69505487c7aa1a6521b54a973e2dd9dd65bf921e486950658796c23a5a1b2400943678aa7a22ed9735587c33aa5287ce77596fe5418dda54a973e2dda6e63e39d62771a1f29d08dfe05e9676336a98e173552b385952957bc62a06198c954ad52a5c855eb0469fa954cd50654a973e3df8fa23c1871e50d832aa1b870a5bf9eaa5b0552b54a871e50d552b54a81ea569552b486921e3f7c7de7b948832c5a13a3f780667ad469b0de9c0a2e49fde7c8a1f21a68881521ca02076a722507dc9281053af6078496670534716a934616544a3128985612298354d1dc3296652cb8fe98a54b0c78a8de52bf72d86cd4aeddd66ad4aff2e58b06855a15a6894abb2bf80d62ae528f2c1a58270c9a2548fcd2692d435f2c583220d7499f2e6947105ac0b22b28b662678169452cd9286042cb50782ca4d751278a188ea073468f1a391261509b7d1a3c6861a398ad449d8a26ab85466b041cf002801e073512314a9b1143bd9b6421d9ea1499a053ebc15a3eb5053204a511408e20610e403b2c79ce1005c01600e82fa945501f62a901e408852a63850236c5901f151852e62e4faf01881cd35fcc0a010867a35f4f832fba4dd3cfc02200283053c4c07e14d4ebba259f1204e88d53adc432a079eb9373ccea3a28dce6864e8b33a99f9373c5266714dab36a9346671853e6244dab66ba12e61f4157018979605545376268535331c16e0f44c9f8b39e2d14ddaba14d854a6a74537627853662d4c4f150a39e6634c2315086866334827209869e1a19981209e3a265b4823003a30517ac15a74c44a73139ff1124c4ba79a446301a8431102c09e71743e71fd9a19049c7c2331812669483e666e9a2e1e0877e1fd9a0a1029a5aa3da22695b806a657836e68a8c9e605440b3608d9286085ea34fa2ba30e9a562a09c850f9c7c21249a4e0499a5230883e6118845e3319a2e1e0877e385a8de1299a5a1a8a182102914a58e8a623ad8eba3738d869b98d563378ce68ae8f123e48e3a2a088267d49fae58b44a71019fce8548dae6fe8d76298887e8c38822692882a8ae44931f081266948d52a37448f05c87f9118ccc61f084a666e8e8a68284620d6878268b446311884921238da93a2c7c212999ba3318e8a05c83593a2c49a119849636ada4e676a3de60544a71f0a8da33187c268287fa1e0877e0d69e6a1299a4d049c7c236a878204999ba15e87f9049cdaa1f087823a29a4e04987f93b6c7c23eca145049c12674884666764e8b1f08daa1e087fa126812536acaa280ba9321f085e935ccc463408cb22a84cc71f08cea6948cc673a8cc61f08cea69485225e399ee35c988614aa8dd35cc7c2379807623fa20a1dfa47a8a8a15d331c7c266e8cc667b8526a374cc71f099ba33a9a52880988614fa8dd327c68a947440f318a3e21034c731f2a0b9315c72205c4bf71ed83bd2dbd9de12084666704a7b281a17a6f849cf281a7ce6f847670ca9ddd10bcb9a9ae440f0ca9c3e329417318e87f220f81710d5ca821af9d4905cc7f217f863a19081721e28e160498356103842e3848b46268876654e9376548a6e63e38f927589f525129f7e7c887e61c986960ac952e75295291d9c3561038e161fc81721e2863a1d9a53657d47670768af29d78f8a723a02a4e9a04251e442f268a89602d866e27386fa0cf8766087a14a8ef82164f0815210b49cf8ed87673459902076953254ea6e62818f9660f8fc6a0c9c1e1d940b702d86ed268de622a8866602dcc6a02d483f0ce85ce1be435705c9f6e11581721e2863a7b083551d9dc667b4435738587f282e832a17387662c69c3e75ea3d20d5881f2d48e111d9c76657c947a57d95225798b6e3638a060768fe62ada31d1d9e5361c9d53a9ea9535173e7fa8ed83dd115ce1605c864218e92ca115903a9ea9ec24ac44577db8171049ce161fc81721e2864218e85fe336857a11586e20ac81260bb85ce4b2917240e45cf0bb82b21c985ce7b095f5173e6e645c8f9657c8fc68518a069c9412705c878a15e84561b881263368e161fc864218e85fe10385ce1c9c7260ac8dda5238b929bf9f211cbcd169fe47273768b769b98f8e3e59dc63f18df23728a0635b45cf0ac8cda1c9a7be17395f64e98d163498a066f8917257b8f8e57ca7122c2a83657a947a5999e651c9cca61c99826372981d1c9ccda1c990520339ef657947274ed93ae2dda701115c1261568cda38587f205c878a18e85fe36084563458726103872e1af876619985cd1d9e96e20f472f1da872e173c5ce57d47270db86be7574693)) (q (packedGroup 6 0x50dcc824fbc85e4ecc61e6d7448f123832a1f2a94a1fe817218e8c861039a39123ce161f28902037848e51151c713ba5513aaccdaa63448f1c8848d094c7ca35e86f1037cf9a037872699e8b76471903a094890653e89fa8e38f8e771a7429da94aa47094c1094c25251a837e3aa936d471c25290f9469094d0f243d82528b99d7e8e19f12a2881d6543973a53e8d26217a1d68e342530ce87ca43c90f640e82524db9fc682ea7fa7a485ce89e83de7538b5e732a31612a821a0a5a2f617dc0822658965094ca060ce8b761f290f243d872a6f88f8a3e38fa23e58eca7718e663f1a74252aa76a530878aa5286f2111866a19b8722522863a7328416187825254393b253e91c66ce42531878a0634981e260f825217d8cda93e53b3707a7124f0a3bea1851c71878c827c385f235a47271c9a6791a6cef61a68ef945dcb7a87b4fcb2d18b5a2594a7b6ba86e2312a4151c9ca7a037837a2de872a1c983221f3898689e9d4e0f78b56757a94a9fea89617384528799cd67bc8ada3f2903a2ef8f8e758909a4ec91764719f214ece89618e87fa1e283a2a0691c70aca3153f2c3220f78eba8bf9e1a74e47270378b7a3f2903a1c98f7e3e28f8e7239d62426a02a55447273f2903a0378a7a1f29d5e197837a2de8bb23df8f8a3e38f967238ee27589dc63f183a605e8dda8949c0a37f873a33691c6a638a061ed85de7e48725471e02a55b4fcb0378a7a1f29d5e197837a2de93b24718f7e3e28f8e3b89d6277183a63768fca37f51c755491c63df53b329e80de1f2832aa52837a2de86421fe878a0048e1231a8f7e3e39d620e882b284491cf8f8836d471cf8a3b887b670251a38448ca5467ddfa3df50a392286dd426c37a9aa4fcb14e873929ee67a0378f9a1f2837a2de8bb23f2a1b27748f8a3e39c8e3b89d62771965a426833aa5286f21978dda7c89c0a1ce85b2176803a40e834e29e403b1f2833a7439f1204e8039427ca061879d19426d56e376a1f237fa74205e8cda554a98e1c895353f2cbb288687ca0de909e4288dda89493ee3f2833aa5286f200e865e40ea6e62398a063e28f8e3e593d21988ee27588fc63369c0a1cea1f2177817a7e4a98e4ec4fcb4e58e6b3df8e431ed8e1f3e28f8e1a6cee2758844b7718699037d09a03794da11294ee1c29ec2530444b1ef87ba51a8af2112903a1878a06076a75e3e28fa23e58eca3998fc689a8aa282e817a34584469098d667e485f652a8cda52284ee1e0863a168444b1ee832a24194fa27e8c827b0a38e5308f8e3649dc61c38ea652294aaa5284521e0a5b1037c44a4268bb23e680de38642d71f79cca0c883e27118b5604282e67ba9ef10a5c322753a8e9037c0de56191d24728b7a2bc82962ee8f8a3e58f463f1a7a25bc8c829fe9722345a0a240e429728189fa276903a5bc9e7a5c140df0378fca5b840df47391c62de83420ca87ca757a94a9b98f8a3e88f46399829640e81da1878a06a0b9fe20958ab60c5831a060817e3878e4239a80de0b59abd037cd921c38fe6037429747491ca24196f232089fa36e97062849a6a10384c6130a1120a5829a0a981b207f4dbb07d8db9452c70a55b4ec37759599112c44a99e445732c859d112d09a1129ec21ef8b7a55b845640ea6e656f8f8e2cd9d629aa955213ec78250d44571ef9baa55b87ba2de822a24195a22ed8f8e7718ea61c39552115a7c1112c7ba1d983762de8dae58d903a11294361e087f63df8f8e75883a6061914a1879a21112c7ba2de91a24678f7e2a8a0ba0768a061878f8a3458446a0b9fe260f8eca0c5831a060818605f85f61128ec213e56371ee89065b096b63df8aa232089fa3e58d163f18d6a17f86061fe878258d56c336b87ba50d9d5e04987f61d28d9268885b2680543736b87ba796a85a757807e751509b42694da50d936e1c794ed50dc7ba4db8aa250d96771c494c1426d67642696c25cdc71e5b857231f7833a47491ca75fa7fa0f788d634581d6082a8a25c196f29b7a0015b0ddd642696761c78af6566831280e881a0769039426d6762ec8f9a5b091ca47497220ce9736a52803a40e9dd23e88e661878a068e181d629e89ce42680ca05e964e57c878a18e9c6900ec33a8b99f1275fa8a22d580395cdd6c254c57235b096763e695867748f963f18f8a72383122bda03a0759f0a07085f217097067079f625bc56ff3e3a79d5b0ddd65b056cb18785f55b0c7ba5b0877e54ad52a75d56c359d96c23e650c30af90c15b0ddd23e29c8e1c4956e81081d67c28f963f18aa234581c217096ca7079f625ad56775019676775941a07a93953f2c7b21868fc959dd40624a9dd6501492b1ee8b7a2ec93960dd8de62a8a21a9e78f8e7589dc624a93ee50dc6661df943675d492b1ee90a24278d920e98ea637d870e05e93d233693b21e0863a16885aa7328cca13f841a1079cf624a8771069c1a67ce5667338a1bd587e6aa2cd903d569c94216a553350187125a5552b2a8866650de56218e80b5) (packedGroup 6 0x4a4a38a06e82fe36b96aa93382ca6674253005941a0949039084c81a3b040c7986a0a6070403b00580c6005803a084a4960a7cb3a40142130de97329258fee4009c8e3d18e8e7cd903a084959a0ce87de92683de5ad9729084d65a506403b005803a031d736501403b00e80163e6829e031903a2e48dda0de86360848b9a13e87de16084c60ad8baa2789f5e1ea8efa3ab9b865f69b5205e8e22842a265131c6362e48dda0de9f5e1ea8efa3ab9dc605e84f50adc71e50f42131c79445031d03a2e48dda005837a50691f247e97325668b9a0ce87de5548e9e160861e06e82122c4857e7e88ad65ca885a1318d260788c7a31f898a3d28f5a7589dc63999f220e99fde37f82560ad82be05f8d8633780c515fcb4e5ea97c2842857e25b44c721688664ec9729084d41a40e97160338c82084865604d9851084c6fa60684c612f9b6506ecb9a47f91f628089e25c5972a2c488669c49c1e7e8820e0848a5e29680424f081ba9909fa5160c7de0ce8a2275fa7fa0f78b567358bca2b5429f0058f9a0a783be3e68a3628a8b9a1ea9e567bb8ac613e87de9269d7e9fe9d0e2358b5e06c896e2598cb201b8d323f5829a316863e16095d66e244fb1c7939513de2627e943bf0058e190a7d1f647f97325668b9a28aa49a718833a75f87de9fe972a5c58b5e0f788d6345885e32089d207581b25e1896617fa12900ec0163e6803a07a941a5cc82537bb94865c5403b005803a9a2a636506403b0058b92376837a1a087b690b803a506921a5968fda0a78e9a0af9d623b99dc60e987367f784f6393403b1ed871e1a6a86d005c25200e8f9a2e280160ef946a1ef94da43c90f65b0a7a2545977653e43bf0ef84fa00e8f9a40e8ce600e8f9a27d82523858aa25458d16187983d480c7f663244fb0ef84fa005825200e8f9a33987ba24187661fe94fa5308dae19186423208d923298d0a6f544fb094803a3e68ce61df8782a5d94c236b94aa36487f61819b790efc252536920240e803a3e689f609487b60ef84f9480c25248094d9172e702172a759480c252005890653e803a3e68b8a5dd84fb3859515094c4fa00e8f9a094903a9ee8f8e758a45d094c25200584fa1d99635394e2d61664b270c9836913ec2520058e1613e48832bc89f1094c03a3e6825247491ca2c98016220970a27b83222e387ce0f78af2075a2e23e28f46394903a062861e7f84e53075820a93d9705094c03a3e68e5200582522c94eef03f9dcd094c3221f19f123aea27a7ae82e60944e531f990392c9cb2600e8f9a2e380163bb903a062920256189f6076a26a3958e52758970aa309eb5480c7e63e64eef3bb95864808e165c2520300e8f9a3398b8e00589ee2f08f962418fc65bca75a9c085c617292013bbce162c9801600e8f9a3bb8f5656a4eef1f29d5e1978dda1ed8eee925577796aa4953d5c9ee8ee8f56925573b002a8c5507c9f606281da507a269005ce16005567759d8fed37cc78a37c56773499cad2c9c3760de9585005c0164db803a2e88b2643c90f600e973a59d4f37062987524acce627d8f35005cb2677580165dd892a2c94b5b2d68b5e1dc51977719d627698b3688f40172c9803a2e897761c49dd23e58fc62bd803a3e6801655b9f0a0c4953280e40171f0877e7809d7600584fe14089a25ce91962f8a6015ddd44600e8ba22c9923248b87125b4973b1ee8666908877e7808aa275d9eaa6a68cca02d9c5a465a7ea94986d2593c07287f553327b8ce65e551c319a810137cc64217d4b272c9978e5364b275cea21a00e8f9a54c978e00e8f9a5ce94067748f8e758a21a5dd9da6593878a33989ee7718f162e291c240e818a87687222c982b257c8df2105a4e55e5c5c217c8d655e3d73a00e8f9a886a2e954ce2ea54c57772cd89ee33986615ced70a545837a00e8f9a9258fee4008f463a39f3640e97765ce95a95ddc03a3e694465d0e4965958fed5cedf128e197425adc1d693d403b3858902037803a5c296b613ec76688d96d25ce84fa5a0573b1ee95162e496d21ef95aa3a990023a398461c3903a5888aa2757a112191811619c83068bda9451d9c7ba1d956b724080de5ad96d21c494455adc03a24080de5c2952b1df87c254a45f71f187f9123cb923649f7100ece1624080de545848e5ad96822e4878a5b4803a36ba2363a58fee1c3962218e8ee224080de5458b92376878a0ca837a48c922e1ca87ca7578012732865e3849c0a1ce85da16c87b65ee992e5ec95aa38a9e9289e9d4e3fa88da094a31606e85f55adc03a24080de545837a1f296b675753372e4a74100ec902037848e5ce968251195163768b9240f90023a3909a40e933656a833a00ea9495cfc9d29d6573b511878a1c496d15b0c7c6a258881568d6c268b550f0de95a1123ce161238902037950d5c8c37a2e4a42d5b0c7f268156b71978dda40fa52e3fb55a337695532e4903e3d8a6a9543d5165a087ca3768b9240f8fee4008ee23a3909a40ea47a20fa8821ed95a9))))) (q (q (packedGroup 6 0x2e19dd618593a65308cc24ff53a74e98d8e2e18cc14e9cd8e1c79dd616087de0ce9d0e08a870a41b93da1c68ef61bc93a6113866e0ad8b1292aa7fa75393fa0868c8228093c269a8c3269d57bb75c92995ecc33e00e491b246a4295eae1fa1dd4eaf8188895263e0ae81c433f0cf8b0607a870a1c6898e7db8fde4a5a106547498f1c781ea725833e2c18b96263923a2879c6279593924e2923e4e3498f7258b062e58a520ce9d7e1f7a7fa20f83860f78ad6732898e5888219272c9caa2f483f1f7883d307c9ca9c245eb3798ead159c56617a49132448c1d5e3c6ba95b4a6f2e18a6d53bc01653b55532c395510d2cafa0d240f73a080f52c8c4da2c8486320088614a4c7d24a449272e289255bcc7d6a1747ff28087fd570c7dea1053ef280a721275c9d69f2507b2e4984513fdeee4979ce10cfc4fe7db833d264c322446433f1f884fe0cf879626481ea08a8b061f886160ca9a06195a1e641e836a320a7f1264c4fe08a899113fc1ea13f978e0cf84fe07a9c9626e8b067bb925e41e871e3208c674fb939113fc4fe08a8b96319a4b20ce87de0f79d4e96f8219319c22a725833a9fe87de64c83dd13fcb060ad433f0cf9c962c18a520ca8aa252f9ef23199bbe0da433f07a822a5bc95c21999eaa1f5833e0cca89613f978f1c79775268c7d626844ff3798b962c18a52497967604e9cf613fa4fe701a015570cb9629495c25ad57772e494c24e356f377581ea5bc500f057900d5cddd4a1b28a815ccdd629aa55ab0e28b962c18a52199833a1f4a89656a8deb37aa08d5c2cb962c18a528aa9c165e4a5ce0e3833256ae33656a57070e488f279d56ff856a5f543cc9c672b507b55e907a43c55c31f6838a3798b9629495c251c95155bcc71e1c2937d5b4c6ae1aca659570cb96294838a3798b6623c87da8f99db62c19676806804257080b271756c3368a5cd5adc38a81756978568c9959dc2f248a42af0b782ad59bdc8e9f9563728a8b9629488ea267a63e0e381a69719cf5588c7de0ce9c629fe9cd60f7522f2e49d62771922e75b55f316b99d5576c33e11386f5575cb9273755ab7129c06303556f55b9039561cd8277d556f7c98725393ce4e01055530ba922913fdcf601084fe93f55373579d9e3ef8b2e79343bb84983ba7588a9a5bf5517a0e9c01401d66e4014b339ee9c267c98b323e382b22cd8812771a6f637e4b33062a7ba7c98f8e2cc8f166f94cc31eaa6e12f0dd3a33049c32708bc289c54c3062a50e420549b2d2837278c4bc382c8bc1511c9c6a11543f7f29cc520dc8362a34663376866113ecce613e53b37529ed62a0539733da31148cdcd2340522f0ac8399489cbaa84851f347c86d51d0c7421d286f1487c54a62051fb0b482c649148ef25a896e20b88ed47dca0e23aa3b2116887231aa00547cdefe1b451d3283a005472cad674fa8793f4cb863f49ffe7e751c328aa1e93f7cb16911832a9328fdd082c32a93287de02fcef60f785ce082813a02f514b33ea3c143dca5a7e850f33bea86d36ec9d236e50a32e68a0e7e94f630ce9ea93d6dd0e1bc91c213a4eff1308ef71f7a4393b3d95a68c8a666914ec3316a2c23ec4eaf1f6838a1de4cc7703a3be3314e4f008831e5264b3b75098a518bcbee18b4abb33690a120cd3c208748173b38efd1b9cf6237d469b50093fa20593fd18bcbfa34c457f2748ab9089e61208944fb27b8d6513dc61a3399e090efcce635842d72c587de77b9d7e9fe9f167188b567359ef1037cc865fa403b00e80de0ef80160b584f640e899215f8efa7719d623bd8ee20d0921e13e457f7d784fb1c295867b0956d13dc2d66b48b16911832a1c2871a93295da7a895350b5c81a15f42b72e685822f340df0ef803a13e86e640e86361a680de062987607582b67ee8b390adc6363df870a2de818a3e39d6213d98760758f963f189ee561969681582b6345862e57c42b747491ca81582d63458b1a0ad96f11a6c3be1b984fa00e95aa1a69dd65c2469b40e83427d787aa1a646e713e83be00e86e620c9dd62cedec245248333df8fa23c18832a1b871a57c4833a1b870a47291d256180be5a546e756a86e61c696211b9d22e48c80be1c296d102fe1062b0a112045832a7799e1a0b688d694f80421b9820202f44fb0ef84fa15fe67240e44fb005881913dc37a0e9444b2ada82e17092250efc3be00e8016112959a75496e22648dda0de8b928b6a49a3e6972a27184c759da495112c01600e83be206903a11281da1878b1647f91f60ca87d62a89ec23458dae5aaa4ce5e4870e75786fa5818672131971692f81220ac9a9213d8fbe8048f9913dc82228882527c688329e0992d131cc826a0a782688444b206903a0d096e21eda02a3a69d623b984490adc61a98742130849e51094e7122199a624f041bb92589c672b8fed00ec01699e81ba00e9dd613ea68a7aa830e186a87d084cac679541bb00e80165cc821240e81ba24a8f9906ed03a1f5801647d8252566833a160838a) (packedGroup 4 0x55fa6927a995790a7d7b20cf83be1a68fde4a6829e5ee469b5ec833e0ef871e32a869a4e0829e75c469b1c78d8e2e18ae60ce87de9269d0e04e9d7e9fe9e920f788d62d58b5e3459c6258881d62b58bca401869a75c8fee4008ffa3d18f6e3cb90f638da37e50c8aae45150f75089446509500706c8966928896d32ac71e363923a492833a1f787aa575865e1bc43bf5ec871e0cf8b861c283be7549ec24a59ad21c6951d0efcaa23458d8e2b98caa775937e186a4a64e3a4d29a490023ff938a3db8fc628b8a6a1c683be204937631da21d32ad2463d892390cfe6720cf4c67280a0451b9ccea1b99079292c9e250d433f5ec8caa1858c663f78d8e2e1833e53090050cfcc660ca8b863638fde9328b161c6a4460cf8cc22e68d8e54893a628388ea292957a43d82514e9c22a08795822788d2607893a6288943655e53a7653994a81ba57e34c5007330957d32ad7b23198fde2c58d8e2e1870a0cf832a7b087d69119d0e36b979218d94c21c695665478b9a32a8a0e23a8252292956132ac22a087956a0789915292cd8e3208a0229288122588cda92b4c671c793a631993824019d71319c71e1c2937e5dd9eee4e28caa7aa8a022b1925e31953a71c78d8e)) (packedGroup 1 0xa7c29e99d433f7719d710a7c1ea5ec8d8e0ef869a2c58fde0a7a2da0cf8aaf75a9bdd0cfc32a)))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(0,1894190602793263113),(1,472901975265379155712518),(4,128692),(5,55673428),(14,55617565),(18,26222862385),(34,15146926024837),(36,9293627406424585),(42,3898512423887380106),(45,32127935656),(47,3429115242085690513),(49,5439181568537),(55,5507908395049),(56,14661586334353),(57,26887639580),(59,1912738762250850210948),(61,605413898233909788423824521),(64,3500750621911618697),(67,16035843758245),(73,50689598),(77,13766483845257),(78,105667),(85,6062658566560393),(87,17209452206731),(90,8811238056861839),(92,25950509608),(99,7188076605747213),(105,3699788614818142854),(106,3699789372880132742),(110,2201633231901849114),(112,19664381688345),(114,27425579149),(115,27425577607),(116,8811239545853579),(122,33311),(124,2291251243922454),(127,3735817411837107844),(130,24335168145),(132,15489446002321),(135,27690344591),(136,31333126341),(137,1130271754270875809550470),(148,1144808691506584289366690),(150,9579857063206929),(151,27417975433),(165,917894804927156614145158),(167,33309),(170,32932980379),(171,28637475475),(173,30255717023),(178,7472301440264725),(181,30240748177),(191,28501422229),(194,74760789),(203,41756302),(205,25546276491),(207,109357627),(209,9999038878594073),(210,1551522721221557243621896),(213,14664815962803),(214,23129511976),(215,15483263068296),(217,29031213192),(219,40183944),(229,17209448297630),(230,38125447180),(231,9998206727893516),(235,9997659120350228),(237,19657937923086),(238,6674118883860),(240,3664199548674568),(241,10066995192540174),(243,1182790753762456314388623),(249,16243750131760),(250,1893344459880155654),(252,21043877013010),(258,15490522616455),(259,31316856473),(260,10280715587439108),(264,3501491285944259237),(267,30253619865),(268,12392635386500),(269,15692245061797),(270,15691170269828),(271,1995876232958808756356),(272,15692245060228),(274,2147132364785204765),(277,4313721689099290764),(278,30914203270),(280,12392635386505),(282,8174891275718697),(285,25951558313),(286,15691842407049),(291,4300616274831901),(292,16035842444965),(295,13768098632244),(296,8174890999926825),(297,16860476164749),(298,3824198903642761244),(305,2200999088570529306),(310,23666706056),(311,26889769635),(317,8396144411198),(318,25303556856368),(319,7931355366510230),(322,1968079840689127772834),(323,25009673866),(324,31455795371),(325,31452124810),(326,24265096442905),(327,31455794826),(333,8315629300946989),(345,14044185307789),(346,31859242155),(351,22550610727449),(352,30253882015),(366,98979),(370,6633105241833247247),(371,13079293017750),(378,25145463967),(381,25953394847),(382,10633248247397905),(384,9575652814234124),(395,63823566),(402,25816289325),(408,7434745716795),(415,16655125145234),(419,1154437350387564133245485),(420,28635902600),(421,3029236698084924469781),(432,13010166950546),(435,7755433906367141),(441,7977507240465),(457,14581570246685),(459,81519),(460,8072368540183188),(463,13013126827158),(464,25416259222),(470,7755020111804075),(471,21245010063),(473,25953135257),(474,13081982624938),(475,31859234459),(484,7470643046277660),(495,25953123993),(505,10350246417),(511,13251879482176017),(517,164655),(518,50405919),(519,62498494),(520,28501420683),(521,6274934910249520),(524,2236369509552821444751),(525,8600752596816532),(526,1154290407820323693867158),(527,86175),(529,15696548434117),(530,14595962014340),(531,15695473642116),(532,15696547383940),(533,31865277069),(536,539329260602073164825610),(542,15833181032070),(544,6676139489809),(552,14664278043289),(556,31326309001),(557,208167561194607663075158135155216),(562,15970888681608),(565,6838846670840452),(569,6673719900689),(571,586236700529506369428604044),(573,16386830994574),(574,14321486209675),(575,31853726349),(577,52769425),(578,8423936576822934),(580,22279759104525),(582,1569904773301517074340364),(583,11688643994617868),(585,10043036544309772),(586,20199953),(588,4511953470081047194),(590,8812407777735821),(602,16245767637132),(605,56982694),(607,11759152459977801),(608,2032932133820016195226),(609,25945781401),(610,11759150178274318),(611,2079102966554844799113),(612,28635905689),(615,8811583144565402),(616,49113768),(623,10623423041),(624,3876959087794702),(626,2784860963088401),(627,3416185987406860),(629,3664613341934097),(631,55936665),(633,3681986009454912044),(636,3418941756815889),(653,30252828305),(658,20746769),(659,3356031447453153304),(661,16317441463973),(666,11970670340647492),(667,23376048437785),(668,11970670340647444),(670,3825996748911882900),(671,32935078037),(672,32805067465),(673,15147331848340),(674,6803665791832208),(675,16796599290004),(676,16797136160916),(677,6626779844921357),(680,122043),(683,14863964599837),(686,199323640069299453243532221117978),(703,8213449220919476),(712,2264093879967028693128),(713,29031207047),(716,3898611027460504081),(718,2208643941636240132141),(726,13975604524722),(731,31182112809),(749,47270115401),(750,24202299093072),(751,47270115416),(752,4313724717726525619),(753,14664273842841),(756,14114515931793),(765,6676542144017),(768,31869458595),(774,10281059184822788),(775,14536584854256145),(776,2179927293093228071436),(777,20150530116117),(787,2179928144047046416933),(789,25950509593),(793,28942327357960),(796,50678937),(803,6784962295826240017),(805,4367733621030212258),(807,3970782160059717797),(808,16042568011849),(809,61182120),(814,62232261),(816,7983824401968),(817,16448964345494),(819,33737496747),(820,53310635),(827,11687544079538705),(833,16317171196587),(834,62232748),(836,31864486541),(838,16383070475791),(849,32005804208),(860,31858710693),(862,7261062362654354),(863,4512201339067501700),(869,11428729397),(874,16241461893165),(875,64334004),(878,44849467935),(881,25953391249),(883,16241463478317),(890,32670840501),(891,13288005261471),(892,13287197851281),(893,99674220),(896,25303552383505),(903,12425864120384024),(904,7516303143849202714),(905,7155734524663464994),(906,7444245549811274778),(907,14041767813261),(908,15490524211865),(909,45656349257),(910,7335878509758284834),(911,3418935574932497),(912,12425863710390808),(915,285249458590296741871058750596),(916,1116363450764034433948292),(918,1996038363506659890308),(919,217873),(920,219921),(921,221969),(922,3418664455649816),(923,28506688165),(924,10033596720490504),(925,215833),(926,219929),(928,25550747299),(930,31719971370),(931,219933),(932,221981),(933,51026884149),(935,25814925356),(937,99674157),(938,6803045302474861),(939,794171738316422305865044550),(940,150285),(941,3411066347609993873),(942,13288402133636),(943,32140284584),(944,32139222184),(945,213805),(946,211759),(947,16793908357205),(948,31864998442),(949,4367592540749790370),(950,16042290411176),(952,211771),(953,213819),(954,8388133056515217),(955,24333591173),(956,208709),(957,85151),(959,31319216799),(961,222017),(962,2069860732384716810269),(963,9471478259026436),(964,4257602200071637549),(965,213837),(968,22623499100208),(969,217929),(970,219977),(971,215929),(973,3418181942387214),(975,28501420679),(976,219981),(977,211791),(980,217935),(981,25467451),(982,561859475106361865989071498),(984,49113759),(985,215893),(987,219989),(989,32041057),(990,31858448555),(991,92324381),(992,4168023892412673170),(993,5532744849849584644),(998,28507678796),(999,19523452548121),(1001,15594727956),(1002,26486067365),(1003,14041903602313),(1004,32139233448),(1005,2687564320064418828),(1009,217969),(1010,17276559788172),(1012,15591553561),(1013,4277660736071227532),(1014,3241227008094740),(1015,59063961),(1017,8124492986441),(1018,6839052829265028),(1020,27022138503),(1021,917802228369371332678788),(1026,7984502575661),(1027,2309813791375638995085),(1028,15489313839168),(1029,13288409750185),(1031,8316454741547053),(1032,8248834239844517),(1038,28491950096),(1039,51034741277),(1040,15421668125280),(1044,14320664629829),(1052,25550741569),(1054,19522379332113),(1056,10342380561),(1057,12942928534053),(1058,15969947570841),(1061,31721545773),(1062,9998691795745297),(1063,25304499798545),(1064,16248049867404),(1066,16378089721358),(1068,19662099986958),(1072,3662868847197848605702),(1083,12942928594989),(1084,7444246649322117658),(1090,7984500718105),(1093,14872046561432),(1094,28635902614),(1095,55915156),(1096,4185966812435077645),(1097,7332597449693831),(1099,28642215577),(1100,2254473452429122806916),(1101,3806245135070732),(1102,30254925465),(1103,7755225462302373),(1106,4367838968524921506),(1111,14537478889829919),(1112,27824827531),(1113,30244114476),(1114,20020753949),(1116,25471508),(1117,47270083089),(1121,7984492329497),(1124,24199113355),(1125,55989000733),(1126,14594751916608),(1127,6673716230673),(1128,16038521809041),(1129,13426251098777),(1132,25953393297),(1136,8319001261333137),(1137,6626779837028907),(1138,14871636823702),(1139,15828072084116),(1140,16385488820934),(1147,7930596755841678),(1148,3139339580075857195093),(1149,15489719160999),(1150,3247949663285029392),(1152,4258201638850813964),(1153,13081710253727),(1154,8811238468959898),(1155,15966584522793),(1156,15966584508457),(1157,3242607852680730),(1158,8391708130841),(1159,12938080705061),(1161,7444245411029359130),(1162,14872049166469),(1163,14687373663681036),(1164,8354393808787610),(1167,20748873),(1172,7157447940639),(1174,11429457711654),(1175,30255718093),(1185,25276000309),(1187,4277344077394055348),(1188,13219283420319),(1193,16450705760399),(1194,16797136153241),(1198,25548640415),(1199,3970782161138707109),(1200,2180937973338921327268),(1201,28395928567313),(1202,2180109064028476491821),(1205,2093476472502646303),(1208,19527753808410),(1214,20023885341),(1215,605380804738976608546262148),(1221,12941584781833),(1226,21380013195),(1229,51018226205),(1231,8318657934729868),(1233,1040916718848719933753484),(1253,1121095040970992026458250),(1255,6058736368154),(1256,25817075864),(1259,15964966015017),(1260,14664815900189),(1264,8531072656442530),(1275,18701503705617),(1287,5295568073233),(1290,31712107020),(1295,4403127722137700997),(1297,10623418894),(1308,8811239547181722),(1313,5020690166289),(1318,5124689035518588957),(1327,7614283567167129),(1328,12368230929),(1339,28476211228),(1345,199323657017900592508386042738202),(1347,7930657297),(1349,14181755332240),(1350,9997656972077073),(1354,50689717),(1356,25301806775823),(1357,1985390907423235654),(1361,19662099986966),(1364,28642194053),(1371,7468995528636954),(1377,14872049150485),(1384,25953336368),(1385,2180488036345503111844),(1386,4115214007217777311),(1387,52264114),(1388,8810758510844570),(1389,45656324633),(1390,11546532115680264),(1391,32031285),(1392,17207696375439),(1393,25550470798),(1394,3843905110712587398),(1398,46748295),(1402,15970754441873),(1403,4257600132959451665),(1404,25276473899),(1410,12804388320284),(1412,8072368135432852),(1414,14176642414616),(1415,13389590084991505),(1418,6677218752053),(1421,1182670723789864750105745),(1423,2143431396337335214212),(1427,2180199206183205153413),(1429,55447404057),(1430,38401752601),(1431,30244110380),(1432,8802771180207633),(1433,539356966392312130702340),(1434,4313724717727312051),(1435,19752744678941),(1437,14872049183365),(1445,8213793760979656),(1453,15146524178079),(1456,15767015103157),(1458,10633245160382990),(1460,15490520279731),(1468,6838712590226052),(1471,4205110286619349142),(1473,1107159247597509179950219),(1474,591020300708619101972546712),(1480,8336988701),(1484,14678211400315921),(1485,14664815966901),(1486,27418237575),(1487,25303559741001),(1488,10350247449),(1493,2678969353654309),(1505,1985248518919970830),(1507,64317093),(1508,64087739),(1509,25303283957263),(1511,8174892216553605),(1514,310071218168759924952569037978),(1524,16383604742705),(1527,4403831274281687125),(1529,16386966265905),(1530,7157583214128),(1533,28368791731),(1547,31333140553),(1551,7573663424560),(1566,12117487982637),(1570,25282046618),(1577,8316454739974189),(1583,14525081391129),(1595,2180900074399701678609),(1598,19730420481562),(1601,2189837756013632381605),(1624,16455824414892),(1625,16237696440345),(1628,16792828323893),(1633,4402422316165802544),(1637,7330462848557073),(1638,14179201261190),(1642,12388863850512),(1673,8600685085300936),(1687,7930658321),(1698,92324440),(1699,24272766541872),(1700,55999216148),(1701,99920404),(1702,7755018500404875),(1704,8316454741559341),(1705,14521590422153),(1706,4403828865614538797),(1708,14516263441),(1711,6676534802964),(1714,3753621256284446765),(1716,30243369617),(1721,16797807241881),(1727,28367202957),(1729,28628559496),(1740,3500891359399975558),(1746,32140283086),(1749,6677216917045),(1763,8529764966019732),(1764,6677205365785),(1770,14592729737758),(1772,539329297475363698656260),(1782,14038809516682),(1783,11423988244),(1784,47270081041),(1786,1097436802267056652177937),(1787,92324437),(1788,28491966992),(1789,25550470806),(1791,8425233371174022),(1794,21586252686365),(1795,32126883466),(1796,20748817),(1798,7157447942175),(1799,27836912270),(1800,7432326897678),(1801,6676131620881),(1802,7569765862468),(1803,174877),(1804,16317309628629),(1805,213845),(1806,181077),(1808,13833189533832),(1809,1792762621681473227908),(1810,8847113526539938),(1811,33733826186),(1812,32138435755),(1813,15489719176334),(1814,13353361413252),(1815,30254926998),(1816,30256763537),(1819,7613593812021904),(1820,64344787),(1821,8212552506230932),(1822,8811239537718411),(1823,8319482677205577),(1824,32939009701),(1826,32946115272),(1827,211743),(1829,59091664),(1830,32123213450),(1831,12944405513375),(1832,16861283575442),(1833,8318658068945035),(1834,23801450149),(1836,16317171194027),(1837,27432946341),(1838,31854777994),(1839,31316856485),(1840,4420225609926793893),(1842,49894023),(1843,31870783660),(1845,32130567823),(1846,26488164517),(1848,7614283162668694),(1849,16040145816196),(1850,62215845),(1851,8809175004832915),(1852,12393570708100),(1853,6838640511356036),(1854,32140282028),(1856,31054189206),(1858,14871632876167),(1859,49890966),(1860,5438652038678),(1861,32932193941),(1863,8529765377337492),(1865,29046149767),(1866,32944540840),(1867,31870799016),(1869,31585291913),(1870,16174088808091),(1871,15903245291158),(1872,32123213453),(1874,28642218644),(1875,25543126155),(1876,49102489),(1877,7982875949593),(1878,19734845469716),(1879,49898649),(1880,213789),(1881,261619953289292855430646852),(1882,56701461),(1884,99658299),(1885,25953135276),(1886,56701588),(1887,81562),(1888,23445697213460),(1890,174879),(1891,2092913033848825864),(1892,15147331818117),(1893,7984500730397),(1894,99926613),(1896,22995356301),(1898,16236607191569),(1899,10104240880494604),(1900,15584737812),(1902,13041429021),(1903,8395609631261),(1904,30254930577),(1905,213885),(1906,15973171958408),(1908,47270083097),(1909,95903),(1910,4087232486191633),(1912,7190004537305741),(1913,21380014731),(1914,11416122393),(1915,58031263),(1916,50675354),(1918,47394340369),(1919,51033192507),(1920,13081982626474),(1921,8177645568496324),(1923,6838712593091716),(1924,32945591468),(1925,25320866468369),(1926,24337789573),(1927,7050092744048692),(1928,850136516596331980808),(1929,7048439057683078),(1930,220001),(1931,16797136956100),(1933,31871062700),(1934,16797136956052),(1935,16796599294612),(1936,62486175),(1937,17279518606498),(1938,16455819415183),(1940,49102486),(1941,30255717009),(1942,32798492725),(1943,4223124269719181483),(1944,25550482086),(1946,16035842445477),(1947,22990712225297),(1948,5912916810046411272),(1949,1107159247597303021520026),(1950,14252499091089),(1951,2319470001557257682068),(1952,16248984345161),(1953,6062245554706453),(1954,8313147055421969),(1955,13287059960372),(1956,113311),(1957,3897949130877383318),(1958,16248989588041),(1959,11424000537),(1961,27017948305),(1962,49113750),(1963,19536353966618),(1964,6058737953309),(1967,16796194517652),(1968,49113753),(1969,15212555105970),(1970,16452047937679),(1971,56983705),(1974,45656336925),(1975,38150093332),(1976,31184703529),(1978,26749511816),(1979,59087561),(1980,29046181017),(1982,15147331820165),(1984,8811239546648203),(1985,16796192172697),(1986,6674118883865),(1988,27833745041),(1991,4087445892379668),(1992,38133316116),(1994,5912387943879447048),(1995,28327215669296),(1996,22321737),(1997,19526673773585),(1999,25471556),(2000,6836922121784452),(2001,29043010707),(2002,7327980878838289),(2003,13833995626641),(2004,215881),(2005,8318657934755985),(2006,12942921179662),(2008,25303556854320),(2009,31734471363),(2010,6677211658778),(2011,55929497),(2012,4300617889658968),(2013,31319214733),(2014,16248049867460),(2015,30458427),(2016,23129511961),(2017,25320907657296),(2018,32945580204),(2019,16241463466029),(2020,25303552381457),(2021,4402949244878872597),(2022,38156924445),(2023,23380213643801),(2024,14871647064726),(2025,8318658069502604),(2028,15903245308566),(2029,6380489240038536),(2030,49102478),(2031,14039616135309),(2032,32132126375),(2034,26488166565),(2036,3898442266413982856),(2037,7659784599299199496),(2038,5845054401544),(2039,51033175581),(2041,553496395724810502016004),(2042,23932512403),(2043,6677218748948),(2044,15692245060237),(2045,15146926027397),(2046,11773486375055),(2049,16383207119558),(2050,3970782161138690180),(2051,24333854867),(2052,25303551598609),(2054,6836922120737924),(2055,25282046636),(2056,4511354643444736141),(2057,28367202948),(2058,38401752593),(2059,32140284588),(2060,19589218446350),(2061,6784962296901833224),(2062,3418935574932494),(2063,3419218111118865),(2064,19657938711054),(2065,28942329221640),(2066,2033040466915327287433),(2067,14596634151561),(2068,7754883076790411),(2069,62471822),(2070,51159263773),(2073,32123213455),(2074,14538715573292046),(2075,64343764),(2076,7931148401453193),(2077,3970500136136675973),(2078,4042696742929197080),(2079,4058630856855797277),(2080,14539608926469646),(2081,3898618669983928453),(2082,7508591935836805),(2083,33618242229),(2084,11839786261130),(2085,38401752590),(2086,29032788616),(2087,16245767606917),(2090,24199113351),(2091,7049264363806857),(2093,1948375086238282764),(2095,19589218446353),(2096,65658015),(2097,32664811158),(2098,7050432593597062),(2099,8847524772546700),(2100,7930736219359372),(2101,91295),(2102,45656336921),(2103,29043274376),(2104,7516092999688821260),(2105,960818743487814443528),(2106,561982497019895093933453456),(2107,16402917908),(2108,2201845439393737284),(2109,8601302889474189),(2110,28507736741),(2111,16383072373902),(2112,14114516705925),(2113,29035410065),(2116,22722979985),(2117,14592593963652),(2118,6026877271229082641),(2119,13769709244992),(2121,19529358653972),(2124,1778638962205531654103113),(2125,16383610035910),(2126,56701576),(2127,16383207118025),(2128,53303467),(2129,62487739),(2130,26213949583),(2131,6677205891604),(2132,64343732),(2133,32944525492),(2134,16042431721685),(2136,25816277037),(2137,18702443225608),(2138,8597925937834525),(2139,29032788628),(2140,22963063395342),(2141,47270111824),(2143,7754883078363205),(2145,49898519),(2146,4902736167321215502),(2147,4205426945293897864),(2148,14538715573293582),(2149,15146924716692),(2150,4187377981426866377),(2151,2236170648380910437538),(2152,19527747515417),(2153,31452124813),(2154,42966744109),(2155,6673715704332),(2157,31316856471),(2158,13041416729),(2160,1097668018799954570585226),(2161,3500820990655270020),(2162,11841933744778),(2163,4402985264509692548),(2164,38550926877),(2167,29712807605),(2168,28367211157),(2169,52777625),(2172,38133316108),(2173,4403303646150344340),(2176,62215821),(2177,31452124805),(2178,31856872077),(2179,16792832002101),(2180,23380216818196),(2181,16042699105430),(2182,30120423513),(2184,16860476164740),(2186,6626779440683053),(2187,8177301155289736),(2188,62246572),(2189,15421664193120),(2190,3393263330881773196),(2192,62510782),(2193,7930867334583430),(2194,16400034324),(2195,59060872),(2196,25458229),(2197,29220569927728),(2198,51034765389),(2199,19662099986969),(2202,18702443225612),(2203,11759150178277902),(2205,10315903189158404),(2206,49888915),(2208,3898442266683986577),(2209,14321487258247),(2210,15969947823752),(2211,47270115353),(2212,14175577119366),(2213,31602362568),(2214,61165641),(2215,7895964702025872),(2216,15212555105962),(2217,4403268670215762066),(2218,4403268670215775896),(2219,8529282855940756),(2220,16796194539668),(2221,32946903732),(2222,14042977589812),(2223,16243074091053),(2224,32138447566),(2225,32139222216),(2226,11423988249),(2228,16797136145029),(2230,30252806801),(2231,3735817413582200452),(2233,6839052829270660),(2234,13042227771),(2235,28642218517),(2237,14592727393421),(2238,16310720352421),(2239,8425176198619791),(2240,4511355061270552717),(2242,12393307523721),(2245,3500750622851933322),(2246,32126884011),(2247,3418385819118606),(2248,12392635386509),(2249,8316453934667821),(2250,3753621668601307181),(2251,7190416852022285),(2252,16860476166309),(2254,30913940105),(2255,4367909615905098402),(2256,15420057506400),(2258,27431622797),(2260,7297072978272909),(2261,10281059185872421),(2262,23129543212),(2263,8174203805159465),(2264,4185967232828887085),(2265,4185967233640484909),(2266,26894717468),(2267,27425327757),(2268,8318036868356621),(2269,31863166629),(2270,4259644135578884772),(2271,50496842313),(2272,28946489971268),(2273,50675342),(2275,47270109257),(2276,3500503850672786564),(2277,31721578065),(2278,32140282060),(2281,31184734249),(2282,8176335728232581),(2283,31856088719),(2285,32122162831),(2286,92324432),(2287,32126883471),(2289,14037734197265),(2290,14177456166025),(2291,32122162822),(2292,32124522121),(2293,13766483825176),(2294,25548893331),(2296,30914203273),(2298,15691170269833),(2299,31317904009),(2300,19662107328025),(2301,16034767653517),(2302,25009673869),(2303,13288409750161),(2304,16034767653508),(2305,5922471102452356),(2306,12804953034917),(2307,27690344069),(2308,7472303601647656),(2310,8353289994586260),(2311,8465531026969),(2312,55409842),(2314,30254925972),(2316,3807072054448688),(2317,50685081),(2319,13034602001),(2320,25303550550033),(2322,89450604),(2323,29583836825),(2324,8213794830754441),(2325,14665218623121),(2326,30251779729),(2328,32808217284),(2329,27431622765),(2330,61179560),(2331,28505368693),(2333,15833180768905),(2334,13288409748113),(2335,95855),(2336,6677211659805),(2337,22309405),(2339,25009673871),(2340,32946115240),(2341,99654203),(2342,30253334161),(2343,32002907853),(2345,15489446013585),(2348,30256766665),(2349,14784698953),(2350,14252096430734),(2351,27022144148),(2352,27835835019),(2353,3419218116638261),(2354,83606),(2355,14594346117696),(2356,99674189),(2357,99654197),(2358,15904454057622),(2360,5153210478910249481),(2362,12943598086677),(2363,21244223109),(2364,8600133716748421),(2365,44849469966),(2367,13081846043802),(2368,8739634705),(2369,15146913442949),(2370,8600748830315156),(2373,25280464532),(2374,2263949588446119549604),(2376,31869475006),(2378,32946874533),(2380,13218315515929),(2381,25550681631),(2382,15594729531),(2384,28642742934),(2385,32946903764),(2386,15417366098016),(2387,16860475116173),(2389,7047751449984016),(2390,16310720350852),(2391,8177645701632135),(2392,50690224),(2393,63822540),(2394,16317309627028),(2396,31863169677),(2397,8600133716494996),(2398,16655663589542),(2399,64345812),(2400,32945576116),(2401,64345780),(2402,8177644760814215),(2403,56982706),(2404,62246604),(2405,31870785736),(2406,31869474987),(2407,1737242739021222844548),(2408,6345027140737065),(2409,6673716230681),(2411,4510297602468162195),(2413,25953400496),(2414,8633938723817608),(2416,23380216818244),(2418,6802424794732574),(2420,16655125145237),(2421,10877042236038),(2422,8597930390147732),(2423,16310720350869),(2424,31721576493),(2425,31327604873),(2426,61723304),(2428,4404040798632495157),(2429,8213655783575702),(2430,61182147),(2431,61182115),(2433,8600133701802629),(2434,64325300),(2435,4087717691155482),(2437,15584737804),(2438,44849469983),(2440,55939719),(2441,43112249371),(2442,51034765397),(2443,31870799048),(2444,30254931601),(2446,578784436689123640125758086),(2447,15489718362759),(2449,30254925845),(2450,11694763786934796),(2451,6128983214411508253),(2453,15489718126728),(2454,32808217236),(2455,14867740567176),(2456,28601825140784),(2457,49903215),(2458,195169),(2459,16799277049901),(2461,114753),(2462,98401),(2463,6058736369181),(2464,24199070236),(2465,64059477),(2467,11422416413),(2468,15591578185),(2469,189213),(2470,8423936574434447),(2471,5660817893911442447),(2472,31320001161),(2473,89172500),(2474,9998689912501265),(2475,30254928529),(2476,16868410236084),(2477,32946101428),(2478,30256767129),(2479,195441),(2481,13392890776558148),(2482,25320069060688),(2484,15903245311638),(2485,28632756881),(2486,89205333),(2488,4087718094599728),(2489,180321),(2490,2584130318511991168525),(2491,21463176341528),(2492,4475095626766),(2494,27017947281),(2496,7434746761776),(2497,61962285),(2499,896327513966534466572),(2500,31998188233),(2501,2245501964763107777188),(2502,12955284611815953),(2503,25302747077137),(2509,14664815965363),(2511,6803665791569573),(2512,51026884141),(2513,51028194861),(2514,47410894940),(2515,16383207119502),(2516,10070366613683734),(2517,2180758780640098328716),(2518,25303559741513),(2523,15490522110117),(2524,55447404049),(2525,16247378249356),(2526,3806590342029353),(2527,16868808157349),(2529,21918982287),(2530,14538715573272081),(2531,5849485163033),(2535,47270113309),(2536,7085416314912409),(2537,2125273482220437058198),(2538,25471547),(2539,8178264042721945),(2540,12390349482628),(2549,4830535838628321796),(2550,8424893539242151),(2551,8422351589691025),(2552,4294759446736347274),(2553,28342679270941),(2555,58014099548),(2557,16041894846120),(2558,122015),(2559,3970570573866694303),(2560,2254563524284368098438),(2561,31455794831),(2563,7332460547608709),(2564,3897946999632505999),(2565,8140671664860306),(2568,1182624462637951522512524),(2569,47394339348),(2570,25953132717),(2575,7508385767961233),(2578,984109663875323186975876),(2579,32004689999),(2580,6202081098605071),(2581,31059448473),(2582,32798484533),(2585,3970782161138690185),(2586,52769415),(2587,83919419),(2589,21586252683802),(2593,8318177032639689),(2594,31871062732),(2595,25282040991),(2597,97443),(2598,13034602009),(2600,14114511200901),(2601,8313147055430161),(2603,28669049059860),(2604,29031213079),(2610,15146926017045),(2611,15146926041733),(2613,6802217978109068),(2615,25953860656),(2617,4403127721062910612),(2620,16241463417357),(2621,16861684124292),(2622,14042440212525),(2623,5357938585176137),(2624,27418237485),(2625,62232621),(2626,12942091508237),(2627,16243074078765),(2628,12942121654797),(2630,14388186929293),(2631,11839114382980),(2632,3608941878620525188),(2634,31184710192),(2635,4294759097229713034),(2636,32946117292),(2637,27017945621),(2639,6626091433218598),(2640,11970670339854868),(2642,50678934),(2643,2572723937620497),(2644,25303552397841),(2646,25948147359),(2647,3465462486902275120),(2648,11840168155164),(2649,13217264850972),(2650,12392608323612),(2652,8354737406171290),(2653,16313947093691),(2655,33745374358),(2656,8105692239831686),(2657,5849082509849),(2658,28238515353),(2659,8316799010820748)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s32700,get4 s32700 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s32700 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (q (packedGroup 6 0x3c8935e3858f220cf94c253287863a78cea1a4836e53b99da0ac9a9637d54c32c586926cc4f2338594c20cf8f225ec803a59b87863a78a4e1948cea978566f4a7942b4c187b659b4f235ec803a2c1942a3c895766529eee4979cd150acb962c187863798e9e8c08a4e06194293c8c92a59596da7bb94865b5457f3228f2215f5cff0dd9575530ce160cf8b9273f938649394c25049eee5038c822809d063a787864fd9d1a2948b065b4a7e649784fe7238f46505830e8465d1b3768a022be8c820dd8b9200e994e98aa6167dc8fee3fe8ab6723a4e28115d0741ea6969c75cff1a4836e00e82b29a98f723d98e923fe9ede6df5cdf0d3980d734d58e2929595731cbda8a558b729498b5667c81a49e8b167bb925e6675cbf1c4955d3f4e4ce00e8fd292193dd72ce0665715583930958172bc4525a55c9391295b55d0d7425395c6b1139be720694596ccd4ee2e099da77f90023db9be69a945eb0e285ea8508b65667d4e25c2ca4a53a566f4a7966e8fc54477259eee283940e2929415293cd0a66786ca663462728aa80d13dd412530924d115d576652929d0cfc29e0cf845613da2da189a681205e6b65c2462728aa2da0a7871e1c6934a4d388161e19eaa4d4830e18948170a787e21e6935a06d863e0df87ae0a381d69bc47eb320a25513dc4560cf87e20a784f61c2881a51444f71fa87861c7829e8939eaa4d293524d9830e13d47eb0a7a24e1c7934a2939365173c44e1e544571f8833e11387e23be444f926813a7758ef60ce87de9fe879a0fe8c6a173844e7f0a27a34c863e1059b3211545fb07594450cfc33e72b829e7249c6a18d87e21e5829e2a887d60ca8d161c286fa51484461ec85fa20587e972bc7e20cf8efb77587950cfc33e3be9ec2724c71e6e54efb0cf829e3be81ea4994efb0a786361c79b962c5832a0d982b20bb9c3e1e987ea3be9c369a994da94094690cfcf620ce87de70f9bbe0a7871e1bc935a1aca65aa1b936e0cf8ef9721c66e1bc5c6b1c29271719c29e07a9461037c9f60375c3f1ab86f1189c7b207cccea189a1aa07c8b2a989460b0a7860913dc6262e287b213d8b3607c5c1734281caa295c0732089ea5fa5c033c59dc69b15bfb1c29451595d6569f95be70ac836538dd4e638d94e16f5c2c66575bbf2c5a0996e5c29e07a93496e3c03a53b5b7f2e0a62963ac29e616c1ea51358330c48af680e4f0f2538f0d5ffd85a60c453314c97fd636dde22a358c795a8d0160cdba6617888e6e54533612853260c45bf16b85be6c2424f14a98d9091d8c60919b42093985d091c246092984d631d8c609397fd61cd8726358a6663a5b136b398de14c9b116d7e9126205b3b12e9cbd025c0966045b1731aa7d96bac06a02880daa15812d6b5c00aa474617148851508ec23a1855ac3056855e8725abb0339811025d88208b9901011c0960115ab762c847e5ff5aaf60498820919a356a7c43610c8bda8814e5b2d1a0cd0b2c2ca4f740ab39680a94c5e93e4c5846660c447b0028479616da9e6e688926165a9f221888a61851474519ace12b9831451c4961269861185d146631460b185860a49a5a6b2e7a1593eccc3a3ec424f093824263658c363084e9036c06a901404701180d9600cd8e005423b08e97fe08c980108ec23a090986d5dad7d65ef8a665da5a6321f8a31213c87e2135a5b08a82154ccccca155c5568694f0f09f8586072490f281933111ecbd6116419f311857a11e4057015824a2438f0e067533327b89fa4cc5a5749a934e0339481692c61e4a7465b148865968ac61e1869279680c2ee81c59ff493940e03493a967bd9ee07681f64c959ef4a781e256559e332094cd677ccbe33481d214759cb17f99c9676cd8e53b59cb35b8c8605c59c73768b8a13d59bb3399591669ccea3399679663d98e918599f90a998f24f9c95660cbde2fe8d0165bc81a55d595f2e1a6a63dc8f663a48ffa0ea8b3698a44ff13f86f5653cd8e506594b0a787e656459332c5a16d64bcd8e5b859230a7a61655d59130a7929e062959163dc2f69eca5ad63cc53e66d58cf68f921e66d4063018a921630c06258f58bb70c8d0148cc96a2598b5e48c58b770c923162bc46210c807e0db58ab8cc943e10c58a3148879d61dc52261d589f12ca325480c18618a9201626c68663058870a78186064932161dd8a688a9c3272c4d131fd8d1261f58530c89e950ebd1360eb520348098e1611dd5a810583706d8b9e4cf58270ac911d606c642a0a581718ea829403ca5240357db53096d91d3e48640e47471d1874e1bc57c32c1925d035d7c24ad80d64c757c303380ca57e57bb23aa8855eadc4a5ea51c705e91c55eccd8e3f457772c3832a6e39e3a35d86f1588cb0e913a811575c18a57f5583716a541547cd8236392aa00e54373458e11508cd8e68853a74b189e27cb53770b6866a7fa5147613822e64850f70728b9e8c050072e792a93d6cb923a54cab78f9cb52f2c33a7798f591a6cd820efc2f22e7a4f1) (packedGroup 6 0xb58b922639e2222ba645102c3764f78b923f48b062e59d92102848e504870e93593aa400811e3a39eae802448f3f4840a41d907e0048815102d24e24a94120b5deee82b8409060ce162068e160b587863a78de60dd80de0cf80c21238312060803a2c18b96293a3020f097d913fc12a02780a6717448f493818624a86e633a9412360994e663a462725894262442d70b58e1620642d70dd8e16037833e03082d60c4818200e83c203083b20dd8312060803a50a80c20dd8312060803a59595990f0cb962c19d922949eee74981290b5d24e4fd892a5048b9a7bb940e0529d19077dc1653941832baa1a20b18e71052ca522c1a049037c0de3858796754814a0a79bfa07a814b052833e0378e161e581167549291052c0de385833e1e5814a030818252d927a5398d92935870e27d90023fe947e3ca8f2e04894e22bea035060dd52060803a2c58a5272594be077418306093224bba05a93541df2c58a527258a322299ef1060cae6060955e64482d2657418324aa67e5a8414b0378e161e59d52052999e516414b0378e161e5833e2e69d522c580c24979eee2f389ba052929e4c999562178afa320889a3c68f4636e414b2c59eee4979d527348b9a2c580c2754925e7bb8bce26e82d67648a5204e8b920dd814a5a791de5c48d9207790820e882b28ab8bde2fb8bfa5c19d0a393414b2e68b160309d524979eee2f389ba0b58c8205296a6364821e67b9916855990d052cc822be83762eb8b920779f2a8398f1a3c78aa62ad83160c6a08238a92c648b848e7dc880205288e234781824629fe50b5c03a2b982d655795965639eda3209fd63da42d700e8ae6933837699f9f1e5a9969e0ac8c82a2ca0e5037ce160cf80de046a2da71a881a0f0829e0b5996e51a9f3251843c32069c6a8b6811a3f794c256440df7b0833e13f829e0f0979a26480de53494da7cc94ce0489609037c7ae2288122182829e3e6903a0379489228da020a78f9a40e94fa18d9c051ebdd724008f6e5d2a6a50f0df6e0f084fe0a78e1640e946a94094d90f0c4fe0a78e162e08d8e0f09a76515863633043c336384fe0cf80c2385871a2e0829e1eb9a9651e87b20f0812253343c332083c11ebc29e1eb9a2a9b844ff385879a13f94ca2288fde51648a3385927a0cf8e3a38d88a253b4e37539a4963ff8fc64008f6e3fb89f62e2837e2908e36485915e04894ea236947e2859e1684f4e3b38590d2436927a1a08b160d0833e0308b9a6488a5276492aa0bb973690a8d8253888122be8c82280a3822278ffa3c98df63f88ce23378dd23708dbe7428e3a04b8ede9bb59232e68dda385833e03099da53b8a422b98b826df8fee4008ffa4578f6e2368a6a204859226e8a2281194e113fcfde13f579b2c582b51b2d74a6f744ff385833e13f86ca00e88a30bba42a228a0711b2cd8e1b2991264846cb3638ae681f44ff2c58b9a547832a75e86ae1b2979a13f5c6b8b6811a68057db33a9886624559b0a78b925f64593258859225951e70a790e9439d1e60a790e551ad59a0a794696ccc29e5155a974c1829e49d5a774a7829e499596f563829e51759574c7829e49f594b1c4935160eca028118ff956ecafa56e574b0ac9931102deee2c1922a996a42a497812a854a476102566f1c496a1530d58e7cc9599173d66e493436ba4a9a210cfc33e1738e16530833e1738e1671a8369576c1a625a481758d8aa21f58815444c03a9339d55173c5ce385836a0cf974a77591122069cbd444c7863a7a4a63428cea65986ae2068722444910e56495260648aa21f595da98e98915d2c36a38587961138e160da85ce1e687960cf996e20687228b2952600e863e1059fb62c18b969ab9cae13a45cf385836a5d29dd6173574b385836a0cf97495d5c37642c83b61e9a1855d2e24e3be5293206955e1c395253c8c81a5494efb20693850dac33e3858efa49e8f2253989f60da9bbe4d7871252d833a3399eaa83594ca5b48dda6ac9b8e53a9f3283b94e20d38b12285974a7e84f233c885222408efa0cf8e160da9bbe4d7927a1c48b021c894b651f878610594ca8358dda1ac96d26e399da2e0a62a4008ffa3ca8f6e3cb87fe9a98a6a0d3975660e4f233be833e385836a43592921e64efb0da8e163be836a6ef8e160cf8f224938f6283593065b4a2ca00e4f23385836a0cf9bbe9fe87de75f833a20fa0d677b9cca0e183de1ac96d2086803a92c89965ec8d8e5038a0269d436b3c88e160cf836a530d4b61c4a24e4d7436b3c88e160cf836a72f94c259bc7124bb54c30d0892a1c48fd25a88b067bb925e5a796a6511cc82275436b385833e511836a8939385511c33e893924d0dacf22385833e0da508339f8e92820a7ed0dac3764208b920da94125118fd10dac3762c5836e0da82b20c3a0be0e84f233c88e160cf94c20d0927a516966e1e19eaa3a79a2a194833233a81da73798fe686995693b8a4e0be566f532837e1eda02aa538e9a5389dc67bba49653954c30cf8e16)) (q (packedGroup 6 0x744967d0dae7aa00542671df878a018836a1fd883623b87ee33a8b922bc892641a906e4e0a2e648186069c093fa8408d0a4ff9b5a6c0819227b85da6329b6a0999929249cb929d1a2ea4009e2a2ed8bba276a8962499f12413938e4e2a102707a4c207f9c5a8f6492704e93925099432840a2e523bcb92037940a4e6837a376a7423fb8ee213c873a197a0d520dc7f62e4836a1e2877e20d88ee33aa6e61818f8e9c09a1a77193fa3428df65cd980120dc36a1df80de20d48ef9b988e39ea8e41228ccea137483750286df1ed9721137e74a9b9436b01884de2e4878a1dfa6e65ec8f8e0059d62771836a1fb87f620d86de4818cea37f8df62cd8d820e9817aa3c987a34283f63118b9e340a2d22ff88d520dcaf61e2877e7c2831280e883617c85da679a31a68748372bd9f0a0c485c280e46df9b98f927d48f8e4659dc6758957e33a903e5cd8b9e37d9ede1a595790dae6e63e39dc67588f8a3b88b921e2837a7df8dda87c9f223608dfe14e82b2151873a19786de1fd9cde8fb8369137c78a137890233c88173428799137c77e03784de5c08cea1238016037877e5cd96f63208cea1e287f622844df20d837a77a80163768cea40f90023a39f220ac84f65cd878a18180de1fd84de1fb9a1a205a232340a342791888332c8e11137c3fa0fda5fe137920e45048371e280de34299a61e6c6060f940631e2877e03780621e688364f593be220924120dc0de20d9dd23e39dc624aa4964b448374b987e6594479b1e280622408d0a06481ca33c989117ecb0a20d44f72e79611018c4f60188b921e2877e03785fa4f593be49090562e98a063df8af20de8dda9ea9f7e1988f8a3e38f920058d8a3618cda3379d627d497362e7a1f24f1817a05f8c829d588122258a9e2188e2917ec78a1df80de17e92e64b48f7e7dfa7aa3e38f920059d627d497362e79f221a592d917ec78a17e9be23e48f8e7588a062bd877e03797b200597362e785ea590866287c9f22336817a9d587ee1fd861e1c89cde0d69cca83245fb1e2877e03796525ec80165cd8b9e59c87ca1fd85ea3a18ffa7c89fde0ac8d822a49e3e2108ac696386aa1c8835a740822258f45eb28080ce3cb9f5239d85f9018c4f61df80de01885ea2e4879a229d1763e39d62771961d1e6c0de1df950e50240631df80622e48cea1e680621fd8cea1e2848e0059736037933a3208cea228c606205c3e67339a151ebc6960d39e723f9479b7748f8e3e49d627719f529d0903e37d9ede36380165cd8b9e1a59309018c62a06187f61e28cea0f98d1288c9a122808a0661f878a0379bd61c880165cd806298b960e13a86c60da47879b99f7e27f80ce3e49f5239d834917ec34a1ff45eb49884fe49244f71e2877e03781ca34284f600587f617a92de59e96469b98a067df8f8e3609d627c882b217e8a3e2c28a8e22a861e0da45fb1879a1117accea57b930e4d084ff99aa74513dc78a34281ca1df84f633a9202123925513dd3ca8b29645131df3253b444f9dc8fed0f0c37661143af376837a38a433f0cf9a5603493610cfc3420329a550b2ca620a782c60b242d70df94c9077e0ca81d40a70299c55060c85248c40df077871e0b581de0a781820378e164d2a49a4da833e1e582121f695c617e93650cfc1de0a780de0b581824d28e1611342d7077871e077829e06080de4d29dd607780de0a7923618d81824d28e160cf87964d68ef61f7871a835934e1ac96d212f936e36387aa6d841df0378e16077935e94c818238581de516844e0608e16077945a0b596d283542d738581de037935e060945a0cf99da1c8947e3bd9a2a83584be1ac9a21077ce1606080de07787967759cbe7759385077ce1606081de0f082d613187863a78cea123803a2948b965ad8cea385833e56481922498b962c18b929ab9c96a1989ba0ac83ad131ce16077833e06083c20b5844e66e9576564848e925803a4008e8e7c882b281c811e1c89525115c9c62e48dda0de84c50f0c1de2e48e160608a360b583c21e18de60848e9e4438cea123803a5cd963665b9596320885e274a47e54d43c30778e1611381de38582d606095768b29dc200e42d70778e1606080de1139385077ce1606080de07787863798e9e33a83c23429886072975a0b5848e00e8b965b485ea4a79e8a56443c338581de1e18e9e33a80de0cf845612383c200e448f3639c91115ce1607781820378f624e141df385818203781de0b597b200e96d283584550b5cb9213d41df385879a06080de0cf8b9a07797b200e8b06764973613f41df2e68e160cf907e41d93863bd833a16087de028a7fa31a9c86452a09e116812a7118b12094a29223b4183060871e03781820ec9b95060c0de38581824d7a532385881a3858182037927a0b587863a78cea077927a4d79eee5388c8227594ea102c6661f5a58e49742d70378182385935e53297423858182532879a037833e0f09921060c0de385833e0dd81821e5840a2c091120c4881a0309c96) (packedGroup 6 0xc9705094ca0a094468f17f868d33bcb964a3429789e829529ec06229e43cf0f389b12fec0629584bcb01891f12f0c0623ad4b2b2ca9135142c0621424baf018a4192dcc06271d4b030379a2d2aed7f62f049c32dc89c12a9cc0635f4a4f641a0f9291cb929aa46633769dd23e39d623e28ee22bd80620dea1ae7c8866205e82b25414a3301883f293aa539275c0e24ef4993281861e096cd6a3598c7633684ea09685a9016c05a6ec498f28189fa4c249271c7935923bc8ea284933e8a181a5144c5124c348e33639405053c7b605348a71fd9879055c322055a0920db48a308680ae1be48372b782c60fc47371f18eee3ae46ab210a7550fce8266a243bb0389299053c37a3768ba60eea79e94e8f8a3e38e1e7238ee21aa82ce0ae95461cd9c0a05383f20c68f851c9ccea1e28df67668725200c3fe8719c451e2ccea06489ee82d43470d18725040c10213a43470de83451dfcdda0de8b7a7748f8a3e38ee27589dc67c8a1f27f78dfe0ac817a3608ab91acc7de4dd9cca0a546af2008a460eb43db0f683de2b194991aaca422e08e2113cc2ee13d4063018808b0378e19018c0de1df878a018808a13c94ae5258dda2bca2ea5288f760efcd8236383bd13cc4f21e287ca90d832a70f89067db86b21aaa1121fd80160d68ca68d68d8e6b8848a6dd44f31e2877e1f2832a70f84f23df8f921ab92d27db9d7a0db80162c680c231996411abe7aa7db801513cc32a1f29c3e1e2877e03792e65948dda0379f6e75e836e5a08b1a0309b7e60e96710c2c32a1f29d4e8c5883d099c2b20bba1260c28015038cb92229408b02280621df80de13c94de2dd8cea1ab927620d80160bb80e29be947a09994cd20dcb763638df64009e2a3db8bb69a9a93653346af33a877e03794de2bc8b762818bba3e38f167718dfe37d8b2e363883600544f301884f21ab47eb0ac82ee89280151abcdda2288dda0228062037928a33a86ae697946e0c8836e44680c200580de2e0a62a3fe8c6653f8b1a75e46af0ac82ee83b80150efd0060054267188a701022c06213c83be018877e02286ae09989862d2951e1fa45132e485129b947eb2618b5e2d287ce0c883de753878a1dfa43631ca7fa20f86b21aaa48e02b87f67869aaa6ff81be7928fd5099c2664a646af1df80de562931a47691d61f389860c883de33a862a2d28b62a04951e2c68df638496f63ff8d161fa45135cc8f8d0efc3be01884f31e2877e90d8c727db86b21ab86aa00587f6844836e363a3e274da2321449aa90efc3762e480621df84f23df8f8e7589dc6465a6aa1b9930e33a83be37d46e73df8f8e771933513cc0621df80de022931a24a86e65c083bf5478d8e2e78015022c06290d86b21aa9f6e00587f6363a616688853e67340631e280620229352037878a52b8b762bd877e52590ba42da2ea52884f251388e249ba2e60ef9dfe4009e2a2ed949ea289d7d0efcd8236383be00548e31e280de52b877e5258af68ba94a23769be23dd8f9236380165cd8b9e1b1c5ea52744f31e2877e52580dea2694ad022c6c6018877e037808a4dc934a4d68af22dda7468ba90024d99e2a2ee8bb628189da4d8923679e9369022c6c6018877e13c94561df8cea1f380de5378b7643390ca9b984de3e38b2e3c59dc637d8d82363801620d92768b982f21fd808920dc77e03794de18a8cee9c094d25cd94cd13ccdda1b1806222880de51b80de43f90fa1e2877e20d928a8b9800e14384f218187f6679483733a878a18a83e634288e21fd8835238c0de5cd8b9e53f8c8228085ea3f0a71d20dc0167e294211b1c0621df80de1b193724d6837e9b98f8a3b88835228cb7622848371eda8751b1c0621a6877e03794de9b98f8a7238b760c4878a33a84de2cd8dd690783b61e98e121fda31a18185da679469b0df98fa596426f2e29215099e6e63e58fc63e39dc633a8a0637d8dca9c64063018826609b878a03793d62bc905e416877e4efa2ea4f286c64dea2e69ea9f7e1a680151b1c78a03793d62bc877e4ef88e29e7426f099806220d898e1e2877e5ec801629488ee4569152550a2e61f392060bc87f624997362e784f606c96762108ac648c8a921c883de09b86c696e8359249cd0a5918ce624948ef1e297b20059dd23e49f523e39d622e48dda7df9f2287c84de36082b205e88ee1f3a89633689922e7a7762a488428b949931fd87ce1e2a4668b9808b835833a20f9e921aa9d020228a920888bc9263c062099878a20d877e037917a594917e555a2ca1f3a2e648180160bc87ce1e280de1fd898e2e788422a486b2835498f34299a6249da5268685b267e48ef339954e5cd8b9e1a5954920dc266018878a20d8af60c4a03a0dd8b927748f8e75883a6050a1260af8f963f19f0a08a877e1ed915645385f207b81f617085da430964a7d88e4a59081969308a1a27b850e67c48370c483762e4878a1df80de59497b2376965a0058e9a7589dc60e9a49637f817a59e8cda5cd8b9e59c933e))) (q (q (packedGroup 6 0x77c8b6283087c60c8883e7408242a259dee0f79622005a1e631c80ae2d79d4e89e87be0d1867e7289bf27a38c062a982d20c2a2128bd808270da8223e3890e85d4347032a43677c8b6283087c60c8883e740824231ca8961ef8e861ac84be40b836e37687e9090c3221f183de77c87be1cd9d3a8bf40cb99e9dd609087120328012090834620da0c234588b623989c28358b7a7748f8e758898a0dc9df20e08b4a0e1a7b27459fbe703a2d216543832709df20e09ca22d2838274ea5769c5867d0dcc0ca0d1824220d80128308d1622d88e6270a0d62bd8b9e0dc82b274582a697482f62a08bde2fba2d20198c9a13a83f222743730328346090883628180128308d1622d88e62de9dd23e39d6226280ca2e78012830a0d62ae89c21f3833a74382420d1884234c88020dc83820e19ca27038511270c63a20f48432fb8d2e545867d144cb9e2a4880621080427328af69679cda1448599262c0120ce87ce1fd9dee77c883e89e83de753a0d67328372740867e08682aa0e88bde2a9a5420ac841a326a3aa2a448e77748f8e77180e25899fde9258d8258c8a822e79dd23e480e217a962d22dddd23e58fc6005910a4279bf1227c72257348377748f927d48f8e7718af64ba83f27f7a49620d92f600593b22e788b5200ca5256c46e73e28eca5b24243775834609086e62de8bb2200924a36495be24a8f7e2818b364ff8f8e3e48b9e7589dc66a483a637d82b205e8cda752a7564fe8863204a381200e25209046e776e8015090c34603293da49186e600580121f39f7e9b98af23608f8e3e48f960fc89f27589f523f182b24f9a1f22e793b22a493e2384881227f8d167d88c82090889d1b9c0ca9ea93d90d1cbb238680ca1b987ce0048bb20ce9d7e7a4a7fa775a3867c49d0e0dc8d1621881d604e9dd28b98f8e7588f9e7748f8e7588f8a3d18af620089c25a389da0d19f22a3289c2262885e5ac48035a4a2ea5af46e720080ca1f380122de8bb20ce9d7e7a4a7fa775a3867c48b5621888e627386e62a58b0a20e9fb29ac4a970758d162de9cd62b58ada2ee8f8a3e38f46771a26e92594011b9c6e64ff49cf005877e70ea175239c9ee2769431218df1204e833a743a2e68e182022d78b56775a27a069a8a27358ad62c7884225ca82232c8f828bf48030328af241890668b98b7a75fa7fa775a3867c48d164f681d64faa2ea27693e62eea8a23e2a1924f8477f2de8bb2005a21a364a64d1b9caf293146631fe86464ae451305e8fb683d43db333a31a83040cb032a679096cfaa44f423b36082b205fc65e1b640cb3d887ce144817e08e80ca18e8416281a3ba3e58fc63e88e66018861e281825a3458e128158de2075a8062a589cd0e6cda20bc86e1032c9a2032823a144817e3158a068ee8f8e70d822a0ce8ef61c895b600e861e29491ca2c28ca604d95e632080ce61540cb08e8512281a3ba3e88e663e39dc6758817e1f38b7a20d9fde00e8d8219883da17f81d609580ca05c423b144817e08e883d0d5c4162de835605ea98e3368dfe37d8f867b743572de83a60e68b360ac8e3a3dd423b18e87ce08e424787c8dda37f817a3aa423b1058a068ee8f963f18fa23998f8e7719d623e28ee20188b7a0ce8f62a2586f219b9d02197823a41b8f26264861e2f68d168dea05645281d63cd93fd08ec37a87c8dda37f91c61ce417f144817e08e91763e48f963f18f8e70d80e256d803a1f39d760ce86f218782463458d26384964a2d1a54217a9641091df6280496420d5964508ec7ce0188f6a275417f14491763e49f523e39dc67588f8a281822a1f380622de8bb223987e6376a1f27c89fde37f817a05f82b23608cda3388cde1b983461c8835a1b8822a0ce8ef674084b212d824608ea29e265a5423848a3e79f8e591b9cbb22e990564f28af29ea8d864f493b22e793c69d58c8220488962a788620eb451314486e67748f8e70d8df220f877e2004e3b36086e1200c7ce105863a018833a3d8a8961bc9cca740902e19a866e56d8f2600e8da238e82f257288027118152165477f105863a1df4f273038a337918e123328cb216645131b987ce0188f263938a323da9dd23e39dc670d9d622de92d21818cea40f95b6465a7022cd9ede00e85128bb930928cc33a3bd86f2197837a7748f8a3b88af60188dda0fc8a32702873a12d84b216c834e6134f271b98f2675d8fd21c892b13f4ddd23e39dc61c893360d64f8736082b21b846e71b98f6237c924a2bc883e1058a313dade4272ca88d1b9dd763c986e64924f273bd87ce393a9591b9c6e649043af2e483ad137cb761374f1f01896693c6c0627834edf0379a3d108c0621084ebb01898a13adc0629764e8701885f539cd1266b54e4f018a47938ec0629424e37018a01d38ac01651a40db12d80d9388c0627804e1f01898891b6c0621b646e301886e11b5c0621b546d301886d11e7c0621e747a301887a11e3c0621e34797018879535fc0626bf4d1f018a515344cff60bd4033) (packedGroup 6 0x7c28f7e3e29c8e8108f963f185f207bc5c27d841433df8f8a7238f8e75880062e78b7a84983760e9a042050817a0af91ba46d81d624081c207b96ee43088ea284933e9d38e4a32c8fd6148a7d505fc31a0dd804e3df8f8e7719d623e28f460018b9e2de924a05f80124f68d9256f83a20e98df62cb82b205e8cda1f28e12752933e345831625f940105fc0061f281fe05f93f907fc7ca41a906e3df8f963f18f927d48f2e3e28f460018b9e32089fa0d582f20b881fe36e940107fc8ea28488ee07f9f8626c4357320906a41b84f684c8ac22b19c8636e9402284a19d0c6c30a01393824a6830a1c4955a00187ca0c68b0a752882a2a08a261af872256ba282548431b0c287125568f7e3e49f520018b9e2de957a1c881465488f7e3e39dc6758830a7b7835640f9541065cb0a752882a2a08a260ac831905fcb0a752882a2a08a2636886be56b86ee23088c6318a451013c04e2bca79e3e29c8e0018a625968e41051c9fa3208af21eb404f2bc80062e7830a051804e3dfa2524ec851a7df41472bc8b9e0c2923a7df9dd24ec83f23e484fa4a8404f376837a2bc80062e789022de8f7e4ec9f7e0fc84de3e38d820ac8cda75883a605e933e05f8af20fc837a2de8f7e3e39d620e9804e3e58fc62e98f8a1ab8ee27df8d863628dda137830a702873a0fb814614e8cae0658e4a17785b23899f6231e959e27680e1146c3f23e4937e55884fb7d486950eac0621fe436b0fc958694e43530ca8c7284191c90c6c3521af80c27f443175a293fa0aec51a77441e71c8952d03dc72254840230089e25038da8e2ef40070059dba0da80162b78b7a07980060ea8bbe3e58fc63e38f160ae822a0c29102038861e54f87821f08de636b9baa7cf831a20495622c684fa21983165599c1e282875e03d88c513ec30a08a956a08781e2650444b18783190eac0067b082b90c6cf963f1a6667d843172818b7a0628ce613e8f362488d16346426718ca189001c31a0c5826646080162b78b7a0798bbe3e88e663e48f2e076800680e431b0058ade2de81e62ef8f8a723a02a0c5c2660058ade2de8bbe3e39dc60c288366ea9fdd001cab60c683162818d8e7cfa37e374a26a31f8005099c2660dac2ba00581e62b78b7a2ef8f8e3e88e6670d8a0685980c29b6836d0b3e57e3699c82946426700581e60c28ade2de8bbe3e39d62099836a55087ca0798a060058ade2de8bbe3e58fc63e39dc6758830a0d59b7e5488dd650d9f910aec0162b781e60ae9bee0b383aa2278f8e758907a4ee878236ba6850eac2ba07980162b78bb26fb82ce0eaa07a4f643ab0ae80160799bee0ea80620058ade0799bee0b38f923cb87ca1fe817277e88e232181da3748ab680e43ab3e39c36758907a9ea88410b3cf9239d8f8e7588f8a72383760b18312810a6ea0e742bb1fa830a005889e4df9baa442426708a830a2de909a0ee41e70ea80166fc9d96005826622883aa6fc872636b877e1ee902a9b98f923cb90262a88d163e58fc645c82ba0b382b22b781e64aba4be4bca37e27e844a7d8477f0bf91fa65a47270c29dba4a543ab00588a21c989060ea82d21df43ab005a14e0ea477f36b82b28448d8e329849e6a0472700583aa920801645c88a20998dae5e480160ea9bee3e39dc675883762de82c641890662a88d8e1c993ba1e086420e98df66d3817a3368d5216885aa6ee85028cf43ab1df8906099981a1ee88a20058ade0c28b7a36b9baa22d82d229c8f7270d8e923e38bba26e9dbe2cd8aa231c8c6a0eaa16a1fe8f3ea6043ab0ea87f605e82920a681168ed48b70c28b7a54f900a558477f22882fe09980160c28dae6ea910a4df877e85a8f661e08ffa3a99379079cc860798dd11f3c06219987ba79887ce38848a322782651c9c3761c941e72ad8dc236fa14680e8d1618481ee0799666358489f1ee80627988e220058ade6fb8f8e70d8b7a19987cf9cf8bc9099c0160da826622787ce0dd8dae7da92ea2419f6a5a28d8e45c8c820ac91a26a047cf0c2929a55682d27fb89fa1f3489f20d83767daa1ba4f648370c29dba5564267005836a20d889e6fb8f9209991720ac836e75e80c22c6930a263a045099c7ca31c8bfa3938642099489f0c2929a0c28b7a2418bfa55e85fe190a70233a954120dc7ea005836a6fb8f8e70d883656d924920dc3761f28835210d5b64ef483700580626e488e21c9a3fe4ef47eb005836a0c2a1ba4e042670188016099836e29ea3e281b8ecd1f3c90655e47373219ee1144c1d692e8a1a3349b5216d9b1d0e1c80221d9f410e0cb7a2cc437339485a90d1cbb627e8c8a6a3430b02ba67902fc32202f4183002802234440cb1008be60fd8c0a36986d502bc0ca0c887c677ca89677b83de588801602b9dba7a34157281a95102bc30a03283221f183de77c8b62830883e753a4367408242228899631c80ae6ff87be703a1e6a259dee58881d62d580623a19e1a1ac85fe27084b22f88f363408156060a32645b430b032a436)) (q (packedGroup 6 0x59399710ead81600842bf1c4930105cd46e514a25251540f7281a3b9008c0f605ca82a00882be03780620ea804e14443ab0af806203780f605ca82a17042bf03d817295840f70088e160ea80f61c8804e1f28e1620f940a4e682be95240f738583aa1c889a20088e1695280221f2883e38580f62a880b619c89a237985faa0a878200183ee82a82f613e821601c809503dd26203d92390eac3aa20f80221c883bd14ed276499a89a4a243bf48d935a4dca43e4d243ab0088e162a88612345872248d853a4dc405b4c681da562402300881721b687ca1fe83aa03785c201395de57d8d9276ca4860ac8059008ce1620f87ca008405b4478015008c6da177805a31c83be71b8abe2c3801645a832a0dba3e26ba802281b86e2a0545df1778059038caf22dd80e1177cc7210383be71b80e62c39a4e0058b821ed946e499945e0348bb63198f910efcc72a1a8b1a8f3881e0ee405b1b6805a0138c72321958a4c6840e0769a4e6439ffa8ed99f61779a7d016d4de49da6e63e58fc63e49f523cb8f8e70d8af24318c86281863235b8d6a3388cde3398d165348e12004817e0ef80163e98dd29708c8e3488dbe01646db0fca82a1d98aa231ca3d28f386af3cf836d1a5cde673d877517ec7821f08de60c545f32b0a0dd172cd5a68e45c351d947a894948d154d40a1c4969914ecb762bc8c86038ca06038451b2d78b4a259858e258451357787124ed44a312784a1142c93e56944fb01998f50c5c036007800e00b831513dc9da281928113cc61e0768a0663f9eca68444df8aa9cee8a940f700180f60fccb0e29483bb0ca91ca31c40f701387821f0901603d41ff5e38d762c840f70138de61f0878203d80060eea5b605c83ee82a98f601f80662a8a3ce2dba49279683f22a880063298eda3b08b0a9508866863830e26e81fd0fcc72249143ef05c87c21e082662a880b60fba1529619cc234c92862db86ea8f4a5420fc43ef294a85a0fb8b6e1ba91ca8f48b0a0fcc49e4eb43ef73685528a88a910eed81a013436b32184a10d5c2ee3478b0e199a1de46983661b48732142a3e90c6c6e205386d9099cca63b68bd609943173a092fd099ceda74a85f9091e14272689b5079c6b632a8a8d053c6b6a394143258a20225940f754a804f03d814e3768142013830a89484de339956503dc0067db814e050804e03d8f5637684de9b98f8e758a1f20de8f8a3b89f7e3608af20fc82b21b6865e1ce853a771830a2de954e09181e5053c142013830a55f814e0c28316556414f0c281429b98f963f1804e55f8f8e465954227b8ce66728bf9050c14e0998141053c142053804e9b9a2523e29c8e0c6965a4f9431b3d581410c5e6e63e39dc69354143050a6e63e39d6200198268494143013814e0dd81423df8f8e771a4d63e58fc63e29c8e0c593d9099c3420018a6239a41ff076a31d053c1fe053417f0bb8b0e0d9832a29489de1f28c727499c8674f845a8ce8bc61b88da205f414f0998f5601382669698682424908e2bc814d099c2661f280062de8f7e3e28f8e3e59c8e3d191963f1831a4ef89ee339a61a500836a076924a19083550dacaf22dea03a42c830e95093fa9d685c69c043575e5851217293f90c6cf7e3e58fc60998f8a72383177c2953281042f32f68bea28c42bb28688668229581099c04e9b98f963f18f8a72393fe2bd831280e81d67c291be1f2a89600185f207085c207696fa7d8930e5baa4ba5608b42a3341435a382ba4ff40f70c28f564e3404f03d8012099814201380062e787ca38482f24be97750bccd160dd8a0645d9abe3e582b23f1861e7529f620c5426709981410b8c68a66c414303d80062e7830a050955a3df87123648f8e4e082f26a441430b8814200142e303d804e0018b9e0c293b289495621e1937d099d19e01340f700180f644b80062948b0e13c82ee2e792aa3679d4a05fcd1e1f29ef231c83667498c6e3b5887903dc17e03d804e2fe82662bd831238f42670138a0645d89d63e28fa23e581727238f463998fc67e481da79b8d1609994029c493f903dc30a013822a4e083ba550847603d42bf018a53505fc0622ec804e08a80064ec8dda0de8b9e2de87caa259a2e281917668d8f8a3e38a3a3b89d62771a1f27c89fde37f817a0ac8d82336a77613d86da197866e1ce93c2051c5de690404f2bc817e9e78f923e39d62051804e0018b9e0af82e284982f30ac87ca5dd42e32c38b9e0ef82ee7528a864c2898e21842bf0018b0e294835107fdf6e00141970bb9d7905fc146013830a4a6830a0019106a0f957a2c38b7a2ed8c8227e8f8e3e48f2e7d4a1320ac82ee5568d926a44147001804e050cb0e2bc8369013c31a013800605f81420dd80123df8f8a723a0420759f0a1e98f963f18e12345814607b8315051ca82707a6b5050c31a05f804e3df8f927d48f8e7588f8a72380062e78b7a05081964c28146849419781081d670781c24c441437c287a60c48f7e3e48e762bc800607f819605041ff) (packedGroup 6 0x200a8f90e5c24201387ca0048e1229482aa2b18ada25d9a8a3e39dc60aba5b61309a3a3728ea50d5de5a29d92850abc7f61d08746373a8fa24e98790aaca5200890f605587f666d9b5e6208cca1529e5e68f8b9e342424301387ca00480220a581762c282410a5d8aa10c843611e8975090c10a04d8ca601387ca0048e122dd802205d8ada25d9a8a6c58f8e33a9d627718df637f8b360e98a46364a9124ab87f6128417700890f61938157008a5b636a987aa5d87522e798b5042ca522c3835205d8b0e0ca8b7600887ca05f801243d8e12345810a513926e2bc96626a294a63e5a5423f18156527410b042a1e60fc410b01382ae1f28e1231c8a522c39ef231b80baa25832a7389cd6266810a0ee41772c38a520d481762c3832a2948b7609087ca05f80127e88e1234584f62bc8bba3e38f967718fc638099aa3a942432c3832a29480221f29ef231c9ce221c82421e7a7a5090cc722948b0e7bc80ba0ca9ce21f2817e0048e128f3899a735802243d8872a2582ae04242272dd926a52081bb33a862a9c041770fca1e601387ba0ca83f27408b0e841a8960ab80220d58a520049ef231c8aa243d9ce273292a6266810b042839205d87429e941af2bd8aee4d840f72dd80f5068d49251d94ba188834503dc0f68a3923503be2a68aa83321bc4023106878201880221f280ee835a27a7c48d7903bc41a01880121f28e12345a89603b8782037802208981ae0908b921548dda06895724fc8f0a06e96ba32087b64868fda693865e0ac8c5a855a58e0888a8d06ec0de01891aa376837a2e48bd20ae96c606e96cd068c71201880de1e087ca1548dda0de8b920048e12345a8960088f5a3648fee4008ffa3ff9c8e3b88f463db8f2e3f19eda005829650b8afa3208dd22ad80de4e68dda0de81a21ed8d629a783c50a5d0a62f482ba50e90f2510424310680620378295089c41a01880ee037a54a06bc41a01880ee1e080de01383be0fb41a333680de008939a50b8dba33982aa510943a60d801503bc41a01880121e080de00887ca90d8c72a258e125fd8c6a0d482422c3822606b81b60688ba20e58f1e31a80220188d3214ea1120a980ed14ecc6a8f3a3e21ab42271068062008878290d97f60d48b0e00487ca3848c7231a82420088062190853a8448116732a8d6208822514ecc6a8eda3e20a145130dd9dae89744f34e585a913bcdde8234477286a455113c8ea3ba44470c4965a5338c820eaa432171a751106d1b200843ef51494c64d5a89a52c43bf89487124d643ab27ea7590dfc70e4d342f307681e251942cf5cea5d50afca0a5ee421b9e1a14a20c41ff2c19c9678b89ba99240233858021065cb0606540f33539b45038c0fa957405b03c8b25008c02211d80e20ea804e00887ca7328012384863a1fe805a0cea27a835837e77c9e9274083de753867e72897f61548b5e331821a26589a62a98ad61068ada07f883a0059eb23c241ff2f78c9a63084ea167a0ca164a565016c04e1f2805a55c93025a6861e1ed9a09016c04e016855207f8b921c48e961139399016c7ca0048e1275797f692180162c3911e7bc82b274592a63649db20169915042ca522778b0e0109ef204282ea7ba42ab2e482d2366a94107fc2be49841731b882a61b540e300880e207f837e05c90fe4dc82f20b3417300880e207f817218e8b760aa806210580f63e88f963998fc62bc83bd0bcc7ca0ce9c861058062740a896732863a0bc8f264b08cfa30f8c2e1b884ea0199c46097a2390efca06264861e345a056075a23a05ea70d0aac7ca0048e1200880e205ca0d6732861e2818d162dd802218e8af22ee8f963f18d6a0ce9df21fe83de75382aa08689963729b6d0dfc7ca0ce9d028359cca18e89863a187fa89ea1e67538b620aa867e2f78aa6326810a5e741ff05c80e23bd84461e09fba3d88aa2a2387be0758d1613b81fe0a5c2ce4dc41ff1b980f505cc7ca00880e20ce9d02835a896732863a406928a05c927607f80621059c8619a82f23c9a37a30f8c2e1b884ea0198042711815288e41ff4a2a25249c417300887ca732a89605c92363d8871249c417340698529e887be0a58b0e49f927649c9b5600540e300887ca18e81fe038a82a2fe81720ef801238484f20b3c71253140e307f80221f29cca18e9d5e0df80e251b94de076861e1ed99261d7a5d60b38062105a2390b3d4c67288d926d840e30df81fe00880e21f29d5e0ca863a0b340e31878a061f280123848d1687981722fd99e2038437f1f281fe0089cca18e878217e82160df946e0769f590dfc0221f29cca17e863a75786722a8878231c81fea258d16281861e8ee8fa23e58e663f1899235a841a12e8042422a36907fc02218e926607f9236a0a853907fd28a2dd80221f2863a0ca9d5e19781fe49d837e1ed83ee0b3c06205f9c8600582ce45c82b23ad43ef66aa60d07fc7ca008832a7409d5e406a896732863a1e09eaa17e867619c9272010810a10684ea0bc8f2607f8c2e)))) (q (q (q (packedGroup 6 0xea94cd049cb762b68b0a6a28f8a3e38f967239dc63f1a74633a935a1119455040cb9e732a896018810205d84261b3880620a81861bb86f2114833279181a623b8e12714901d040d8b670c8b622208d0103bc03254a804e01880221f281022b68b0a96389766a28f8e0399dc604980ee34281760968b46384a31a8f381ce40740ef00c952a0408b0a01380e62b69a8a3e39dc604987ca96380222e7825a03b41270138b76055410300c806254a87ca008810234281ee06881262d18e1205380b5068c1a28c941ef8c681e73338e11068e3fa8af414f1ae814d061c6ba07941774b29aa1040c10a000803254a87ca0138b760088b9e04081ae6a280e60498f8e77180ee055c5fe33aa74690c94cd03bc03254a804e018802203b41273ea86cd040e73620a8a2656b86ee1bca1b623040ef32980e68d8a3fa8d94033042802200c818600081261918032042810203b8ada6a28f8e771a7460ef94b103bc7ca0048e12008879e03b8b9e34283567f2a31a0e3901d03bc38203ba9320d54103000812600c810a00887ba0558ac62b68b0a9639a8a3e38f967718fc60048aa2345810205d871252ea2ba0ea41774d5a4d64d9410319c87ba740a89619180222e781020bd83567f2978e0a1410398b8cb20e58d02464a5de2f88101049c03204281260ef84fe52c412700c810a2dd80220498b0a2a88d1606887120df41271eea89600c8002042802262a82be2a881261fda2be9f79c9a46482664a18b6e51d41272a8802262a817500cc002042802201387ba0aaa8960498f7e3e28f8e3e58f467589dc63f180322c2a58e73286722a88d1607b82ae0b08d92417937a4f18df69348dba33682964f38b9e069933d07bd3ba54f962e7c281ee60c439732c98c500cc0220428126000804e1ee80310abe1267b795be54f4033a2582be00c82963df8f8e7589dc60ab82b29348d822a38812364a2ba27b9c010abcb767b7a25900cd116a258b9e03ba15296182ae747922a2f7a0c600c9c590abcb9e2a8a1529618a7e7d58d310a1e2d244c412700082aa191804e1ee87fa0048aa20a18ac69639d021d087460ab8022342804e0498e8a16c90950a1c04e0aa8002042815700887baa2582be1918aa21fe81567f283822e782860e3c4a663642877e3874a81986ee12d82850e0dfca32741572a880220559d4237342ab008810a0aa835a1c3a5a10d5cb3a6a842bf3428b9e445998288ca2b670ca2aa8a98c0e712838e32f87790aac10a01387ba0008b760088aa20aa8ada25d9a8a6c5a3b63e38cea7589dc637f8b360e9817a0af84628be82861fda7050afc8a66d742ab00898aa01381761fd99b60af82aa342a2be68f9d4248742bf3299a3a12786a2461a3d505dc7ba00887fa0558176373a9762578cb262e41771d29b161bb400304280220008176091d52a01394965138243a26935105dc002042802205d8187652949105dc18600087ca0428022013824205d87fa12c89760af41770908022042800205d804e06187ca0048e122ec87f60918ac62c2a58e25d9d021d180da0ab81ca2798a3e66542470088242042800205d804e06187ca0048e120e082460a59d021bc82f71d182ad090c022042800205d804e06187ca09082be2c283564ee953e521962d0afc1760048e120af82aa0e082950afc01243d911605d8bb20af801243d8e122948b9e6a684de726a9321aa96f1090c022042800205d804e1f281860048e122ec87f60908ac62c2a58e74087460ab81ca0afc9e628f9f4a0a542af2948b9e51c8f1e34c424305d90f60e082962e782420aaca82854a586a4c82be34c4243090a0e90a5d6321c493c9090cbb23168222326a15669a8a8e2798a3e82b9995061c00204280220d6824205d818662a846279a8b0a8d69be9090c7224d441870008022042804e05d80221f280123848a8a008835a1fda3a692482663298a820ac8f7e7098f8ea2b954d05dd2421c492cd000c10a2dd8022000952a2fe804e17f80f63e28f8e3e88f967238f467718e663f18cea9d1935a49d9456281844679b983e18094d6345a7128cb40031f2810a008800203d8f963f181760909fca0a58ac696389765e384b21fe879e1d0867206142970089fca1f282961fe84b2a5286ee0cc978e50f82f62a3429700883ba1e742431f280123848d1629482422b18b0a0aa87fa0d585fe0a542ab00882ae1e74243004824200890f66d782aa8c642977d894b9090c0220aa879d089cb9e70c41771f280123848d162dd80220a581762c28ca608981a28e987f60d541770088a8a00881761e740031f2810a008804e09083967f280022b1a58e25d86725e384b296d8742061c6c28aca8f9000c0227f2845e013812600490f60eea5b668c988212c810e8c28186064a94a6759a3a60480020c3a28a2bda556179a0390eec0221f2801238487f6091a0c61d083ba94a8a82a3e42477f28ad20cc86c22a38a86854a586a3d978e2d28d32003a4ee09187790eeca52a529ce21d08746) (packedGroup 6 0x2ff880a33f8a3605591d2086856e1618e0ea2381a268a9b621ea90cd00ac10200180de04e88060069f6600aa5fa91aa45a99584d2135837100ac04a0019f660a78be204ea19a43880067d981ae012829e006803e00d802a068a69212a41af4798049040c1029198be22ff8d0e3b78005040c0062ff8be23409f65012c04a600919a012c0060378c062f88da62ff804a28d9f660558d0204085866d3404b0129012001404b2f889022ff8cfe0018c06369813a20181ba06b8ce6916a656866804a91a84d66de41bb2f88bfe33f80060378c0636980229199bc106bd1fe7cc91e1001c00638641a3006803e00d802a36384a9001c00643f802202b8cea06b80222ff8be2340801a00d851606e81a219187f608e41bb2ff802200d81ae2f88d0214580ae3018da604e801a203880a8d481ba6aa84420189bc106ec1ae203880a04ea3522fea46d06bc0222ff8be2340800602b801a00d81ae06f8b7604e880625a8a0a40681ba43841af008803600681c62ff8be234081ae0088bfe2f88d0200d801a07180ae1fd8516a43400700880ae00190420058c062f88da6006803e09080620c191aa1109eda0b48f6665d995e3fe854a37d424300880ae00190423018be23698bfe340a66d086c13a301880a2f891d20869c5508ec43a05f41ef0088daa02b41e70088bfe2f8a34a34381a1073d07e0a79049072d01a0a7903506bc516068c02202b801a2f8816a14d80621104187340a77505fcbfe00d851602e416b40785a202b415704e8806203a0d1040c04a02fc02218180ad02ec5a68c980af05a818602b816a04080be58e80ba9a3815502ec0be05a80ae58e87124f58d9245e917e004829e3a78a522c387ca31c83527bc92e602e892a59e95522e797760ac82de76c80427c09651040c0be02b816a0a78e9e05fa5ca02f816a0a78e9e385917a7758d925949fde4008f6e7b6815604087124f5417f385963902fc16a0a781c902bc16a06180ae05a829e3a7800202fa38655540bf05a829e3a78002068817e59480621f281ae1ed95a216d9b0902bc17e05a829e3a78002594917a45f81ce55580ae05a829e3a7800205f965207395561f180be0ce9c8645e917e4f59d4e3a187220d69d029fe8ef67329bfe12ca2ca3fa8c0e0e6815502fd17a02f8e4e7e093d5073c1d606bc7b68258e9a7588ee67719f22702823a7f741a305f816a0a78e9e8c687ca079417f05a829e75d8e9d05ac1a205f94ae3a781ae05aa2daa58416b05f94ae05a8d8e528a692459417f05f81ae206944e06b89da27b89fa52994a279e949d05fce9e1c78e9ea5a93528ee8f8e7b09dc65258b7675c9dfe0558d8205f41af07381ae99d41cf06b94ae072c0023a741af06b985a59741af037926e42d8e163a7861e72787de52587aaa5741a3385800252b417f0bb8b0e7c19e3e1b8831a2f19cb505ac15605f8b06459816a9269e563858e9e0a794a626f94a105ac16a3858e9e0a7926d05fd8ea597416b05a817e51381870a7965d05fc17e08a8b062e580de2948322459887e3858e9e320863619496fe6d1417f3858e9e0a7a96505dcb9617a416b07a965d055c0163a7829e52a40b305a816202c8215053c32a93241275c9829e542410b0a7950103dd18e0a790bd013d12a0a790ad00cc82272640030138032000800600881261e794960539492042944e0908022042944e1f28016241a43631c8e4e32980f68d68d8e1ed9bc9053c04e0008006008812652580320059e9e58a935227e890652741270089d7600c804e00880020018016524994a008890652789fa7a19fed042c7c60428e4e20f410b1f1866103de06e1af91cd03bc01214e8e1100cc002005800600880321f1833a01390b642e926e7759496281a17658a8fa25248e6602b93520f78e8607585fe095834e45c40af1ac883d00cc0020058ade0018b76008804e49b944e6fb8f8a3e39c8e70d80324d4a0da52487ce80a949500cc0020018022013926e1f29d5e00580ae524866600c40af45c82b26fba2521c394960d6a4be112949d013c0020058d8e6fb8f8e7718ea500ccb76008804e525944e49b8af280f40032dd802200080ae1f1833a00c8dee03b8af220f8e4e49b8a062ee8f9205fa0d64d4861e03d94a23399c129c094a6950949d03dcb9e9cd86c503bc022000803237b80620ce87c603b8e4ea5283da03d8d0a072989e40740f700c8002835817e1f180ee393802237b80ae2e7a73603d8f923e39dc69d1935a49d85ea533403300080ae2dd802204294922bc80325258e968ba90025289e2a8358bb69cd949d042c0020ce87c600880ee00c879e004a94a8359cca0f685f60ce87c600884b289e9dee753867e72899822a9a32601ca605040cb0e277985103bc83e00040337758003008810a00c824600c8062000810a00880ee191952a01387caa2581260408d0a05d814e9b98f8a3e38f46771a74651594d298690ce0ae94d5053c12606b92be6a28b463e38f963849dc63f18d169d18cea)) (q (packedGroup 6 0x6a80ad142c50a02b43170c580ad008c02202b4577148a23115cc5226a7456f1489ad515ac522824456714890f50a9c2a602b42870a180ad158c52272e455f1489021156c52239c4553148a021129c522129454b148a1c9124c52212445431489e5d14ec52248145371489e35149c5228fe4517148a931143c5223f54507148a971140c52280b44ff148996113dc5227f2410f148810d137c5227fc44db1488ccd12ac52285044a3148a221122c522784447b1488e3511dc52295644631488f79114c5228fb444b148a3f5111c5229024443148a31910ec5227264437148a30910cc522923442b1488fa9108c522713441f33d80ad106c58e02b441715e80ad104c42a02b440f1488441100c57202b43fb16280ad0fcc55e02b43ef15d80ad0f9c56202b43db15680ad0f2c50202b43c714180ad0efc41602b43bb148864d0eac522143439b16a80ad0e5ccfa02b438f10780ad0e1c59602b43831488d010dfc5221e84373148878d0d6c63e02b43573ce891d0d4d8764d180ad06dc1b602b431b00880ae2a383190ccd32a00a431b0b480150c1c7ba388a73e79842f706c81cd0b8c4161b442d3661987215199926e78a666f042bf68f99b61509a050aeccca0104007001838506ac00606a42af001a2dd0aac00656040ab00180a90a9c0065ea42a300196350a5c00656a42870019149094c00609441a700181a5099c006806425b001a849095c006a0042470019e75090c0063c6423b001a1c1089c006716421b001842107bc0068e441e70019cf5073c00623541cb0018c9505fc0064f040ef00195c9017c00679140430018c0d00ac006010402700880ae0098eba3718029009c02a191a5b61fb802a0188026006805e05f811619184da844802202b832a9b5874220880ed017c02a0458646136a11200880ae1a080260caa6d6208a56201781821e787421ee80ef03b82a20a9a4fd03bc00601081a63c4402b00880ee342818200a8e16241800232996167a0960d03bc1ca1f083f226880ee31c41cb8b6802a00880ae000883e523953a1b795f506fcbe6300402b07281be11780220738eee00a840e900931500acc8600a87f207281ce0db81be07b81e66b341ef1ad9d5d073c1ca06f845e00898ae0739145079c49661841cf117890632941cb00a81ca073811a1178ca5073c19e1178b6e008a2328f841cb06f818668f41c7001869506fc7f600a40e711780e500cc006576402b958845e0088bc200a920e00680221e7806202b80022a883f200c9b1636b9aa900ac45e0088bc200a879e3298eda2c69ea6289811a2b4a18d06ed5920a7946102dc0228af80ad01cc6ee11480b5017c08a006c156008801a80b8aa100cc062037a235006c0221e78d72008803200688a602b403315a8aa21d287ee963805e1db87ee008874a1d58cbe3408c4273a87f6060822600c86ee7f09b1672694727819d7a56b800e25188fa58f4033008806200c405f1fb874a908401b88080628828182256894e1fd802206e9e1278d8d02304801a06089020179a0e66b9a1201c998a6dd869e06840731a881a2685405f060890200880ae01c81be14999f2149848a017997a65f86a2068405f017869e06884123099b2d06fd9be35699c101cc0726b78d5a6b640731499b263569b21006c0620048006008879e35f8072018818225780f600641bb008879e32c81b9006e02224e801a73d41bb1fba14506bd7a67e59765068cc2a017849a221a2763064193571920a0f29bf5061c02206141830088182061ccea02b4183008881602b417f00880ae053860600880628ae83e500ac14e00a814e05f818200880ae061817a008806202ba2ba77881926598fae373419301880de4fc93564f989ee2ca8789060c17e00880628ae814e17f83e505fc17e1fd814e00880ae060818737385663eb836d05fc7f6053802202b8daa00880ae05381561fd818605f874a0189de20b89951061c14e1fd802237380ad05fc74a05f4183053802905fc17e1598182061854a62641871a19b35060c53e308417f3138825055c0221e7414f0088d0903dc5ba03d918e053871241d413b0fe84021f7833a1bf40f716e870a03d41031669aa202b404b2f5a2c100fc0060ffa1c5009c02603a801a0db40375ab829e531401b001801e0604007012801a04e8bfe2fc8be233f80360018c9a04091e247a89ea3208ce600f9bcd040c29e2f88bf200d8006326804a2ff8cfe006813a43a8ce64389c7e00fca1e3864007001847604e4037006800600d913a38640372f8804a2ff8cfe0068006201803600fa42a6f681ce072871e47a9daa437404b001813a5f0803f386801b00f800200880ae0068bfe2f88d0e8d2804a43f922233c819263887f6018879e07998ca98291aa110874a1a3404b0018806037a76e05f403f008800604e88060068bfe00d8be22e7803e01281bd00fc0062ff8be200f404b3409f5500fcb9e061402b1fd81ed001c02a040804a0a787e200180de3018be2369813a) (packedGroup 6 0x2b39c4236c8a525da98be05c41af00e879253b41832b3849206082de0dc41a75db86a65fe418f15197661a997b5043caca2af818e233810e1009789063c4ca10d8aca2afa6a22308282061c02219540772b28abe01d9f760fb843623340770068aca2af8076008858a1378c3a233811ea40407788280760fd8b522d38a5a2b28abe06188ce10f8c3a0728c9212e84de0fc83fa3358b562968e0e0a9a579061c01a0fd8a5a2948aca2afa6a26a988c209e8e2e5dfa9020fe81860e38db229497a2063a4ce067c70a17141872b28abe9a888c209e801aa4083fa38b977e0fd9aa65e8a54e0638a52061418f16d9761061c60a933401b0fd8a522978aca2af818e067801a01da20a129858a1378c3a233a58a10d812200a8302056977e061801604c41875f7852e06b401b067818e0618a222d38aca2cf8abe25c847601a88ce04381c60068e19067c18e0618a262d38aca2cf8abe01881a625c81b2233819e0688ed106cc06207184ce06c41c731181a25df8a5632f8c9215741a7018818e0618a2625381a611284ce6b0824906fd7ce5f497a1069c1862538076018818e28983f62978aca2af88ce06f824a05681a600a41bf13281b301f8659069e58a76841a35d4852a5e841932888e19063c186288802238641872d38aca2cf8abe258896623188c2114841905cc016506829e4db415317193dd051c0625e241330df978902ddb0e0939b4100bc2ee8654027051864601f87f600880b6009a5ea1558536633402768e8022009852617a402719180260088de605498ce1588cbe8eba906007800e00b816e1229e5a0b88132127828a1b8859229482f9054d3322a840b7051807e1fd802202d827e6d740b7051864601f87f6008815202d85766d29d2e68e9a363509a41054c07e1fd80226d780221fd87f201f81461918262156a2be95c81be15da74e70781b20699d2e14581c616a81721279a39051c1a205187f2008a90215b88ea054815a4cc8526108818697585ba83f894a2b48aca2d987621bc41871498192571894a06341530688146008a90223a87f60748f0e257895a05489ae9d38ac22b2851638185661548219054c146008a90225687f215b87f6054a5d615a8236061821b3b38015074c02201f87f68af41a3051807e1fc87f600881d28af80221fd87f201f8146a4085763c3895e2569b4a3848b522d8801214186822409a3668c99b60689a39074c0224cc81d1051ce1605180220eea1e60868146099807e1fd82e30089b5e32f85620e0848a0038c422a080168738ecd051c02201f87f60519b5d08dc5169fe40072e7a74e001a005051c26608687f60088cbe8eb82e22548b9e14d848a005830668e8ece0ac8016051888645c8d8e4ce989608d99150c1c21a09982e225187f668d42e308680221188de60868cbe00884aa1438a3a0e08c42122856205b800e1fd82661189472200801611ea0265da4267053821b008807e1fd98cd074ce1285184d9064c4aa14e83361088191063c4aa0ff8432059a92e0999bf60028ad226a9999001c00602c41473729a6501fc02201f87f21fd85fe9c199eaa3782e2051418787d8a9101fc02208680220ee84ca0748e2e8dd9caa1fc86ee25da13a061807e659818e624407f01f86b673c41d300881d2086c646111830615c41d3008821a2948b9e07480220ee84ce1fc87f6103843a0db440f2949a990dbc02215887f668f9a3a34d9a41099dbf60cd8265086c7f2086a14608680221fc84da384421b008843a05b84420ee802e00384ca1fc87f63818772086836e1ad8821086d78e00587f60be821a3148ecd086c0221fc821a103460373a896d0eac4aa1d681d312a84da07483a917ec5c652d45f700596a917ac46263345df0899f4600a45c70a785c607a9451171c7e277582021ea87de00d9a2d052cb9605245ab05c85a90c1c0620c145c300988190aec3fe0ae457f18580210e1e22a0e1446f34780f50fac9d215f42a73a082a50e6d8a60e6425736882550cfd7120a794f5092d77e5e8852e5f340d708a80d60a7833d029c8ea2e680a5032c0ca03d423f11b83e9035c0d667f409b026803d08cc23208f986a09298fd08fc23ea1445bb12a843a9f845b32b49eea94180dd16ae5f219ea20d169da0663c9881168c4d609a86550aecc5a0ae430b0a781ea4d287aaa1b8f0278aa6e64dc87de2c040af19980ad077d32e0c2927904ac4aa25b40a702981de04a40a702680a5167c87e04c40572218c16015459b0088089164c94624c4233684988e08c99090b7c73e1bd40df0b7802900dc062037859200d85970088cea0068799164c00202241570558795080d4b20a79685073d6e60a794dd00cc08a383859207e859610e82e208083f60bd81ce89e808605a827200c45970fd8596021806a38685861058625165ce0e073459338391ee38642e3311858d02bc2e202b4523148a919163c52273e41bf14881bd162c5228c844f313c80ad161d1c202b451b14680ad15ee23a02b41ab))) (q (q (packedGroup 6 0x228351162c08a7964543022854115fc08a85a416b022816915cc08aa44456f022a7fd0e6c08a0e6456b0229071159c08a6a6455f022a361156c08a6b243870228385155c08a7b1455302298b1152c08a637454702297c914ec08a5f1452f02297d514ac08a6e2452702298d1147c08a6bb451702298d5141c08a64d44f70229b81139c08a6cf44df0229a31136c08a6e644b70229af112bc08a5ef44ab0229939129c08a6e844a30229bad127c08a619449b0229bb5124c08a639448b0229a41120c08a6b140bb02280b911ec08a66d4103022810111dc08a65644630229b85112c08a5e244470229745110c08a1dd443f022877110dc08a6e9442b0229861109c08a6d144230229bb9107c08a6d3441b0229a45103c08a6d044030229af50fec08a62043f3022985d0fbc08a64743bb02299d50e7c08a610438f0229a050dfc08a6044373022984d0dbc08a64f436702299190cdc08a61b431b02287690c1c08a6c6430302299e90bec08a61242ef02299010bac08a68d42e31f5a0c50b7c71a1c8935d0b5d5e20a794790b4c08a16f42bf063947d0aed2a67b38ad5093c29e53f402700985a1086c44a0fc41d30229a3d071c81a564415f2c580de2e59d1d04cc08a9c181d2a408132379895e05781c5074c08a074a16208641d302281d273aa16216941d3022a16207441c7152a162071824d0adcceaa40a90662442a7022a3290a2c02238641870ee81850a0c08a68e4267022a705093c08a43b424b02298cd08dc02619241df0d684e9056c17e7f0403700d8415053ca1e285995503cc14e35580f1053dba63549b4102fd8de4489b45008c02602f81de05382368809a1a05680228db854a15f8cca6878d4634e9cc62899a1108dc026077814e00881c702281c5053c1de0098022022a706053894e681908666d99ea23f808a68d95f202284ba17241df009802202281de086d882a429a05077c08a00880260749cea16941d368f9a061519881072e0fa7bb8e6d071e2020af41bf056a051022c59602241b31479c0e890407f8d7849a01f41a7069837a73f41a70b59459037c2ea03741931c28191068d4e253b8d9653941931c4935d063d5d64ad416f05b9c79060df9e70b839d055d4e627194e9051c9e22809711038c0e27548f6217340e34c180e240e927a043a2ca00040e30778b060ce82b679493220389305043d306376927a0de810e4cb95be9ea956e7db92ed043d27a2e493060de81463f7929e04392ee36487b6983868a76c414749e930640e8d8e2b98a422c58dda2e480e26f79b7e4c882b23fb90023fe8b9a0d98e8e3db80c229a9932204929e87c915e05e88da25989ba288a0464c7410f72589ba2e5927a2e49ae600b8d822049dfe0388ffa4c8a3827bb9955038cce62e2927a92590023fe9e2a3a38f4205180e2000a2ca40e9c967e6810d051d27a3df932d038c72a9258ffa4008f420558b8a3398dda2408b16038903a725810e0bb92ee1c392b6879931e33b8afe7a0410f26ea65a90a8d82204a38224599562378a164c940e33399d6a83b40632e58a5217e810e5a9806271892ee2789eee5a88146038955d051cb8e06289ca30782b23cc8919018c10e5a9969e21789d217e8b920519dc25a888de3399e1e2bf8afa759881201841474bb969e0438a4a5a9410f2c18b9692c925e5a88ce67878cee2bf9a79018c90290a82b27258b069188b96294a58233985fa04380625a9410f17e80e2557881a27292ed038c5fa24096b61158201018ca1e92c80624bb9e1e63b407f12084ae60a40771098011018c0124034003018924e385800249840630a7923500dc4ce192401700596e1006c01a294a0fa00d842a05140370068a5283e8aca2af803601884ce1328181018c01a06480760068086294a0fa0fd8b4e2978b3e018807e038810e13988ae03e896e0568029043c18e01fc06200d80760068a5283e8c520fd8a5a0ef8db601f84e622a819e93397b65fe8d565fb407f2d38a5e2cf88ae03e81aa25b406300d801a294a0fa31483f6296893e01883be1078db6072819e93397b65fc8d5a5fb40630069cea038403701f802200684f601880760218a5283e83f62d38a5e2cf80e200d84e622b80fa00a815a180403700684f6018810e33a801a13d806200d97ad01dca52006a0fa2b28abe12c84ba12da22e234893e068802213d806201d41a3294801a83e8aca2af84ba12d8181064c06213d8599063c01a3148a5a10a810e13380e20ae81bd060c1922344173009a161051c0227bb8e19043caca2948abe0068a4e10a80e23248a55038ca525df824a21581a100dc01a10a85fe0218a5283e8c520fd8a5a2978abe09280365d68942056802a03882ba5f940775d480378dc97a1006c1462948abe01d810e878801a01a8172128847606080360b4831a00e85f9060c1a6063974e1a9975d05cc59a2968a529dfa1e2294819e5da9b8d006c1b22af8aca233801a060817106cc59a05ccabe2b288ce30ea1e22968a52) (packedGroup 6 0x858875e16e80b221d805e0e581aa01d80b9075c02232986566d94147008970a49e40a7008800649e8a025168342033944653a80a6008800632094e63399f3253b814a607a59660840f300880326f9404f274885e3208afa36e92523498f4e3d19f523ee88965cf8812336858500cc022001828a013803232080f253a89d22928d26038a4b6539a7fa77085828b1862e01299da3699bd103cc022013803203c935e0a2800692680e228080ce05180a653941773838e0a0f34147008804e00c80060388a0268a80f24d7828a3208ce67cc8d6e53b81763f040f3051828900cc032013828a00180f2075802200e8ae22908b923769bde363a2ca6df82b20b28fee4009f323208f6e5049f7229a8b9a2aa88123bda0d60eb858219b88da25889669518bae23f84ba10841d70a280f200e86ca00c40f30a28b061f7833a03c40a728380a60fc404f0a281460a7871e1f780320a2800632081d60008a0218d97ea4d9858210384363bf804d075c33a0a7a49a0f7936a58681d621789d21869785068cc822748435051c7de0ce8b1603cc0f29fe41430ef84e903cc3de03c83d504dc0220018d9600e81a100cc02200180d600c9dd66a581ce04d8fde4fd872e03941370089dd603581ce0a78fde24940e70338a02320861e35a8fce3f08e7a3ca8f2e31987fe6e38b960d2403377580220358006073a49a03991ae5b7885e32089d20ce87de9fe9de60f78d16075a4b65e196da17f860600c82f613c40e79fea49a0a794d6345a4b6534a2da24940d7008a679013c02e32980e610d40070088006035814265b829e013995604d8a068ee8fa23c1a86e77594cd035c1420358005013c022013881a65b414307a8005013c00606780060a7804e0829361031c71a00b404f1c780070088006655804e50381ae170996d013c02200199560a294e2050970e031958e926804e05197162948b9611596b65b5414700894e229081425c3828a0019956031958e926804e2378baa56d8f5e0eb8145031c02253881425c38006655828a47780c601381fe5c596565b587125a78dea1998e1e1f58aa2164839205fa63e09541ff00881425c394e2031804e0c4837600199560a291de2ba939e5a7821219981fe9e387a61648e1e2a8a63e0e481e610e9fda1c8841203095fa1b5835a96e421300894e2a6196d507fc0220dd8aea4e7969e1f58e21050c0225388b9200199560a28b9a28a81fe65b837608997162ba82c6084939e204969e0908966050817a06d85121a687a638896d5090c2c62e488ea01381f60f0422700881fe65b94e20a28b0659596d608996760904227008828a1c4969e00199562c18a522e691de3799f020a8866608987d673886fd084c02207f996e53883762e482c67608a6d07fc02200199560a294e27709716084a2ca5b5414777596d5001c022051958e53881ae50387125a780065c5a2ca07f4007008814656381ae50387125a7800607fcf625b54007008828a538814656381ae50387125a787e65c396c22c19676294822a477833a16084ee3bd9d3e738805e05f800506bcfde0a2414700881fe06b971629481da53883760ec822a051a02a0ed96d60c38aa20ae82ed051c0225388b9206b971607683760a28e9a3a89d627718f520e99f360e8817a5c382b29968d8237e8df62cb8cda428804e051a171090c7125a741ff00894e2076940e8108ea239781ae5c5828a0ec822a72589ba2c1a26a062970e497821e0bb41af00881da5388b8606b940e0b183c106bc0222b994e20dd939e363969e0639ec25b5418f874a02904dc022093971903ccb569a640d71c780220a793623f7996d013c0220cf402f0088e1a16f829e01380f20359c96008804e00b85be0a780f28478ca60358b9629495fe2878f22580856e0b5837a14e826d035c02257e80d657f402f00885be0a780f257e804e57f802e035df32581402f008804e16f829e06380d60088b9616f829e03c95fa01395fe339802e33b81d100bcce627a802e54788128e08355035c02216f829e4ad80f2329a11e035813610a40f300885be0a780f2574804e57fa4d633990020748f423dba5827b696062e5a6ae06381fd03cc02216f829e01395fe03c8b9606b82d61f99c624ad41af03c8b96a33a62209040f300885be0a7960603c802216f829e904804e7b082d676ca6160ac82be7d38f21013deee01340f34eaa2ca26895e1013c02232985be0a7a11e57e804e1958a2a10d89d2580a49a3c8404f00885be0a7a11e32995fa01385c64ada2da28a93aa10d842603c89d2352848e580849a06ba49a3838e060a8952614a87b60b545c70088a021878a4a6d98a0e58045bf008947e07a883e5124373103837222284e516ec166a4b408b02297fd03cc08a03c40bf02280bd02dc08a02d45b70229b1114cc08a14c45ab0229ab5169c08a6ae44f302284f115ec08a15e44fb02284f9142c08a14243170228315168c08a6ab40970228095166c08a260459702298f5164c08a2d64353)) (q (packedGroup 6 0x7f81ba170839256d9d8a07041e33638ae60a781e206ea67e776818e10683927b08355078c29e3f783928b2830e3d88355056cd2625e829e00e8a522e5815a00089e207881e60ce856e7178356216a06a9f941e725e803a056800229280062788b962948d2613b829e08781ba9e2828e9f98c860d5802e1f58ff216681e6a339ff60c3415b13b829e07f81ba17083920c396560d58aa21f5804a056411704580010c6c58600b430f0a785120e440632e5829e5478d9201843078b282250c0df3200142e328880050b5c002280861e0768afa2e68a0e23aa7e2345a4423ee8fce7238f2a39883b689a8ab205ea17e22540432198a162c49c1e9c4a4ee1d78d2a34b80410a3c61e34993a509fc28e0004273145848214f84e5042c10a10842632858005092deee2c19a6a97d422f2c6800505cc4ea0da802d024da6e69c8d3e684404712a84a217b840100dc036011850209940370cb8172024832e00da20212281d209f8d3a0ba4093122832e05c80360cb82620b540470d180360cb852202240370d38036011834608b808a024a90508bc0360118cbe14d409332f83462518a26001831a0c040370fe803615c404709280370f283460cb80360d3804602285aa133802d011c9ba0cb85fe101804633680361538ec63ef83ca15482720cd85ee35940370cb837e0f2804602480360d1832e022822e0d382720b8422f311800605c827228983ee34184fe42a40930df804631183ca0d1822e00080920f1808a0c3800628984fe0ee85ee17483050c3c3460c343c701180360cb409373a80470df83ca0d183c60cb81d2022830e01184b6136817209c8d3614185e61298e0e13d404705c822a09c83d62448ef239180920db83ee1218045024c9123bc8e46024845e08d43d70cd854a1548d36179849238385250f1c3c60cb43cb0cb84b208d43c713382350d1c34609943a30018c820a043470d1a9060d39dc20a243470d18c420e88e6e2148846003893e254893615880061568532224850e73185b50e8c3a224fa9050e8e9060e8834616880010e8c9520e843ab36380390e8dc620a2434f05c832d0d1c95aa4143330e8829e544432f181838d0c6c44612b888e151430f0df828222384dd0c0c3aa15042e30db888e14142330a4823200042d70bb85e20c042bb0c8815d072c40e109888613941b30d3837d022c8ca0228005057c32e0cc41571f9839101dc18608d802e17f81b6057800601d8156322830e3458d2627e8aee0f3844e2168b768e3a77a3e48cda7d48ead057deee0a2415700180760c38b760d1414f0f389d205589da0019eee0c3410f72581c903ec39a966838503bc0fa00140e3219800501cc43206c83c6a01400313c80720ae8712000810e2a88d9203883d60618c861848426924841d038c4f201c80120b5828a0ae8712000810e04c87d60c5832a10f9cca0b8815e1d3407313c828a038843e0f7813237986663878aa21f583160c68b4a0f284127aa80ae7328ac62b4807203b82162f38d3240e9c560539f320fc441313c83de3878b4a2a8828a0f581863218612685a7f63b043df0a284f2164800203883de0b584128b2965640e459313c9ec204344f313c871e00044f30a281ea3f784f1161cc76320a7ae00145832c480050e9c3a60a79465056ce222a88dea0569e610e4d3660a78391071c71a1c88391008c02207142df00882dd04cc02204c40370088035053c02205341a700881a5064c02206441570088155054c022054410f008810d038c02203840630088061159c02217e41cf00881cd06ec02206e42030088201148c022148412700881250b2c0220b2453b0088ef9144c02259b44f30089a7513bc02243944e3008992d131c02269244bb00899b9126c02267b448f00893a111ac022933443f008903110ec02241d4423008971d106c0225a8441300893050fcc0224c843df008929d0f5c0224ad43cf00894e90f0c0225ca43b300896a50ebc02250543a700895950e8c0225cb439300894110dec022532435700896d90d2c0224fd433f00891ad0c3c02253c42f700894e50b5c02249e42bf008935d0aec0224bb42ab008945909bc02255d425b008955d095c0224e1424f11a84e200b401b294801a39b42473668419046c11a00142432328005089c022535829e5b742130ce9fa1048c122001420b7bb800507fde927188031058c8662868b1a04695eaa6288c62cf8b4e2d58c36091410728688660aa8b0a041a08502ae4ee4a98e0602a8162267404302a825a296882e01041d70e287d2199843d051deee00c40f384f8005029c0222064077008800601d8b9a2e584c65394077008803203c80a64d7832a516800605180765398ce67cc94ee717802205188762168a5249e8a0232090d668a81da35b8fba3f39c8e3caa09656e94ca03087d615985b101dc022001927a2808c8200c945a43581da68a805f23a8a0e2c581760ca8032075805e740822298b9f79017c02223a832a5f89b666519ef29b482ba) (packedGroup 6 0x2b80c106dc5820b88bcd06cc71600b415f2e0a0f1000c1560004043a4181d100ec0160de871e010803a07a815d010c0420358fde07341af01b80820d7414304d8141000c16200041a3055842d057c0160de412f04b815d063c0e2036418b0019ce6030418703889ad060c22aa3f411308a811105fc22a698417b08a8185000c29a00041770a4800102bc0ae00040ab02a8001046c11a000416306d8001055ca2a00041532878001052c276000413b09e800104dc35a0004133081800104bc1fa00040eb03a800103fc0fe000411f09a8001044c87e04b410721f884503dc87e21440e721f8849001c8d200140db2308005030c8c600140b322b800502bca1a00140ab0478005029c112001406722f8005018c8ba001405f21b8005013c86a00140430d2829e4d6403b6cc826d00cc3ae0a79369008c43a0a79045005c28a0058032013829e00883a600e83ae01885c2019403b005803201383a61ed829e9e396560f040230178022005804200e8b962c19c96029a4b24978a1e36080020529db206c8155010c0320a78041029cb962c1a15a92c925e689405f008801600c829e017803a010e2ca3638041019c18e000405f2e5a4b20e84043095818e14e8001008c0160ca8b16008804201980062be805e1519ef221680627f790023ca80a698c8002280889a03085f1029cb162ab8039018c0620ea405f0ca8b1601080663299ad200080a697d8c3230b8c36074a4627de805d029c29e2cf8a5271c852e5478469019c866285a1367e840432c5832a005803201080669509fa200e9c72363852d019c032005832a0108d2e7228ca6088a62e6b4a4627de81d2000805f00e8ce607840430088b161519fa22428e0e001843614a8a0227a87b6000a2da06e40233218319005c0320a78016010805e019826e28780320a78e1e2d29c961028022718830238a40670298015017c04201382261f58aa23889fc27984043013829e019804206883b1010c066017801601080ae0bf8dae02a857e00e40ab0a780ae11a83762e481520c485f60b18182763817a03080b200d80a902cccda33990a210640af0048a1e03d82a20418cee2bf830e7a6800502ac1522a88d2e34a80f62e4829e0bf85f636b82c6763979266880c2123817e0a1a88a31181dd019c05e1708015017c0f60058032013829e0e9826e0968aa234a8d2e01781628b6a63204d81b9017c29e0968712095401700c829e0008066017801602a826e09682560b0847600487d60bf919282a84fa1658b962c182167be809502ac0f600080ae02a8aa201040af0a781525079486082841902ac0020768032036871224a844a0bb803a0e48b0602a40430a782021c48349005c05e019800200c829e0ca8b16010826e08081da03680160048b96936a542717969600180b2320836d010c05e01980ae000861e07683762c5832a03d80320a787d600481322a8831634580420398006285a5427e8803a36b846a07889f65fb40e70dd8afa320a4423ee8fc27238f2e0ed8ab68df8dd20188039010c0420018c820b540af2c580f600080320a784c609687d600481322a883163458d2e02b81ba2e68a0e01080069218a023208e2a5a5843502be4d69afa011017c06600080320a7805e09b86667b082561f58aa21558d1692c80e6001405f02b9ec202b800207680662e4829e0cf861e017835606289f6339a26a395a0e201884e1017cb160ca80022e68a0e23a81761be9c8647d82521618006280805d02bc066000829e02b834a5079486082835502bc03200081da0dd8666102813a06281ae0ad80ae0ac951a39f9c8e5d541af000802e061860e63f82ce61f413b0e4948600187d6155a4b1036c37699f92e22a6a031019c032087829e12682ed00cc04e0198032775822500cc04e0a7806600c84220a281fe1f98001032c006718800100cc04e019829e03283c20a28b9a06b8032288a6ba0eb8f620c140cb01380660a281ae5b0829608993b200c4067019828a2948b060848031019c28a019833a04e80322c48866772a656084a97e30d8a5a05fa0c1019c1c206b8066803828a032a49a0ce846e00c87de3bd8b1221983e2036a97e0838b7208e95c1019c28a06b81c20328066845a0d5032c33a2c5937675e9f6e0f482e603282ad070c28a00c8b4a92c41af0a281ae070833a0a780329508b1200e846a0bf8dae08482ca5dc41c30a7804e0ec81ae068c7120eb404f0138289056c00628b8001013c04e05681fe068415b013815a48f8005056c04e05681a37048001056c04e2e3815a28b88de34989c6339a4f67088f4a3d186123c58fba00b8916357811e414415b28b804e240897a0a781f6271845609b8aa212e87d6012a5226f185da1799b2a7f09af9013c15a013a2da0008a4a082404f05681460568d2625e829e0138256070826e8b2803a4ec80062748a4a0008a2a068a2c612841c30569eee25e8aa205680068b18a4a0008a2a068404f0569eee0018a4a0138001056c15a0788002))))) (q (q (q (packedGroup 6 0x1bc00226e8a0627d9c9604940136e58211000c0020238a0200482e9019c582036403b0758039017c72a06940570c58039013c72a8ef404b52f8039011ce1e00e40377b0803900ccde600e40130a282e20008a0e013800207a8a4a05183a5000c14e0238002012801230b81b5004c04a00480020238032014821601d89d204d85766d284a100cc012000808e00d89fa2748332068814600c83a61ec831207c813606c40370128012000808e015813615d80366d2811e12f8045015c02e3228435012c002012802e1c68075012c26604d4013000808e019801201284d60708c2e30d8969012c012000808e019805625a8c36012405700480020238c2e012c1c200d8135004c28a0008b9a01988ea25990a23108012017810e927858e04d802e8f3807d004c06e0808bcd000c0020518289000c066023800201e805609f801201c8039004c04a0e58de68518012020851a0f98441004c04a0e5a146004808305c8c5a60b40731ca807215e80120dc808a18682d26ce820e1ed851d015c06601e804a0e5800202380920e180121468fca1108e1200e8082025820e1ed81ca149852a118805613d4097004861a0724093019807a0a281762e6808e019816672581e68f2407b019808e00d807a25a839a025a09e3148b9e03d407b01e83861148c8202f407b32f9cea14d820601e40033838e0a0238c82019828a2e6809600088ea80189662b28872310809260b838602f8011025c16a04a8049000c28a068808e019800202d89d2085871e00c40030a28b9a01980960e1801225988f200040970e5828a2e68e0a019809606f8003000a3ca05d4097023806624d809229480f601ba40e09f40931d699dd023c20a0a24067058808e01981e200d40670588cea01981d230b857660b408f0238161019c162019808f0528035019c1621818cea019808e2568c826dc408f0588606072806701980aa0248241019c16208d8065021c582030404b0128969020cc5a1348ca101ec2a609c8886157405f21d813226b404b0048399002c04a002828a05682620b8801a1c7805b0e49c1200c40533498215012c28a00280b2893403f7758039002c28a004803e002850a0278ce60748c42213807a03e400b012803e0148a0e0278ce60748c4233fa39a96483da213806e0168c82020806e003800a01780ce08481ae6969eea23d405f0be849e10a85d6130839d016c02e3288c8a0348429014c04a00f804f2928215012c03e2048156054809e085885e3499c2900fc9ba004881200f8156054804a213810601e806e0208b962c1835217f813600b8c8a0138ce6700a661013cc8a0429c1a34981ba0fa835e0e4404b0048c4230d81d2339810a013813600b804a322a84d013c39a0408d4604e9fc2093403f004803e01388b201ba04e2138b963108c4a0748ce60148392060870602380a211e828208f83b9014d2aa1628099013c03e05f8636169804e0748ce613b8392719832206b9162039a3c66c182ae025404f1698c4232e8cfe213810632d800a003807a0208a522e58b66025a65a8918d820d7838a0e4803a2e28cc100fc012142817a004893e25080ba1428a0e240819e00f871e017403f1a083fe2c5805a78681da00f802a02582ba04f84d612f821e0db83ee0cd83668d580523ac8199004c04e0048191017ca4a00c401b0279c1208540130a2805e0138c520219cda006812e03d8c8210b893e250892e06a9ebe0268d920688b9a0048b6603783260929a81037c3f603781ee05b8096132816906acc82314a15260b828104bc20a017c04e7368c52021884e0a28122893404f013a0fa0178e320a241131f68039017c3be017401f007812d013c3be013805f077802d013c28a0138c5202183be068820a03d81120c99119013c222314808607e83be0a281fe08982e2013800601783be00b845a0fda65e48481aa00a8416729422731480861a480f5088cb9a0a2414f0558289005c01605340770058075015c016015421f00582f1086c016676419b0058199085c0160f3421300582bd083c0160aa42073108381080c5822c180f507fe29a08241fb08b8b0e03d4193005819215940b70a99cea02d41e723a9fa60e5896601b80f5062c5820388189078c0aa019406300b817a01841cf2f382ea2808581013c04e00141c33288c5e316a00506de29a60b857604d40932558091027c0160bd409b0058565024c1b60a2406700b80630198062027810202687361178fb297980928e59a1e3559a85027c61201899e607099d21cd845e1758ebe687409b01881c2602980e16b980501acaa200e4063018837e019c1c211f83b9018c062070806649699d1019c47211999ad018c1c201980625de84725e0406711787368a68065018c45e1cd821a01aa6a230e806202781da026a5e608c409f1cd845e167809e07340631cda6a2117821a01a806208c809a07681df00582dd076c2da0c78361073e21632841c31cd9b3a1cd8c62117861266b84968f8980d02bc0e2) (packedGroup 4 0x1a800a0038b8a339a7fa083806a6e3821a2909f324b588da004400b0038ce60108b8a72589ba09881520028c82187a46235b8d823ef9dc677f401700382123398016085805298681f607787123d19c2200b809a3ee86069b28031007c2622f38b42061400f01d80720038342000801e04d80b200b401f01d861a0e3400f01e80d601d8002024809607a809e6ef800e64c80fe03a811600a802e0b68702026400f0038322007403302a8141008c0e20988065004c26203c4003067806200080120a281ea0659e1a3f78e2a7049f320e9812209880a1004c012000870a00d8099004c0020a28fde940809d001cc4232e807e03c40031c7802200e8c760a280723208c86160802e004805a0448032015800209880e200180ee02985dd016c71e0c2403b1c7863601b807a3398d6e3ef9dc60168032935809a00e8011016c71e18d97ea01e40030008059006c00200640b300081c5010c00201040a30008189027c00206e40970008125024c00213b408f000a889022c0029644083000825d01fc0028e6407b000839101dc0020274073000a906099406f000807227d806e3e689ba281809e04986360738b4a2da8d8e330804501cc00227d806e3e6809a36b8245)) (q (packedGroup 3 0x15a813620f4017003800a1e999c60444013000800b0a2800e0048d16002803e083801e085801a92d8016046a24d007c00a007858209880e22f38b3e2d29ef20118191007c00e0028ce600f820e0048d1627a9f329d69b8e3f38a522c19c96398804a05493ee084400b003800a6e38ae62df8a420048ce6376821a7cc9dfe05785823fb881200a821634a8262038801e06380860138026020808e05a402b0039ab248980ca7a4805d002c00e0048d162e5800a085801a92d80c9004c00e9fe806a083801208588de00a8b96006923e032402b0038b8a3399b8e0868a424b54013) (packedGroup 2 0xa000800a0048006186828a0038152684400f003800a33980121869a1a0229b4a6878d260054007003801a022828a27a89c626e8016001801d005c00a00581ea0e9401f16080ae00880aa74b401b002800e339861a6868013002807200481360314017002800201c8016))) (packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h120 h124 h126 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xab:=zu 6 1 [7,2,14] (by decide)
  have Xac:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xad:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xae:=zu 7 0 [5,3,23] (by decide)
  have Xaf:=zs 11 (by decide)
  have Xah:=zu 7 1 [3,23,39] (by decide)
  have Xaj:=zs 3 (by decide)
  have Xak:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xal:=zu 9 0 [11,13,25] (by decide)
  have Xam:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xao:=zu 6 1 [2,14,38] (by decide)
  have Xar:=zu 18 1 [19,26,50] (by decide)
  have Xat:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xau:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xav:=zu 5 0 [13,21,37] (by decide)
  have Xaw:=zl 7 1 [6,5,15,23,39] (by decide)
  have Xay:=zu 3 0 [7,19,35] (by decide)
  have Xaz:=zl 5 1 [7,1,13,21,37] (by decide)
  have XaA:=zu 9 0 [13,25,41] (by decide)
  have XaB:=zl 14 1 [15,12,10,6,46] (by decide)
  have XaD:=zu 17 1 [19,25,1] (by decide)
  have XaE:=zu 3 1 [11,19,35] (by decide)
  have XaF:=zl 6 1 [7,2,14,22,38] (by decide)
  have XaJ:=zl 11 1 [10,9,15,27,43] (by decide)
  have XaL:=zu 5 1 [4,7,21] (by decide)
  have XaN:=zl 13 0 [12,15,9,29,45] (by decide)
  have XaO:=zu 6 0 [7,22,38] (by decide)
  have XaP:=zu 9 1 [8,25,41] (by decide)
  have XaQ:=zl 14 1 [12,10,6,30,46] (by decide)
  have XaS:=zl 17 1 [16,19,21,25,1] (by decide)
  have XaT:=zl 3 1 [2,1,11,19,35] (by decide)
  have XaU:=zu 7 0 [6,5,23] (by decide)
  have XaV:=zu 10 1 [8,26,42] (by decide)
  have XaY:=zu 7 1 [6,23,39] (by decide)
  have XaZ:=zs 12 (by decide)
  have Xba:=zu 5 1 [7,1,37] (by decide)
  have Xbb:=zs 9 (by decide)
  have Xbc:=zs 14 (by decide)
  have Xbd:=zu 3 1 [2,11,19] (by decide)
  have Xbe:=zu 9 1 [1,25,41] (by decide)
  have Xbf:=zu 6 1 [7,2,38] (by decide)
  have Xbg:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xbh:=zs 18 (by decide)
  have Xbj:=zu 5 0 [7,13,21] (by decide)
  have Xbk:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xbm:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xbn:=zu 9 0 [11,13,41] (by decide)
  have Xbo:=zl 14 0 [12,10,6,30,46] (by decide)
  have Xbq:=zu 17 1 [19,21,25] (by decide)
  have Xbr:=zu 3 1 [7,11,19] (by decide)
  have Xbs:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xbv:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xbw:=zu 11 1 [9,3,43] (by decide)
  have Xbx:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xby:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xbz:=zu 3 0 [11,19,35] (by decide)
  have XbA:=zs 6 (by decide)
  have XbB:=zl 14 1 [15,12,10,30,46] (by decide)
  have XbD:=zu 17 1 [19,25,49] (by decide)
  have XbE:=zl 6 1 [4,2,14,22,38] (by decide)
  have XbI:=zu 7 1 [6,5,39] (by decide)
  have XbK:=zu 5 1 [4,7,37] (by decide)
  have XbM:=zl 13 0 [12,15,5,29,45] (by decide)
  have XbN:=zu 9 1 [11,1,25] (by decide)
  have XbQ:=zl 17 1 [16,19,21,25,49] (by decide)
  have XbR:=zl 3 1 [2,7,11,19,35] (by decide)
  have XbU:=zl 4 1 [5,6,12,20,36] (by decide)
  have XbX:=zu 5 1 [7,21,37] (by decide)
  have XbY:=zl 14 0 [15,12,10,6,46] (by decide)
  have XbZ:=zu 3 1 [2,11,35] (by decide)
  have Xca:=zu 6 0 [14,22,38] (by decide)
  have Xcb:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xce:=zu 3 1 [1,11,19] (by decide)
  have Xcf:=zu 6 1 [7,14,38] (by decide)
  have Xcg:=zl 9 1 [11,13,1,25,41] (by decide)
  have Xch:=zu 11 0 [10,3,27] (by decide)
  have Xci:=zu 5 0 [7,13,37] (by decide)
  have Xck:=zu 3 0 [7,11,19] (by decide)
  have Xcl:=zl 5 1 [4,7,13,21,37] (by decide)
  have Xcm:=zu 9 0 [11,25,41] (by decide)
  have Xco:=zu 17 1 [19,21,1] (by decide)
  have Xcp:=zu 3 1 [7,11,35] (by decide)
  have Xcq:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xcs:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xct:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xcv:=zl 7 1 [5,3,15,23,39] (by decide)
  have Xcw:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xcx:=zu 6 0 [7,14,22] (by decide)
  have Xcy:=zu 9 1 [8,11,25] (by decide)
  have Xcz:=zl 14 1 [15,12,6,30,46] (by decide)
  have XcB:=zu 17 1 [21,25,1] (by decide)
  have XcC:=zl 3 1 [2,1,7,11,35] (by decide)
  have XcD:=zs 7 (by decide)
  have XcE:=zu 10 1 [11,26,42] (by decide)
  have XcG:=zl 11 1 [10,15,3,27,43] (by decide)
  have XcH:=zu 5 1 [4,21,37] (by decide)
  have XcJ:=zl 13 0 [12,9,5,29,45] (by decide)
  have XcK:=zu 3 1 [2,7,11] (by decide)
  have XcL:=zu 9 1 [11,1,41] (by decide)
  have XcN:=zl 17 1 [16,19,21,1,49] (by decide)
  have XcO:=zl 3 1 [1,7,11,19,35] (by decide)
  have XcP:=zu 7 0 [6,3,23] (by decide)
  have XcQ:=zu 10 1 [14,26,42] (by decide)
  have XcS:=zs 5 (by decide)
  have XcT:=zu 7 1 [5,3,39] (by decide)
  have XcW:=zu 5 1 [1,21,37] (by decide)
  have XcX:=zl 14 0 [15,12,10,30,46] (by decide)
  have XcY:=zu 3 1 [2,19,35] (by decide)
  have XcZ:=zu 6 1 [7,4,14] (by decide)
  have Xda:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xdd:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xde:=zu 6 1 [4,14,38] (by decide)
  have Xdf:=zs 10 (by decide)
  have Xdg:=zu 18 1 [19,26,2] (by decide)
  have Xdh:=zu 11 0 [9,3,27] (by decide)
  have Xdi:=zu 5 0 [7,21,37] (by decide)
  have Xdk:=zu 3 0 [7,11,35] (by decide)
  have Xdl:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xdn:=zu 17 1 [19,21,49] (by decide)
  have Xdo:=zu 3 1 [7,19,35] (by decide)
  have Xdp:=zl 6 1 [7,4,14,22,38] (by decide)
  have Xdt:=zu 7 1 [6,5,3] (by decide)
  have Xdv:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xdw:=zu 6 0 [7,14,38] (by decide)
  have Xdx:=zu 9 1 [8,11,41] (by decide)
  have Xdy:=zl 14 1 [15,10,6,30,46] (by decide)
  have XdA:=zu 17 1 [21,25,49] (by decide)
  have XdB:=zl 3 1 [2,1,7,19,35] (by decide)
  have XdC:=zu 7 0 [6,5,3] (by decide)
  have XdG:=zu 7 1 [6,3,39] (by decide)
  have XdH:=zl 11 1 [9,15,3,27,43] (by decide)
  have XdJ:=zu 5 1 [7,1,21] (by decide)
  have XdK:=zl 8 1 [9,10,12,24,40] (by decide)
  have XdL:=zl 13 0 [15,9,5,29,45] (by decide)
  have XdM:=zu 9 1 [11,25,41] (by decide)
  have XdO:=zl 17 1 [16,19,25,1,49] (by decide)
  have XdP:=zu 10 1 [2,26,42] (by decide)
  have XdR:=zu 7 1 [5,23,39] (by decide)
  have XdT:=zl 2 1 [3,6,10,18,34] (by decide)
  have XdU:=zl 5 1 [4,7,1,13,21] (by decide)
  have XdV:=zl 14 0 [15,12,6,30,46] (by decide)
  have XdW:=zu 3 1 [1,7,11] (by decide)
  have XdX:=zu 6 1 [7,4,38] (by decide)
  have XdY:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xea:=zu 20 1 [21,28,52] (by decide)
  have Xeb:=zs 37 (by decide)
  have Xec:=zu 23 0 [22,21,7] (by decide)
  have Xed:=zu 39 0 [35,55,7] (by decide)
  have Xef:=zu 33 1 [37,41,1] (by decide)
  have Xeg:=zu 21 0 [23,17,53] (by decide)
  have Xeh:=zu 37 1 [39,33,5] (by decide)
  have Xei:=zu 23 1 [21,31,7] (by decide)
  have Xel:=zu 19 0 [18,27,51] (by decide)
  have Xem:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xen:=zs 25 (by decide)
  have Xeo:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xep:=zu 29 1 [28,31,21] (by decide)
  have Xer:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xes:=zu 25 1 [29,17,9] (by decide)
  have Xeu:=zs 33 (by decide)
  have Xev:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xew:=zu 37 0 [33,53,5] (by decide)
  have Xex:=zu 23 0 [22,19,55] (by decide)
  have Xey:=zu 27 0 [25,11,59] (by decide)
  have XeA:=zl 33 1 [32,35,41,49,1] (by decide)
  have XeB:=zu 21 1 [20,23,17] (by decide)
  have XeD:=zu 28 1 [29,20,12] (by decide)
  have XeE:=zu 19 0 [17,23,51] (by decide)
  have XeF:=zu 21 1 [29,5,53] (by decide)
  have XeG:=zu 25 0 [24,17,9] (by decide)
  have XeH:=zl 41 1 [40,45,33,57,9] (by decide)
  have XeJ:=zl 35 1 [34,39,43,51,3] (by decide)
  have XeK:=zu 39 0 [38,35,55] (by decide)
  have XeL:=zl 25 1 [24,27,29,17,9] (by decide)
  have XeN:=zu 30 1 [28,26,14] (by decide)
  have XeO:=zs 21 (by decide)
  have XeP:=zl 37 0 [36,39,45,53,5] (by decide)
  have XeQ:=zu 39 1 [37,35,47] (by decide)
  have XeR:=zu 27 0 [19,11,59] (by decide)
  have XeS:=zu 19 0 [18,17,23] (by decide)
  have XeT:=zu 21 1 [20,17,53] (by decide)
  have XeU:=zl 37 1 [36,39,33,45,53] (by decide)
  have XeV:=zs 41 (by decide)
  have XeW:=zu 28 1 [24,20,12] (by decide)
  have XeY:=zu 19 0 [23,27,3] (by decide)
  have XeZ:=zu 35 1 [34,33,3] (by decide)
  have Xfa:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xfb:=zu 38 1 [36,54,6] (by decide)
  have Xfc:=zu 25 0 [27,17,57] (by decide)
  have Xfd:=zu 39 0 [38,55,7] (by decide)
  have Xfe:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xfg:=zu 21 0 [20,17,5] (by decide)
  have Xfh:=zu 23 0 [19,7,55] (by decide)
  have Xfi:=zl 39 1 [38,37,35,55,7] (by decide)
  have Xfj:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xfl:=zu 19 0 [18,23,27] (by decide)
  have Xfn:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xfo:=zu 24 1 [26,28,8] (by decide)
  have Xfp:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xfq:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xfr:=zu 19 1 [18,17,23] (by decide)
  have Xfs:=zu 35 1 [33,51,3] (by decide)
  have Xft:=zu 25 1 [24,29,57] (by decide)
  have Xfv:=zu 20 0 [21,22,28] (by decide)
  have Xfw:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xfx:=zu 31 1 [30,23,63] (by decide)
  have Xfz:=zu 37 0 [36,33,53] (by decide)
  have XfA:=zu 23 0 [22,21,55] (by decide)
  have XfC:=zu 21 0 [23,5,53] (by decide)
  have XfD:=zu 23 1 [19,31,7] (by decide)
  have XfF:=zu 19 0 [18,3,51] (by decide)
  have XfG:=zu 21 1 [23,5,53] (by decide)
  have XfH:=zl 38 0 [39,36,46,54,6] (by decide)
  have XfI:=zu 25 0 [24,27,17] (by decide)
  have XfJ:=zl 41 1 [40,43,45,33,9] (by decide)
  have XfK:=zu 29 1 [28,25,21] (by decide)
  have XfM:=zu 19 1 [18,3,51] (by decide)
  have XfN:=zl 35 1 [34,33,39,43,3] (by decide)
  have XfO:=zu 39 0 [38,37,55] (by decide)
  have XfP:=zu 25 1 [29,17,57] (by decide)
  have XfR:=zu 30 1 [31,26,14] (by decide)
  have XfS:=zu 33 0 [35,37,41] (by decide)
  have XfT:=zl 20 1 [21,22,16,4,52] (by decide)
  have XfU:=zl 37 0 [36,39,33,45,53] (by decide)
  have XfV:=zu 39 1 [38,35,47] (by decide)
  have XfX:=zu 18 1 [26,2,50] (by decide)
  have XfY:=zl 33 1 [32,37,41,49,1] (by decide)
  have XfZ:=zu 21 1 [20,23,5] (by decide)
  have Xgb:=zu 28 1 [29,20,60] (by decide)
  have Xgd:=zu 19 0 [17,27,3] (by decide)
  have Xge:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xgf:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xgg:=zu 38 1 [39,54,6] (by decide)
  have Xgh:=zu 25 0 [24,17,57] (by decide)
  have Xgj:=zu 19 1 [23,3,51] (by decide)
  have Xgk:=zu 39 0 [38,35,7] (by decide)
  have Xgl:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xgm:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xgo:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xgp:=zu 21 0 [20,23,17] (by decide)
  have Xgq:=zu 39 1 [37,35,7] (by decide)
  have Xgs:=zu 19 0 [18,17,27] (by decide)
  have Xgu:=zu 21 1 [20,29,5] (by decide)
  have Xgv:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xgw:=zu 24 1 [25,26,28] (by decide)
  have Xgx:=zu 41 0 [33,57,9] (by decide)
  have Xgy:=zu 28 1 [24,20,60] (by decide)
  have Xgz:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XgA:=zu 19 0 [23,27,51] (by decide)
  have XgB:=zl 21 1 [20,17,29,5,53] (by decide)
  have XgC:=zu 25 0 [27,9,57] (by decide)
  have XgE:=zs 30 (by decide)
  have XgF:=zl 19 1 [18,23,27,3,51] (by decide)
  have XgG:=zu 22 0 [18,30,6] (by decide)
  have XgH:=zu 26 1 [24,30,18] (by decide)
  have XgJ:=zu 21 0 [20,17,53] (by decide)
  have XgK:=zl 28 0 [29,30,20,12,60] (by decide)
  have XgM:=zu 19 0 [18,23,3] (by decide)
  have XgN:=zu 21 1 [23,17,5] (by decide)
  have XgO:=zl 37 1 [39,33,45,53,5] (by decide)
  have XgP:=zu 24 1 [26,28,56] (by decide)
  have XgQ:=zl 28 1 [29,30,20,12,60] (by decide)
  have XgR:=zu 19 1 [18,17,3] (by decide)
  have XgS:=zl 38 1 [36,34,46,54,6] (by decide)
  have XgT:=zu 25 1 [24,17,9] (by decide)
  have XgV:=zu 30 0 [28,22,14] (by decide)
  have XgW:=zu 39 0 [37,55,7] (by decide)
  have XgX:=zl 26 1 [27,24,18,10,58] (by decide)
  have XgY:=zu 31 1 [29,23,63] (by decide)
  have Xha:=zu 20 1 [28,4,52] (by decide)
  have Xhb:=zu 39 1 [38,37,35] (by decide)
  have Xhd:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xhe:=zu 21 0 [17,5,53] (by decide)
  have Xhf:=zu 28 1 [29,24,20] (by decide)
  have Xhh:=zu 19 0 [17,23,27] (by decide)
  have Xhi:=zu 21 1 [17,29,5] (by decide)
  have Xhj:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xhk:=zu 25 0 [24,27,9] (by decide)
  have Xhl:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xhm:=zu 29 1 [31,25,21] (by decide)
  have Xho:=zu 19 1 [17,23,3] (by decide)
  have Xhp:=zu 22 0 [23,6,54] (by decide)
  have Xhq:=zu 25 1 [29,9,57] (by decide)
  have Xhr:=zu 47 1 [43,39,63] (by decide)
  have Xhs:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xht:=zu 39 1 [38,35,7] (by decide)
  have Xhv:=zl 18 1 [19,16,22,2,50] (by decide)
  have Xhw:=zu 21 1 [20,23,53] (by decide)
  have Xhx:=zu 37 1 [33,53,5] (by decide)
  have Xhz:=zu 28 1 [30,20,12] (by decide)
  have XhB:=zu 19 0 [17,27,51] (by decide)
  have XhC:=zl 35 0 [34,39,43,51,3] (by decide)
  have XhD:=zl 21 1 [20,23,17,29,53] (by decide)
  have XhF:=zl 19 1 [18,17,23,27,3] (by decide)
  have XhG:=zs 36 (by decide)
  have XhH:=zu 22 0 [20,30,6] (by decide)
  have XhI:=zl 25 1 [24,27,29,9,57] (by decide)
  have XhJ:=zs 43 (by decide)
  have XhK:=zu 33 1 [35,37,41] (by decide)
  have XhL:=zu 21 0 [20,23,5] (by decide)
  have XhM:=zu 23 0 [21,7,55] (by decide)
  have XhN:=zu 39 1 [37,47,7] (by decide)
  have XhO:=zs 28 (by decide)
  have XhQ:=zu 19 0 [18,17,3] (by decide)
  have XhR:=zl 37 1 [36,39,33,53,5] (by decide)
  have XhS:=zu 24 1 [25,26,8] (by decide)
  have XhT:=zl 41 0 [40,43,45,33,57] (by decide)
  have XhU:=zl 28 1 [29,30,24,20,12] (by decide)
  have XhV:=zs 45 (by decide)
  have XhW:=zu 19 0 [23,3,51] (by decide)
  have XhX:=zu 35 1 [33,39,51] (by decide)
  have XhY:=zl 21 1 [23,17,29,5,53] (by decide)
  have XhZ:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xib:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xid:=zu 22 0 [18,30,54] (by decide)
  have Xie:=zu 39 0 [37,35,55] (by decide)
  have Xif:=zu 26 1 [24,18,10] (by decide)
  have Xih:=zu 21 0 [20,5,53] (by decide)
  have Xii:=zu 37 1 [36,53,5] (by decide)
  have Xij:=zu 23 1 [21,19,31] (by decide)
  have Xik:=zl 28 0 [29,24,20,12,60] (by decide)
  have Xil:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xim:=zu 19 0 [18,23,51] (by decide)
  have Xin:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xio:=zu 21 1 [23,17,53] (by decide)
  have Xip:=zs 38 (by decide)
  have Xiq:=zu 41 1 [45,57,9] (by decide)
  have Xir:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xis:=zu 19 1 [18,17,51] (by decide)
  have Xit:=zu 35 1 [39,51,3] (by decide)
  have Xiu:=zu 22 0 [23,20,54] (by decide)
  have Xiv:=zs 39 (by decide)
  have Xiw:=zu 25 1 [24,17,57] (by decide)
  have Xix:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xiy:=zu 30 1 [31,28,26] (by decide)
  have XiA:=zl 26 1 [27,30,18,10,58] (by decide)
  have XiC:=zl 31 1 [30,29,27,23,15] (by decide)
  have XiE:=zl 20 1 [21,22,16,28,4] (by decide)
  have XiF:=zu 37 0 [39,33,5] (by decide)
  have XiG:=zu 23 0 [22,19,7] (by decide)
  have XiH:=zu 39 1 [38,37,47] (by decide)
  have XiI:=zu 27 0 [25,19,59] (by decide)
  have XiK:=zl 33 1 [32,35,37,49,1] (by decide)
  have XiL:=zl 21 0 [23,17,29,5,53] (by decide)
  have XiM:=zu 37 1 [39,53,5] (by decide)
  have XiN:=zl 23 1 [22,21,19,7,55] (by decide)
  have XiO:=zu 19 0 [17,23,3] (by decide)
  have XiP:=zu 21 1 [17,5,53] (by decide)
  have XiQ:=zu 25 0 [24,27,57] (by decide)
  have XiR:=zl 41 1 [40,43,33,57,9] (by decide)
  have XiT:=zu 19 1 [17,23,51] (by decide)
  have XiU:=zl 35 1 [34,33,43,51,3] (by decide)
  have XiV:=zu 22 0 [20,18,30] (by decide)
  have XiW:=zu 25 1 [17,9,57] (by decide)
  have XiY:=zl 47 1 [46,45,43,39,15] (by decide)
  have XiZ:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xja:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xjb:=zu 23 0 [22,7,55] (by decide)
  have Xjc:=zu 39 1 [38,47,7] (by decide)
  have Xjd:=zs 19 (by decide)
  have Xjf:=zu 21 1 [20,17,5] (by decide)
  have Xjg:=zu 37 1 [45,53,5] (by decide)
  have Xjh:=zs 24 (by decide)
  have Xjj:=zu 28 1 [30,20,60] (by decide)
  have Xjl:=zu 19 0 [17,3,51] (by decide)
  have Xjm:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xjn:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xjo:=zu 25 0 [27,17,9] (by decide)
  have Xjq:=zl 29 1 [28,25,21,13,61] (by decide)
  have Xjs:=zc 10 (by decide)
  have Xjt:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xjv:=zu 22 0 [20,30,54] (by decide)
  have Xjw:=zl 25 1 [24,27,17,9,57] (by decide)
  have Xjx:=zu 21 0 [20,23,53] (by decide)
  have Xjy:=zu 37 1 [36,39,33] (by decide)
  have Xjz:=zu 39 1 [35,47,7] (by decide)
  have XjA:=zu 28 0 [30,24,20] (by decide)
  have XjC:=zu 19 0 [18,17,51] (by decide)
  have XjE:=zu 21 1 [20,5,53] (by decide)
  have XjF:=zl 37 1 [36,39,45,53,5] (by decide)
  have XjG:=zu 24 1 [25,26,56] (by decide)
  have XjH:=zl 28 1 [29,30,24,20,60] (by decide)
  have XjI:=zu 19 0 [27,3,51] (by decide)
  have XjJ:=zu 35 1 [33,39,3] (by decide)
  have XjK:=zu 22 0 [23,20,18] (by decide)
  have XjL:=zl 38 1 [39,36,34,46,6] (by decide)
  have XjM:=zu 25 1 [24,29,9] (by decide)
  have XjP:=zs 20 (by decide)
  have XjR:=zu 22 0 [18,6,54] (by decide)
  have XjS:=zl 26 1 [27,24,30,18,58] (by decide)
  have XjT:=zu 31 1 [30,29,63] (by decide)
  have XjU:=zu 33 1 [37,41,49] (by decide)
  have XjV:=zu 21 0 [23,17,5] (by decide)
  have XjW:=zu 37 1 [39,33,53] (by decide)
  have XjX:=zu 23 1 [21,19,7] (by decide)
  have XjZ:=zu 19 0 [18,27,3] (by decide)
  have Xka:=zs 35 (by decide)
  have Xkb:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xkc:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xkd:=zu 41 1 [33,57,9] (by decide)
  have Xke:=zu 29 1 [28,31,25] (by decide)
  have Xkg:=zu 19 1 [18,23,3] (by decide)
  have Xkh:=zu 39 0 [38,37,35] (by decide)
  have Xki:=zu 25 1 [24,9,57] (by decide)
  have Xkk:=zu 20 1 [21,28,4] (by decide)
  have Xkl:=zl 36 1 [37,38,32,52,4] (by decide)
  have Xkm:=zs 23 (by decide)
  have Xkn:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xks:=zu 3 1 [1,7,19] (by decide)
  have Xkt:=zl 9 1 [8,11,1,25,41] (by decide)
  have Xku:=zu 27 0 [25,31,19] (by decide)
  have Xkw:=zu 28 1 [29,30,20] (by decide)
  have Xkx:=zu 35 0 [34,33,3] (by decide)
  have Xky:=zu 5 0 [7,1,13] (by decide)
  have Xkz:=zu 21 1 [23,29,53] (by decide)
  have XkA:=zu 19 1 [18,23,51] (by decide)
  have XkB:=zu 22 0 [23,30,6] (by decide)
  have XkC:=zu 39 0 [38,37,47] (by decide)
  have XkD:=zu 30 1 [31,28,62] (by decide)
  have XkE:=zl 47 0 [46,45,39,63,15] (by decide)
  have XkF:=zl 17 0 [16,19,25,1,49] (by decide)
  have XkG:=zu 3 1 [1,19,35] (by decide)
  have XkH:=zu 39 1 [38,37,7] (by decide)
  have XkI:=zu 37 1 [33,45,53] (by decide)
  have XkJ:=zl 23 1 [22,21,31,7,55] (by decide)
  have XkM:=zu 35 0 [39,51,3] (by decide)
  have XkN:=zu 38 1 [39,34,6] (by decide)
  have XkO:=zl 29 1 [28,31,25,21,61] (by decide)
  have XkP:=zu 19 1 [17,3,51] (by decide)
  have XkQ:=zu 22 0 [20,18,6] (by decide)
  have XkR:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XkS:=zl 33 0 [32,35,41,49,1] (by decide)
  have XkT:=zu 23 0 [21,19,55] (by decide)
  have XkW:=zu 7 1 [6,5,23] (by decide)
  have XkX:=zl 24 0 [25,26,16,8,56] (by decide)
  have XkZ:=zl 29 1 [31,25,21,13,61] (by decide)
  have Xla:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xlb:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xlc:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xle:=zu 22 0 [20,6,54] (by decide)
  have Xlf:=zs 31 (by decide)
  have Xlg:=zu 33 1 [35,37,1] (by decide)
  have Xlh:=zu 37 1 [36,39,53] (by decide)
  have Xli:=zc 4 (by decide)
  have Xlj:=zu 21 1 [23,17,29] (by decide)
  have Xlm:=zu 22 0 [23,20,30] (by decide)
  have Xln:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xlo:=zu 30 0 [31,22,14] (by decide)
  have Xlp:=zs 47 (by decide)
  have Xlr:=zu 6 0 [2,14,38] (by decide)
  have Xls:=zu 22 0 [30,6,54] (by decide)
  have Xlt:=zu 39 0 [37,47,7] (by decide)
  have Xlv:=zc 5 (by decide)
  have Xlx:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xly:=zs 17 (by decide)
  have Xlz:=zu 3 1 [1,7,35] (by decide)
  have XlA:=zu 20 1 [21,4,52] (by decide)
  have XlB:=zu 39 0 [47,55,7] (by decide)
  have XlC:=zu 27 0 [25,31,11] (by decide)
  have XlE:=zl 33 1 [32,35,37,41,49] (by decide)
  have XlG:=zu 37 1 [39,45,53] (by decide)
  have XlH:=zu 7 0 [5,3,39] (by decide)
  have XlJ:=zu 11 0 [10,9,27] (by decide)
  have XlK:=zu 28 1 [29,30,12] (by decide)
  have XlL:=zu 35 0 [33,39,51] (by decide)
  have XlM:=zu 3 0 [2,7,11] (by decide)
  have XlN:=zu 22 0 [23,30,54] (by decide)
  have XlO:=zl 47 0 [46,43,39,63,15] (by decide)
  have XlP:=zu 23 0 [22,31,7] (by decide)
  have XlR:=zu 27 0 [31,19,11] (by decide)
  have XlS:=zu 37 1 [33,45,5] (by decide)
  have XlT:=zl 23 1 [22,19,31,7,55] (by decide)
  have XlV:=zl 5 0 [4,7,1,21,37] (by decide)
  have XlX:=zl 29 1 [28,31,25,13,61] (by decide)
  have XlY:=zl 35 1 [33,39,43,51,3] (by decide)
  have XlZ:=zu 22 0 [20,18,54] (by decide)
  have Xma:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xmb:=zu 30 1 [28,26,62] (by decide)
  have Xmc:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xmd:=zl 37 0 [36,33,45,53,5] (by decide)
  have Xme:=zu 23 0 [21,31,55] (by decide)
  have Xmf:=zl 27 0 [26,25,31,19,11] (by decide)
  have Xmg:=zl 11 1 [10,9,3,27,43] (by decide)
  have Xmh:=zu 35 1 [34,39,3] (by decide)
  have Xmi:=zu 38 1 [34,54,6] (by decide)
  have Xmk:=zl 3 0 [1,7,11,19,35] (by decide)
  have Xml:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xmm:=zu 6 0 [4,14,22] (by decide)
  have Xmn:=zu 39 0 [37,35,47] (by decide)
  have Xmo:=zu 31 0 [30,27,23] (by decide)
  have Xmp:=zu 33 1 [35,41,49] (by decide)
  have Xmq:=zu 37 1 [36,33,53] (by decide)
  have Xmr:=zu 7 0 [6,5,39] (by decide)
  have Xms:=zu 23 0 [31,7,55] (by decide)
  have Xmt:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xmv:=zu 7 1 [5,3,23] (by decide)
  have Xmw:=zu 41 1 [43,57,9] (by decide)
  have Xmy:=zu 35 1 [39,43,51] (by decide)
  have Xmz:=zu 22 0 [23,20,6] (by decide)
  have XmA:=zu 9 0 [8,11,13] (by decide)
  have XmB:=zl 47 0 [46,45,43,39,63] (by decide)
  have XmC:=zu 20 0 [22,28,4] (by decide)
  have XmE:=zl 22 0 [23,20,18,6,54] (by decide)
  have XmG:=zl 17 0 [16,19,21,25,49] (by decide)
  have XmH:=zu 37 0 [36,53,5] (by decide)
  have XmI:=zu 23 0 [22,19,31] (by decide)
  have XmJ:=zu 27 0 [25,31,59] (by decide)
  have XmL:=zl 18 0 [19,16,26,2,50] (by decide)
  have XmN:=zu 37 1 [39,45,5] (by decide)
  have XmO:=zu 7 0 [5,23,39] (by decide)
  have XmP:=zl 23 1 [22,21,19,31,55] (by decide)
  have XmR:=zl 1 1 [3,5,9,17,33] (by decide)
  have XmS:=zu 35 0 [33,39,3] (by decide)
  have XmT:=zl 7 1 [6,5,3,15,39] (by decide)
  have XmU:=zl 35 1 [34,33,39,51,3] (by decide)
  have XmV:=zu 39 0 [38,37,7] (by decide)
  have XmX:=zu 14 1 [12,10,6] (by decide)
  have XmY:=zu 30 1 [31,26,62] (by decide)
  have XmZ:=zu 33 0 [35,41,49] (by decide)
  have Xna:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xnb:=zu 23 0 [22,31,55] (by decide)
  have Xnd:=zu 27 0 [31,19,59] (by decide)
  have Xnf:=zs 34 (by decide)
  have Xng:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xnh:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xni:=zu 38 1 [36,34,54] (by decide)
  have Xnj:=zu 25 0 [24,9,57] (by decide)
  have Xnl:=zl 29 1 [28,31,21,13,61] (by decide)
  have Xnm:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xnn:=zu 39 0 [38,47,55] (by decide)
  have Xno:=zu 30 1 [28,14,62] (by decide)
  have Xnp:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xns:=zu 21 1 [20,29,53] (by decide)
  have Xnt:=zu 7 1 [6,3,23] (by decide)
  have Xnv:=zu 25 1 [24,29,17] (by decide)
  have Xnx:=zu 30 0 [31,28,22] (by decide)
  have Xny:=zu 6 0 [4,14,38] (by decide)
  have XnA:=zl 31 0 [30,29,23,15,63] (by decide)
  have XnB:=zu 33 1 [35,41,1] (by decide)
  have XnC:=zl 39 1 [38,35,47,55,7] (by decide)
  have XnD:=zu 24 1 [26,8,56] (by decide)
  have XnF:=zu 9 0 [8,13,41] (by decide)
  have XnG:=zl 47 0 [46,45,43,39,15] (by decide)
  have XnH:=zl 20 0 [21,16,28,4,52] (by decide)
  have XnI:=zl 22 0 [23,18,30,6,54] (by decide)
  have XnJ:=zu 39 0 [35,47,55] (by decide)
  have XnK:=zu 3 1 [1,11,35] (by decide)
  have XnN:=zu 7 0 [3,23,39] (by decide)
  have XnP:=zu 28 1 [29,24,12] (by decide)
  have XnR:=zs 2 (by decide)
  have XnS:=zu 35 0 [33,51,3] (by decide)
  have XnT:=zu 38 1 [39,34,54] (by decide)
  have XnU:=zl 7 1 [6,5,3,23,39] (by decide)
  have XnV:=zl 29 1 [28,31,25,21,13] (by decide)
  have XnW:=zu 39 0 [38,35,47] (by decide)
  have XnX:=zu 9 0 [13,1,41] (by decide)
  have XnY:=zu 14 1 [12,6,30] (by decide)
  have XnZ:=zu 30 1 [31,14,62] (by decide)
  have Xoa:=zl 37 0 [36,39,33,53,5] (by decide)
  have Xob:=zu 27 0 [31,11,59] (by decide)
  have Xoc:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xod:=zl 11 1 [10,9,15,3,43] (by decide)
  have Xoe:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xof:=zu 38 1 [36,34,6] (by decide)
  have Xoh:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xoi:=zu 39 0 [38,47,7] (by decide)
  have Xok:=zu 30 1 [26,14,62] (by decide)
  have Xol:=zu 33 1 [35,37,49] (by decide)
  have Xom:=zu 23 0 [19,31,55] (by decide)
  have Xon:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xop:=zu 30 0 [31,28,14] (by decide)
  have Xoq:=zu 3 1 [2,7,19] (by decide)
  have Xor:=zu 6 0 [2,14,22] (by decide)
  have Xos:=zu 39 0 [37,47,55] (by decide)
  have Xov:=zs 4 (by decide)
  have Xow:=zu 7 0 [6,23,39] (by decide)
  have Xox:=zl 39 1 [37,35,47,55,7] (by decide)
  have Xoy:=zu 28 1 [29,30,24] (by decide)
  have Xoz:=zu 5 0 [4,7,13] (by decide)
  have XoA:=zu 21 1 [23,29,5] (by decide)
  have XoB:=zu 35 1 [43,51,3] (by decide)
  have XoC:=zu 22 0 [23,18,30] (by decide)
  have XoD:=zu 9 0 [11,13,1] (by decide)
  have XoE:=zu 30 1 [31,28,14] (by decide)
  have XoF:=zl 47 0 [46,45,43,63,15] (by decide)
  have XoG:=zu 39 0 [35,47,7] (by decide)
  have XoH:=zl 6 1 [7,4,2,14,38] (by decide)
  have XoI:=zu 11 1 [10,9,3] (by decide)
  have XoJ:=zb 61 4 (by decide)
  have XoL:=zp false [6,15,29] [] 0 0 (by decide)
  have XoM:=zl 53 1 [52,55,49,61,21] (by decide)
  have XoN:=zl 61 0 [63,57,53,45,29] (by decide)
  have XoO:=zp false [20,23,53] [] 0 0 (by decide)
  have XoQ:=zp true [14,21,28] [] 0 0 (by decide)
  have XoR:=zu 55 0 [54,51,39] (by decide)
  have XoS:=zp true [7,11,21] [] 0 0 (by decide)
  have XoT:=zp true [21,28,35] [] 0 0 (by decide)
  have XoU:=zp false [15,29,54] [] 0 0 (by decide)
  have XoV:=zb 37 4 (by decide)
  have XoW:=zp true [13,19,35] [] 0 0 (by decide)
  have XoX:=zp false [5,15,29] [] 0 0 (by decide)
  have XoY:=zu 51 0 [55,59,35] (by decide)
  have XoZ:=zs 57 (by decide)
  have Xpa:=zp true [7,13,38] [] 0 0 (by decide)
  have Xpb:=zp false [15,51,57] [] 0 0 (by decide)
  have Xpc:=zb 13 1 (by decide)
  have Xpd:=zp true [11,14,28] [] 0 0 (by decide)
  have Xpe:=zb 44 4 (by decide)
  have Xpf:=zp true [13,25] [32] 0 1 (by decide)
  have Xpg:=zp true [13,25,41] [] 0 0 (by decide)
  have Xph:=zp true [28,38] [32] 0 1 (by decide)
  have Xpi:=zp true [19,21,38] [] 0 0 (by decide)
  have Xpj:=zp false [15,17,51] [] 0 0 (by decide)
  have Xpk:=zp true [25,37,41] [] 0 0 (by decide)
  have Xpl:=zp false [17,24,53] [] 0 0 (by decide)
  have Xpm:=zp false [29,53,57] [] 0 0 (by decide)
  have Xpn:=zb 55 2 (by decide)
  have Xpo:=zp false [3,15,29] [] 0 0 (by decide)
  have Xpp:=zp false [6,15,54] [] 0 0 (by decide)
  have Xpq:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xpr:=zp true [19,37,41] [] 0 0 (by decide)
  have Xps:=zp false [15,23,39] [] 0 0 (by decide)
  have Xpt:=zb 33 4 (by decide)
  have Xpu:=zp true [13,14,25] [] 0 0 (by decide)
  have Xpw:=zp true [14,21,41] [] 0 0 (by decide)
  have Xpx:=zu 55 0 [53,51,23] (by decide)
  have Xpy:=zp true [7,11,35] [] 0 0 (by decide)
  have Xpz:=zp false [15,30,53] [] 0 0 (by decide)
  have XpA:=zb 7 0 (by decide)
  have XpB:=zp true [11,13,21] [] 0 0 (by decide)
  have XpC:=zb 38 3 (by decide)
  have XpD:=zp true [13,21,25] [] 0 0 (by decide)
  have XpE:=zp false [5,15,53] [] 0 0 (by decide)
  have XpF:=zu 57 0 [59,61,25] (by decide)
  have XpG:=zp true [7,14,21] [] 0 0 (by decide)
  have XpH:=zp false [17,18,23] [] 0 0 (by decide)
  have XpI:=zb 13 5 (by decide)
  have XpJ:=zp true [11,14,38] [] 0 0 (by decide)
  have XpK:=zp true [13,28,37] [] 0 0 (by decide)
  have XpM:=zp true [28,41] [32] 0 1 (by decide)
  have XpN:=zp false [15,18,23] [] 0 0 (by decide)
  have XpO:=zl 59 0 [58,57,63,51,43] (by decide)
  have XpP:=zp true [7,21,28] [] 0 0 (by decide)
  have XpQ:=zp false [17,29,53] [] 0 0 (by decide)
  have XpR:=zp true [11,21,41] [] 0 0 (by decide)
  have XpS:=zc 2 (by decide)
  have XpT:=zp true [11,35,37] [] 0 0 (by decide)
  have XpU:=zp false [3,15,53] [] 0 0 (by decide)
  have XpW:=zp true [14,19,28] [] 0 0 (by decide)
  have XpX:=zp false [6,23,29] [] 0 0 (by decide)
  have XpY:=zp false [15,23,57] [] 0 0 (by decide)
  have XpZ:=zb 35 2 (by decide)
  have Xqa:=zp true [11,25] [16] 1 0 (by decide)
  have Xqb:=zp true [13,14,37] [] 0 0 (by decide)
  have Xqd:=zp true [14,25,35] [] 0 0 (by decide)
  have Xqe:=zp false [15,33,53] [] 0 0 (by decide)
  have Xqf:=zp true [11,13,35] [] 0 0 (by decide)
  have Xqg:=zb 41 1 (by decide)
  have Xqh:=zp true [11,41] [32] 0 1 (by decide)
  have Xqi:=zp true [13,21,37] [] 0 0 (by decide)
  have Xqj:=zp true [14,35,41] [] 0 0 (by decide)
  have Xqk:=zp false [9,53,57] [] 0 0 (by decide)
  have Xql:=zu 57 1 [49,41,25] (by decide)
  have Xqm:=zp true [7,14,35] [] 0 0 (by decide)
  have Xqn:=zp false [17,20,29] [] 0 0 (by decide)
  have Xqo:=zb 14 3 (by decide)
  have Xqp:=zp true [11,19,25] [] 0 0 (by decide)
  have Xqq:=zp true [13,35] [32] 0 1 (by decide)
  have Xqr:=zp false [5,29,53] [] 0 0 (by decide)
  have Xqs:=zp false [15,18,54] [] 0 0 (by decide)
  have Xqt:=zp true [7,21,41] [] 0 0 (by decide)
  have Xqu:=zb 28 0 (by decide)
  have Xqv:=zp true [11,25,35] [] 0 0 (by decide)
  have Xqx:=zp true [11,37,38] [] 0 0 (by decide)
  have Xqz:=zp true [21,25,37] [] 0 0 (by decide)
  have XqA:=zp false [15,29,33] [] 0 0 (by decide)
  have XqB:=zp true [7,35,37] [] 0 0 (by decide)
  have XqC:=zb 37 0 (by decide)
  have XqD:=zp true [13,19,21] [] 0 0 (by decide)
  have XqE:=zp false [9,17,29] [] 0 0 (by decide)
  have XqF:=zp true [7,13,25] [] 0 0 (by decide)
  have XqG:=zp false [15,39,54] [] 0 0 (by decide)
  have XqH:=zb 11 1 (by decide)
  have XqI:=zp false [23,51,53] [] 0 0 (by decide)
  have XqJ:=zb 41 5 (by decide)
  have XqK:=zp true [13,25,28] [] 0 0 (by decide)
  have XqM:=zp true [19,21,28] [] 0 0 (by decide)
  have XqN:=zp true [7,19,28] [] 0 0 (by decide)
  have XqO:=zp true [25,35,37] [] 0 0 (by decide)
  have XqP:=zp false [17,23,29] [] 0 0 (by decide)
  have XqQ:=zp true [11,19,41] [] 0 0 (by decide)
  have XqR:=zp false [29,51,53] [] 0 0 (by decide)
  have XqS:=zp true [13,41] [16] 1 0 (by decide)
  have XqT:=zp false [6,15,17] [] 0 0 (by decide)
  have XqU:=zu 53 0 [61,37,21] (by decide)
  have XqV:=zl 61 0 [60,63,57,53,45] (by decide)
  have XqW:=zp true [28,35,41] [] 0 0 (by decide)
  have XqY:=zb 61 1 (by decide)
  have XqZ:=zb 61 5 (by decide)
  have Xra:=zp true [11,28,41] [] 0 0 (by decide)
  have Xrc:=zp true [13,37,41] [] 0 0 (by decide)
  have Xrd:=zp false [6,15,30] [] 0 0 (by decide)
  have Xre:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xrf:=zp false [15,23,29] [] 0 0 (by decide)
  have Xrg:=zp true [28,38,41] [] 0 0 (by decide)
  have Xrh:=zp false [3,18,51] [] 0 0 (by decide)
  have Xrj:=zu 55 0 [54,51,23] (by decide)
  have Xrk:=zp true [7,11,25] [] 0 0 (by decide)
  have Xrl:=zp true [21,28,37] [] 0 0 (by decide)
  have Xrm:=zp false [15,29,57] [] 0 0 (by decide)
  have Xrn:=zp false [23,29,51] [] 0 0 (by decide)
  have Xro:=zb 38 0 (by decide)
  have Xrp:=zp true [13,19,37] [] 0 0 (by decide)
  have Xrq:=zp false [5,15,30] [] 0 0 (by decide)
  have Xrr:=zu 51 0 [55,59,19] (by decide)
  have Xrs:=zp true [25,28] [32] 0 1 (by decide)
  have Xrt:=zp true [14,28,41] [] 0 0 (by decide)
  have Xru:=zp true [7,13,41] [] 0 0 (by decide)
  have Xrv:=zp false [15,53,54] [] 0 0 (by decide)
  have Xrw:=zb 13 2 (by decide)
  have Xrx:=zp false [5,23,29] [] 0 0 (by decide)
  have Xry:=zp true [19,21,41] [] 0 0 (by decide)
  have Xrz:=zp false [15,17,53] [] 0 0 (by decide)
  have XrA:=zp true [7,19,41] [] 0 0 (by decide)
  have XrB:=zp true [11,21,35] [] 0 0 (by decide)
  have XrC:=zb 55 3 (by decide)
  have XrD:=zp true [7,11] [32] 0 1 (by decide)
  have XrE:=zp false [3,15,30] [] 0 0 (by decide)
  have XrF:=zs 54 (by decide)
  have XrG:=zp false [15,23,51] [] 0 0 (by decide)
  have XrH:=zp true [7,28,41] [] 0 0 (by decide)
  have XrI:=zp false [20,29,53] [] 0 0 (by decide)
  have XrJ:=zb 33 5 (by decide)
  have XrK:=zp true [13,14,28] [] 0 0 (by decide)
  have XrL:=zp false [3,23,51] [] 0 0 (by decide)
  have XrM:=zp false [9,15,23] [] 0 0 (by decide)
  have XrN:=zp true [7,11,37] [] 0 0 (by decide)
  have XrO:=zp false [15,30,54] [] 0 0 (by decide)
  have XrP:=zb 7 1 (by decide)
  have XrQ:=zp true [11,13,25] [] 0 0 (by decide)
  have XrR:=zb 38 4 (by decide)
  have XrS:=zp true [11,37] [32] 0 1 (by decide)
  have XrT:=zp true [13,21,28] [] 0 0 (by decide)
  have XrU:=zp false [9,29,57] [] 0 0 (by decide)
  have XrV:=zu 57 0 [59,41,25] (by decide)
  have XrW:=zp true [7,14,25] [] 0 0 (by decide)
  have XrX:=zp true [25,28,41] [] 0 0 (by decide)
  have XrY:=zb 14 0 (by decide)
  have XrZ:=zp true [11,14,41] [] 0 0 (by decide)
  have Xsa:=zp true [13,28,38] [] 0 0 (by decide)
  have Xsb:=zp true [19,25,35] [] 0 0 (by decide)
  have Xsc:=zp false [15,18,29] [] 0 0 (by decide)
  have Xsd:=zs 60 (by decide)
  have Xse:=zp false [17,29,57] [] 0 0 (by decide)
  have Xsf:=zp false [51,53,57] [] 0 0 (by decide)
  have Xsg:=zb 59 1 (by decide)
  have Xsh:=zp true [11,35,38] [] 0 0 (by decide)
  have Xsi:=zp false [3,15,57] [] 0 0 (by decide)
  have Xsj:=zu 54 0 [55,38,22] (by decide)
  have Xsk:=zp true [38,41] [32] 0 1 (by decide)
  have Xsl:=zp false [15,24,29] [] 0 0 (by decide)
  have Xsm:=zb 35 3 (by decide)
  have Xsn:=zp true [11,25] [32] 0 1 (by decide)
  have Xso:=zp true [13,14,38] [] 0 0 (by decide)
  have Xsp:=zp false [3,29,54] [] 0 0 (by decide)
  have Xsq:=zp true [21,35] [16] 1 0 (by decide)
  have Xsr:=zp true [14,25,37] [] 0 0 (by decide)
  have Xss:=zp false [9,15,53] [] 0 0 (by decide)
  have Xst:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xsu:=zp true [7,13,14] [] 0 0 (by decide)
  have Xsv:=zp true [11,13,37] [] 0 0 (by decide)
  have Xsw:=zb 41 2 (by decide)
  have Xsx:=zp true [13,21,38] [] 0 0 (by decide)
  have Xsy:=zp false [5,17,29] [] 0 0 (by decide)
  have Xsz:=zl 51 1 [50,55,59,35,19] (by decide)
  have XsA:=zp true [14,37,41] [] 0 0 (by decide)
  have XsB:=zp false [15,17,18] [] 0 0 (by decide)
  have XsC:=zl 57 1 [56,59,61,49,41] (by decide)
  have XsD:=zp true [7,14,41] [] 0 0 (by decide)
  have XsE:=zp false [17,20,53] [] 0 0 (by decide)
  have XsF:=zb 14 4 (by decide)
  have XsG:=zp true [11,19,28] [] 0 0 (by decide)
  have XsH:=zp false [29,39,51] [] 0 0 (by decide)
  have XsI:=zu 53 0 [55,61,37] (by decide)
  have XsJ:=zp true [19,28,35] [] 0 0 (by decide)
  have XsK:=zp false [15,20,23] [] 0 0 (by decide)
  have XsL:=zb 28 1 (by decide)
  have XsM:=zp true [11,25,37] [] 0 0 (by decide)
  have XsO:=zp true [11,37,41] [] 0 0 (by decide)
  have XsP:=zp false [3,17,51] [] 0 0 (by decide)
  have XsR:=zu 55 0 [54,53,51] (by decide)
  have XsS:=zp true [7,11,13] [] 0 0 (by decide)
  have XsT:=zp true [21,25,41] [] 0 0 (by decide)
  have XsU:=zp false [15,29,39] [] 0 0 (by decide)
  have XsV:=zp true [7,35,41] [] 0 0 (by decide)
  have XsW:=zp true [35,37,41] [] 0 0 (by decide)
  have XsX:=zp false [23,24,53] [] 0 0 (by decide)
  have XsY:=zb 37 1 (by decide)
  have XsZ:=zp true [13,19,25] [] 0 0 (by decide)
  have Xta:=zp false [5,15,17] [] 0 0 (by decide)
  have Xtb:=zs 51 (by decide)
  have Xtd:=zp true [7,13,28] [] 0 0 (by decide)
  have Xte:=zp true [21,37,41] [] 0 0 (by decide)
  have Xtf:=zp false [15,39,57] [] 0 0 (by decide)
  have Xtg:=zb 11 2 (by decide)
  have Xth:=zp true [11,14,19] [] 0 0 (by decide)
  have Xti:=zp false [15,17] [40] 1 0 (by decide)
  have Xtj:=zb 42 0 (by decide)
  have Xtk:=zp true [13,21] [16] 1 0 (by decide)
  have Xtl:=zp false [5,20,23] [] 0 0 (by decide)
  have Xtn:=zp false [15,17,29] [] 0 0 (by decide)
  have Xto:=zl 57 1 [56,61,49,41,25] (by decide)
  have Xtp:=zp true [25,35,41] [] 0 0 (by decide)
  have Xtq:=zp false [17,23,51] [] 0 0 (by decide)
  have Xtr:=zb 17 4 (by decide)
  have Xts:=zp false [29,51,54] [] 0 0 (by decide)
  have Xtt:=zp true [13,41] [32] 0 1 (by decide)
  have Xtu:=zp true [13,35,38] [] 0 0 (by decide)
  have Xtv:=zp false [6,15,18] [] 0 0 (by decide)
  have Xtw:=zl 61 0 [60,63,57,53,29] (by decide)
  have Xtx:=zp false [53,54] [40] 1 0 (by decide)
  have Xtz:=zc 7 (by decide)
  have XtA:=zc 6 (by decide)
  have XtC:=zl 53 1 [52,55,61,37,21] (by decide)
  have XtD:=zp true [19,35,41] [] 0 0 (by decide)
  have XtE:=zp false [15,23,30] [] 0 0 (by decide)
  have XtF:=zc 11 (by decide)
  have XtG:=zp true [11,13] [32] 0 1 (by decide)
  have XtH:=zp true [13,14,19] [] 0 0 (by decide)
  have XtJ:=zp true [14,21,35] [] 0 0 (by decide)
  have XtK:=zp false [6,39,54] [] 0 0 (by decide)
  have XtL:=zp true [7,11,28] [] 0 0 (by decide)
  have XtM:=zp true [11,13,14] [] 0 0 (by decide)
  have XtN:=zp false [23,29,53] [] 0 0 (by decide)
  have XtO:=zp true [11,35] [32] 0 1 (by decide)
  have XtP:=zu 51 0 [55,35,19] (by decide)
  have XtQ:=zp false [9,23,57] [] 0 0 (by decide)
  have XtR:=zp false [15,53,57] [] 0 0 (by decide)
  have XtS:=zb 13 3 (by decide)
  have XtT:=zp true [11,14,35] [] 0 0 (by decide)
  have XtU:=zp false [29,30,51] [] 0 0 (by decide)
  have XtV:=zp false [5,23,53] [] 0 0 (by decide)
  have XtX:=zp true [28,41] [16] 1 0 (by decide)
  have XtY:=zp false [15,17,54] [] 0 0 (by decide)
  have XtZ:=zu 59 0 [57,51,27] (by decide)
  have Xua:=zp true [25,38,41] [] 0 0 (by decide)
  have Xub:=zp true [11,21,37] [] 0 0 (by decide)
  have Xuc:=zc 9 (by decide)
  have Xud:=zp true [7,13] [32] 0 1 (by decide)
  have Xue:=zp false [3,15,39] [] 0 0 (by decide)
  have Xuf:=zp true [19,21] [16] 1 0 (by decide)
  have Xug:=zp true [14,19,21] [] 0 0 (by decide)
  have Xuh:=zp true [37,41] [16] 1 0 (by decide)
  have Xui:=zp false [15,23,53] [] 0 0 (by decide)
  have Xuk:=zp true [21,28] [32] 0 1 (by decide)
  have Xul:=zp true [14,25,28] [] 0 0 (by decide)
  have Xum:=zp false [9,15,29] [] 0 0 (by decide)
  have Xun:=zu 55 0 [51,39,23] (by decide)
  have Xuo:=zp true [7,11,38] [] 0 0 (by decide)
  have Xup:=zp false [15,30,57] [] 0 0 (by decide)
  have Xuq:=zp true [11,13,28] [] 0 0 (by decide)
  have Xur:=zp false [23,30,53] [] 0 0 (by decide)
  have Xus:=zb 38 5 (by decide)
  have Xut:=zp true [11,38] [32] 0 1 (by decide)
  have Xuu:=zp false [5,17,20] [] 0 0 (by decide)
  have Xuv:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xuw:=zp true [25,38] [32] 0 1 (by decide)
  have Xux:=zu 57 0 [61,41,25] (by decide)
  have Xuy:=zp true [7,14,28] [] 0 0 (by decide)
  have Xuz:=zp false [17,18,51] [] 0 0 (by decide)
  have XuA:=zb 14 1 (by decide)
  have XuB:=zp true [13,28,41] [] 0 0 (by decide)
  have XuC:=zs 53 (by decide)
  have XuE:=zp true [7,21,35] [] 0 0 (by decide)
  have XuF:=zp true [11,25,28] [] 0 0 (by decide)
  have XuH:=zb 59 2 (by decide)
  have XuI:=zp true [11,35,41] [] 0 0 (by decide)
  have XuJ:=zp false [3,17,18] [] 0 0 (by decide)
  have XuL:=zp true [14,19,35] [] 0 0 (by decide)
  have XuM:=zb 35 4 (by decide)
  have XuN:=zp true [13,14,41] [] 0 0 (by decide)
  have XuP:=zp true [21,35] [32] 0 1 (by decide)
  have XuQ:=zp true [14,25,38] [] 0 0 (by decide)
  have XuR:=zp false [9,15,57] [] 0 0 (by decide)
  have XuS:=zl 55 0 [54,51,63,39,23] (by decide)
  have XuT:=zp true [7,13,19] [] 0 0 (by decide)
  have XuU:=zp true [21,35,37] [] 0 0 (by decide)
  have XuV:=zp false [15,39,51] [] 0 0 (by decide)
  have XuW:=zp true [11,13,38] [] 0 0 (by decide)
  have XuX:=zp false [23,39,53] [] 0 0 (by decide)
  have XuY:=zb 41 3 (by decide)
  have XuZ:=zp true [13,14] [32] 0 1 (by decide)
  have Xva:=zp true [13,21,41] [] 0 0 (by decide)
  have Xvb:=zp false [5,17,53] [] 0 0 (by decide)
  have Xvc:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xvd:=zp false [15,17,20] [] 0 0 (by decide)
  have Xve:=zl 57 1 [56,59,61,49,25] (by decide)
  have Xvf:=zp true [7,19,21] [] 0 0 (by decide)
  have Xvg:=zb 14 5 (by decide)
  have Xvh:=zp false [29,39,53] [] 0 0 (by decide)
  have Xvi:=zp true [13,37] [32] 0 1 (by decide)
  have Xvj:=zu 53 0 [55,61,21] (by decide)
  have Xvk:=zp true [19,28,37] [] 0 0 (by decide)
  have Xvl:=zp false [15,20,29] [] 0 0 (by decide)
  have Xvn:=zp true [7,25,28] [] 0 0 (by decide)
  have Xvo:=zp false [18,23,51] [] 0 0 (by decide)
  have Xvp:=zp true [11,25,38] [] 0 0 (by decide)
  have Xvr:=zp true [7,41] [16] 1 0 (by decide)
  have Xvt:=zp false [6,29,39] [] 0 0 (by decide)
  have Xvu:=zu 55 0 [54,53,39] (by decide)
  have Xvv:=zp true [7,11,14] [] 0 0 (by decide)
  have Xvw:=zp false [15,29,51] [] 0 0 (by decide)
  have Xvx:=zp true [35,38,41] [] 0 0 (by decide)
  have Xvy:=zp true [13,19,28] [] 0 0 (by decide)
  have Xvz:=zp false [5,15,20] [] 0 0 (by decide)
  have XvB:=zp false [15,51,53] [] 0 0 (by decide)
  have XvC:=zp true [11,14,21] [] 0 0 (by decide)
  have XvD:=zp false [23,53,57] [] 0 0 (by decide)
  have XvE:=zb 44 0 (by decide)
  have XvF:=zp true [13,21] [32] 0 1 (by decide)
  have XvG:=zp true [13,25,35] [] 0 0 (by decide)
  have XvH:=zp false [5,20,29] [] 0 0 (by decide)
  have XvJ:=zp true [19,21,35] [] 0 0 (by decide)
  have XvK:=zl 57 1 [59,61,49,41,25] (by decide)
  have XvL:=zp true [7,19,35] [] 0 0 (by decide)
  have XvM:=zp false [17,23,53] [] 0 0 (by decide)
  have XvN:=zb 17 5 (by decide)
  have XvO:=zp true [11,21,25] [] 0 0 (by decide)
  have XvP:=zp false [29,51,57] [] 0 0 (by decide)
  have XvQ:=zb 55 0 (by decide)
  have XvR:=zp true [13,35,41] [] 0 0 (by decide)
  have XvS:=zp false [15,20,53] [] 0 0 (by decide)
  have XvT:=zl 61 0 [60,63,57,45,29] (by decide)
  have XvU:=zp true [11,28,35] [] 0 0 (by decide)
  have XvW:=zb 61 2 (by decide)
  have XvX:=zp false [3,15,23] [] 0 0 (by decide)
  have XvY:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XvZ:=zp true [13,38,41] [] 0 0 (by decide)
  have Xwa:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xwb:=zp true [35,41] [32] 0 1 (by decide)
  have Xwc:=zp true [7,28,37] [] 0 0 (by decide)
  have Xwd:=zp true [11,14] [32] 0 1 (by decide)
  have Xwe:=zp true [13,14,21] [] 0 0 (by decide)
  have Xwg:=zp true [14,21,37] [] 0 0 (by decide)
  have Xwh:=zu 55 0 [53,51,39] (by decide)
  have Xwi:=zp true [21,28,41] [] 0 0 (by decide)
  have Xwj:=zp false [15,30,51] [] 0 0 (by decide)
  have Xwk:=zp true [11,13,19] [] 0 0 (by decide)
  have Xwl:=zp false [23,29,57] [] 0 0 (by decide)
  have Xwm:=zb 38 2 (by decide)
  have Xwn:=zu 57 0 [59,61,41] (by decide)
  have Xwo:=zp true [7,14,19] [] 0 0 (by decide)
  have Xwp:=zp false [15,54,57] [] 0 0 (by decide)
  have Xwq:=zb 13 4 (by decide)
  have Xwr:=zp true [11,14,37] [] 0 0 (by decide)
  have Xws:=zp false [29,30,54] [] 0 0 (by decide)
  have Xwt:=zp true [13,28] [32] 0 1 (by decide)
  have Xwu:=zp true [13,28,35] [] 0 0 (by decide)
  have Xww:=zp true [7,21,25] [] 0 0 (by decide)
  have Xwx:=zp false [17,29,51] [] 0 0 (by decide)
  have Xwy:=zb 22 3 (by decide)
  have Xwz:=zp true [11,21,38] [] 0 0 (by decide)
  have XwA:=zp false [39,51,53] [] 0 0 (by decide)
  have XwB:=zb 55 4 (by decide)
  have XwC:=zp false [3,15,51] [] 0 0 (by decide)
  have XwE:=zp true [19,21] [32] 0 1 (by decide)
  have XwF:=zp true [14,19,25] [] 0 0 (by decide)
  have XwG:=zp true [37,41] [32] 0 1 (by decide)
  have XwH:=zp false [15,23,54] [] 0 0 (by decide)
  have XwI:=zp true [13,14,35] [] 0 0 (by decide)
  have XwK:=zl 55 0 [54,53,51,63,39] (by decide)
  have XwL:=zp true [7,11,41] [] 0 0 (by decide)
  have XwM:=zb 7 3 (by decide)
  have XwN:=zp false [23,30,54] [] 0 0 (by decide)
  have XwO:=zb 41 0 (by decide)
  have XwP:=zp true [13,21,35] [] 0 0 (by decide)
  have XwQ:=zp false [5,17,23] [] 0 0 (by decide)
  have XwR:=zl 51 1 [50,49,55,59,19] (by decide)
  have XwS:=zp true [14,35,38] [] 0 0 (by decide)
  have XwT:=zu 57 1 [56,41,25] (by decide)
  have XwU:=zp false [17,20,23] [] 0 0 (by decide)
  have XwV:=zb 14 2 (by decide)
  have XwW:=zp true [11,19,21] [] 0 0 (by decide)
  have XwX:=zp false [5,29,51] [] 0 0 (by decide)
  have XwY:=zp false [15,18,51] [] 0 0 (by decide)
  have XwZ:=zp true [7,21,37] [] 0 0 (by decide)
  have Xxb:=zc 8 (by decide)
  have Xxc:=zp true [7,28] [32] 0 1 (by decide)
  have Xxd:=zp false [3,17,23] [] 0 0 (by decide)
  have Xxf:=zp true [14,19,37] [] 0 0 (by decide)
  have Xxg:=zp true [21,25,35] [] 0 0 (by decide)
  have Xxh:=zp false [15,29,30] [] 0 0 (by decide)
  have Xxi:=zp true [11,28] [32] 0 1 (by decide)
  have Xxk:=zp true [21,37] [32] 0 1 (by decide)
  have Xxl:=zp true [14,25,41] [] 0 0 (by decide)
  have Xxm:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xxn:=zp true [7,13,21] [] 0 0 (by decide)
  have Xxo:=zp true [21,35,41] [] 0 0 (by decide)
  have Xxp:=zp false [15,39,53] [] 0 0 (by decide)
  have Xxq:=zp true [11,13,41] [] 0 0 (by decide)
  have Xxr:=zp false [23,39,57] [] 0 0 (by decide)
  have Xxs:=zb 41 4 (by decide)
  have Xxt:=zp true [19,21,25] [] 0 0 (by decide)
  have Xxu:=zp false [15,17,23] [] 0 0 (by decide)
  have Xxv:=zl 57 1 [56,59,61,41,25] (by decide)
  have Xxw:=zp true [7,19,25] [] 0 0 (by decide)
  have Xxx:=zp true [11,19,35] [] 0 0 (by decide)
  have Xxy:=zp false [23,53] [40] 1 0 (by decide)
  have Xxz:=zp false [29,39,54] [] 0 0 (by decide)
  have XxA:=zp true [13,38] [32] 0 1 (by decide)
  have XxB:=zu 53 0 [55,37,21] (by decide)
  have XxC:=zp false [15,20,30] [] 0 0 (by decide)
  have XxE:=zp true [28,35,38] [] 0 0 (by decide)
  have XxF:=zp true [11,25,41] [] 0 0 (by decide)
  have XxH:=zb 61 0 (by decide)
  have XxI:=zp true [7,41] [32] 0 1 (by decide)
  have XxJ:=zp false [3,18,23] [] 0 0 (by decide)
  have XxL:=zp true [14,21,25] [] 0 0 (by decide)
  have XxM:=zu 55 0 [54,53,23] (by decide)
  have XxN:=zp true [7,11,19] [] 0 0 (by decide)
  have XxO:=zp false [15,29,53] [] 0 0 (by decide)
  have XxP:=zp true [7,37,41] [] 0 0 (by decide)
  have XxQ:=zb 37 3 (by decide)
  have XxR:=zp false [5,15,23] [] 0 0 (by decide)
  have XxS:=zl 56 1 [57,58,60,40,24] (by decide)
  have XxT:=zp true [7,13,35] [] 0 0 (by decide)
  have XxU:=zp false [15,51,54] [] 0 0 (by decide)
  have XxV:=zb 13 0 (by decide)
  have XxW:=zp true [11,14,25] [] 0 0 (by decide)
  have XxX:=zb 44 1 (by decide)
  have XxY:=zp true [13,25] [16] 1 0 (by decide)
  have XxZ:=zp true [13,25,38] [] 0 0 (by decide)
  have Xya:=zp false [5,20,53] [] 0 0 (by decide)
  have Xyc:=zp true [28,37] [32] 0 1 (by decide)
  have Xyd:=zp true [19,21,37] [] 0 0 (by decide)
  have Xye:=zp true [7,19,37] [] 0 0 (by decide)
  have Xyf:=zp true [25,37,38] [] 0 0 (by decide)
  have Xyg:=zp true [11,21,28] [] 0 0 (by decide)
  have Xyh:=zp false [29,53,54] [] 0 0 (by decide)
  have Xyi:=zp false [6,15,23] [] 0 0 (by decide)
  have Xyj:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xyk:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xyl:=zp true [7,25,41] [] 0 0 (by decide)
  have Xym:=zp true [28,37,41] [] 0 0 (by decide)
  have Xyn:=zp false [20,23,29] [] 0 0 (by decide)
  have Xyp:=zb 61 3 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u92 := (R u28 (zs 27 (by decide)) 28)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xaa:=bk65.2.1.1.1.1
  have Xag:=bk65.1.2.2.2.1.1
  have Xai:=bk109.1.1.1.2.1
  have Xan:=bk65.1.1.1.2.2.1
  have Xap:=bk43.1.1.1.1.1
  have Xaq:=bk1.1.2.1.2.2.2
  have Xas:=bk65.2.2.1.2.1.2
  have Xax:=bk109.1.1.1.2.2.1
  have XaC:=bk65.1.1.2.1.2.2
  have XaG:=bk107.1.1.1.1.1
  have XaH:=bk65.1.2.1.2.1.2
  have XaI:=bk65.2.2.1.2.2.1
  have XaK:=bk65.2.1.2.1.1
  have XaM:=bk65.2.2.2.2.2.2
  have XaR:=bk65.1.1.2.2.1.1
  have XaW:=bk65.1.2.2.1.2.1
  have XaX:=bk65.2.2.1.1.1
  have Xbi:=bk65.1.2.1.1.2.1
  have Xbl:=bk109.1.1.1.1.2
  have Xbp:=bk65.1.1.1.1.1
  have Xbt:=bk1.1.2.2.1.1
  have Xbu:=bk65.2.2.1.1.2.1
  have XbC:=bk65.1.1.1.2.2.2
  have XbF:=bk107.1.1.1.1.2.1
  have XbG:=bk65.1.2.1.2.2.1
  have XbH:=bk65.2.2.1.2.2.2
  have XbJ:=bk65.2.1.2.1.2.1
  have XbL:=bk65.2.2.2.2.1.2
  have XbO:=bk1.1.2.2.2.1.2
  have XbP:=bk65.1.1.2.2.1.2
  have XbS:=bk107.1.1.1.2.1.2
  have XbT:=bk65.1.2.1.2.2.2
  have XbV:=bk45.1.1.1.1.1
  have XbW:=bk65.2.1.1.1.2.1
  have Xcc:=bk65.1.2.2.2.1.2
  have Xcd:=bk65.1.1.1.1.2.1
  have Xcj:=bk109.1.1.1.1.1
  have Xcn:=bk65.1.1.1.1.2.2
  have Xcr:=bk65.2.2.1.1.2.2
  have Xcu:=bk65.2.1.2.1.2.2
  have XcA:=bk65.1.1.2.1.1
  have XcF:=bk65.1.2.1.1.2.2
  have XcI:=bk65.2.2.2.2.1.1
  have XcM:=bk65.1.1.2.2.2.2
  have XcR:=bk65.1.2.2.1.1
  have XcU:=bk45.1.1.1.1.2.1
  have XcV:=bk65.2.1.1.1.2.2
  have Xdb:=bk65.1.2.2.2.2.1
  have Xdc:=bk65.1.1.1.2.1
  have Xdj:=bk109.1.1.1.2.2.2
  have Xdm:=bk65.1.1.2.1.2.1
  have Xdq:=bk107.1.1.1.2.1.1
  have Xdr:=bk1.1.2.1.1.2.1
  have Xds:=bk65.2.2.1.2.1.1
  have Xdu:=bk65.2.1.1.2.2.2
  have Xdz:=bk65.1.1.2.2.2.1
  have XdD:=bk107.1.1.2.1.1
  have XdE:=bk65.1.2.1.2.1.1
  have XdF:=bk65.2.1.2.2.2.2
  have XdI:=bk65.2.1.1.2.1.2
  have XdN:=bk65.1.2.1.1.1
  have XdQ:=bk65.1.2.2.1.2.2
  have XdS:=bk45.1.1.1.2.2.1
  have XdZ:=bk65.1.2.2.2.2.2
  have Xee:=bk43.2.2.1.1.1
  have Xej:=bk43.1.2.1.1.2.1
  have Xek:=bk109.1.2.2.2.1
  have Xeq:=bk45.2.1.2.2.2.1
  have Xet:=bk107.1.2.2.2.1.2
  have Xez:=bk107.2.1.2.2.2.1
  have XeC:=bk107.1.2.1.1.2.1
  have XeI:=bk45.2.2.1.2.1
  have XeM:=bk107.1.2.1.2.2.1
  have XeX:=bk109.2.1.2.1.1
  have Xff:=bk43.2.1.2.1.2.1
  have Xfk:=bk45.1.2.1.2.1
  have Xfm:=bk107.1.1.2.2.2.2
  have Xfu:=bk43.1.2.1.2.2.1
  have Xfy:=bk65.2.1.2.2.1.1
  have XfB:=bk107.2.1.2.1.2.2
  have XfE:=bk109.2.1.1.1.1
  have XfL:=bk45.2.1.2.1.2.2
  have XfQ:=bk107.1.2.2.2.1.1
  have XfW:=bk107.2.1.2.2.1.2
  have Xga:=bk107.1.2.1.1.2.2
  have Xgc:=bk109.1.2.1.2.2.1
  have Xgi:=bk109.2.2.1.1.1
  have Xgn:=bk113.1.1.1.2.1
  have Xgr:=bk45.2.1.1.1.1
  have Xgt:=bk107.1.1.2.1.2.2
  have XgD:=bk43.1.2.2.1.1
  have XgI:=bk43.2.1.2.2.1.1
  have XgL:=bk45.2.1.1.2.2.2
  have XgU:=bk43.2.1.1.2.1.2
  have XgZ:=bk65.2.1.2.2.1.2
  have Xhc:=bk107.2.1.2.1.2.1
  have Xhg:=bk109.1.2.2.1.2
  have Xhn:=bk45.2.1.2.1.2.1
  have Xhu:=bk107.2.1.1.2.2.1
  have Xhy:=bk107.1.2.1.2.1.1
  have XhA:=bk109.1.2.1.2.1
  have XhE:=bk109.2.1.2.2.2.2
  have XhP:=bk45.1.2.2.1.2.2
  have Xia:=bk43.2.2.1.1.2.2
  have Xic:=bk109.1.1.2.1.1
  have Xig:=bk43.2.1.2.1.1
  have Xiz:=bk109.1.1.2.2.2.1
  have XiB:=bk43.2.1.1.2.2.2
  have XiD:=bk65.2.1.2.2.2.1
  have XiJ:=bk107.2.1.2.1.1
  have XiS:=bk45.2.1.2.1.1
  have XiX:=bk107.1.2.2.1.1
  have Xje:=bk43.1.1.2.1.2.2
  have Xji:=bk107.1.2.1.2.1.2
  have Xjk:=bk109.1.2.1.1.2
  have Xjp:=bk43.1.2.2.1.2.1
  have Xjr:=bk109.2.1.2.2.1
  have Xju:=bk45.1.1.2.2.1
  have XjB:=bk45.1.2.1.2.2.1
  have XjD:=bk107.1.1.2.2.1.1
  have XjN:=bk43.1.2.1.2.2.2
  have XjO:=bk43.2.2.1.1.2.1
  have XjQ:=bk109.1.1.2.2.1
  have XjY:=bk109.1.2.2.2.2.1
  have Xkf:=bk45.2.1.2.2.1
  have Xkj:=bk107.1.2.2.2.2.1
  have Xko:=bk43.2.1.1.2.2.1
  have Xkp:=bk1.2.1.2.2.1.1
  have Xkq:=bk1.1.1.1.1.2.1
  have Xkr:=bk1.2.1.2.2.2.1
  have Xkv:=bk1.2.2.1.2.1.2
  have XkK:=bk109.1.2.2.1.1
  have XkL:=bk1.2.1.2.1.2.2
  have XkU:=bk45.1.2.2.2.1
  have XkV:=bk43.1.1.2.2.1.2
  have XkY:=bk43.1.2.2.1.2.2
  have Xld:=bk45.1.2.1.1.2.1
  have Xlk:=bk45.2.2.1.1.1
  have Xll:=bk65.2.1.1.2.2.1
  have Xlq:=bk109.1.1.2.1.2
  have Xlu:=bk43.2.1.2.2.2.2
  have Xlw:=bk1.2.1.1.1.1
  have XlD:=bk1.1.2.1.2.1.2
  have XlF:=bk1.2.2.1.1.2.2
  have XlI:=bk43.1.2.1.1.2.2
  have XlQ:=bk43.1.1.2.1.1
  have XlU:=bk1.2.1.2.1.1
  have XlW:=bk43.1.2.2.2.2.1
  have Xmj:=bk43.2.2.1.2.1.2
  have Xmu:=bk107.1.1.2.2.2.1
  have Xmx:=bk45.2.2.1.1.2.2
  have XmD:=bk109.1.1.2.2.2.2
  have XmF:=bk43.2.1.2.2.1.2
  have XmK:=bk1.1.2.1.2.1.1
  have XmM:=bk1.2.2.1.2.1.1
  have XmQ:=bk43.1.2.1.2.1.1
  have XmW:=bk107.1.2.2.1.2.1
  have Xnc:=bk43.1.1.1.2.1.2
  have Xne:=bk1.1.2.2.2.1.1
  have Xnk:=bk43.1.2.2.2.1.1
  have Xnq:=bk107.1.1.2.2.1.2
  have Xnr:=bk65.2.2.2.1.1
  have Xnu:=bk65.2.1.1.2.1.1
  have Xnw:=bk43.2.1.1.2.1.1
  have Xnz:=bk1.1.2.2.2.2.1
  have XnE:=bk45.2.1.2.2.2.2
  have XnL:=bk1.1.2.2.1.2.1
  have XnM:=bk1.2.2.1.1.1
  have XnO:=bk43.1.2.1.2.1.2
  have XnQ:=bk109.1.2.1.2.2.2
  have Xog:=bk1.2.2.2.2.1.2
  have Xoj:=bk43.2.1.2.1.2.2
  have Xoo:=bk45.2.2.1.1.2.1
  have Xot:=bk43.2.1.2.2.2.1
  have Xou:=bk1.1.2.2.2.2.2
  by_cases h127 : (∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
    have u27 := (R u91 (zs 26 (by decide)) 91)
    have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
    have u123 := (R u127 (R u107 (R u91 (zu 58 1 [62,42,26] (by decide)) 91) 107) 127)
    have good : Claims4 f s32700 := ⟨⟨⟨⟨⟨⟨Xkq,XoJ,Xkq,Xkq⟩,⟨(R u113 Xaa 113),(zp true [11,28,38] [] 0 0 (by decide)),(R u113 Xaa 113),(R u113 Xaa 113)⟩,⟨(R u49 Xkr 49),(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),(R u49 Xkr 49),(R u49 Xkr 49)⟩,bk113.1.1.2.2.2.1⟩,⟨⟨Xks,(zp true [14,25] [32] 0 1 (by decide)),Xks,Xks⟩,⟨Xea,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Xea,Xea⟩,⟨Xeb,(R (R (R XoL u16 16) u30 30) u80 80),Xeb,Xeb⟩,(R (R XoM u120 120) u126 126)⟩,⟨⟨Xab,(zp true [31,47] [32] 0 1 (by decide)),Xab,Xab⟩,⟨(R u23 Xec 23),(zp true [19,31,38] [] 0 0 (by decide)),(R u23 Xec 23),(R u23 Xec 23)⟩,⟨(R u56 Xed 56),(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),(R u56 Xed 56),(R u56 Xed 56)⟩,(R (R u62 (R XoN u30 30) 62) u64 64)⟩,⟨⟨Xkt,(zp true [7,25,47] [] 0 0 (by decide)),Xkt,Xkt⟩,⟨(R u28 Xku 28),(zp true [28,37,47] [] 0 0 (by decide)),(R u28 Xku 28),(R u28 Xku 28)⟩,⟨(R u60 Xee 60),XoO,(R u60 Xee 60),(R u60 Xee 60)⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Xac 65),(zp true [7,47] [32] 0 1 (by decide)),(R u65 Xac 65),(R u65 Xac 65)⟩,⟨Xad,(zp true [11,38,47] [] 0 0 (by decide)),Xad,Xad⟩,⟨Xef,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),Xef,Xef⟩,bk113.1.2.2.2.1⟩,⟨⟨Xkv,(zp true [19,47] [16] 1 0 (by decide)),Xkv,Xkv⟩,⟨Xeg,XoQ,Xeg,Xeg⟩,⟨Xeh,(R (zp false [6,29,57] [] 0 0 (by decide)) u30 30),Xeh,Xeh⟩,(R u56 XoR 56)⟩,⟨⟨Xae,XoS,Xae,Xae⟩,⟨Xei,XoT,Xei,Xei⟩,⟨(R u45 Xej 45),(R (R (R XoU u16 16) u30 30) u80 80),(R u45 Xej 45),(R u45 Xej 45)⟩,(zb 3 0 (by decide))⟩,⟨⟨Xaf,(zp true [7,37,47] [] 0 0 (by decide)),Xaf,Xaf⟩,⟨Xkw,(zp true [38,41,47] [] 0 0 (by decide)),Xkw,Xkw⟩,⟨Xek,(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),Xek,Xek⟩,XoV⟩⟩,⟨⟨⟨Xag,(zp true [11,35] [16] 0 0 (by decide)),Xag,Xag⟩,⟨(R u28 Xel 28),(R XoW u78 78),(R u28 Xel 28),(R u28 Xel 28)⟩,⟨Xkx,(R (R (R XoX u16 16) u30 30) u80 80),Xkx,Xkx⟩,(R u60 (R u56 XoY 56) 60)⟩,⟨⟨Xky,(zp true [25,28] [16] 0 0 (by decide)),Xky,Xky⟩,⟨Xkz,(zp true [14,28,38] [] 0 0 (by decide)),Xkz,Xkz⟩,⟨Xem,(zp false [9,23,24] [] 0 0 (by decide)),Xem,Xem⟩,XoZ⟩,⟨⟨Xah,(R Xpa u78 78),Xah,Xah⟩,⟨Xen,(zp true [21,41,47] [] 0 0 (by decide)),Xen,Xen⟩,⟨Xeo,(R (R Xpb u16 16) u80 80),Xeo,Xeo⟩,Xpc⟩,⟨⟨Xai,Xpd,Xai,Xai⟩,⟨Xep,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),Xep,Xep⟩,⟨(R u62 Xeq 62),(R (zp false [29,30,33] [] 0 0 (by decide)) u30 30),(R u62 Xeq 62),(R u62 Xeq 62)⟩,Xpe⟩⟩,⟨⟨⟨Xaj,(R Xpf u78 78),Xaj,Xaj⟩,⟨XkA,(R Xpg u78 78),XkA,XkA⟩,⟨Xer,(zp false [5,23,24] [] 0 0 (by decide)),Xer,Xer⟩,bk113.2.2.2.1.1⟩,⟨⟨(R Xak u78 78),Xph,(R Xak u78 78),(R Xak u78 78)⟩,⟨(R u23 XkB 23),Xpi,(R u23 XkB 23),(R u23 XkB 23)⟩,⟨XkC,(R (R Xpj u16 16) u80 80),XkC,XkC⟩,(R u60 bk43.2.2.2.1.2.2 60)⟩,⟨⟨Xal,(zp true [7,19,38] [] 0 0 (by decide)),Xal,Xal⟩,⟨Xes,Xpk,Xes,Xes⟩,⟨Xet,Xpl,Xet,Xet⟩,(zb 20 2 (by decide))⟩,⟨⟨(R Xam u16 16),(zp true [11,21,31] [] 0 0 (by decide)),(R Xam u16 16),(R Xam u16 16)⟩,⟨(R u127 XkD 127),(R (zp false [29,39] [40] 1 0 (by decide)) u30 30),(R u127 XkD 127),(R u127 XkD 127)⟩,⟨(R (R XkE u16 16) u64 64),(R Xpm u30 30),(R (R XkE u16 16) u64 64),(R (R XkE u16 16) u64 64)⟩,Xpn⟩⟩⟩,⟨⟨⟨⟨Xan,(zp true [7,11] [32] 0 0 (by decide)),Xan,Xan⟩,⟨XkF,(zp true [11,31,37] [] 0 0 (by decide)),XkF,XkF⟩,⟨Xeu,(R (R (R Xpo u16 16) u30 30) u80 80),Xeu,Xeu⟩,(zs 49 (by decide))⟩,⟨⟨XkG,(zp true [14,31] [32] 0 1 (by decide)),XkG,XkG⟩,⟨(R Xev u87 87),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R Xev u87 87),(R Xev u87 87)⟩,⟨Xew,(R (R Xpp u16 16) u80 80),Xew,Xew⟩,(R (R Xpq u120 120) u126 126)⟩,⟨⟨Xao,(zp true [35,47] [32] 0 1 (by decide)),Xao,Xao⟩,⟨(R u56 (R u23 Xex 23) 56),Xpr,(R u56 (R u23 Xex 23) 56),(R u56 (R u23 Xex 23) 56)⟩,⟨XkH,(R (R Xps u16 16) u80 80),XkH,XkH⟩,(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u123 123) 127)⟩,⟨⟨Xap,(zp true [7,28,38] [] 0 0 (by decide)),Xap,Xap⟩,⟨(R u60 (R u28 Xey 28) 60),(zp true [31,35,38] [] 0 0 (by decide)),(R u60 (R u28 Xey 28) 60),(R u60 (R u28 Xey 28) 60)⟩,⟨Xez,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),Xez,Xez⟩,Xpt⟩⟩,⟨⟨⟨Xaq,(zp true [11,19] [32] 0 1 (by decide)),Xaq,Xaq⟩,⟨(R u91 Xar 91),(R Xpu u78 78),(R u91 Xar 91),(R u91 Xar 91)⟩,⟨XeA,(zp false [3,23,39] [] 0 0 (by decide)),XeA,XeA⟩,bk113.1.2.1.2.1⟩,⟨⟨Xas,(zp true [21,28] [16] 1 0 (by decide)),Xas,Xas⟩,⟨XeB,Xpw,XeB,XeB⟩,⟨XkI,(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),XkI,XkI⟩,(R u56 Xpx 56)⟩,⟨⟨(R Xat u16 16),Xpy,(R Xat u16 16),(R Xat u16 16)⟩,⟨(R (R XkJ u87 87) u120 120),(zp true [21,28,47] [] 0 0 (by decide)),(R (R XkJ u87 87) u120 120),(R (R XkJ u87 87) u120 120)⟩,⟨(R u109 XeC 109),(R (R Xpz u16 16) u80 80),(R u109 XeC 109),(R u109 XeC 109)⟩,XpA⟩,⟨⟨(R Xau u16 16),(R XpB u78 78),(R Xau u16 16),(R Xau u16 16)⟩,⟨XeD,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),XeD,XeD⟩,⟨XkK,(zp false [23,30,39] [] 0 0 (by decide)),XkK,XkK⟩,XpC⟩⟩,⟨⟨⟨XkL,(zp true [11,37] [32] 0 0 (by decide)),XkL,XkL⟩,⟨XeE,(R XpD u78 78),XeE,XeE⟩,⟨XkM,(R (R XpE u16 16) u80 80),XkM,XkM⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Xav,(zp true [25,31] [32] 0 1 (by decide)),Xav,Xav⟩,⟨XeF,(zp true [14,31,37] [] 0 0 (by decide)),XeF,XeF⟩,⟨XkN,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),XkN,XkN⟩,(R u62 (R u60 XpF 60) 62)⟩,⟨⟨(R Xaw u80 80),XpG,(R Xaw u80 80),(R Xaw u80 80)⟩,⟨XeG,(zp true [25,28,38] [] 0 0 (by decide)),XeG,XeG⟩,⟨XeH,XpH,XeH,XeH⟩,XpI⟩,⟨⟨Xax,XpJ,Xax,Xax⟩,⟨(R XkO u126 126),(R (R (zp false [15,33] [40] 0 0 (by decide)) u16 16) u80 80),(R XkO u126 126),(R XkO u126 126)⟩,⟨(R u62 XeI 62),(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),(R u62 XeI 62),(R u62 XeI 62)⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Xay,(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),Xay,Xay⟩,⟨XkP,(R XpK u78 78),XkP,XkP⟩,⟨XeJ,(R (zp false [5,29,30] [] 0 0 (by decide)) u30 30),XeJ,XeJ⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R Xaz u78 78),XpM,(R Xaz u78 78),(R Xaz u78 78)⟩,⟨(R u23 XkQ 23),(zp true [19,25,31] [] 0 0 (by decide)),(R u23 XkQ 23),(R u23 XkQ 23)⟩,⟨(R u56 XeK 56),(R (R XpN u16 16) u80 80),(R u56 XeK 56),(R u56 XeK 56)⟩,(R (R u60 XpO 60) u64 64)⟩,⟨⟨XaA,XpP,XaA,XaA⟩,⟨(R XeL u92 92),(zp true [25,41,47] [] 0 0 (by decide)),(R XeL u92 92),(R XeL u92 92)⟩,⟨XeM,(R XpQ u30 30),XeM,XeM⟩,(zb 24 4 (by decide))⟩,⟨⟨(R (R XaB u80 80) u111 111),XpR,(R (R XaB u80 80) u111 111),(R (R XaB u80 80) u111 111)⟩,⟨(R u91 XeN 91),(R (zp false [29,54] [40] 1 0 (by decide)) u30 30),(R u91 XeN 91),(R u91 XeN 91)⟩,⟨(R u49 XkR 49),(zp false [39,51,57] [] 0 0 (by decide)),(R u49 XkR 49),(R u49 XkR 49)⟩,XpS⟩⟩⟩,⟨⟨⟨⟨XaC,(zp true [7,19] [32] 0 1 (by decide)),XaC,XaC⟩,⟨XaD,XpT,XaD,XaD⟩,⟨XkS,(R (R XpU u16 16) u80 80),XkS,XkS⟩,bk49.1.2.2.1.2.1⟩,⟨⟨XaE,(zp true [19,25] [16] 0 0 (by decide)),XaE,XaE⟩,⟨XeO,XpW,XeO,XeO⟩,⟨XeP,(R XpX u30 30),XeP,XeP⟩,(R u56 (R u23 (zu 54 0 [55,50,22] (by decide)) 23) 56)⟩,⟨⟨(R XaF u87 87),(zp true [37,47] [32] 0 1 (by decide)),(R XaF u87 87),(R XaF u87 87)⟩,⟨(R u56 XkT 56),(zp true [19,41,47] [] 0 0 (by decide)),(R u56 XkT 56),(R u56 XkT 56)⟩,⟨XeQ,(R (R XpY u16 16) u80 80),XeQ,XeQ⟩,(zb 0 2 (by decide))⟩,⟨⟨XaG,(zp true [7,31,37] [] 0 0 (by decide)),XaG,XaG⟩,⟨(R u60 (R u28 XeR 28) 60),(zp true [31,37,41] [] 0 0 (by decide)),(R u60 (R u28 XeR 28) 60),(R u60 (R u28 XeR 28) 60)⟩,⟨XkU,(zp false [20,33,39] [] 0 0 (by decide)),XkU,XkU⟩,XpZ⟩⟩,⟨⟨⟨XaH,Xqa,XaH,XaH⟩,⟨XeS,(R Xqb u78 78),XeS,XeS⟩,⟨XkV,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),XkV,XkV⟩,bk113.2.1.2.1.1⟩,⟨⟨XaI,(zp true [21,31] [32] 0 1 (by decide)),XaI,XaI⟩,⟨XeT,Xqd,XeT,XeT⟩,⟨XeU,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u80 80),XeU,XeU⟩,(R (R u56 (zl 55 0 [54,53,51,63,23] (by decide)) 56) u64 64)⟩,⟨⟨XkW,(zp true [7,11,47] [] 0 0 (by decide)),XkW,XkW⟩,⟨(R XkX u27 27),(zp true [21,31,41] [] 0 0 (by decide)),(R XkX u27 27),(R XkX u27 27)⟩,⟨XeV,(R (R Xqe u16 16) u80 80),XeV,XeV⟩,(zb 7 4 (by decide))⟩,⟨⟨(R (R XaJ u80 80) u92 92),(R Xqf u78 78),(R (R XaJ u80 80) u92 92),(R (R XaJ u80 80) u92 92)⟩,⟨XeW,(zp false [6,57] [40] 1 0 (by decide)),XeW,XeW⟩,⟨XeX,(zp false [23,30,57] [] 0 0 (by decide)),XeX,XeX⟩,Xqg⟩⟩,⟨⟨⟨XaK,Xqh,XaK,XaK⟩,⟨(R u28 XeY 28),(R Xqi u78 78),(R u28 XeY 28),(R u28 XeY 28)⟩,⟨XeZ,(zp false [5,17,24] [] 0 0 (by decide)),XeZ,XeZ⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨XaL,(zp true [25,41] [32] 0 0 (by decide)),XaL,XaL⟩,⟨Xfa,Xqj,Xfa,Xfa⟩,⟨Xfb,Xqk,Xfb,Xfb⟩,Xql⟩,⟨⟨XaM,Xqm,XaM,XaM⟩,⟨(R u28 Xfc 28),(zp true [25,31,37] [] 0 0 (by decide)),(R u28 Xfc 28),(R u28 Xfc 28)⟩,⟨XkY,(R Xqn u30 30),XkY,XkY⟩,Xqo⟩,⟨⟨(R (R XaN u16 16) u30 30),Xqp,(R (R XaN u16 16) u30 30),(R (R XaN u16 16) u30 30)⟩,⟨(R (R XkZ u78 78) u126 126),(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),(R (R XkZ u78 78) u126 126),(R (R XkZ u78 78) u126 126)⟩,⟨(R (R Xla u78 78) u126 126),(R (zp false [29,33,54] [] 0 0 (by decide)) u30 30),(R (R Xla u78 78) u126 126),(R (R Xla u78 78) u126 126)⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Xlb,(R Xqq u78 78),Xlb,Xlb⟩,⟨Xlc,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Xlc,Xlc⟩,⟨Xld,(R Xqr u30 30),Xld,Xld⟩,(R u62 (R u56 (zu 53 0 [55,49,61] (by decide)) 56) 62)⟩,⟨⟨(R u23 XaO 23),(zp true [31,35] [32] 0 1 (by decide)),(R u23 XaO 23),(R u23 XaO 23)⟩,⟨(R u23 Xle 23),(zp true [19,28,31] [] 0 0 (by decide)),(R u23 Xle 23),(R u23 Xle 23)⟩,⟨(R u56 Xfd 56),(R (R Xqs u16 16) u80 80),(R u56 Xfd 56),(R u56 Xfd 56)⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩,⟨⟨XaP,Xqt,XaP,XaP⟩,⟨(R Xfe u92 92),(zp true [28,31,41] [] 0 0 (by decide)),(R Xfe u92 92),(R Xfe u92 92)⟩,⟨Xff,(zp false [17,51,57] [] 0 0 (by decide)),Xff,Xff⟩,Xqu⟩,⟨⟨(R XaQ u111 111),Xqv,(R XaQ u111 111),(R XaQ u111 111)⟩,⟨Xlf,(zp false [39,51] [40] 1 0 (by decide)),Xlf,Xlf⟩,bk113.1.1.1.1.2.2,(zb 59 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨XaR,(zp true [7,31] [16] 1 0 (by decide)),XaR,XaR⟩,⟨XaS,Xqx,XaS,XaS⟩,⟨Xlg,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Xlg,Xlg⟩,bk113.1.2.2.1.2.1⟩,⟨⟨XaT,(zp true [19,35] [32] 0 1 (by decide)),XaT,XaT⟩,⟨Xfg,(zp true [14,19,38] [] 0 0 (by decide)),Xfg,Xfg⟩,⟨Xlh,(R (zp false [6,29,30] [] 0 0 (by decide)) u30 30),Xlh,Xlh⟩,(R (R (zl 54 1 [55,52,50,38,22] (by decide)) u87 87) u120 120)⟩,⟨⟨XaU,(zp true [41,47] [32] 0 1 (by decide)),XaU,XaU⟩,⟨(R u56 Xfh 56),Xqz,(R u56 Xfh 56),(R u56 Xfh 56)⟩,⟨(R Xfi u120 120),(R (R (R XqA u16 16) u30 30) u80 80),(R Xfi u120 120),(R Xfi u120 120)⟩,Xli⟩,⟨⟨(R u107 (R u91 XaV 91) 107),XqB,(R u107 (R u91 XaV 91) 107),(R u107 (R u91 XaV 91) 107)⟩,⟨(R Xfj u30 30),(zp true [31,41,47] [] 0 0 (by decide)),(R Xfj u30 30),(R Xfj u30 30)⟩,⟨Xfk,(zp false [20,53,57] [] 0 0 (by decide)),Xfk,Xfk⟩,XqC⟩⟩,⟨⟨⟨XaW,(zp true [11,31] [16] 0 0 (by decide)),XaW,XaW⟩,⟨(R u28 Xfl 28),(R XqD u78 78),(R u28 Xfl 28),(R u28 Xfl 28)⟩,⟨Xfm,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),Xfm,Xfm⟩,(R (zl 50 1 [51,54,58,34,18] (by decide)) u123 123)⟩,⟨⟨XaX,(zp true [21,38] [32] 0 1 (by decide)),XaX,XaX⟩,⟨Xlj,(zp true [14,25,47] [] 0 0 (by decide)),Xlj,Xlj⟩,⟨Xfn,(R XqE u30 30),Xfn,Xfn⟩,bk49.2.2.2.1.1⟩,⟨⟨XaY,(R XqF u78 78),XaY,XaY⟩,⟨(R u91 Xfo 91),(zp true [21,35,47] [] 0 0 (by decide)),(R u91 Xfo 91),(R u91 Xfo 91)⟩,⟨Xfp,(R (R XqG u16 16) u80 80),Xfp,Xfp⟩,XqH⟩,⟨⟨XaZ,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),XaZ,XaZ⟩,⟨Xfq,(zp false [9,57] [40] 1 0 (by decide)),Xfq,Xfq⟩,⟨Xlk,XqI,Xlk,Xlk⟩,XqJ⟩⟩,⟨⟨⟨Xll,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Xll,Xll⟩,⟨Xfr,(R XqK u78 78),Xfr,Xfr⟩,⟨Xfs,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),Xfs,Xfs⟩,bk113.2.2.1.2.1⟩,⟨⟨Xba,(zp true [28,31] [32] 0 1 (by decide)),Xba,Xba⟩,⟨(R u23 Xlm 23),XqM,(R u23 Xlm 23),(R u23 Xlm 23)⟩,⟨(R Xln u111 111),(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u80 80),(R Xln u111 111),(R Xln u111 111)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Xbb,XqN,Xbb,Xbb⟩,⟨Xft,XqO,Xft,Xft⟩,⟨Xfu,(R XqP u30 30),Xfu,Xfu⟩,(zb 17 2 (by decide))⟩,⟨⟨Xbc,XqQ,Xbc,Xbc⟩,⟨(R u23 Xlo 23),(zp false [23,57] [40] 0 0 (by decide)),(R u23 Xlo 23),(R u23 Xlo 23)⟩,⟨Xlp,(R XqR u30 30),Xlp,Xlp⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨Xbd,(R XqS u78 78),Xbd,Xbd⟩,⟨(R u23 Xfv 23),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u23 Xfv 23),(R u23 Xfv 23)⟩,⟨Xlq,(R (R XqT u16 16) u80 80),Xlq,Xlq⟩,(R u62 XqU 62)⟩,⟨⟨Xlr,(zp true [31,41] [16] 0 0 (by decide)),Xlr,Xlr⟩,⟨(R u23 Xls 23),(zp true [19,28,41] [] 0 0 (by decide)),(R u23 Xls 23),(R u23 Xls 23)⟩,⟨Xlt,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),Xlt,Xlt⟩,(R (R u62 XqV 62) u64 64)⟩,⟨⟨Xbe,(zp true [7,25,35] [] 0 0 (by decide)),Xbe,Xbe⟩,⟨(R (R (R u91 Xfw 91) u92 92) u123 123),XqW,(R (R (R u91 Xfw 91) u92 92) u123 123),(R (R (R u91 Xfw 91) u92 92) u123 123)⟩,⟨(R u60 Xlu 60),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),(R u60 Xlu 60),(R u60 Xlu 60)⟩,Xlv⟩,⟨⟨(R u49 Xlw 49),(zp true [11,25,47] [] 0 0 (by decide)),(R u49 Xlw 49),(R u49 Xlw 49)⟩,⟨(R u128 Xfx 128),(zp false [51,57] [40] 1 0 (by decide)),(R u128 Xfx 128),(R u128 Xfx 128)⟩,bk113.1.1.2.1.2.1,XqY⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xlx 1),XqZ,(R u1 Xlx 1),(R u1 Xlx 1)⟩,⟨Xly,Xra,Xly,Xly⟩,⟨(R u113 Xfy 113),(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R u113 Xfy 113),(R u113 Xfy 113)⟩,bk113.1.2.1.1.2.2⟩,⟨⟨Xlz,(zp true [14,28] [16] 1 0 (by decide)),Xlz,Xlz⟩,⟨XlA,(R Xrc u78 78),XlA,XlA⟩,⟨Xfz,(R (R Xrd u16 16) u80 80),Xfz,Xfz⟩,(R Xre u120 120)⟩,⟨⟨Xbf,(zp true [35,37] [32] 0 1 (by decide)),Xbf,Xbf⟩,⟨(R u56 (R u23 XfA 23) 56),(zp true [19,31,41] [] 0 0 (by decide)),(R u56 (R u23 XfA 23) 56),(R u56 (R u23 XfA 23) 56)⟩,⟨(R u56 XlB 56),(R (R (R Xrf u16 16) u30 30) u80 80),(R u56 XlB 56),(R u56 XlB 56)⟩,(R u128 (R u127 (zu 62 1 [63,60,54] (by decide)) 127) 128)⟩,⟨⟨(R Xbg u78 78),(zp true [7,28,31] [] 0 0 (by decide)),(R Xbg u78 78),(R Xbg u78 78)⟩,⟨(R u28 XlC 28),Xrg,(R u28 XlC 28),(R u28 XlC 28)⟩,⟨XfB,(zp false [20,23,57] [] 0 0 (by decide)),XfB,XfB⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨XlD,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),XlD,XlD⟩,⟨Xbh,(zp true [11,41,47] [] 0 0 (by decide)),Xbh,Xbh⟩,⟨XlE,Xrh,XlE,XlE⟩,bk113.1.2.2.1.2.2⟩,⟨⟨XlF,(zp true [19,47] [32] 0 1 (by decide)),XlF,XlF⟩,⟨XfC,(zp true [14,21,31] [] 0 0 (by decide)),XfC,XfC⟩,⟨XlG,(zp false [6,39,51] [] 0 0 (by decide)),XlG,XlG⟩,(R u56 Xrj 56)⟩,⟨⟨XlH,Xrk,XlH,XlH⟩,⟨XfD,Xrl,XfD,XfD⟩,⟨(R u45 XlI 45),(R (R (R Xrm u16 16) u30 30) u80 80),(R u45 XlI 45),(R u45 XlI 45)⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u28 XlJ 28),(zp true [7,41,47] [] 0 0 (by decide)),(R u28 XlJ 28),(R u28 XlJ 28)⟩,⟨XlK,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),XlK,XlK⟩,⟨XfE,(R Xrn u30 30),XfE,XfE⟩,Xro⟩⟩,⟨⟨⟨Xbi,(zp true [11,35] [32] 0 0 (by decide)),Xbi,Xbi⟩,⟨XfF,(R Xrp u78 78),XfF,XfF⟩,⟨XlL,(R (R Xrq u16 16) u80 80),XlL,XlL⟩,(R u60 (R u56 Xrr 56) 60)⟩,⟨⟨Xbj,Xrs,Xbj,Xbj⟩,⟨XfG,Xrt,XfG,XfG⟩,⟨XfH,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),XfH,XfH⟩,(R u62 (R u60 (zu 57 0 [56,59,61] (by decide)) 60) 62)⟩,⟨⟨(R Xbk u80 80),(R Xru u78 78),(R Xbk u80 80),(R Xbk u80 80)⟩,⟨(R u28 XfI 28),(zp true [25,28,31] [] 0 0 (by decide)),(R u28 XfI 28),(R u28 XfI 28)⟩,⟨XfJ,(R (R Xrv u16 16) u80 80),XfJ,XfJ⟩,Xrw⟩,⟨⟨Xbl,(zp true [11,14,31] [] 0 0 (by decide)),Xbl,Xbl⟩,⟨XfK,(R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30) u80 80),XfK,XfK⟩,⟨XfL,(R (zp false [29,30,39] [] 0 0 (by decide)) u30 30),XfL,XfL⟩,Xli⟩⟩,⟨⟨⟨XlM,(R (zp true [13,28] [16] 0 0 (by decide)) u78 78),XlM,XlM⟩,⟨XfM,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),XfM,XfM⟩,⟨XfN,(R Xrx u30 30),XfN,XfN⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Xbm,(zp true [28,41] [16] 0 0 (by decide)),Xbm,Xbm⟩,⟨(R u23 XlN 23),Xry,(R u23 XlN 23),(R u23 XlN 23)⟩,⟨(R u56 XfO 56),(R (R Xrz u16 16) u80 80),(R u56 XfO 56),(R u56 XfO 56)⟩,(R u60 (R u28 (zu 59 0 [58,57,27] (by decide)) 28) 60)⟩,⟨⟨Xbn,XrA,Xbn,Xbn⟩,⟨XfP,(zp true [25,37,47] [] 0 0 (by decide)),XfP,XfP⟩,⟨XfQ,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),XfQ,XfQ⟩,(zb 21 1 (by decide))⟩,⟨⟨Xbo,XrB,Xbo,Xbo⟩,⟨(R u91 XfR 91),(R (zp false [29,51] [40] 0 0 (by decide)) u30 30),(R u91 XfR 91),(R u91 XfR 91)⟩,⟨(R (R XlO u16 16) u64 64),(zp false [30,39,53] [] 0 0 (by decide)),(R (R XlO u16 16) u64 64),(R (R XlO u16 16) u64 64)⟩,XrC⟩⟩⟩,⟨⟨⟨⟨Xbp,XrD,Xbp,Xbp⟩,⟨Xbq,(zp true [11,31,38] [] 0 0 (by decide)),Xbq,Xbq⟩,⟨XfS,(R (R XrE u16 16) u80 80),XfS,XfS⟩,bk49.1.2.1.2.2.1⟩,⟨⟨Xbr,(zp true [14,47] [32] 0 1 (by decide)),Xbr,Xbr⟩,⟨(R XfT u87 87),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R XfT u87 87),(R XfT u87 87)⟩,⟨XfU,(R (R (zp false [6,15,57] [] 0 0 (by decide)) u16 16) u80 80),XfU,XfU⟩,XrF⟩,⟨⟨(R Xbs u87 87),(zp true [37,38] [32] 0 1 (by decide)),(R Xbs u87 87),(R Xbs u87 87)⟩,⟨(R u23 XlP 23),(zp true [19,37,47] [] 0 0 (by decide)),(R u23 XlP 23),(R u23 XlP 23)⟩,⟨XfV,(R (R XrG u16 16) u80 80),XfV,XfV⟩,(R u128 (R u127 (zu 63 1 [62,47,31] (by decide)) 127) 128)⟩,⟨⟨XlQ,XrH,XlQ,XlQ⟩,⟨(R u28 XlR 28),(zp true [31,35,41] [] 0 0 (by decide)),(R u28 XlR 28),(R u28 XlR 28)⟩,⟨XfW,(R XrI u30 30),XfW,XfW⟩,XrJ⟩⟩,⟨⟨⟨Xbt,(zp true [11,21] [16] 0 0 (by decide)),Xbt,Xbt⟩,⟨(R u91 XfX 91),(R XrK u78 78),(R u91 XfX 91),(R u91 XfX 91)⟩,⟨XfY,XrL,XfY,XfY⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Xbu,(zp true [21,28] [32] 0 0 (by decide)),Xbu,Xbu⟩,⟨XfZ,(zp true [14,21,47] [] 0 0 (by decide)),XfZ,XfZ⟩,⟨XlS,(R (R XrM u16 16) u80 80),XlS,XlS⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩,⟨⟨(R Xbv u16 16),XrN,(R Xbv u16 16),(R Xbv u16 16)⟩,⟨(R (R XlT u87 87) u120 120),(zp true [21,31,35] [] 0 0 (by decide)),(R (R XlT u87 87) u120 120),(R (R XlT u87 87) u120 120)⟩,⟨(R u109 Xga 109),(R (R XrO u16 16) u80 80),(R u109 Xga 109),(R u109 Xga 109)⟩,XrP⟩,⟨⟨Xbw,(R XrQ u78 78),Xbw,Xbw⟩,⟨Xgb,(zp false [5,53] [40] 0 0 (by decide)),Xgb,Xgb⟩,⟨Xgc,(zp false [23,30,51] [] 0 0 (by decide)),Xgc,Xgc⟩,XrR⟩⟩,⟨⟨⟨XlU,XrS,XlU,XlU⟩,⟨(R u28 Xgd 28),(R XrT u78 78),(R u28 Xgd 28),(R u28 Xgd 28)⟩,⟨Xge,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u80 80),Xge,Xge⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨XlV,(zp true [25,37] [32] 0 1 (by decide)),XlV,XlV⟩,⟨Xgf,(zp true [14,31,38] [] 0 0 (by decide)),Xgf,Xgf⟩,⟨Xgg,(R XrU u30 30),Xgg,Xgg⟩,(R u60 XrV 60)⟩,⟨⟨(R Xbx u80 80),XrW,(R Xbx u80 80),(R Xbx u80 80)⟩,⟨Xgh,XrX,Xgh,Xgh⟩,⟨XlW,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),XlW,XlW⟩,XrY⟩,⟨⟨(R Xby u78 78),XrZ,(R Xby u78 78),(R Xby u78 78)⟩,⟨(R (R XlX u78 78) u126 126),(R (R (zp false [15,53] [40] 0 0 (by decide)) u16 16) u80 80),(R (R XlX u78 78) u126 126),(R (R XlX u78 78) u126 126)⟩,⟨Xgi,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),Xgi,Xgi⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Xbz,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Xbz,Xbz⟩,⟨Xgj,(R Xsa u78 78),Xgj,Xgj⟩,⟨XlY,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),XlY,XlY⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨XbA,(zp true [28,47] [16] 1 0 (by decide)),XbA,XbA⟩,⟨(R u23 XlZ 23),Xsb,(R u23 XlZ 23),(R u23 XlZ 23)⟩,⟨Xgk,(R (R (R Xsc u16 16) u30 30) u80 80),Xgk,Xgk⟩,Xsd⟩,⟨⟨Xma,(zp true [7,21,31] [] 0 0 (by decide)),Xma,Xma⟩,⟨(R Xgl u92 92),(zp true [28,31,35] [] 0 0 (by decide)),(R Xgl u92 92),(R Xgl u92 92)⟩,⟨(R (R (R u107 Xgm 107) u111 111) u123 123),(R Xse u30 30),(R (R (R u107 Xgm 107) u111 111) u123 123),(R (R (R u107 Xgm 107) u111 111) u123 123)⟩,(zb 27 0 (by decide))⟩,⟨⟨(R (R XbB u80 80) u111 111),(zp true [11,21,47] [] 0 0 (by decide)),(R (R XbB u80 80) u111 111),(R (R XbB u80 80) u111 111)⟩,⟨(R u127 (R u91 Xmb 91) 127),(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),(R u127 (R u91 Xmb 91) 127),(R u127 (R u91 Xmb 91) 127)⟩,⟨Xgn,Xsf,Xgn,Xgn⟩,Xsg⟩⟩⟩,⟨⟨⟨⟨XbC,(zp true [7,25] [16] 0 0 (by decide)),XbC,XbC⟩,⟨XbD,Xsh,XbD,XbD⟩,⟨Xgo,(R (R Xsi u16 16) u80 80),Xgo,Xgo⟩,bk49.1.2.2.2.2.2⟩,⟨⟨Xmc,(zp true [19,25] [32] 0 0 (by decide)),Xmc,Xmc⟩,⟨Xgp,(zp true [14,19,31] [] 0 0 (by decide)),Xgp,Xgp⟩,⟨Xmd,(zp false [6,23,30] [] 0 0 (by decide)),Xmd,Xmd⟩,(R u56 (R u23 Xsj 23) 56)⟩,⟨⟨(R XbE u87 87),Xsk,(R XbE u87 87),(R XbE u87 87)⟩,⟨(R u56 Xme 56),(zp true [21,25,28] [] 0 0 (by decide)),(R u56 Xme 56),(R u56 Xme 56)⟩,⟨Xgq,(R (R (R Xsl u16 16) u30 30) u80 80),Xgq,Xgq⟩,XpS⟩,⟨⟨XbF,(zp true [7,31,38] [] 0 0 (by decide)),XbF,XbF⟩,⟨(R u28 (R Xmf u27 27) 28),(zp true [31,37,47] [] 0 0 (by decide)),(R u28 (R Xmf u27 27) 28),(R u28 (R Xmf u27 27) 28)⟩,⟨Xgr,(zp false [20,33,51] [] 0 0 (by decide)),Xgr,Xgr⟩,Xsm⟩⟩,⟨⟨⟨XbG,Xsn,XbG,XbG⟩,⟨(R u28 Xgs 28),(R Xso u78 78),(R u28 Xgs 28),(R u28 Xgs 28)⟩,⟨Xgt,(R Xsp u30 30),Xgt,Xgt⟩,bk113.2.1.1.2.1⟩,⟨⟨XbH,Xsq,XbH,XbH⟩,⟨Xgu,Xsr,Xgu,Xgu⟩,⟨Xgv,(R (R Xss u16 16) u80 80),Xgv,Xgv⟩,(R (R u56 Xst 56) u64 64)⟩,⟨⟨XbI,(R Xsu u78 78),XbI,XbI⟩,⟨(R u91 Xgw 91),(zp true [21,31,47] [] 0 0 (by decide)),(R u91 Xgw 91),(R u91 Xgw 91)⟩,⟨Xgx,(R (R (zp false [15,33,57] [] 0 0 (by decide)) u16 16) u80 80),Xgx,Xgx⟩,(zb 7 5 (by decide))⟩,⟨⟨(R Xmg u92 92),(R Xsv u78 78),(R Xmg u92 92),(R Xmg u92 92)⟩,⟨Xgy,(zp false [9,23] [40] 1 0 (by decide)),Xgy,Xgy⟩,⟨(R (R u109 Xgz 109) u111 111),(zp false [23,39,51] [] 0 0 (by decide)),(R (R u109 Xgz 109) u111 111),(R (R u109 Xgz 109) u111 111)⟩,Xsw⟩⟩,⟨⟨⟨XbJ,(zp true [11,47] [32] 0 1 (by decide)),XbJ,XbJ⟩,⟨(R u28 XgA 28),(R Xsx u78 78),(R u28 XgA 28),(R u28 XgA 28)⟩,⟨Xmh,(R Xsy u30 30),Xmh,Xmh⟩,(R (R Xsz u120 120) u124 124)⟩,⟨⟨XbK,(zp true [25,41] [32] 0 1 (by decide)),XbK,XbK⟩,⟨XgB,XsA,XgB,XgB⟩,⟨Xmi,(R (R XsB u16 16) u80 80),Xmi,Xmi⟩,(R (R XsC u124 124) u126 126)⟩,⟨⟨XbL,XsD,XbL,XbL⟩,⟨(R u28 XgC 28),(zp true [25,31,38] [] 0 0 (by decide)),(R u28 XgC 28),(R u28 XgC 28)⟩,⟨XgD,XsE,XgD,XgD⟩,XsF⟩,⟨⟨(R (R XbM u16 16) u30 30),XsG,(R (R XbM u16 16) u30 30),(R (R XbM u16 16) u30 30)⟩,⟨XgE,(zp false [23,33] [40] 1 0 (by decide)),XgE,XgE⟩,⟨(R u45 Xmj 45),(R XsH u30 30),(R u45 Xmj 45),(R u45 Xmj 45)⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Xmk,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Xmk,Xmk⟩,⟨(R XgF u92 92),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R XgF u92 92),(R XgF u92 92)⟩,⟨Xml,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),Xml,Xml⟩,(R u62 (R u56 XsI 56) 62)⟩,⟨⟨(R u23 Xmm 23),(zp true [31,37] [16] 1 0 (by decide)),(R u23 Xmm 23),(R u23 Xmm 23)⟩,⟨(R u23 XgG 23),XsJ,(R u23 XgG 23),(R u23 XgG 23)⟩,⟨Xmn,(R (R XsK u16 16) u80 80),Xmn,Xmn⟩,(R u127 bk109.2.2.2.2.1 127)⟩,⟨⟨XbN,(zp true [7,21,47] [] 0 0 (by decide)),XbN,XbN⟩,⟨(R u91 XgH 91),(zp true [28,31,47] [] 0 0 (by decide)),(R u91 XgH 91),(R u91 XgH 91)⟩,⟨(R u60 XgI 60),(zp false [17,53,57] [] 0 0 (by decide)),(R u60 XgI 60),(R u60 XgI 60)⟩,XsL⟩,⟨⟨(R u49 XbO 49),XsM,(R u49 XbO 49),(R u49 XbO 49)⟩,⟨(R u28 Xmo 28),(zp false [39,53] [40] 1 0 (by decide)),(R u28 Xmo 28),(R u28 Xmo 28)⟩,bk113.1.1.1.1.2.1,(zb 59 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨XbP,(zp true [7,31] [32] 0 1 (by decide)),XbP,XbP⟩,⟨XbQ,XsO,XbQ,XbQ⟩,⟨Xmp,XsP,Xmp,Xmp⟩,bk113.1.2.1.2.2.2⟩,⟨⟨XbR,(zp true [19,37] [32] 0 1 (by decide)),XbR,XbR⟩,⟨XgJ,(zp true [14,19,41] [] 0 0 (by decide)),XgJ,XgJ⟩,⟨Xmq,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),Xmq,Xmq⟩,(R u56 XsR 56)⟩,⟨⟨Xmr,(R XsS u78 78),Xmr,Xmr⟩,⟨(R u56 Xms 56),XsT,(R u56 Xms 56),(R u56 Xms 56)⟩,⟨(R Xmt u120 120),(R (R (R XsU u16 16) u30 30) u80 80),(R Xmt u120 120),(R Xmt u120 120)⟩,(zb 0 5 (by decide))⟩,⟨⟨XbS,XsV,XbS,XbS⟩,⟨(R XgK u30 30),XsW,(R XgK u30 30),(R XgK u30 30)⟩,⟨XgL,XsX,XgL,XgL⟩,XsY⟩⟩,⟨⟨⟨XbT,(zp true [11,31] [16] 1 0 (by decide)),XbT,XbT⟩,⟨XgM,(R XsZ u78 78),XgM,XgM⟩,⟨Xmu,(R (R Xta u16 16) u80 80),Xmu,Xmu⟩,Xtb⟩,⟨⟨XbU,(zp true [21,41] [32] 0 1 (by decide)),XbU,XbU⟩,⟨XgN,(zp true [14,28,31] [] 0 0 (by decide)),XgN,XgN⟩,⟨XgO,(zp false [9,17,57] [] 0 0 (by decide)),XgO,XgO⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Xmv,(R Xtd u78 78),Xmv,Xmv⟩,⟨(R u91 XgP 91),Xte,(R u91 XgP 91),(R u91 XgP 91)⟩,⟨Xmw,(R (R Xtf u16 16) u80 80),Xmw,Xmw⟩,Xtg⟩,⟨⟨XbV,Xth,XbV,XbV⟩,⟨XgQ,(R (R Xti u16 16) u80 80),XgQ,XgQ⟩,⟨(R u62 Xmx 62),(zp false [23,51,57] [] 0 0 (by decide)),(R u62 Xmx 62),(R u62 Xmx 62)⟩,Xtj⟩⟩,⟨⟨⟨XbW,(R Xtk u78 78),XbW,XbW⟩,⟨XgR,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),XgR,XgR⟩,⟨Xmy,Xtl,Xmy,Xmy⟩,bk113.2.2.1.1.2.2⟩,⟨⟨XbX,(zp true [28,35] [16] 0 0 (by decide)),XbX,XbX⟩,⟨(R u23 Xmz 23),(zp true [19,21,31] [] 0 0 (by decide)),(R u23 Xmz 23),(R u23 Xmz 23)⟩,⟨(R XgS u111 111),(R (R (R Xtn u16 16) u30 30) u80 80),(R XgS u111 111),(R XgS u111 111)⟩,(R Xto u126 126)⟩,⟨⟨XmA,(zp true [7,19,31] [] 0 0 (by decide)),XmA,XmA⟩,⟨XgT,Xtp,XgT,XgT⟩,⟨XgU,Xtq,XgU,XgU⟩,Xtr⟩,⟨⟨(R XbY u16 16),(zp true [11,19,47] [] 0 0 (by decide)),(R XbY u16 16),(R XbY u16 16)⟩,⟨(R u23 XgV 23),(zp false [23,57] [40] 1 0 (by decide)),(R u23 XgV 23),(R u23 XgV 23)⟩,⟨(R XmB u64 64),(R Xts u30 30),(R XmB u64 64),(R XmB u64 64)⟩,(zc 3 (by decide))⟩⟩,⟨⟨⟨XbZ,(R Xtt u78 78),XbZ,XbZ⟩,⟨(R u23 XmC 23),(R Xtu u78 78),(R u23 XmC 23),(R u23 XmC 23)⟩,⟨XmD,(R (R Xtv u16 16) u80 80),XmD,XmD⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨(R u23 Xca 23),(zp true [31,41] [16] 1 0 (by decide)),(R u23 Xca 23),(R u23 Xca 23)⟩,⟨(R u23 XmE 23),(zp true [19,28,47] [] 0 0 (by decide)),(R u23 XmE 23),(R u23 XmE 23)⟩,⟨(R u56 XgW 56),(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),(R u56 XgW 56),(R u56 XgW 56)⟩,(R (R u62 (R Xtw u30 30) 62) u64 64)⟩,⟨⟨(R Xcb u78 78),(zp true [7,25,37] [] 0 0 (by decide)),(R Xcb u78 78),(R Xcb u78 78)⟩,⟨(R (R (R u91 XgX 91) u92 92) u123 123),(zp true [28,35,47] [] 0 0 (by decide)),(R (R (R u91 XgX 91) u92 92) u123 123),(R (R (R u91 XgX 91) u92 92) u123 123)⟩,⟨XmF,(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),XmF,XmF⟩,(zb 31 0 (by decide))⟩,⟨⟨(R u113 Xcc 113),(zp true [11,28,31] [] 0 0 (by decide)),(R u113 Xcc 113),(R u113 Xcc 113)⟩,⟨(R u128 XgY 128),Xtx,(R u128 XgY 128),(R u128 XgY 128)⟩,bk113.1.1.2.1.1,Xtz⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xcd,XtA,Xcd,Xcd⟩,⟨XmG,(zp true [11,28,47] [] 0 0 (by decide)),XmG,XmG⟩,⟨(R u113 XgZ 113),(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R u113 XgZ 113),(R u113 XgZ 113)⟩,bk113.1.2.1.1.2.1⟩,⟨⟨Xce,(zp true [14,28] [32] 0 1 (by decide)),Xce,Xce⟩,⟨Xha,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Xha,Xha⟩,⟨XmH,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),XmH,XmH⟩,(R (R XtC u120 120) u126 126)⟩,⟨⟨Xcf,(zp true [35,38] [32] 0 1 (by decide)),Xcf,Xcf⟩,⟨(R u23 XmI 23),XtD,(R u23 XmI 23),(R u23 XmI 23)⟩,⟨Xhb,(R (R XtE u16 16) u80 80),Xhb,Xhb⟩,(R u128 (R u127 (zu 62 1 [63,60,30] (by decide)) 127) 128)⟩,⟨⟨(R Xcg u78 78),(zp true [7,28,35] [] 0 0 (by decide)),(R Xcg u78 78),(R Xcg u78 78)⟩,⟨(R u60 (R u28 XmJ 28) 60),(zp true [28,41,47] [] 0 0 (by decide)),(R u60 (R u28 XmJ 28) 60),(R u60 (R u28 XmJ 28) 60)⟩,⟨Xhc,(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),Xhc,Xhc⟩,XtF⟩⟩,⟨⟨⟨XmK,(R XtG u78 78),XmK,XmK⟩,⟨(R XmL u27 27),(R XtH u78 78),(R XmL u27 27),(R XmL u27 27)⟩,⟨Xhd,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),Xhd,Xhd⟩,bk113.2.1.1.1.1⟩,⟨⟨XmM,(zp true [21,25] [32] 0 0 (by decide)),XmM,XmM⟩,⟨Xhe,XtJ,Xhe,Xhe⟩,⟨XmN,XtK,XmN,XmN⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨XmO,XtL,XmO,XmO⟩,⟨(R (R XmP u87 87) u120 120),(zp true [21,28,38] [] 0 0 (by decide)),(R (R XmP u87 87) u120 120),(R (R XmP u87 87) u120 120)⟩,⟨(R u45 XmQ 45),(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u80 80),(R u45 XmQ 45),(R u45 XmQ 45)⟩,(zb 5 2 (by decide))⟩,⟨⟨(R u28 Xch 28),(R XtM u78 78),(R u28 Xch 28),(R u28 Xch 28)⟩,⟨Xhf,(zp false [3,39] [40] 1 0 (by decide)),Xhf,Xhf⟩,⟨Xhg,(R XtN u30 30),Xhg,Xhg⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨XmR,XtO,XmR,XmR⟩,⟨(R u28 Xhh 28),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u28 Xhh 28),(R u28 Xhh 28)⟩,⟨XmS,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),XmS,XmS⟩,(R u56 XtP 56)⟩,⟨⟨Xci,(zp true [25,31] [16] 0 0 (by decide)),Xci,Xci⟩,⟨Xhi,(zp true [14,28,47] [] 0 0 (by decide)),Xhi,Xhi⟩,⟨Xhj,XtQ,Xhj,Xhj⟩,(R u62 (R u60 (zu 57 0 [59,61,49] (by decide)) 60) 62)⟩,⟨⟨(R XmT u80 80),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R XmT u80 80),(R XmT u80 80)⟩,⟨(R u28 Xhk 28),(zp true [25,28,35] [] 0 0 (by decide)),(R u28 Xhk 28),(R u28 Xhk 28)⟩,⟨Xhl,(R (R XtR u16 16) u80 80),Xhl,Xhl⟩,XtS⟩,⟨⟨Xcj,XtT,Xcj,Xcj⟩,⟨Xhm,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30) u80 80),Xhm,Xhm⟩,⟨(R u62 Xhn 62),(R XtU u30 30),(R u62 Xhn 62),(R u62 Xhn 62)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Xck,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Xck,Xck⟩,⟨Xho,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Xho,Xho⟩,⟨XmU,XtV,XmU,XmU⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R Xcl u78 78),XtX,(R Xcl u78 78),(R Xcl u78 78)⟩,⟨(R u23 Xhp 23),(zp true [19,21,47] [] 0 0 (by decide)),(R u23 Xhp 23),(R u23 Xhp 23)⟩,⟨XmV,(R (R XtY u16 16) u80 80),XmV,XmV⟩,(R u60 (R u28 XtZ 28) 60)⟩,⟨⟨Xcm,(zp true [7,19,47] [] 0 0 (by decide)),Xcm,Xcm⟩,⟨Xhq,Xua,Xhq,Xhq⟩,⟨XmW,(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),XmW,XmW⟩,(zb 22 0 (by decide))⟩,⟨⟨XmX,Xub,XmX,XmX⟩,⟨(R u127 (R u91 XmY 91) 127),(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),(R u127 (R u91 XmY 91) 127),(R u127 (R u91 XmY 91) 127)⟩,⟨(R u128 Xhr 128),(zp false [30,51,57] [] 0 0 (by decide)),(R u128 Xhr 128),(R u128 Xhr 128)⟩,Xuc⟩⟩⟩,⟨⟨⟨⟨Xcn,(R Xud u78 78),Xcn,Xcn⟩,⟨Xco,(zp true [11,31,41] [] 0 0 (by decide)),Xco,Xco⟩,⟨XmZ,(R (R Xue u16 16) u80 80),XmZ,XmZ⟩,bk49.1.2.1.2.1⟩,⟨⟨Xcp,Xuf,Xcp,Xcp⟩,⟨Xhs,Xug,Xhs,Xhs⟩,⟨Xna,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),Xna,Xna⟩,(R u56 (zu 54 0 [55,52,38] (by decide)) 56)⟩,⟨⟨(R Xcq u87 87),Xuh,(R Xcq u87 87),(R Xcq u87 87)⟩,⟨(R u56 (R u23 Xnb 23) 56),(zp true [19,38,41] [] 0 0 (by decide)),(R u56 (R u23 Xnb 23) 56),(R u56 (R u23 Xnb 23) 56)⟩,⟨Xht,(R (R Xui u16 16) u80 80),Xht,Xht⟩,(R u128 (R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120) u124 124) u126 126) 128)⟩,⟨⟨Xnc,(zp true [7,28,47] [] 0 0 (by decide)),Xnc,Xnc⟩,⟨(R u60 (R u28 Xnd 28) 60),(zp true [31,35,47] [] 0 0 (by decide)),(R u60 (R u28 Xnd 28) 60),(R u60 (R u28 Xnd 28) 60)⟩,⟨Xhu,(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),Xhu,Xhu⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Xne,(zp true [11,21] [16] 1 0 (by decide)),Xne,Xne⟩,⟨(R Xhv u87 87),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R Xhv u87 87),(R Xhv u87 87)⟩,⟨Xnf,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),Xnf,Xnf⟩,bk113.2.1.2.1.2.2⟩,⟨⟨Xcr,Xuk,Xcr,Xcr⟩,⟨Xhw,Xul,Xhw,Xhw⟩,⟨Xhx,(R (R (R Xum u16 16) u30 30) u80 80),Xhx,Xhx⟩,(R u56 Xun 56)⟩,⟨⟨(R Xcs u16 16),Xuo,(R Xcs u16 16),(R Xcs u16 16)⟩,⟨(R Xng u120 120),(zp true [21,31,37] [] 0 0 (by decide)),(R Xng u120 120),(R Xng u120 120)⟩,⟨(R u109 Xhy 109),(R (R Xup u16 16) u80 80),(R u109 Xhy 109),(R u109 Xhy 109)⟩,(zb 7 2 (by decide))⟩,⟨⟨(R (R Xct u80 80) u92 92),(R Xuq u78 78),(R (R Xct u80 80) u92 92),(R (R Xct u80 80) u92 92)⟩,⟨Xhz,(zp false [5,53] [40] 1 0 (by decide)),Xhz,Xhz⟩,⟨XhA,Xur,XhA,XhA⟩,Xus⟩⟩,⟨⟨⟨Xcu,Xut,Xcu,Xcu⟩,⟨(R u28 XhB 28),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R u28 XhB 28),(R u28 XhB 28)⟩,⟨XhC,Xuu,XhC,XhC⟩,(R (R Xuv u120 120) u124 124)⟩,⟨⟨Xnh,Xuw,Xnh,Xnh⟩,⟨XhD,(zp true [14,31,41] [] 0 0 (by decide)),XhD,XhD⟩,⟨Xni,(zp false [9,30,57] [] 0 0 (by decide)),Xni,Xni⟩,(R u62 Xux 62)⟩,⟨⟨(R Xcv u80 80),Xuy,(R Xcv u80 80),(R Xcv u80 80)⟩,⟨Xnj,(zp true [25,28,47] [] 0 0 (by decide)),Xnj,Xnj⟩,⟨Xnk,Xuz,Xnk,Xnk⟩,XuA⟩,⟨⟨(R (R Xcw u16 16) u30 30),(zp true [11,14,47] [] 0 0 (by decide)),(R (R Xcw u16 16) u30 30),(R (R Xcw u16 16) u30 30)⟩,⟨(R (R Xnl u78 78) u126 126),(R (R (zp false [15,57] [40] 1 0 (by decide)) u16 16) u80 80),(R (R Xnl u78 78) u126 126),(R (R Xnl u78 78) u126 126)⟩,⟨XhE,(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),XhE,XhE⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Xnm,(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),Xnm,Xnm⟩,⟨(R XhF u92 92),(R XuB u78 78),(R XhF u92 92),(R XhF u92 92)⟩,⟨XhG,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),XhG,XhG⟩,XuC⟩,⟨⟨(R u23 Xcx 23),(zp true [28,47] [32] 0 1 (by decide)),(R u23 Xcx 23),(R u23 Xcx 23)⟩,⟨(R u23 XhH 23),(zp true [19,25,41] [] 0 0 (by decide)),(R u23 XhH 23),(R u23 XhH 23)⟩,⟨(R u56 Xnn 56),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),(R u56 Xnn 56),(R u56 Xnn 56)⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨Xcy,XuE,Xcy,Xcy⟩,⟨(R XhI u92 92),(zp true [28,31,37] [] 0 0 (by decide)),(R XhI u92 92),(R XhI u92 92)⟩,⟨XhJ,(zp false [17,33,39] [] 0 0 (by decide)),XhJ,XhJ⟩,(zb 27 3 (by decide))⟩,⟨⟨(R (R Xcz u80 80) u111 111),XuF,(R (R Xcz u80 80) u111 111),(R (R Xcz u80 80) u111 111)⟩,⟨(R u127 Xno 127),(zp false [30,39] [40] 0 0 (by decide)),(R u127 Xno 127),(R u127 Xno 127)⟩,bk113.1.1.1.2.2.1,XuH⟩⟩⟩,⟨⟨⟨⟨XcA,(zp true [7,25] [32] 0 0 (by decide)),XcA,XcA⟩,⟨XcB,XuI,XcB,XcB⟩,⟨XhK,XuJ,XhK,XhK⟩,bk49.1.2.1.1.2.2⟩,⟨⟨XcC,(zp true [19,31] [16] 1 0 (by decide)),XcC,XcC⟩,⟨XhL,XuL,XhL,XhL⟩,⟨Xnp,(zp false [6,23,53] [] 0 0 (by decide)),Xnp,Xnp⟩,(R u127 (zu 54 1 [52,62,38] (by decide)) 127)⟩,⟨⟨XcD,(zp true [38,47] [32] 0 1 (by decide)),XcD,XcD⟩,⟨(R u56 XhM 56),(zp true [21,25,31] [] 0 0 (by decide)),(R u56 XhM 56),(R u56 XhM 56)⟩,⟨XhN,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),XhN,XhN⟩,(zb 0 3 (by decide))⟩,⟨⟨(R u107 (R u91 XcE 91) 107),(zp true [7,31,41] [] 0 0 (by decide)),(R u107 (R u91 XcE 91) 107),(R u107 (R u91 XcE 91) 107)⟩,⟨XhO,(zp true [31,38,41] [] 0 0 (by decide)),XhO,XhO⟩,⟨XhP,(zp false [20,39,53] [] 0 0 (by decide)),XhP,XhP⟩,XuM⟩⟩,⟨⟨⟨XcF,(zp true [11,28] [16] 1 0 (by decide)),XcF,XcF⟩,⟨XhQ,(R XuN u78 78),XhQ,XhQ⟩,⟨Xnq,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),Xnq,Xnq⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Xnr,XuP,Xnr,Xnr⟩,⟨Xns,XuQ,Xns,Xns⟩,⟨XhR,(R (R XuR u16 16) u80 80),XhR,XhR⟩,(R (R u56 XuS 56) u64 64)⟩,⟨⟨Xnt,(R XuT u78 78),Xnt,Xnt⟩,⟨(R u91 XhS 91),XuU,(R u91 XhS 91),(R u91 XhS 91)⟩,⟨XhT,(R (R XuV u16 16) u80 80),XhT,XhT⟩,(zb 9 0 (by decide))⟩,⟨⟨(R (R XcG u80 80) u92 92),(R XuW u78 78),(R (R XcG u80 80) u92 92),(R (R XcG u80 80) u92 92)⟩,⟨XhU,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),XhU,XhU⟩,⟨XhV,XuX,XhV,XhV⟩,XuY⟩⟩,⟨⟨⟨Xnu,(R XuZ u78 78),Xnu,Xnu⟩,⟨XhW,(R Xva u78 78),XhW,XhW⟩,⟨XhX,Xvb,XhX,XhX⟩,(R (R Xvc u120 120) u124 124)⟩,⟨⟨XcH,(zp true [25,47] [32] 0 1 (by decide)),XcH,XcH⟩,⟨XhY,(zp true [14,41,47] [] 0 0 (by decide)),XhY,XhY⟩,⟨(R XhZ u111 111),(R (R Xvd u16 16) u80 80),(R XhZ u111 111),(R XhZ u111 111)⟩,(R (R Xve u124 124) u126 126)⟩,⟨⟨XcI,Xvf,XcI,XcI⟩,⟨Xnv,(zp true [25,31,41] [] 0 0 (by decide)),Xnv,Xnv⟩,⟨Xnw,(zp false [17,20,57] [] 0 0 (by decide)),Xnw,Xnw⟩,Xvg⟩,⟨⟨(R XcJ u30 30),(zp true [11,19,31] [] 0 0 (by decide)),(R XcJ u30 30),(R XcJ u30 30)⟩,⟨(R u23 Xnx 23),(zp false [23,39] [40] 1 0 (by decide)),(R u23 Xnx 23),(R u23 Xnx 23)⟩,⟨(R u45 Xia 45),(R Xvh u30 30),(R u45 Xia 45),(R u45 Xia 45)⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨XcK,(R Xvi u78 78),XcK,XcK⟩,⟨(R Xib u92 92),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Xib u92 92),(R Xib u92 92)⟩,⟨Xic,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),Xic,Xic⟩,(R u62 (R u56 Xvj 56) 62)⟩,⟨⟨Xny,(zp true [31,37] [32] 0 1 (by decide)),Xny,Xny⟩,⟨(R u23 Xid 23),Xvk,(R u23 Xid 23),(R u23 Xid 23)⟩,⟨(R u56 Xie 56),(R (R (R Xvl u16 16) u30 30) u80 80),(R u56 Xie 56),(R u56 Xie 56)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨XcL,Xvn,XcL,XcL⟩,⟨(R u91 Xif 91),(zp true [28,35,37] [] 0 0 (by decide)),(R u91 Xif 91),(R u91 Xif 91)⟩,⟨Xig,Xvo,Xig,Xig⟩,(zb 28 4 (by decide))⟩,⟨⟨(R u49 Xnz 49),Xvp,(R u49 Xnz 49),(R u49 Xnz 49)⟩,⟨(R (R (R XnA u16 16) u30 30) u64 64),(zp false [39,54] [40] 1 0 (by decide)),(R (R (R XnA u16 16) u30 30) u64 64),(R (R (R XnA u16 16) u30 30) u64 64)⟩,bk113.1.1.2.1.2.2,(zc 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XcM,Xvr,XcM,XcM⟩,⟨XcN,(zp true [11,37,47] [] 0 0 (by decide)),XcN,XcN⟩,⟨XnB,(zp false [3,17,57] [] 0 0 (by decide)),XnB,XnB⟩,bk113.1.2.1.2.2.1⟩,⟨⟨XcO,(zp true [19,38] [32] 0 1 (by decide)),XcO,XcO⟩,⟨Xih,(zp true [14,19,47] [] 0 0 (by decide)),Xih,Xih⟩,⟨Xii,(R Xvt u30 30),Xii,Xii⟩,(R u56 Xvu 56)⟩,⟨⟨XcP,Xvv,XcP,XcP⟩,⟨Xij,(zp true [21,25,47] [] 0 0 (by decide)),Xij,Xij⟩,⟨(R XnC u120 120),(R (R (R Xvw u16 16) u30 30) u80 80),(R XnC u120 120),(R XnC u120 120)⟩,Xlv⟩,⟨⟨(R u107 (R u91 XcQ 91) 107),(zp true [7,35,47] [] 0 0 (by decide)),(R u107 (R u91 XcQ 91) 107),(R u107 (R u91 XcQ 91) 107)⟩,⟨(R Xik u30 30),Xvx,(R Xik u30 30),(R Xik u30 30)⟩,⟨(R u45 Xil 45),(R (zp false [23,29,30] [] 0 0 (by decide)) u30 30),(R u45 Xil 45),(R u45 Xil 45)⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨XcR,(zp true [11,31] [32] 0 0 (by decide)),XcR,XcR⟩,⟨Xim,(R Xvy u78 78),Xim,Xim⟩,⟨Xin,(R (R Xvz u16 16) u80 80),Xin,Xin⟩,(R u60 (R u56 (zu 51 0 [50,55,59] (by decide)) 56) 60)⟩,⟨⟨XcS,(zp true [21,47] [16] 1 0 (by decide)),XcS,XcS⟩,⟨Xio,(zp true [14,28,35] [] 0 0 (by decide)),Xio,Xio⟩,⟨Xip,(zp false [9,20,51] [] 0 0 (by decide)),Xip,Xip⟩,bk113.2.2.2.2.2.2⟩,⟨⟨XcT,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),XcT,XcT⟩,⟨(R u91 XnD 91),(zp true [21,37,47] [] 0 0 (by decide)),(R u91 XnD 91),(R u91 XnD 91)⟩,⟨Xiq,(R (R XvB u16 16) u80 80),Xiq,Xiq⟩,(zb 11 4 (by decide))⟩,⟨⟨XcU,XvC,XcU,XcU⟩,⟨Xir,(R (R (zp false [15,18] [40] 1 0 (by decide)) u16 16) u80 80),Xir,Xir⟩,⟨XnE,XvD,XnE,XnE⟩,XvE⟩⟩,⟨⟨⟨XcV,(R XvF u78 78),XcV,XcV⟩,⟨Xis,(R XvG u78 78),Xis,Xis⟩,⟨Xit,(R XvH u30 30),Xit,Xit⟩,bk113.2.2.1.1.2.1⟩,⟨⟨XcW,(zp true [28,35] [32] 0 0 (by decide)),XcW,XcW⟩,⟨(R u23 Xiu 23),XvJ,(R u23 Xiu 23),(R u23 Xiu 23)⟩,⟨Xiv,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),Xiv,Xiv⟩,(R (R XvK u124 124) u126 126)⟩,⟨⟨XnF,XvL,XnF,XnF⟩,⟨Xiw,(zp true [25,35,47] [] 0 0 (by decide)),Xiw,Xiw⟩,⟨(R u43 Xix 43),XvM,(R u43 Xix 43),(R u43 Xix 43)⟩,XvN⟩,⟨⟨(R XcX u16 16),XvO,(R XcX u16 16),(R XcX u16 16)⟩,⟨(R u91 Xiy 91),(zp false [23,57] [46] 0 0 (by decide)),(R u91 Xiy 91),(R u91 Xiy 91)⟩,⟨(R XnG u16 16),(R XvP u30 30),(R XnG u16 16),(R XnG u16 16)⟩,XvQ⟩⟩,⟨⟨⟨XcY,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),XcY,XcY⟩,⟨XnH,(R XvR u78 78),XnH,XnH⟩,⟨Xiz,(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),Xiz,Xiz⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨XcZ,(zp true [31,41] [32] 0 0 (by decide)),XcZ,XcZ⟩,⟨(R u23 XnI 23),(zp true [19,31,35] [] 0 0 (by decide)),(R u23 XnI 23),(R u23 XnI 23)⟩,⟨(R u56 XnJ 56),(R (R XvS u16 16) u80 80),(R u56 XnJ 56),(R u56 XnJ 56)⟩,(R (R u62 (R XvT u30 30) 62) u64 64)⟩,⟨⟨(R Xda u78 78),(zp true [7,25,38] [] 0 0 (by decide)),(R Xda u78 78),(R Xda u78 78)⟩,⟨(R (R (R u91 XiA 91) u92 92) u123 123),(zp true [28,37,38] [] 0 0 (by decide)),(R (R (R u91 XiA 91) u92 92) u123 123),(R (R (R u91 XiA 91) u92 92) u123 123)⟩,⟨(R u60 XiB 60),(zp false [18,39,53] [] 0 0 (by decide)),(R u60 XiB 60),(R u60 XiB 60)⟩,(zb 31 1 (by decide))⟩,⟨⟨(R u113 Xdb 113),XvU,(R u113 Xdb 113),(R u113 Xdb 113)⟩,⟨(R (R XiC u80 80) u92 92),(zp false [53,57] [40] 1 0 (by decide)),(R (R XiC u80 80) u92 92),(R (R XiC u80 80) u92 92)⟩,bk113.1.2.1.1.1,XvW⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xdc,(zp true [7,11] [16] 0 0 (by decide)),Xdc,Xdc⟩,⟨Xdd,(zp true [11,31,35] [] 0 0 (by decide)),Xdd,Xdd⟩,⟨(R u113 XiD 113),(R (R XvX u16 16) u80 80),(R u113 XiD 113),(R u113 XiD 113)⟩,(R u113 XvY 113)⟩,⟨⟨XnK,(zp true [14,31] [16] 1 0 (by decide)),XnK,XnK⟩,⟨(R XiE u87 87),(R XvZ u78 78),(R XiE u87 87),(R XiE u87 87)⟩,⟨XiF,(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u80 80),XiF,XiF⟩,(R Xwa u126 126)⟩,⟨⟨Xde,Xwb,Xde,Xde⟩,⟨(R u23 XiG 23),(zp true [19,35,47] [] 0 0 (by decide)),(R u23 XiG 23),(R u23 XiG 23)⟩,⟨XiH,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),XiH,XiH⟩,(R u128 (R u127 (zu 62 1 [63,54,30] (by decide)) 127) 128)⟩,⟨⟨Xdf,Xwc,Xdf,Xdf⟩,⟨(R u60 (R u28 XiI 28) 60),(zp true [31,35,37] [] 0 0 (by decide)),(R u60 (R u28 XiI 28) 60),(R u60 (R u28 XiI 28) 60)⟩,⟨XiJ,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),XiJ,XiJ⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨XnL,Xwd,XnL,XnL⟩,⟨(R u91 Xdg 91),(R Xwe u78 78),(R u91 Xdg 91),(R u91 Xdg 91)⟩,⟨XiK,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),XiK,XiK⟩,bk113.1.2.2.2.2.2⟩,⟨⟨XnM,(zp true [21,28] [16] 0 0 (by decide)),XnM,XnM⟩,⟨(R XiL u30 30),Xwg,(R XiL u30 30),(R XiL u30 30)⟩,⟨XiM,(zp false [6,39,57] [] 0 0 (by decide)),XiM,XiM⟩,(R u56 Xwh 56)⟩,⟨⟨XnN,(zp true [7,11,31] [] 0 0 (by decide)),XnN,XnN⟩,⟨(R (R XiN u87 87) u120 120),Xwi,(R (R XiN u87 87) u120 120),(R (R XiN u87 87) u120 120)⟩,⟨(R u45 XnO 45),(R (R Xwj u16 16) u80 80),(R u45 XnO 45),(R u45 XnO 45)⟩,(zb 5 4 (by decide))⟩,⟨⟨(R u28 Xdh 28),(R Xwk u78 78),(R u28 Xdh 28),(R u28 Xdh 28)⟩,⟨XnP,(zp false [5,9] [40] 1 0 (by decide)),XnP,XnP⟩,⟨XnQ,(R Xwl u30 30),XnQ,XnQ⟩,Xwm⟩⟩,⟨⟨⟨XnR,(zp true [11,37] [16] 0 0 (by decide)),XnR,XnR⟩,⟨XiO,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),XiO,XiO⟩,⟨XnS,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),XnS,XnS⟩,(R u60 (zu 51 0 [59,35,19] (by decide)) 60)⟩,⟨⟨Xdi,(zp true [25,31] [16] 1 0 (by decide)),Xdi,Xdi⟩,⟨XiP,(zp true [14,31,35] [] 0 0 (by decide)),XiP,XiP⟩,⟨XnT,(zp false [9,24,53] [] 0 0 (by decide)),XnT,XnT⟩,(R u62 (R u60 Xwn 60) 62)⟩,⟨⟨XnU,Xwo,XnU,XnU⟩,⟨(R u28 XiQ 28),(zp true [25,28,37] [] 0 0 (by decide)),(R u28 XiQ 28),(R u28 XiQ 28)⟩,⟨XiR,(R (R Xwp u16 16) u80 80),XiR,XiR⟩,Xwq⟩,⟨⟨Xdj,Xwr,Xdj,Xdj⟩,⟨(R XnV u78 78),(R (R (zp false [15,30] [40] 1 0 (by decide)) u16 16) u80 80),(R XnV u78 78),(R XnV u78 78)⟩,⟨XiS,(R Xws u30 30),XiS,XiS⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Xdk,(R Xwt u78 78),Xdk,Xdk⟩,⟨XiT,(R Xwu u78 78),XiT,XiT⟩,⟨XiU,(zp false [5,24,53] [] 0 0 (by decide)),XiU,XiU⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R Xdl u78 78),(zp true [28,41] [32] 0 0 (by decide)),(R Xdl u78 78),(R Xdl u78 78)⟩,⟨(R u23 XiV 23),(zp true [19,25,28] [] 0 0 (by decide)),(R u23 XiV 23),(R u23 XiV 23)⟩,⟨XnW,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),XnW,XnW⟩,(R u60 (R u28 (zu 59 0 [57,43,27] (by decide)) 28) 60)⟩,⟨⟨XnX,Xww,XnX,XnX⟩,⟨XiW,(zp true [25,38,47] [] 0 0 (by decide)),XiW,XiW⟩,⟨XiX,(R Xwx u30 30),XiX,XiX⟩,Xwy⟩,⟨⟨XnY,Xwz,XnY,XnY⟩,⟨(R u127 XnZ 127),(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),(R u127 XnZ 127),(R u127 XnZ 127)⟩,⟨(R (R XiY u80 80) u111 111),XwA,(R (R XiY u80 80) u111 111),(R (R XiY u80 80) u111 111)⟩,XwB⟩⟩⟩,⟨⟨⟨⟨Xdm,(zp true [7,19] [16] 1 0 (by decide)),Xdm,Xdm⟩,⟨Xdn,(zp true [11,31,47] [] 0 0 (by decide)),Xdn,Xdn⟩,⟨XiZ,(R (R XwC u16 16) u80 80),XiZ,XiZ⟩,bk49.1.2.2.1.2.2⟩,⟨⟨Xdo,XwE,Xdo,Xdo⟩,⟨(R Xja u87 87),XwF,(R Xja u87 87),(R Xja u87 87)⟩,⟨Xoa,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),Xoa,Xoa⟩,(R u56 (zu 54 0 [55,50,38] (by decide)) 56)⟩,⟨⟨(R Xdp u87 87),XwG,(R Xdp u87 87),(R Xdp u87 87)⟩,⟨(R u56 (R u23 Xjb 23) 56),(zp true [19,38,47] [] 0 0 (by decide)),(R u56 (R u23 Xjb 23) 56),(R u56 (R u23 Xjb 23) 56)⟩,⟨Xjc,(R (R XwH u16 16) u80 80),Xjc,Xjc⟩,(zb 0 0 (by decide))⟩,⟨⟨Xdq,(zp true [7,31,35] [] 0 0 (by decide)),Xdq,Xdq⟩,⟨(R u60 (R u28 Xob 28) 60),(zp true [31,37,38] [] 0 0 (by decide)),(R u60 (R u28 Xob 28) 60),(R u60 (R u28 Xob 28) 60)⟩,⟨(R Xoc u124 124),(zp false [20,30,39] [] 0 0 (by decide)),(R Xoc u124 124),(R Xoc u124 124)⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Xdr,(zp true [11,21] [32] 0 1 (by decide)),Xdr,Xdr⟩,⟨Xjd,(R XwI u78 78),Xjd,Xjd⟩,⟨Xje,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),Xje,Xje⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Xds,(zp true [21,31] [16] 1 0 (by decide)),Xds,Xds⟩,⟨Xjf,(zp true [14,25,31] [] 0 0 (by decide)),Xjf,Xjf⟩,⟨Xjg,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u80 80),Xjg,Xjg⟩,(R (R u56 XwK 56) u64 64)⟩,⟨⟨Xdt,XwL,Xdt,Xdt⟩,⟨Xjh,(zp true [21,31,38] [] 0 0 (by decide)),Xjh,Xjh⟩,⟨(R u109 Xji 109),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),(R u109 Xji 109),(R u109 Xji 109)⟩,XwM⟩,⟨⟨(R Xod u80 80),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Xod u80 80),(R Xod u80 80)⟩,⟨Xjj,(zp false [5,57] [40] 1 0 (by decide)),Xjj,Xjj⟩,⟨Xjk,XwN,Xjk,Xjk⟩,XwO⟩⟩,⟨⟨⟨Xdu,(zp true [11,41] [16] 1 0 (by decide)),Xdu,Xdu⟩,⟨Xjl,(R XwP u78 78),Xjl,Xjl⟩,⟨Xjm,XwQ,Xjm,Xjm⟩,(R (R XwR u120 120) u124 124)⟩,⟨⟨Xoe,(zp true [25,41] [16] 0 0 (by decide)),Xoe,Xoe⟩,⟨Xjn,XwS,Xjn,Xjn⟩,⟨Xof,(zp false [9,39,57] [] 0 0 (by decide)),Xof,Xof⟩,XwT⟩,⟨⟨Xog,(zp true [7,14,31] [] 0 0 (by decide)),Xog,Xog⟩,⟨(R u28 Xjo 28),(zp true [25,31,35] [] 0 0 (by decide)),(R u28 Xjo 28),(R u28 Xjo 28)⟩,⟨Xjp,XwU,Xjp,Xjp⟩,XwV⟩,⟨⟨(R Xdv u16 16),XwW,(R Xdv u16 16),(R Xdv u16 16)⟩,⟨(R (R Xjq u78 78) u126 126),(zp false [20,23] [40] 0 0 (by decide)),(R (R Xjq u78 78) u126 126),(R (R Xjq u78 78) u126 126)⟩,⟨Xjr,(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Xjr,Xjr⟩,Xjs⟩⟩,⟨⟨⟨Xoh,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Xoh,Xoh⟩,⟨(R Xjt u92 92),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Xjt u92 92),(R Xjt u92 92)⟩,⟨Xju,(R XwX u30 30),Xju,Xju⟩,(R u62 (R u56 (zu 53 0 [52,55,61] (by decide)) 56) 62)⟩,⟨⟨Xdw,(zp true [31,35] [16] 1 0 (by decide)),Xdw,Xdw⟩,⟨(R u23 Xjv 23),(zp true [19,25,47] [] 0 0 (by decide)),(R u23 Xjv 23),(R u23 Xjv 23)⟩,⟨Xoi,(R (R XwY u16 16) u80 80),Xoi,Xoi⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩,⟨⟨Xdx,XwZ,Xdx,Xdx⟩,⟨(R Xjw u92 92),(zp true [28,31,38] [] 0 0 (by decide)),(R Xjw u92 92),(R Xjw u92 92)⟩,⟨Xoj,(zp false [17,33,51] [] 0 0 (by decide)),Xoj,Xoj⟩,(zb 27 5 (by decide))⟩,⟨⟨(R (R Xdy u80 80) u111 111),(zp true [11,25,31] [] 0 0 (by decide)),(R (R Xdy u80 80) u111 111),(R (R Xdy u80 80) u111 111)⟩,⟨(R u127 (R u91 Xok 91) 127),(zp false [33,53] [40] 1 0 (by decide)),(R u127 (R u91 Xok 91) 127),(R u127 (R u91 Xok 91) 127)⟩,bk113.1.1.1.2.2.2,Xxb⟩⟩⟩,⟨⟨⟨⟨Xdz,Xxc,Xdz,Xdz⟩,⟨XdA,(zp true [11,35,47] [] 0 0 (by decide)),XdA,XdA⟩,⟨Xol,Xxd,Xol,Xol⟩,bk113.1.2.2.1.1⟩,⟨⟨XdB,(zp true [19,31] [32] 0 1 (by decide)),XdB,XdB⟩,⟨Xjx,Xxf,Xjx,Xjx⟩,⟨Xjy,(zp false [6,23,57] [] 0 0 (by decide)),Xjy,Xjy⟩,(R u127 (zu 54 1 [50,62,38] (by decide)) 127)⟩,⟨⟨XdC,(zp true [41,47] [16] 1 0 (by decide)),XdC,XdC⟩,⟨(R u56 Xom 56),Xxg,(R u56 Xom 56),(R u56 Xom 56)⟩,⟨Xjz,(R (R (R Xxh u16 16) u30 30) u80 80),Xjz,Xjz⟩,(zb 0 4 (by decide))⟩,⟨⟨XdD,(zp true [7,31,47] [] 0 0 (by decide)),XdD,XdD⟩,⟨XjA,(zp true [31,38,47] [] 0 0 (by decide)),XjA,XjA⟩,⟨XjB,(zp false [20,51,57] [] 0 0 (by decide)),XjB,XjB⟩,(zb 36 2 (by decide))⟩⟩,⟨⟨⟨XdE,Xxi,XdE,XdE⟩,⟨XjC,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),XjC,XjC⟩,⟨XjD,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),XjD,XjD⟩,bk113.2.1.1.1.2.1⟩,⟨⟨XdF,Xxk,XdF,XdF⟩,⟨XjE,Xxl,XjE,XjE⟩,⟨XjF,(zp false [9,17,23] [] 0 0 (by decide)),XjF,XjF⟩,(R (R u56 Xxm 56) u64 64)⟩,⟨⟨XdG,(R Xxn u78 78),XdG,XdG⟩,⟨(R u91 XjG 91),Xxo,(R u91 XjG 91),(R u91 XjG 91)⟩,⟨Xon,(R (R Xxp u16 16) u80 80),Xon,Xon⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R XdH u80 80) u92 92),(R Xxq u78 78),(R (R XdH u80 80) u92 92),(R (R XdH u80 80) u92 92)⟩,⟨XjH,(zp false [9,53] [40] 1 0 (by decide)),XjH,XjH⟩,⟨Xoo,Xxr,Xoo,Xoo⟩,Xxs⟩⟩,⟨⟨⟨XdI,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),XdI,XdI⟩,⟨(R u28 XjI 28),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R u28 XjI 28),(R u28 XjI 28)⟩,⟨XjJ,(zp false [5,17,57] [] 0 0 (by decide)),XjJ,XjJ⟩,bk49.2.1.2.2.2.2⟩,⟨⟨XdJ,(zp true [28,31] [16] 1 0 (by decide)),XdJ,XdJ⟩,⟨(R u23 XjK 23),Xxt,(R u23 XjK 23),(R u23 XjK 23)⟩,⟨(R XjL u111 111),(R (R Xxu u16 16) u80 80),(R XjL u111 111),(R XjL u111 111)⟩,(R (R Xxv u124 124) u126 126)⟩,⟨⟨XdK,Xxw,XdK,XdK⟩,⟨XjM,(zp true [25,31,47] [] 0 0 (by decide)),XjM,XjM⟩,⟨XjN,(zp false [17,23,24] [] 0 0 (by decide)),XjN,XjN⟩,(zb 17 0 (by decide))⟩,⟨⟨(R (R XdL u16 16) u30 30),Xxx,(R (R XdL u16 16) u30 30),(R (R XdL u16 16) u30 30)⟩,⟨Xop,Xxy,Xop,Xop⟩,⟨(R u45 XjO 45),(R Xxz u30 30),(R u45 XjO 45),(R u45 XjO 45)⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Xoq,(R XxA u78 78),Xoq,Xoq⟩,⟨XjP,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),XjP,XjP⟩,⟨XjQ,(zp false [5,51,53] [] 0 0 (by decide)),XjQ,XjQ⟩,(R u56 XxB 56)⟩,⟨⟨(R u23 Xor 23),(zp true [31,38] [32] 0 1 (by decide)),(R u23 Xor 23),(R u23 Xor 23)⟩,⟨(R u23 XjR 23),(zp true [19,28,38] [] 0 0 (by decide)),(R u23 XjR 23),(R u23 XjR 23)⟩,⟨(R u56 Xos 56),(R (R XxC u16 16) u80 80),(R u56 Xos 56),(R u56 Xos 56)⟩,bk109.2.2.1.2.1⟩,⟨⟨XdM,(zp true [7,25,31] [] 0 0 (by decide)),XdM,XdM⟩,⟨(R (R (R u91 XjS 91) u92 92) u123 123),XxE,(R (R (R u91 XjS 91) u92 92) u123 123),(R (R (R u91 XjS 91) u92 92) u123 123)⟩,⟨Xot,(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),Xot,Xot⟩,(zb 28 5 (by decide))⟩,⟨⟨(R u49 Xou 49),XxF,(R u49 Xou 49),(R u49 Xou 49)⟩,⟨(R u128 XjT 128),(zp false [39,57] [40] 1 0 (by decide)),(R u128 XjT 128),(R u128 XjT 128)⟩,bk113.1.1.2.2.1,XxH⟩⟩⟩,⟨⟨⟨⟨XdN,XxI,XdN,XdN⟩,⟨XdO,(zp true [11,38,41] [] 0 0 (by decide)),XdO,XdO⟩,⟨XjU,XxJ,XjU,XjU⟩,bk113.1.2.2.2.2.1⟩,⟨⟨Xov,(zp true [19,41] [32] 0 1 (by decide)),Xov,Xov⟩,⟨XjV,XxL,XjV,XjV⟩,⟨XjW,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),XjW,XjW⟩,(R u56 XxM 56)⟩,⟨⟨Xow,XxN,Xow,Xow⟩,⟨XjX,(zp true [21,28,31] [] 0 0 (by decide)),XjX,XjX⟩,⟨(R Xox u120 120),(R (R (R XxO u16 16) u30 30) u80 80),(R Xox u120 120),(R Xox u120 120)⟩,Xjs⟩,⟨⟨(R u107 (R u91 XdP 91) 107),XxP,(R u107 (R u91 XdP 91) 107),(R u107 (R u91 XdP 91) 107)⟩,⟨Xoy,(zp true [37,41,47] [] 0 0 (by decide)),Xoy,Xoy⟩,⟨XjY,(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),XjY,XjY⟩,XxQ⟩⟩,⟨⟨⟨XdQ,(zp true [11,31] [32] 0 1 (by decide)),XdQ,XdQ⟩,⟨(R u28 XjZ 28),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u28 XjZ 28),(R u28 XjZ 28)⟩,⟨Xka,(R (R XxR u16 16) u80 80),Xka,Xka⟩,(R u60 (R u56 (zu 51 0 [49,55,59] (by decide)) 56) 60)⟩,⟨⟨Xoz,(zp true [21,47] [32] 0 1 (by decide)),Xoz,Xoz⟩,⟨XoA,(zp true [14,28,37] [] 0 0 (by decide)),XoA,XoA⟩,⟨Xkb,(zp false [9,20,57] [] 0 0 (by decide)),Xkb,Xkb⟩,(R XxS u123 123)⟩,⟨⟨XdR,(R XxT u78 78),XdR,XdR⟩,⟨Xkc,(zp true [21,38,47] [] 0 0 (by decide)),Xkc,Xkc⟩,⟨Xkd,(R (R XxU u16 16) u80 80),Xkd,Xkd⟩,XxV⟩,⟨⟨XdS,XxW,XdS,XdS⟩,⟨Xke,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),Xke,Xke⟩,⟨Xkf,(zp false [24,53,57] [] 0 0 (by decide)),Xkf,Xkf⟩,XxX⟩⟩,⟨⟨⟨XdT,(R XxY u78 78),XdT,XdT⟩,⟨Xkg,(R XxZ u78 78),Xkg,Xkg⟩,⟨XoB,Xya,XoB,XoB⟩,bk113.2.2.1.1.1⟩,⟨⟨(R XdU u78 78),Xyc,(R XdU u78 78),(R XdU u78 78)⟩,⟨(R u23 XoC 23),Xyd,(R u23 XoC 23),(R u23 XoC 23)⟩,⟨Xkh,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),Xkh,Xkh⟩,(R u60 bk43.2.2.2.2.1.1 60)⟩,⟨⟨XoD,Xye,XoD,XoD⟩,⟨Xki,Xyf,Xki,Xki⟩,⟨Xkj,(zp false [17,23,57] [] 0 0 (by decide)),Xkj,Xkj⟩,(zb 18 0 (by decide))⟩,⟨⟨(R XdV u16 16),Xyg,(R XdV u16 16),(R XdV u16 16)⟩,⟨XoE,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),XoE,XoE⟩,⟨(R (R XoF u16 16) u64 64),(R Xyh u30 30),(R (R XoF u16 16) u64 64),(R (R XoF u16 16) u64 64)⟩,(zb 55 1 (by decide))⟩⟩,⟨⟨⟨XdW,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),XdW,XdW⟩,⟨Xkk,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Xkk,Xkk⟩,⟨Xkl,(R (R Xyi u16 16) u80 80),Xkl,Xkl⟩,(R (R Xyj u120 120) u126 126)⟩,⟨⟨XdX,(zp true [31,41] [32] 0 1 (by decide)),XdX,XdX⟩,⟨Xkm,(zp true [19,31,37] [] 0 0 (by decide)),Xkm,Xkm⟩,⟨XoG,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),XoG,XoG⟩,(R (R u62 (R Xyk u30 30) 62) u64 64)⟩,⟨⟨(R XdY u78 78),Xyl,(R XdY u78 78),(R XdY u78 78)⟩,⟨(R (R u91 Xkn 91) u123 123),Xym,(R (R u91 Xkn 91) u123 123),(R (R u91 Xkn 91) u123 123)⟩,⟨Xko,(R Xyn u30 30),Xko,Xko⟩,(zb 31 3 (by decide))⟩,⟨⟨(R u113 XdZ 113),(zp true [11,28,37] [] 0 0 (by decide)),(R u113 XdZ 113),(R u113 XdZ 113)⟩,⟨(R u49 Xkp 49),(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),(R u49 Xkp 49),(R u49 Xkp 49)⟩,bk113.1.1.2.2.2.2,Xyp⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1part1 branch1check1)
  · have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
    have u112 := (R u128 (R (R (R (R (zl 63 1 [62,61,59,55,47] (by decide)) u120 120) u124 124) u126 126) u127 127) 128)
    have u96 := (R u128 (R (R (R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124) u126 126) u127 127) 128)
    have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
    have good : Claims4 f s17988 := ⟨⟨⟨⟨⟨⟨Xcd,XtD,Xcd,Xcd⟩,Xgp,(R (R u107 Xgm 107) u111 111),Xwd⟩,⟨⟨XbU,(R (R XrE u16 16) u80 80),XbU,XbU⟩,Xen,bk49.1.2.1.1.2.2,Xpy⟩,⟨⟨XaA,(R (R XpN u16 16) u80 80),XaA,XaA⟩,(R u23 (zu 30 0 [22,14,62] (by decide)) 23),(R (R u56 Xxm 56) u64 64),Xth⟩,⟨⟨(R u113 XdZ 113),Xxr,(R u113 XdZ 113),(R u113 XdZ 113)⟩,XjF,XsL,(R XvG u78 78)⟩⟩,⟨⟨⟨Xbt,XuU,Xbt,Xbt⟩,XeT,bk45.1.2.2.1.1,(R Xwt u78 78)⟩,⟨⟨(R Xcl u78 78),(R (R Xvz u16 16) u80 80),(R Xcl u78 78),(R Xcl u78 78)⟩,Xhq,bk113.2.1.1.1.2.2,XpG⟩,⟨⟨XaG,(R (R (R Xxh u16 16) u30 30) u80 80),XaG,XaG⟩,XhK,(R Xto u126 126),Xyg⟩,⟨⟨(R u91 Xdg 91),(zp false [51,53,54] [] 0 0 (by decide)),(R u91 Xdg 91),(R u91 Xdg 91)⟩,(R u56 XfO 56),Xus,(R XvZ u78 78)⟩⟩,⟨⟨⟨XdI,Xpk,XdI,XdI⟩,(R u23 Xiu 23),Xkf,Xuk⟩,⟨⟨XoH,(R XwX u30 30),XoH,XoH⟩,(R (R u91 XgX 91) u92 92),bk113.2.1.2.2.2.2,XpP⟩,⟨⟨(R (R XcG u80 80) u92 92),(R (R XvB u16 16) u80 80),(R (R XcG u80 80) u92 92),(R (R XcG u80 80) u92 92)⟩,Xjm,(R (R u62 XqV 62) u64 64),Xsh⟩,⟨XiO,(R Xfi u120 120),XrC,Xul⟩⟩,⟨⟨⟨Xcp,Xvx,Xcp,Xcp⟩,(R u56 (R u23 Xex 23) 56),bk113.1.1.1.2.2.1,Xwb⟩,⟨⟨XaY,(zp false [6,53,54] [] 0 0 (by decide)),XaY,XaY⟩,XeW,(R u56 (R u23 Xsj 23) 56),(zp true [7,37,38] [] 0 0 (by decide))⟩,⟨⟨(R XcJ u30 30),(R XpQ u30 30),(R XcJ u30 30),(R XcJ u30 30)⟩,Xeb,Xpc,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127)⟩,⟨Xgj,XeH,(zb 62 2 (by decide)),Xxt⟩⟩⟩,⟨⟨⟨⟨Xcn,(R (zp true [19,37,62] [] 0 0 (by decide)) u127 127),Xcn,Xcn⟩,XgJ,Xig,(zp true [11,35] [16] 1 0 (by decide))⟩,⟨⟨Xdi,(R (R (zp false [3,15,54] [] 0 0 (by decide)) u16 16) u80 80),Xdi,Xdi⟩,XeG,bk113.1.2.1.2.2.1,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨XbN,(R (R XsK u16 16) u80 80),XbN,XbN⟩,(R u128 (R u96 XjT 96) 128),bk113.2.2.2.2.2.2,XtT⟩,⟨⟨Xco,(R XtU u30 30),Xco,Xco⟩,Xkb,XrJ,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u127 127)⟩⟩,⟨⟨⟨XcF,(zp true [21,37,38] [] 0 0 (by decide)),XcF,XcF⟩,Xio,XgL,(R XqS u78 78)⟩,⟨⟨(R u23 Xcx 23),(R (R XpE u16 16) u80 80),(R u23 Xcx 23),(R u23 Xcx 23)⟩,(R XhI u92 92),(R u60 (R u56 XoY 56) 60),(zp true [7,14,37] [] 0 0 (by decide))⟩,⟨⟨(R u107 (R u91 XaV 91) 107),(R (R (R XxO u16 16) u30 30) u80 80),(R u107 (R u91 XaV 91) 107),(R u107 (R u91 XaV 91) 107)⟩,XiK,(R u107 (R u91 (zu 58 1 [56,42,26] (by decide)) 91) 107),XpR⟩,⟨Xjd,(R u56 Xie 56),XuY,XwF⟩⟩,⟨⟨⟨Xaj,(R (zp true [25,41,62] [] 0 0 (by decide)) u127 127),Xaj,Xaj⟩,(R u23 XiV 23),XiS,(R (zp true [21,62] [16] 1 0 (by decide)) u127 127)⟩,⟨⟨(R XbE u87 87),(zp false [5,53,57] [] 0 0 (by decide)),(R XbE u87 87),(R XbE u87 87)⟩,(R u60 (R u28 Xey 28) 60),(R u62 (R u56 Xvj 56) 62),Xqt⟩,⟨⟨XcU,(R (R XtR u16 16) u80 80),XcU,XcU⟩,Xfs,(R (R u62 (R XoN u30 30) 62) u64 64),XsO⟩,⟨Xjl,(R u109 Xhy 109),XuH,Xxl⟩⟩,⟨⟨⟨XdB,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),XdB,XdB⟩,(R u96 Xij 96),bk113.1.1.2.1.2.2,(R (zp true [37,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨(R Xbk u80 80),(R (R XuR u16 16) u80 80),(R Xbk u80 80),(R Xbk u80 80)⟩,Xfq,(R (R (R (zl 54 1 [55,50,62,38,22] (by decide)) u87 87) u120 120) u127 127),(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨(R XcX u16 16),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),(R XcX u16 16),(R XcX u16 16)⟩,XfU,XpI,(R XoW u78 78)⟩,⟨(R Xib u92 92),Xfu,XrD,Xpi⟩⟩⟩,⟨⟨⟨⟨XcA,Xqz,XcA,XcA⟩,XfC,(R u112 XfB 112),Xqh⟩,⟨⟨XcH,XsP,XcH,XcH⟩,(R u28 XgC 28),bk113.2.1.1.1.1,(R XqF u78 78)⟩,⟨⟨(R Xcb u78 78),(R (R (R Xrf u16 16) u30 30) u80 80),(R Xcb u78 78),(R Xcb u78 78)⟩,(R u49 Xkp 49),(R u62 (R u60 XpF 60) 62),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨XcB,(R Xxz u30 30),XcB,XcB⟩,Xgg,XqC,(R XuB u78 78)⟩⟩,⟨⟨⟨XcR,(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),XcR,XcR⟩,XeF,XfE,(zp true [14,35] [32] 0 1 (by decide))⟩,⟨⟨XcZ,(R Xsy u30 30),XcZ,XcZ⟩,(R u91 (zu 26 1 [24,30,10] (by decide)) 91),(R (R XwR u120 120) u124 124),Xvf⟩,⟨⟨Xaf,(R (R Xpz u16 16) u80 80),Xaf,Xaf⟩,Xgt,(R (R u60 XpO 60) u64 64),XsM⟩,⟨XjC,(R u112 XiH 112),(zb 42 2 (by decide)),(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨Xbz,Xym,Xbz,Xbz⟩,(R u23 Xid 23),Xjr,(zp true [25,41] [16] 1 0 (by decide))⟩,⟨⟨XcP,(R (R (R XoL u16 16) u30 30) u80 80),XcP,XcP⟩,(R Xfj u30 30),(R (R XoM u120 120) u126 126),(R (zp true [7,25,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨Xcj,XwU,Xcj,Xcj⟩,XiU,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),(R XtH u78 78)⟩,⟨(R u28 XjI 28),XhT,Xtz,XwS⟩⟩,⟨⟨⟨Xas,(zp false [51,53] [40] 1 0 (by decide)),Xas,Xas⟩,(R (R XiN u87 87) u120 120),bk113.1.2.1.1.1,(R (zp true [41,62] [16] 1 0 (by decide)) u127 127)⟩,⟨⟨XaM,Xqk,XaM,XaM⟩,(R u96 Xep 96),(R u56 XoR 56),(R XpB u78 78)⟩,⟨⟨(R (R XaB u80 80) u111 111),(R XrI u30 30),(R (R XaB u80 80) u111 111),(R (R XaB u80 80) u111 111)⟩,XjW,Xqo,(R XpD u78 78)⟩,⟨Xea,Xet,(zp true [7,21] [32] 0 1 (by decide)),(zp true [19,25,37] [] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XcM,XoT,XcM,XcM⟩,XeB,(R u112 XfW 112),(R Xtk u78 78)⟩,⟨⟨XcW,(R Xsp u30 30),XcW,XcW⟩,Xiw,bk113.2.1.2.1.2.2,(R Xpa u78 78)⟩,⟨⟨(R Xcg u78 78),(R (R Xui u16 16) u80 80),(R Xcg u78 78),(R Xcg u78 78)⟩,Xeu,Xql,Xxx⟩,⟨⟨XcN,(R Xyh u30 30),XcN,XcN⟩,(R (zl 38 1 [39,34,46,54,6] (by decide)) u111 111),Xro,(R XvR u78 78)⟩⟩,⟨⟨⟨Xcu,XqO,Xcu,Xcu⟩,Xfa,Xjk,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨Xcf,Xya,Xcf,Xcf⟩,(R u91 (zu 26 1 [30,18,58] (by decide)) 91),bk113.2.2.1.1.2.2,Xye⟩,⟨⟨XoI,(R (R XuV u16 16) u80 80),XoI,XoI⟩,Xka,bk45.2.2.2.2.1.2,XvU⟩,⟨(R u28 XjZ 28),(R u112 XeQ 112),Xli,Xwg⟩⟩,⟨⟨⟨XcY,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),XcY,XcY⟩,Xkm,(R u128 (R u112 (zu 47 1 [45,39,63] (by decide)) 112) 128),Xph⟩,⟨⟨(R Xcs u16 16),(R XpX u30 30),(R Xcs u16 16),(R Xcs u16 16)⟩,XeD,(R (R Xpq u120 120) u126 126),XqB⟩,⟨⟨(R (R Xcw u16 16) u30 30),Xtq,(R (R Xcw u16 16) u30 30),(R (R Xcw u16 16) u30 30)⟩,Xic,XwM,(R XwI u78 78)⟩,⟨Xkg,Xeo,XqZ,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨XaI,(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),XaI,XaI⟩,(R u91 XjG 91),bk113.1.2.1.1.2.1,XxN⟩,⟨⟨Xbb,(R (R (R Xtn u16 16) u30 30) u80 80),Xbb,Xbb⟩,XgE,(R u56 Xun 56),(R Xsv u78 78)⟩,⟨⟨(R XaQ u111 111),(R Xwl u30 30),(R XaQ u111 111),(R XaQ u111 111)⟩,Xjg,XvN,(R Xsx u78 78)⟩,⟨(R XfT u87 87),XiX,Xvr,Xvk⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xdc,(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),Xdc,Xdc⟩,XhL,XhJ,Xqa⟩,⟨⟨XcS,(R (R Xue u16 16) u80 80),XcS,XcS⟩,(R u28 XfI 28),bk113.1.2.2.1.1,XrN⟩,⟨⟨Xcy,(R (R (R Xsc u16 16) u30 30) u80 80),Xcy,Xcy⟩,(R u96 (R u91 Xiy 91) 96),bk113.2.2.2.1.2.2,XvC⟩,⟨⟨(R u113 Xaa 113),XqI,(R u113 Xaa 113),(R u113 Xaa 113)⟩,Xfn,Xlv,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xdr,(zp true [21,35,38] [] 0 0 (by decide)),Xdr,Xdr⟩,Xgu,bk45.1.2.2.1.2.1,(R Xqq u78 78)⟩,⟨⟨(R Xdl u78 78),(R (R XxR u16 16) u80 80),(R Xdl u78 78),(R Xdl u78 78)⟩,XiW,bk113.2.1.1.2.2.2,XrW⟩,⟨⟨XbF,(R (R (R XqA u16 16) u30 30) u80 80),XbF,XbF⟩,XjU,(R (R XvK u124 124) u126 126),XrB⟩,⟨⟨(R u91 Xar 91),Xsf,(R u91 Xar 91),(R u91 Xar 91)⟩,(R u56 XeK 56),XwO,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127)⟩⟩,⟨⟨⟨XbW,(R (zp true [25,37,62] [] 0 0 (by decide)) u127 127),XbW,XbW⟩,(R u23 (zu 22 0 [23,18,6] (by decide)) 23),(R u62 Xeq 62),Xsq⟩,⟨⟨(R Xcq u87 87),(R Xqr u30 30),(R Xcq u87 87),(R Xcq u87 87)⟩,(R (R u91 XiA 91) u92 92),bk113.2.1.2.2.2.1,XuE⟩,⟨⟨(R (R XdH u80 80) u92 92),(R (R XxU u16 16) u80 80),(R (R XdH u80 80) u92 92),(R (R XdH u80 80) u92 92)⟩,XeZ,(R (R u62 (R Xtw u30 30) 62) u64 64),XuI⟩,⟨XeE,(R u45 Xej 45),Xuc,Xqd⟩⟩,⟨⟨⟨Xdo,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Xdo,Xdo⟩,(R u56 (R u23 Xjb 23) 56),bk113.1.1.1.2.2.2,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨XcT,(R (R XrM u16 16) u80 80),XcT,XcT⟩,Xgy,(R (R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120) u127 127),XxP⟩,⟨⟨(R (R XdL u16 16) u30 30),(R Xse u30 30),(R (R XdL u16 16) u30 30),(R (R XdL u16 16) u30 30)⟩,Xfz,Xrw,(R XqD u78 78)⟩,⟨(R XhF u92 92),Xjp,(zb 62 3 (by decide)),XqM⟩⟩⟩,⟨⟨⟨⟨Xdm,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Xdm,Xdm⟩,Xih,(R u60 XiB 60),XtO⟩,⟨⟨Xav,(R (R Xsi u16 16) u80 80),Xav,Xav⟩,Xgh,bk113.1.2.2.2.2.1,(R Xsu u78 78)⟩,⟨⟨XcL,(R (R (R Xvl u16 16) u30 30) u80 80),XcL,XcL⟩,(R u128 (R u96 Xfx 96) 128),XxS,Xwr⟩,⟨⟨Xdn,(R Xws u30 30),Xdn,Xdn⟩,Xem,XpZ,(R Xwu u78 78)⟩⟩,⟨⟨⟨XdE,Xte,XdE,XdE⟩,XfG,(R u45 Xil 45),(R Xtt u78 78)⟩,⟨⟨Xdw,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u80 80),Xdw,Xdw⟩,(R Xjw u92 92),(R u60 (R u56 Xrr 56) 60),(zp true [7,14,38] [] 0 0 (by decide))⟩,⟨⟨XbS,(R (R (R XoU u16 16) u30 30) u80 80),XbS,XbS⟩,XeA,(R u107 (R u91 (zu 58 1 [50,42,26] (by decide)) 91) 107),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127)⟩,⟨XeS,(R u56 XgW 56),Xxs,XpW⟩⟩,⟨⟨⟨Xck,XxE,Xck,Xck⟩,(R u23 XhH 23),(R u62 XeI 62),(R (zp true [21,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨XcD,(R (R XqT u16 16) u80 80),XcD,XcD⟩,(R u60 (R u28 XeR 28) 60),(R u56 XxB 56),(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨XdS,(R (R Xwp u16 16) u80 80),XdS,XdS⟩,Xit,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127)⟩,⟨(R u28 XeY 28),(R u109 Xji 109),Xxb,(R (zp true [14,25,62] [] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨XaT,(zp false [3,6] [40] 0 0 (by decide)),XaT,XaT⟩,XjX,bk113.1.1.2.2.1,(zp true [38,41] [16] 1 0 (by decide))⟩,⟨⟨(R Xaw u80 80),(R XqE u30 30),(R Xaw u80 80),(R Xaw u80 80)⟩,XgQ,(R u56 XsR 56),(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨(R XdV u16 16),(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),(R XdV u16 16),(R XdV u16 16)⟩,XeP,XrY,(R Xrp u78 78)⟩,⟨XjP,XgU,(R Xud u78 78),Xry⟩⟩⟩,⟨⟨⟨⟨Xdz,(zp true [21,25,38] [] 0 0 (by decide)),Xdz,Xdz⟩,Xhe,Xhc,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127)⟩,⟨⟨XdJ,XxJ,XdJ,XdJ⟩,XjM,bk113.1.2.2.2.2.2,(R Xtd u78 78)⟩,⟨⟨(R Xda u78 78),(R (R XtE u16 16) u80 80),(R Xda u78 78),(R Xda u78 78)⟩,(R u113 Xfy 113),(R u60 XrV 60),XwW⟩,⟨⟨XdA,(R XqR u30 30),XdA,XdA⟩,Xfb,XsY,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127)⟩⟩,⟨⟨⟨XdQ,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),XdQ,XdQ⟩,Xgf,Xhg,(zp true [14,37] [32] 0 1 (by decide))⟩,⟨⟨XdX,Xvb,XdX,XdX⟩,(R u91 (zu 26 1 [24,30,58] (by decide)) 91),(R (R Xsz u120 120) u124 124),Xxw⟩,⟨⟨(R u28 Xch 28),(R (R XrO u16 16) u80 80),(R u28 Xch 28),(R u28 Xch 28)⟩,XjD,Xsd,Xvp⟩,⟨(R u28 Xfl 28),(R u112 XfV 112),XvE,XxL⟩⟩,⟨⟨⟨XcK,(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),XcK,XcK⟩,(R u23 XjR 23),(R u45 Xia 45),(R (zp true [25,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨Xae,(R (R Xrd u16 16) u80 80),Xae,Xae⟩,(R XgK u30 30),(R Xre u120 120),Xwc⟩,⟨⟨Xdj,(R Xqn u30 30),Xdj,Xdj⟩,XeJ,Xjs,(R Xwe u78 78)⟩,⟨Xfr,Xfp,XvW,Xqj⟩⟩,⟨⟨⟨Xbu,(zp false [51,54] [40] 0 0 (by decide)),Xbu,Xbu⟩,Xjh,bk113.1.1.2.2.2.2,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨XbL,(R (R XsB u16 16) u80 80),XbL,XbL⟩,XfK,(R u56 Xrj 56),(R XrQ u78 78)⟩,⟨⟨(R (R XbB u80 80) u111 111),XsX,(R (R XbB u80 80) u111 111),(R (R XbB u80 80) u111 111)⟩,Xeh,XsF,(R XrT u78 78)⟩,⟨Xha,bk107.2.1.1.1.1,Xxc,(zp true [19,25,38] [] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XdN,Xrl,XdN,XdN⟩,XfZ,Xhu,(R XvF u78 78)⟩,⟨⟨(R XdU u78 78),(zp false [3,51,53] [] 0 0 (by decide)),(R XdU u78 78),(R XdU u78 78)⟩,Xki,bk113.2.1.2.2.1,(R Xru u78 78)⟩,⟨⟨Xdf,(R (R XwH u16 16) u80 80),Xdf,Xdf⟩,XfS,(R (R XsC u124 124) u126 126),XqQ⟩,⟨⟨XdO,(R Xpm u30 30),XdO,XdO⟩,(R XgS u111 111),Xwm,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127)⟩⟩,⟨⟨⟨Xdu,Xtp,Xdu,Xdu⟩,XgB,XeX,Xuf⟩,⟨⟨Xde,(R Xrx u30 30),Xde,Xde⟩,(R (R u91 (zl 26 1 [27,24,30,18,10] (by decide)) 91) u92 92),bk113.2.2.1.1.2.1,XrA⟩,⟨⟨Xbw,(R (R Xxp u16 16) u80 80),Xbw,Xbw⟩,(zu 35 0 [34,51,3] (by decide)),bk109.2.2.1.2.2.1,Xra⟩,⟨(R u28 Xel 28),Xgq,Xjs,(zp true [14,21,38] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XdW,(zp true [35,37,38] [] 0 0 (by decide)),XdW,XdW⟩,(R u23 Xec 23),(R u128 (R u112 Xhr 112) 128),XtX⟩,⟨⟨Xdt,(zp false [6,23,51] [] 0 0 (by decide)),Xdt,Xdt⟩,Xgb,XrF,(zp true [7,35,38] [] 0 0 (by decide))⟩,⟨⟨(R Xdv u16 16),XvM,(R Xdv u16 16),(R Xdv u16 16)⟩,XjQ,XqH,(R Xqb u78 78)⟩,⟨XfM,XfJ,(zb 62 0 (by decide)),(zp true [14,38,41] [] 0 0 (by decide))⟩⟩,⟨⟨⟨XbH,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),XbH,XbH⟩,(R u91 Xfo 91),(R u113 XvY 113),XoS⟩,⟨⟨Xal,(R (R Xpj u16 16) u80 80),Xal,Xal⟩,(R u23 XgV 23),(R (R u56 XwK 56) u64 64),(R XuW u78 78)⟩,⟨⟨(R u49 XbO 49),Xur,(R u49 XbO 49),(R u49 XbO 49)⟩,XeU,(zb 21 3 (by decide)),(R Xva u78 78)⟩,⟨Xhs,bk107.1.2.1.2.2.2,XxI,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xan,(zp true [19,37,38] [] 0 0 (by decide)),Xan,Xan⟩,Xjx,Xff,Xsn⟩,⟨⟨Xbj,(R (R XwC u16 16) u80 80),Xbj,Xbj⟩,(R u28 Xhk 28),bk113.1.2.2.1.2.1,Xuo⟩,⟨⟨Xdx,(R (R XwY u16 16) u80 80),Xdx,Xdx⟩,(R u96 (R u91 XfR 91) 96),bk113.2.2.2.2.1.1,XxW⟩,⟨⟨Xdd,XvD,Xdd,Xdd⟩,XgO,XtF,(R XxZ u78 78)⟩⟩,⟨⟨⟨XaH,Xxo,XaH,XaH⟩,XjE,XjB,(R Xvi u78 78)⟩,⟨⟨(R Xaz u78 78),(R (R (R XoX u16 16) u30 30) u80 80),(R Xaz u78 78),(R Xaz u78 78)⟩,(R XeL u92 92),bk113.2.1.1.1.2.1,Xuy⟩,⟨⟨(R u107 (R u91 XcE 91) 107),(R (R (R XsU u16 16) u30 30) u80 80),(R u107 (R u91 XcE 91) 107),(R u107 (R u91 XcE 91) 107)⟩,Xef,(zs 58 (by decide)),Xub⟩,⟨(R u91 XfX 91),Xgk,Xqg,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127)⟩⟩,⟨⟨⟨XcV,Xua,XcV,XcV⟩,(R u23 (zu 22 0 [23,18,54] (by decide)) 23),XfL,XuP⟩,⟨⟨(R Xdp u87 87),(zp false [5,39,53] [] 0 0 (by decide)),(R Xdp u87 87),(R Xdp u87 87)⟩,(R u91 Xkn 91),XuC,XwZ⟩,⟨⟨XaZ,(R (R Xpb u16 16) u80 80),XaZ,XaZ⟩,XhX,(R (R u62 (R XvT u30 30) 62) u64 64),(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127)⟩,⟨(R u28 Xgd 28),(R u109 XeC 109),XwB,Xsr⟩⟩,⟨⟨⟨XaE,(zp true [37,38,41] [] 0 0 (by decide)),XaE,XaE⟩,(R u56 XhM 56),bk113.1.1.1.1.2.2,Xuh⟩,⟨⟨XdR,(R (R (R Xum u16 16) u30 30) u80 80),XdR,XdR⟩,XhU,(R (R (R (zl 54 1 [55,52,50,62,22] (by decide)) u87 87) u120 120) u127 127),(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨Xbc,(zp false [17,51,53] [] 0 0 (by decide)),Xbc,Xbc⟩,XiF,XtS,(R XsZ u78 78)⟩,⟨(R Xjt u92 92),XgD,(zb 62 4 (by decide)),XvJ⟩⟩⟩,⟨⟨⟨⟨XaC,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),XaC,XaC⟩,XjV,Xko,XrS⟩,⟨⟨XaL,XuJ,XaL,XaL⟩,(R u28 Xjo 28),bk113.1.2.2.2.1,(R XuT u78 78)⟩,⟨⟨XdM,(R (R XxC u16 16) u80 80),XdM,XdM⟩,(R u128 (R u96 XgY 96) 128),XoZ,XpJ⟩,⟨⟨XaD,(R XsH u30 30),XaD,XaD⟩,XfH,Xsm,(R XpK u78 78)⟩⟩,⟨⟨⟨XaW,(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),XaW,XaW⟩,Xhi,XjY,(R (R (zp true [13,62] [16] 1 0 (by decide)) u78 78) u127 127)⟩,⟨⟨(R u23 XaO 23),Xuu,(R u23 XaO 23),(R u23 XaO 23)⟩,(R Xfe u92 92),(R u56 XtP 56),XsD⟩,⟨⟨(R u107 (R u91 XcQ 91) 107),(R (R (R Xrm u16 16) u30 30) u80 80),(R u107 (R u91 XcQ 91) 107),(R u107 (R u91 XcQ 91) 107)⟩,XfY,(R u60 (R u28 (zu 59 0 [58,51,27] (by decide)) 28) 60),XuF⟩,⟨(R u28 Xgs 28),(R u56 Xed 56),XqJ,XuL⟩⟩,⟨⟨⟨Xdk,XqW,Xdk,Xdk⟩,(R u23 Xjv 23),(R u112 Xgi 112),Xrs⟩,⟨⟨XdC,(R (R Xtv u16 16) u80 80),XdC,XdC⟩,XhO,(R u62 XqU 62),Xvn⟩,⟨⟨Xai,XpH,Xai,Xai⟩,Xer,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64),(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127)⟩,⟨(R u28 XgA 28),XeV,XxH,Xrt⟩⟩,⟨⟨⟨XbR,(R (R Xti u16 16) u80 80),XbR,XbR⟩,(R u96 Xei 96),bk113.1.1.2.1.2.1,Xsk⟩,⟨⟨(R Xbx u80 80),XtQ,(R Xbx u80 80),(R Xbx u80 80)⟩,Xir,(R u56 Xvu 56),(R XtM u78 78)⟩,⟨⟨(R Xam u16 16),(R Xyn u30 30),(R Xam u16 16),(R Xam u16 16)⟩,Xjy,XuA,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78)⟩,⟨(R u23 Xfv 23),(R u43 Xix 43),(zp true [7,14] [32] 0 1 (by decide)),(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127)⟩⟩⟩,⟨⟨⟨⟨XaR,XsT,XaR,XaR⟩,(R (zl 21 0 [20,23,29,5,53] (by decide)) u30 30),XiJ,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨Xba,Xrh,Xba,Xba⟩,Xft,bk113.1.2.1.2.1,(R XxT u78 78)⟩,⟨⟨(R XdY u78 78),(R (R Xps u16 16) u80 80),(R XdY u78 78),(R XdY u78 78)⟩,(R u113 XgZ 113),(R u62 Xux 62),Xqp⟩,⟨⟨XaS,(R Xts u30 30),XaS,XaS⟩,(R XhZ u111 111),XxQ,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xag,XrX,Xag,Xag⟩,XhD,Xgc,(zp true [14,38] [32] 0 1 (by decide))⟩,⟨⟨Xab,Xtl,Xab,Xab⟩,(R u91 Xif 91),(R (R Xvc u120 120) u124 124),XqN⟩,⟨⟨(R u28 Xdh 28),(R (R Xup u16 16) u80 80),(R u28 Xdh 28),(R u28 Xdh 28)⟩,Xfm,(R u62 bk45.2.2.2.2.1.1 62),XxF⟩,⟨XgM,Xht,XxX,XoQ⟩⟩,⟨⟨⟨Xbd,Xrg,Xbd,Xbd⟩,(R u23 (zl 22 0 [23,20,30,6,54] (by decide)) 23),(R u45 bk43.2.2.1.2.1.1 45),(zp true [28,35] [32] 0 1 (by decide))⟩,⟨⟨(R Xat u16 16),(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R Xat u16 16),(R Xat u16 16)⟩,(R Xik u30 30),(R (R XtC u120 120) u126 126),XrH⟩,⟨⟨Xax,XsE,Xax,Xax⟩,XhG,XpA,(R Xpu u78 78)⟩,⟨XgR,Xiq,Xyp,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨Xcr,Xtx,Xcr,Xcr⟩,(R u91 Xgw 91),bk113.1.1.2.2.2.1,(R XsS u78 78)⟩,⟨⟨XcI,(R (R Xvd u16 16) u80 80),XcI,XcI⟩,(R u96 Xhm 96),(R u56 Xwh 56),(R Xuq u78 78)⟩,⟨⟨(R (R Xcz u80 80) u111 111),(R Xrn u30 30),(R (R Xcz u80 80) u111 111),(R (R Xcz u80 80) u111 111)⟩,XiM,Xvg,(R XwP u78 78)⟩,⟨(R XiE u87 87),XfQ,(zp true [7,35] [32] 0 1 (by decide)),(R (zp true [19,25,62] [] 0 0 (by decide)) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Xac 65),Xwi,(R u65 Xac 65),(R u65 Xac 65)⟩,Xhw,Xgr,(R XxY u78 78)⟩,⟨⟨(R Xak u78 78),(zp false [5,9,23] [] 0 0 (by decide)),(R Xak u78 78),(R Xak u78 78)⟩,Xes,bk113.2.1.2.1.2.1,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127)⟩,⟨⟨Xap,(R (R XpY u16 16) u80 80),Xap,Xap⟩,XiZ,(R (R Xve u124 124) u126 126),(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨Xad,(zp false [30,51,53] [] 0 0 (by decide)),Xad,Xad⟩,Xiv,XpC,(R Xrc u78 78)⟩⟩,⟨⟨⟨XaK,(R (zp true [25,35,62] [] 0 0 (by decide)) u127 127),XaK,XaK⟩,XhY,(R (R u109 Xgz 109) u111 111),XwE⟩,⟨⟨Xao,XtV,Xao,Xao⟩,(R (R u91 XjS 91) u92 92),bk113.2.2.1.1.1,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨(R (R Xct u80 80) u92 92),(R (R XqG u16 16) u80 80),(R (R Xct u80 80) u92 92),(R (R Xct u80 80) u92 92)⟩,Xge,bk109.2.2.1.2.1,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127)⟩,⟨XfF,(R u112 XhN 112),XvQ,Xpw⟩⟩,⟨⟨⟨Xce,XsW,Xce,Xce⟩,(R u56 (R u23 XfA 23) 56),(R u112 (R (R XiY u80 80) u111 111) 112),XpM⟩,⟨⟨XbI,(R Xvt u30 30),XbI,XbI⟩,Xhz,(R u56 (zu 54 0 [55,62,38] (by decide)) 56),XsV⟩,⟨⟨(R (R XaN u16 16) u30 30),Xpl,(R (R XaN u16 16) u30 30),(R (R XaN u16 16) u30 30)⟩,Xiz,Xtg,(R Xso u78 78)⟩,⟨Xho,Xhl,XtA,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨XdF,(R (R XvX u16 16) u80 80),XdF,XdF⟩,(R u91 XgP 91),bk49.1.2.2.1.2.2,Xrk⟩,⟨⟨Xbn,(R (R Xrz u16 16) u80 80),Xbn,Xbn⟩,(R u23 (zu 30 0 [28,22,62] (by decide)) 23),(R (R u56 Xst 56) u64 64),(R Xxq u78 78)⟩,⟨⟨(R u113 Xcc 113),XwN,(R u113 Xcc 113),(R u113 Xcc 113)⟩,Xgv,Xwy,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127)⟩,⟨(R Xja u87 87),XeM,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),(zp true [19,35,37] [] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbp,Xpr,Xbp,Xbp⟩,Xfg,(R u60 XgI 60),Xxi⟩,⟨⟨Xci,(R (R XpU u16 16) u80 80),Xci,Xci⟩,(R u28 XiQ 28),bk113.1.2.1.2.2.2,XwL⟩,⟨⟨XaP,(R (R Xqs u16 16) u80 80),XaP,XaP⟩,(R u91 XeN 91),bk113.2.2.2.1.2.1,Xpd⟩,⟨⟨Xbq,(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),Xbq,Xbq⟩,Xip,Xpt,(R Xpg u78 78)⟩⟩,⟨⟨⟨XbG,(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),XbG,XbG⟩,XgN,Xfk,(R XxA u78 78)⟩,⟨⟨XbA,(R (R Xrq u16 16) u80 80),XbA,XbA⟩,(R Xgl u92 92),Xtb,Xqm⟩,⟨⟨XdD,(R (R (R Xvw u16 16) u30 30) u80 80),XdD,XdD⟩,Xhd,(R u60 bk43.2.2.2.2.1.2 60),Xwz⟩,⟨(R Xhv u87 87),(R u56 Xfd 56),Xsw,Xug⟩⟩,⟨⟨⟨XdT,(R (zp true [25,38,62] [] 0 0 (by decide)) u127 127),XdT,XdT⟩,(R u23 Xhp 23),(R u62 Xhn 62),Xxk⟩,⟨⟨(R XaF u87 87),(zp false [5,39,54] [] 0 0 (by decide)),(R XaF u87 87),(R XaF u87 87)⟩,(R u60 (R u28 XiI 28) 60),(R u62 (R u56 XsI 56) 62),(zp true [7,21,38] [] 0 0 (by decide))⟩,⟨⟨XbV,(R (R Xrv u16 16) u80 80),XbV,XbV⟩,XjJ,(R (R u62 (R Xyk u30 30) 62) u64 64),Xqx⟩,⟨(R u28 XhB 28),(R u109 Xga 109),Xsg,XuQ⟩⟩,⟨⟨⟨XcC,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),XcC,XcC⟩,(R u56 Xfh 56),bk113.1.1.1.1.2.1,XwG⟩,⟨⟨Xah,(R (R Xss u16 16) u80 80),Xah,Xah⟩,XjH,(R (R (R (zl 54 1 [55,52,62,38,22] (by decide)) u87 87) u120 120) u127 127),(zp true [7,38,41] [] 0 0 (by decide))⟩,⟨⟨(R XbY u16 16),Xvo,(R XbY u16 16),(R XbY u16 16)⟩,Xew,Xwq,(R Xvy u78 78)⟩,⟨(R XgF u92 92),XjN,(zb 62 5 (by decide)),Xyd⟩⟩⟩,⟨⟨⟨⟨XbC,Xxg,XbC,XbC⟩,Xeg,(R u60 Xee 60),Xut⟩,⟨⟨XbK,Xxd,XbK,XbK⟩,(R u28 Xfc 28),bk113.1.2.2.1.2.2,(R Xxn u78 78)⟩,⟨⟨Xbe,(R (R XvS u16 16) u80 80),Xbe,Xbe⟩,(R u96 (R (R XiC u80 80) u92 92) 96),(R u62 (R u60 Xwn 60) 62),XrZ⟩,⟨⟨XbD,(R Xvh u30 30),XbD,XbD⟩,Xhj,XuM,(R Xsa u78 78)⟩⟩,⟨⟨⟨XbT,(zp true [21,38,41] [] 0 0 (by decide)),XbT,XbT⟩,XiP,Xek,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127)⟩,⟨⟨(R u23 Xca 23),XwQ,(R u23 Xca 23),(R u23 Xca 23)⟩,(R u91 XgH 91),(R (R Xuv u120 120) u124 124),(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨(R u107 (R u91 XdP 91) 107),(R (R Xwj u16 16) u80 80),(R u107 (R u91 XdP 91) 107),(R u107 (R u91 XdP 91) 107)⟩,Xje,(R u60 (R u28 XtZ 28) 60),Xqv⟩,⟨XhQ,Xhb,Xtj,Xxf⟩⟩,⟨⟨⟨Xay,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Xay,Xay⟩,(R u23 XgG 23),(R u112 XhE 112),Xuw⟩,⟨⟨XaU,(R (R Xyi u16 16) u80 80),XaU,XaU⟩,XjA,(R (R Xyj u120 120) u126 126),Xyl⟩,⟨⟨Xbl,Xuz,Xbl,Xbl⟩,XfN,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127)⟩,⟨XhW,Xgx,XqY,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨XcO,Xxy,XcO,XcO⟩,(R u96 XfD 96),bk113.1.1.2.1.1,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨(R Xcv u80 80),(R XrU u30 30),(R Xcv u80 80),(R Xcv u80 80)⟩,(R u96 Xke 96),(R u56 XxM 56),(R Xwk u78 78)⟩,⟨⟨Xbo,XoO,Xbo,Xbo⟩,Xii,XwV,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127)⟩,⟨Xkk,Xkj,(zp true [7,21] [16] 1 0 (by decide)),Xsb⟩⟩⟩,⟨⟨⟨⟨XbP,(R (zp true [21,25,62] [] 0 0 (by decide)) u127 127),XbP,XbP⟩,(R XiL u30 30),(R u112 Xez 112),(R XuZ u78 78)⟩,⟨⟨XbX,XrL,XbX,XbX⟩,XgT,(zl 49 1 [51,53,57,33,17] (by decide)),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78)⟩,⟨⟨(R Xbg u78 78),(R (R XrG u16 16) u80 80),(R Xbg u78 78),(R Xbg u78 78)⟩,(R u113 XiD 113),XwT,XsG⟩,⟨⟨XbQ,(R XvP u30 30),XbQ,XbQ⟩,(R XjL u111 111),XoV,(R Xtu u78 78)⟩⟩,⟨⟨⟨Xbi,(R (zp true [25,28,62] [] 0 0 (by decide)) u127 127),Xbi,Xbi⟩,Xjn,XhA,(zp true [14,41] [32] 0 1 (by decide))⟩,⟨⟨Xbf,(R XvH u30 30),Xbf,Xbf⟩,(R u91 (zu 26 1 [30,18,10] (by decide)) 91),bk113.2.2.1.2.1,XvL⟩,⟨⟨(R Xau u16 16),(R (R Xqe u16 16) u80 80),(R Xau u16 16),(R Xau u16 16)⟩,Xin,(R u62 bk45.2.2.2.1.1 62),(R (zp true [11,25,62] [] 0 0 (by decide)) u127 127)⟩,⟨Xim,(R u112 Xjc 112),Xpe,XtJ⟩⟩,⟨⟨⟨XbZ,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),XbZ,XbZ⟩,(R u23 (zl 22 0 [20,18,30,6,54] (by decide)) 23),(R u45 XjO 45),Xyc⟩,⟨⟨(R Xbv u16 16),(R (R Xpp u16 16) u80 80),(R Xbv u16 16),(R Xbv u16 16)⟩,Xhf,(R Xwa u126 126),(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨(R Xby u78 78),(R XqP u30 30),(R Xby u78 78),(R Xby u78 78)⟩,Xju,XrP,(R XrK u78 78)⟩,⟨Xis,Xkd,XoJ,XsA⟩⟩,⟨⟨⟨Xds,(zp false [54,57] [40] 1 0 (by decide)),Xds,Xds⟩,(R u91 XhS 91),bk113.1.2.1.1.2.2,Xvv⟩,⟨⟨XdK,(R (R Xxu u16 16) u80 80),XdK,XdK⟩,(R (R Xjq u78 78) u126 126),(R u56 Xpx 56),(R Xqf u78 78)⟩,⟨⟨(R (R Xdy u80 80) u111 111),(R XtN u30 30),(R (R Xdy u80 80) u111 111),(R (R Xdy u80 80) u111 111)⟩,Xhx,Xtr,(R Xqi u78 78)⟩,⟨(R Xev u87 87),bk107.1.2.2.1.2.2,(zp true [7,37] [32] 0 1 (by decide)),XsJ⟩⟩⟩,⟨⟨⟨⟨Xaq,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Xaq,Xaq⟩,Xjf,XhP,(R Xpf u78 78)⟩,⟨⟨Xbm,(R (R Xta u16 16) u80 80),Xbm,Xbm⟩,XfP,bk113.2.1.2.1.1,Xwo⟩,⟨⟨Xdq,(R (R (R Xsl u16 16) u30 30) u80 80),Xdq,Xdq⟩,Xgo,(R (R Xxv u124 124) u126 126),XvO⟩,⟨⟨Xbh,XwA,Xbh,Xbh⟩,Xkh,XrR,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u127 127)⟩⟩,⟨⟨⟨XbJ,Xyf,XbJ,XbJ⟩,(R u23 XjK 23),XhV,(zp true [19,28] [32] 0 1 (by decide))⟩,⟨⟨(R Xbs u87 87),(zp false [5,23,57] [] 0 0 (by decide)),(R Xbs u87 87),(R Xbs u87 87)⟩,(R (R u91 Xfw 91) u92 92),bk113.2.2.1.2.2.1,Xww⟩,⟨⟨(R (R XaJ u80 80) u92 92),(R (R Xtf u16 16) u80 80),(R (R XaJ u80 80) u92 92),(R (R XaJ u80 80) u92 92)⟩,XhC,(R (R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126) u127 127),XpT⟩,⟨(R u28 Xhh 28),(R u112 Xjz 112),Xpn,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨Xbr,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Xbr,Xbr⟩,(R u23 XiG 23),Xgn,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127)⟩,⟨⟨XdG,XtK,XdG,XdG⟩,Xjj,(R u56 (R u23 (zu 54 0 [55,62,22] (by decide)) 23) 56),(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127)⟩,⟨⟨(R (R XbM u16 16) u30 30),(R Xwx u30 30),(R (R XbM u16 16) u30 30),(R (R XbM u16 16) u30 30)⟩,Xkl,XxV,(R XuN u78 78)⟩,⟨XiT,XiR,(zb 62 1 (by decide)),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨XaX,(R (R (R Xpo u16 16) u30 30) u80 80),XaX,XaX⟩,Xkc,bk49.1.2.2.1.2.1,XtL⟩,⟨⟨Xcm,(R (R XtY u16 16) u80 80),Xcm,Xcm⟩,(zu 30 0 [28,14,62] (by decide)),(R (R u56 XuS 56) u64 64),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127)⟩,⟨⟨(R u113 Xdb 113),XuX,(R u113 Xdb 113),(R u113 Xdb 113)⟩,XhR,Xqu,(R XqK u78 78)⟩,⟨XeO,bk107.2.1.1.2.1.2,(R XtG u78 78),(zp true [19,35,38] [] 0 0 (by decide))⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p17988 ok17988)
