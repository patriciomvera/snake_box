import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902398014) (lf 1098975073886765104) (lf 57349)) (node (lf 95119098552453) (lf 7379562399781945344016) (lf 95119098552453) (lf 95119098552453)) (node (lf 499757) (lf 14227767372) (lf 499757) (lf 499757)) (node (lf 1810635) (lf 96766553096206) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 8707800059272789360708) (lf 79791760605869319544422404)) (node (lf 90068884532267569981440010) (lf 9371873814539030609944) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1026937276696404162) (lf 1098994318561935396) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852597349) (lf 6567779561946705330196) (lf 7852597349) (lf 7852597349))) (node (node (lf 81605370723245044590043146) (lf 3539297) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 61026049777679) (lf 9371810772940340330536) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 8707601867903835865096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 13959299132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893331) (lf 927836092177694764) (lf 10268893331) (lf 10268893331)) (node (lf 958525) (lf 16107044910) (lf 958525) (lf 958525)) (node (lf 102762974726248130400632900) (lf 114358605185036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 8781532974780047196196) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 8781695110963702595632) (lf 1335435)) (node (lf 127005875298439) (lf 116557896908816) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705567) (lf 950336496316022792) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 8560027918612425900046) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261177481) (lf 3359035) (lf 8781713156148537688168) (lf 110512261177481)) (node (lf 59926403964965) (lf 94568603549726) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 134154579509308) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 96768029491236) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3342703) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446957) (lf 139649252048936) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125265038) (lf 1153014972222357512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957302001836) (lf 129756331606096) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 972861642219094152) (lf 927847081589604387) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100617327796375) (lf 105565599039546) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 747674507984289804) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 855775192826740774) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 882809985133166652) (lf 11074084997)) (node (lf 57727112241161) (lf 9371702677753190219800) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144299327646) (lf 1098994316951322636) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 855761998687207438) (lf 1843297) (lf 1843297))) (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 7822284265248361283614) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 630578718649188360) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 3359103) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030833297) (lf 11543347244) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 140746615652360) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 8560036937906308562980) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12550627467) (lf 15033720928) (lf 12550627467) (lf 12550627467)) (node (lf 4362412057) (lf 1080969471202000960) (lf 4362412057) (lf 4362412057)) (node (lf 1728663) (lf 9002803818478277361676) (lf 1728663) (lf 1728663)) (node (lf 16443654356) (lf 1153018273038991402) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 10134610055) (lf 3457297) (lf 140751447654460) (lf 10134610055)) (node (lf 97318121808009) (lf 102264782405656) (lf 97318121808009) (lf 97318121808009)) (node (lf 140750441922736) (lf 14161526846) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892581) (lf 1153049057485979662) (lf 1892581) (lf 1892581))) (node (node (lf 11610988683) (lf 3391829) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994347) (lf 900812289283047464) (lf 34637904994347) (lf 34637904994347)) (node (lf 1053955576127045770) (lf 97865662087176) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1049465172316979368) (lf 104465416306736) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403094675) (lf 1144003925751349272) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322978) (lf 1008911876090232878) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178546321) (lf 1153052355618258952) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913489) (lf 801730897652367396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 105014031999119) (lf 8264898028930557345808) (lf 105014031999119) (lf 105014031999119)) (node (lf 102816351084699) (lf 927851479636213832) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 8781587004781436207116) (lf 14564368585) (lf 14564368585)) (node (lf 1007675) (lf 8707800044979138199594) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548871) (lf 141304358985975) (lf 1153025970023153712) (lf 548871)) (node (lf 8412490009117514285188) (lf 900799095412162576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244511) (lf 17046683724) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 107761669537806) (lf 1827019) (lf 1827019))) (node (node (lf 92918464454791) (lf 3326247) (lf 8781713136357328388164) (lf 92918464454791)) (node (lf 837764100167843978) (lf 9372026936926361485336) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1026937276495052932) (lf 950357389721616432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 7010555462912068419604) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 3211625) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622125) (lf 9371846801737359360040) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858300615) (lf 6494001586253917896712) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 16375513148) (lf 7584194605) (lf 7584194605))) (node (node (lf 10671546515) (lf 1080971124496269356) (lf 10671546515) (lf 10671546515)) (node (lf 4093943829) (lf 7822284278442500816950) (lf 4093943829) (lf 4093943829)) (node (lf 102762974726246480931749908) (lf 134149814779916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347177) (lf 8707908128071660404772) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 7158066364012550996100) (lf 141303419248833) (lf 1153051258790969392) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 139647641436176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216607263) (lf 140751649439752) (lf 69823216607263) (lf 69823216607263)) (node (lf 761933) (lf 747675607495917582) (lf 761933) (lf 761933))) (node (node (lf 7379454313395251101828) (lf 3244351) (lf 9003083094431732973676) (lf 7379454313395251101828)) (node (lf 33538393350181) (lf 10603577374) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 1062957271447396420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 107763145932836) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 3482023) (lf 44531361898505) (lf 44531361898505)) (node (lf 62125695639569) (lf 6863008545114027376684) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412365) (lf 7674638242969750470664) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574823) (lf 129757942218856) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 12482871354) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778263) (lf 6494019602851450667020) (lf 778263) (lf 778263)) (node (lf 7986913395) (lf 1071947978161750054) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 1071961172301299772) (lf 13221601413)) (node (lf 2751766537) (lf 774702703892070424) (lf 2751766537) (lf 2751766537)) (node (lf 1144019871287656606) (lf 140751649488910) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348688) (lf 1062927584633257998) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624500363) (lf 3391821) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 109961766567966) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 78074452492296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 96768432144426) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607889) (lf 123156845821996) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750363153) (lf 1153025967338799112) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 8560054952304818077732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120956615032972) (lf 17047249022) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638710399003) (lf 8265069192104676802624) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023623) (lf 882782497342455820) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 936842186350624810) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 1071986461069115452) (lf 13356032135)) (node (lf 792726454291169416) (lf 7822284261949826400280) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1614019) (lf 15571083368) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 9003083042754686468110) (lf 1876131) (lf 1876131))) (node (node (lf 11610988677) (lf 3490135) (lf 11610988677) (lf 11610988677)) (node (lf 26941189316623) (lf 1008898681950552104) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 114358336749576) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 129754184122416) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 109956263641134) (lf 499763) (lf 499763)) (node (lf 1080978823360086160) (lf 639588116927201292) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129722695729) (lf 855774093315112996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999903581552427150) (lf 6715389541134645952528) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004372998078618) (lf 13422395464) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 1153049057351761932) (lf 14564270233) (lf 14564270233)) (node (lf 17114816699) (lf 9003074050948594499626) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1204357) (lf 141304358953151) (lf 9002893910262034235440) (lf 1204357)) (node (lf 30239724216359) (lf 9371846788543219826704) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356146207) (lf 131955220676686) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 130851414065166) (lf 2056403) (lf 2056403))) (node (node (lf 110512261111943) (lf 3260715) (lf 8781695128555888640080) (lf 110512261111943)) (node (lf 1053944578863022218) (lf 7600815249972386922526) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13490512007) (lf 950367285460631602) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 882786895388966932) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124955783) (lf 3195245) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189333009) (lf 11274911784) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858267791) (lf 8707610875103090622472) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016382146554406048989228) (lf 134153170223166) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159239) (lf 1335342) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 9371846809433940754486) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 6493992581253686394892) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 9003074047650059616292) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4630585349) (lf 1157564758318907584) (lf 855781789896507442) (lf 4630585349)) (node (lf 2751782949) (lf 7084261376612771282968) (lf 2751782949) (lf 2751782949)) (node (lf 140200686117051) (lf 1004392886252634124) (lf 140200686117051) (lf 140200686117051)) (node (lf 794719) (lf 792711603769704462) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 3408193) (lf 1138699) (lf 1138699)) (node (lf 59927477755949) (lf 100066161770526) (lf 59927477755949) (lf 59927477755949)) (node (lf 110514274869385) (lf 1062965524495695952) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 130852890460196) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 3187075) (lf 44533509398541) (lf 44533509398541)) (node (lf 91882494582086001678942224) (lf 837764093791649836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434569) (lf 1153018270757289992) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 130857722298476) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1302683) (lf 13423108168) (lf 1302683) (lf 1302683)) (node (lf 1107989974220062870) (lf 131953878499386) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038938879508502) (lf 8707628891700623392780) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846348531) (lf 1153035864956862502) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1044942872669356092) (lf 1105927)) (node (lf 7046832169) (lf 83567984361496) (lf 7046832169) (lf 7046832169)) (node (lf 35738356260913) (lf 14161313828) (lf 35738356260913) (lf 35738356260913)) (node (lf 9445746397716005191888) (lf 1153025967741452302) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9887652990688889487364) (lf 3408207) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 113260301500446) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 7674485120582419595272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404841) (lf 107763548586026) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 792713258540826760) (lf 9663963152) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080969475564863632) (lf 864791188308672558) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085573321) (lf 1153029265873731592) (lf 123709085573321) (lf 123709085573321)) (node (lf 1080995317913796814) (lf 6567833613938326896676) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14765162636) (lf 83572547584016) (lf 14765162636) (lf 14765162636)) (node (lf 94902964506261946789871642) (lf 8265096213702441074752) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777753) (lf 1071933684510588940) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 1098971775351881770) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13745036271621) (lf 3440927) (lf 140753461166140) (lf 13745036271621)) (node (lf 1044931881915957384) (lf 900803493458673688) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 46734412161093) (lf 16376291444) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 96766955749396) (lf 1892515) (lf 1892515))) (node (node (lf 25840603766799) (lf 3539291) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 100066832859176) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 134149546344456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 11945869362) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 1144006675268616232) (lf 10268876933) (lf 10268876933)) (node (lf 4094058533) (lf 123151745384494) (lf 4094058533) (lf 4094058533)) (node (lf 942163) (lf 90169349013516) (lf 942163) (lf 942163)) (node (lf 13577312605488510795824) (lf 1062939679261163556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 352291) (lf 94567664025616) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 8855446071655795523656) (lf 35738222026797) (lf 35738222026797)) (node (lf 761883) (lf 1153052355886694412) (lf 761883) (lf 761883)) (node (lf 7852630077) (lf 7231925414389403238448) (lf 7852630077) (lf 7852630077))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106334) (lf 8781587024572645507120) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 9664299024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 139652204838996) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 6272631653468280750094) (lf 2056347) (lf 2056347))) (node (node (lf 92919001325701) (lf 3457327) (lf 9003074071839315427408) (lf 92919001325701)) (node (lf 26941055131661) (lf 6862963501421172195358) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 127557509644348) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8781713109969049321492) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394321764490) (lf 3162479) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35737416605737) (lf 8265096200508301541416) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532684431) (lf 7231889363602151653384) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152620) (lf 129755526299716) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330573011789929414664) (lf 107214866579514) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307680295) (lf 123157516910646) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 8560027917512914272268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 792724797909237798) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 140749434224690) (lf 4630683653)) (node (lf 26940786663433) (lf 86871619387416) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309471) (lf 950373879980359692) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 1153018271159943182) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 102265185058846) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 140753327874156) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 96768163708966) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 3416479) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318390276241) (lf 105564659515436) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843434513) (lf 936823494652952584) (lf 62127843434513) (lf 62127843434513)) (node (lf 110620845065368920025317422) (lf 17181818990) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671579283) (lf 1597516) (lf 10671579283) (lf 10671579283)) (node (lf 4362526745) (lf 8265042170506912530496) (lf 4362526745) (lf 4362526745)) (node (lf 2023641) (lf 7674638245168773726220) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 7674638261661448142890) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 140750642249788) (lf 9597689991)) (node (lf 92919941079177) (lf 1143997876691910680) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 14161412144) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564909264) (lf 8707800029585975410702) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9887797121270128132100) (lf 3539279) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062946280693907596) (lf 131951999451166) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7181279307) (lf 90169080578056) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 134151828045866) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 936845489248256136) (lf 774708756306296856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133603213631667) (lf 1144016568389681198) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573265) (lf 8707908112678497615880) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 8560081973902582349860) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399822) (lf 756683905322778640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 123158187999296) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 9002893890470824935436) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 7674728333653995716650) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40134926016521) (lf 3178789) (lf 8560226103384309628990) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 1008889885857775640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115943859833552900) (lf 116009483075620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750407) (lf 3440993) (lf 25840603750407) (lf 25840603750407)) (node (lf 34637770743823) (lf 7822284270745919422504) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114897932) (lf 6493992579054663139336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 134152364916786) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 837764099630121004) (lf 1237015) (lf 1237015)) (node (lf 7852154917) (lf 1144027563506122798) (lf 7852154917) (lf 7852154917)) (node (lf 1990867) (lf 97865930522636) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 9002866882067200196644) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1466531) (lf 1008885487811018768) (lf 1466531) (lf 1466531)) (node (lf 4094124077) (lf 139651399532616) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 9002677718788222386190) (lf 1007643) (lf 1007643)) (node (lf 1711434935858593852) (lf 936845484885508144) (lf 1711434935858593852) (lf 1711434935858593852)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 140749300006960) (lf 90117)) (node (lf 125905692598437) (lf 7600923328666862616592) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 1080987063388209228) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 97866064740366) (lf 2056413) (lf 2056413))) (node (node (lf 79791760605869320014209030) (lf 3162407) (lf 9002947964452679057476) (lf 79791760605869320014209030)) (node (lf 102815948431499) (lf 116558433779736) (lf 102815948431499) (lf 102815948431499)) (node (lf 954873085387358340) (lf 140751649669156) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258181) (lf 738671706776043540) (lf 7047258181) (lf 7047258181))) (node (node (lf 81605370723245044590043142) (lf 3228003) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 61027123585039) (lf 900812289551695912) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465358) (lf 8781388844198808289288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 15570108476) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 954870334929666092) (lf 10671562903) (lf 10671562903)) (node (lf 303125) (lf 17046683694) (lf 303125) (lf 303125)) (node (lf 102762089264516544363790356) (lf 127552744914956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363537) (lf 8560226089090658467876) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1597579) (lf 141304358904033) (lf 1153049059767681072) (lf 1597579)) (node (lf 819747502366670982) (lf 8855446040869469945872) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638307647519) (lf 14161084424) (lf 34638307647519) (lf 34638307647519)) (node (lf 794717) (lf 8707601871202370748430) (lf 794717) (lf 794717))) (node (node (lf 110512261243017) (lf 3391803) (lf 1153051262549065832) (lf 110512261243017)) (node (lf 33538124898317) (lf 819741997224280094) (lf 33538124898317) (lf 33538124898317)) (node (lf 57730333745161) (lf 17181597756) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 97867541135396) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3375473) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695672337) (lf 819749693805674540) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092016033906830) (lf 792708305234821128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999))) (node (node (lf 118757524684948) (lf 12885426211) (lf 118757524684948) (lf 118757524684948)) (node (lf 135801968418983) (lf 9371810782835944980538) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 7010510422517748121612) (lf 680007) (lf 680007)) (node (lf 9445818464106941382832) (lf 882796790993616934) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 936853181466918972) (lf 13221568645)) (node (lf 3288670245) (lf 774702701878804504) (lf 3288670245) (lf 3288670245)) (node (lf 1144019871287689398) (lf 140751649472524) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 12986944728738600517712) (lf 882783596854083598) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3408201) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 105563719991326) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668971721) (lf 7231754255613330292744) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 130853024677926) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015049) (lf 3383707) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751733905) (lf 8855364991469339918380) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750395921) (lf 7231979435594699227144) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 6494019616045590200356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094669) (lf 15033983072) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 12885524544) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 1153018271025725452) (lf 1827015) (lf 1827015)) (node (lf 134706416615636) (lf 801734196187250730) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 1062977062656868412) (lf 11208351879)) (node (lf 128104984289445) (lf 7379562404179991855128) (lf 128104984289445) (lf 128104984289445)) (node (lf 17181450416) (lf 14161576004) (lf 17181450416) (lf 17181450416)) (node (lf 1925349) (lf 8781713106670514438158) (lf 1925349) (lf 1925349))) (node (node (lf 9731940485) (lf 3424597) (lf 9731940485) (lf 9731940485)) (node (lf 26941189349391) (lf 92364077383720) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 9127297032) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110232232) (lf 107763951239216) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 1080969471201902638) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353681) (lf 1153055654153191432) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913457) (lf 8781451909986754379812) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 999886538786652302) (lf 8855193839290336739344) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138001260109995) (lf 954873077803089992) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 9002947933666353479692) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 8707908131370195288106) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358985967) (lf 7674728336952530599984) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 8265042144118633463824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956091) (lf 116562057658446) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 114358739402766) (lf 2056415) (lf 2056415))) (node (node (lf 110510650499207) (lf 3162411) (lf 1153051260133146692) (lf 110510650499207)) (node (lf 1053944578930204834) (lf 139648178307096) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302198343) (lf 1098994319367241776) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 801722101559345172) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431687) (lf 3228009) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941189365777) (lf 927833887450169384) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405666967755) (lf 747672308961034248) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 2097212) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12282159251) (lf 11544059948) (lf 12282159251) (lf 12282159251)) (node (lf 7852236837) (lf 8265006136212335362102) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771141) (lf 17181016076) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 8781695104366632828964) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1089541) (lf 141304291786976) (lf 9003083061446384140336) (lf 1089541)) (node (lf 1035927981061849222) (lf 6346391613663047041048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 96114251527134608856891438) (lf 140752454746120) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15101305045) (lf 9002758783581515202574) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793297612932) (lf 3277119) (lf 1153052362329145452) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 1144001175226794014) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 1062965523690389572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 114360215797796) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398543) (lf 3506545) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446929) (lf 7379517379178834346028) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434573) (lf 8560081958509419560968) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 130857453863016) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2080595987) (lf 109962102145096) (lf 2080595987) (lf 2080595987)) (node (lf 1107989974220161190) (lf 113262180548666) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974919) (lf 765688906493804556) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 1098969576328626214) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 1098982770468175932) (lf 11074183301)) (node (lf 7046766629) (lf 7600833261072361553944) (lf 7046766629) (lf 7046766629)) (node (lf 1144019321196298398) (lf 140752454795278) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457315920) (lf 1071934784022216718) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 927828389892030494) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 6051171642093026263048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960348811304) (lf 97867943788586) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 114908697043081) (lf 3539327) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446778294416) (lf 131952938975276) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62127843385361) (lf 7674728314962298044424) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 8707628904894762926116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14765211796) (lf 6346364587667236257808) (lf 14765211796) (lf 14765211796)) (node (lf 33539064487979) (lf 8855365002464456196160) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 936825693676208140) (lf 1630359) (lf 1630359)) (node (lf 8523800691) (lf 1044928579018129450) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 7305658333200028598407) (lf 3424537) (lf 1099008059235991612) (lf 7305658333200028598407)) (node (lf 1044931881915957412) (lf 8265006119719660945432) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1630403) (lf 15839420524) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1153055654555844622) (lf 1925351) (lf 1925351))) (node (node (lf 774698310208405636) (lf 3359067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060967) (lf 1080956277062221864) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 127552476479496) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 130853695766576) (lf 7315742763) (lf 7315742763))) (node (node (lf 5704458261) (lf 92369915854888) (lf 5704458261) (lf 5704458261)) (node (lf 417829) (lf 927851479636181038) (lf 417829) (lf 417829)) (node (lf 1080987069898670224) (lf 8707502790911056789516) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722499121) (lf 882795691481989156) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8191210140077751713934) (lf 6862963493724590800912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004372998013082) (lf 1144024264971223112) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1008925627771322520) (lf 8781713105571002810380) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16846315707) (lf 1153051258388316202) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335429) (lf 141304358887615) (lf 1153029268558086192) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 927820693310636048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956079) (lf 139651802185806) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728667) (lf 134149948997646) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3309867) (lf 9003056057440805912656) (lf 84122371432581)) (node (lf 1417261) (lf 92369580261406) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 1062965522482430002) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 1071938082557100052) (lf 16443580645) (lf 16443580645))) (node (node (lf 711647915559436422) (lf 3244397) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622097) (lf 1144006672785178664) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405666967695) (lf 6494019600652427411464) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 17181425726) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6715326495144419672198) (lf 1597486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309043) (lf 12214435894) (lf 4228309043) (lf 4228309043)) (node (lf 9003002018649834406084) (lf 738667308729532428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 1153051257985663012) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483134469) (lf 141303352131776) (lf 1062947375842558002) (lf 2483134469)) (node (lf 22542605918217) (lf 711652309108768792) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691372703) (lf 116007872462860) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 7010555459613533536270) (lf 778319) (lf 778319))) (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 9371765731446508404766) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 140753059438696) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 3219847) (lf 44533509398537) (lf 44533509398537)) (node (lf 91882494649641645491191824) (lf 7600896322462261133356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 44535523123217) (lf 1153019370268934152) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438094895) (lf 134156257230956) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269907) (lf 13423370312) (lf 1269907) (lf 1269907)) (node (lf 532535) (lf 139650460008506) (lf 532535) (lf 532535)) (node (lf 1777875) (lf 1153014972490792972) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 1153052357631524902) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 1062957271447273532) (lf 1006706695)) (node (lf 57727649128457) (lf 927825091356901400) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592305) (lf 14966620196) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764496) (lf 8707745986390446866446) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9887797105876965343236) (lf 3440975) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 792728653582860428) (lf 9371873817837565493278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262142083443753096) (lf 8559928836122088685576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 114360618450986) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 936828446616682632) (lf 10939924496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1080969475564830864) (lf 12214255662) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132505178595529) (lf 8707800026287440527368) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374734) (lf 792723698397610020) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1302559) (lf 711647909048991760) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 116561118134336) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288981) (lf 140746884087820) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 140748897353770) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852209157) (lf 3473695) (lf 140753863868476) (lf 40133852209157)) (node (lf 1044931881915941000) (lf 8265042148516679974936) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 46734143692805) (lf 2097235) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 97866467393556) (lf 1990891) (lf 1990891))) (node (node (lf 43432789811215) (lf 3318163) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743847) (lf 102265856147496) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344237589254090412032012) (lf 17180983304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 104465550524466) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295441557) (lf 94568939110444) (lf 14295441557) (lf 14295441557)) (node (lf 4094058517) (lf 622638) (lf 4094058517) (lf 4094058517)) (node (lf 679955) (lf 91268860657676) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 1071946878650122276) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1351843) (lf 864770297587679248) (lf 1351843) (lf 1351843)) (node (lf 4362575931) (lf 123158724870216) (lf 4362575931) (lf 4362575931)) (node (lf 680011) (lf 1153055654421626892) (lf 680011) (lf 680011)) (node (lf 1711434936395595868) (lf 9002812845468741419056) (lf 1711434936395595868) (lf 1711434936395595868))))) (node (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 9002947953457562779696) (lf 1335431)) (node (lf 100616656707719) (lf 8265069165716397735952) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705591) (lf 131956428636256) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 738668408241160206) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3178801) (lf 1153051260938453072) (lf 110511187370117)) (node (lf 59926672416811) (lf 774706002426953758) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 129756532932668) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1153055654958497812) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394321764486) (lf 3211631) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941055115281) (lf 116559507521576) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125297862) (lf 7674611221371986198536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152620) (lf 134153572876356) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84122774184073) (lf 954870335869190202) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 131953610063926) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 8707601870102859120652) (lf 729171) (lf 729171)) (node (lf 141303419117745) (lf 8560081975002093977638) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 8707718984583891894322) (lf 4630814725)) (node (lf 57727649128487) (lf 756688303369289752) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866551) (lf 1044951121422778380) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 801718803024461838) (lf 1827023) (lf 1827023))) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 9371783745845017919518) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455598217) (lf 76974940848136) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 11140562982) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605734408) (lf 3441021) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030833321) (lf 900814488574951468) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395977) (lf 1044909887320457224) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567638062) (lf 17181868148) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671579275) (lf 13826023502) (lf 10671579275) (lf 10671579275)) (node (lf 532521) (lf 109964048269376) (lf 532521) (lf 532521)) (node (lf 1777815) (lf 8560081960708442816524) (lf 1777815) (lf 1777815)) (node (lf 958549) (lf 8560081977201117233194) (lf 958549) (lf 958549)))) (node (node (node (lf 10134560903) (lf 3326223) (lf 1044949469739221052) (lf 10134560903)) (node (lf 128104447402149) (lf 7084369463003828371480) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953567408) (lf 679996) (lf 12953567408) (lf 12953567408)) (node (lf 843877) (lf 8781587005880947834894) (lf 843877) (lf 843877))) (node (node (lf 9887797121270329483268) (lf 3244369) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1062944631225090188) (lf 139648580960286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167996939) (lf 91268592222216) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 17181261866) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 936845489248239752) (lf 878296495538143256) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 133602945163411) (lf 105558217064494) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595473) (lf 1153049057083326472) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 8707655926492527198244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777367054) (lf 7084306408210998558736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001528610995) (lf 9371954901322555981888) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288921) (lf 1153029266142167052) (lf 6510288921) (lf 6510288921)) (node (lf 1144050111280365750) (lf 8560172049193664806954) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 40134926082057) (lf 3195173) (lf 1153035866567475262) (lf 40134926082057)) (node (lf 90068884532267570048622626) (lf 10201169944) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 125908377215173) (lf 122606552842276) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 129752305074196) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794823) (lf 3473761) (lf 43432789794823) (lf 43432789794823)) (node (lf 61027123585067) (lf 8265006128515753967656) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 738665109706276872) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 17181327410) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 878304193461829676) (lf 2080579607) (lf 2080579607)) (node (lf 7852154901) (lf 14227767342) (lf 7852154901) (lf 7852154901)) (node (lf 1728659) (lf 9395732492) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 7674728330355460833316) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351717) (lf 9664053264) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 1008919572671742028) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 90169483231246) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711431637323710524) (lf 1044931877553012784) (lf 1711431637323710524) (lf 1711431637323710524)))))) (node (node (node (node (node (lf 90119) (lf 14093884494345342271550) (lf 8707718983484380266544) (lf 90119)) (node (lf 774711505958748292) (lf 8855301925681393827856) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244535) (lf 15033172044) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 9529950222) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605869320014209028) (lf 3211559) (lf 1153035866970128452) (lf 79791760605869320014209028)) (node (lf 129205167038635) (lf 123155503644696) (lf 129205167038635) (lf 129205167038635)) (node (lf 1026930679425286276) (lf 140752454975524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 9002749779680795328532) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365067) (lf 3309923) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 8265042157312772997160) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929432590) (lf 1153011673687425032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742797) (lf 15838576700) (lf 7315742797) (lf 7315742797))) (node (node (lf 10268893319) (lf 1008913530458210348) (lf 10268893319) (lf 10268893319)) (node (lf 958501) (lf 7084387493895012302902) (lf 958501) (lf 958501)) (node (lf 102762974726248130400632852) (lf 129751768203276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363505) (lf 8707800041680603316260) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1335443) (lf 141304358904001) (lf 8781713125362212110384) (lf 1335443)) (node (lf 1035927981128999074) (lf 123154966773776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216672815) (lf 116007604027400) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 8781388847497343172622) (lf 6241820749) (lf 6241820749))) (node (node (lf 6198790635083801870468) (lf 3506491) (lf 1153052362060709992) (lf 6198790635083801870468)) (node (lf 59927477723179) (lf 837756396002197534) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877828) (lf 17181696060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 11006345252) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898509) (lf 3408241) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416572945) (lf 837764092583591980) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 7010555456314998652936) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 134154378182736) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118757524684936) (lf 12886237248) (lf 118757524684936) (lf 118757524684936)) (node (lf 105015642742935) (lf 109963645616186) (lf 105015642742935) (lf 105015642742935)) (node (lf 974931) (lf 8707610877302113878028) (lf 974931) (lf 974931)) (node (lf 9445818463007429755056) (lf 936839987327369254) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 1044939574134423612) (lf 10000375941)) (node (lf 26940786647049) (lf 6715389545532692463640) (lf 26940786647049) (lf 26940786647049)) (node (lf 9371810785588751548574) (lf 14161133582) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12986944728738600517712) (lf 936826793187835918) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3424585) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 9371810767442782191646) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013001) (lf 8707493781512778776584) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040680) (lf 134151559610406) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 114908697059465) (lf 3408255) (lf 114908697059465) (lf 114908697059465)) (node (lf 132504104607913) (lf 113261241024556) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843418129) (lf 7674701293364533772296) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058063) (lf 765702100633337892) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14832279693) (lf 16107462768) (lf 14832279693) (lf 14832279693)) (node (lf 34638710399027) (lf 1144019866924712000) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023647) (lf 1153019370537369612) (lf 2023647) (lf 2023647)) (node (lf 134706416615636) (lf 855777391849996330) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 1071984262045827132) (lf 13355835527)) (node (lf 128104447385737) (lf 864774696439644184) (lf 128104447385737) (lf 128104447385737)) (node (lf 1597507) (lf 14161674320) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 9003074035555431710734) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3473749) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060971) (lf 927833887449923624) (lf 61026184060971) (lf 61026184060971)) (node (lf 42336231399437) (lf 104462731952136) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 114361021104176) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 12885426222) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080987069898670280) (lf 78074720927756) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 9002812838871671652388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 999903581552459926) (lf 92368640737296) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 855786745484361882) (lf 1008916274136842312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272265) (lf 1153035863212032012) (lf 15101272265) (lf 15101272265)) (node (lf 17114816755) (lf 1153049059365027882) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1106053) (lf 141304358985919) (lf 8560172052492199690288) (lf 1106053)) (node (lf 1026915284114751620) (lf 8855337954478412857360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356211759) (lf 8855446074954330406990) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826971) (lf 127552879132686) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325703) (lf 3195179) (lf 1153052359644790852) (lf 92919001325703)) (node (lf 1053936882281627786) (lf 756691601904173086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893181639) (lf 140752455073840) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 9002812830075578630164) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124972175) (lf 3309929) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688749) (lf 1008898681950797864) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 7010510420318724866056) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 114361960628286) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671546503) (lf 13087637548) (lf 10671546503) (lf 10671546503)) (node (lf 7852236821) (lf 105565330604086) (lf 7852236821) (lf 7852236821)) (node (lf 134704738771093) (lf 6125057699778824273932) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057856689) (lf 1153049058962374692) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 872488965) (lf 141304291786944) (lf 1153052358302613552) (lf 872488965)) (node (lf 1384489) (lf 711652307095502872) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 14161117196) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 765690006005432334) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793767399558) (lf 3350935) (lf 1153055660864077932) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 6863008537417445982238) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 1098994320709419076) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 127554355527716) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 3252619) (lf 26939175837705) (lf 26939175837705)) (node (lf 91880723694654925561987088) (lf 100067101294636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535523155985) (lf 8707655911099364409352) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574799) (lf 134155988795496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080595979) (lf 109964249628744) (lf 2080595979) (lf 2080595979)) (node (lf 1107989974220161174) (lf 116560715481146) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 581655) (lf 7674611223571009454092) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 140748628918310) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221666949) (lf 3178765) (lf 140750239547452) (lf 13221666949)) (node (lf 57727112224777) (lf 94568200896536) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 116008409333780) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 1098956382189092878) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 10603823134) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 6493893499862860808200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960214593576) (lf 11408998442) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 114910844559501) (lf 1597475) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080969475564863656) (lf 139649520484396) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62128917192721) (lf 8560172030501967134728) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 9002776810074652622884) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14765211788) (lf 6715299469142098378768) (lf 14765211788) (lf 14765211788)) (node (lf 33539064487963) (lf 113262583201856) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023575) (lf 1044912086343712780) (lf 2023575) (lf 2023575)) (node (lf 8523800679) (lf 1062942977796046890) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1122313) (lf 3359007) (lf 140753326932028) (lf 1122313)) (node (lf 8560081976655523119240) (lf 105563317338136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663171) (lf 15839518828) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 90169885884436) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 11274666024) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458639373) (lf 129751499767816) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960491) (lf 134152230699056) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876947) (lf 864783498371137576) (lf 10268876947) (lf 10268876947)) (node (lf 417813) (lf 13422362670) (lf 417813) (lf 417813)) (node (lf 1080987069898621072) (lf 1152999579327774732) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129454063665) (lf 936838887815741476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 303139) (lf 774698305845559312) (lf 303139) (lf 303139)) (node (lf 1126002723126591642) (lf 113263120072776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761931) (lf 1153051256375050252) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 9003083058147849257002) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1597573) (lf 140204578824383) (lf 8560226095687728234544) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 1008885487811264528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956063) (lf 123159530176596) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 17181032462) (lf 2056395) (lf 2056395))) (node (node (lf 92918464454789) (lf 3326251) (lf 1153049061915164752) (lf 92918464454789)) (node (lf 26941055131685) (lf 774706000413687838) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 1098994319501459506) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1098959680723976212) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600770206283894702214) (lf 3309933) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446959) (lf 8265069178910537269288) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405532717255) (lf 765686707470549000) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 114362363281476) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 3691405351) (lf 113261912113206) (lf 3691405351) (lf 3691405351)) (node (lf 8117540287063797563540) (lf 7231862344203410636812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 1153055656032239652) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 1071954575231516722) (lf 4630618117)) (node (lf 57727112241189) (lf 7600770210677578252312) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117047) (lf 122604942229516) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 7674638246268285353998) (lf 1040479) (lf 1040479))) (node (node (lf 2885787659) (lf 3522881) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 7084387480700872769566) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614601) (lf 1099008065611399276) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 17181212708) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 3375485) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 91882494649641645491159056) (lf 8855274919476792344620) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192783) (lf 855758700152324104) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834702) (lf 17181802604) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269899) (lf 113262784528460) (lf 1269899) (lf 1269899)) (node (lf 450601) (lf 900825483691229248) (lf 450601) (lf 450601)) (node (lf 1827033) (lf 792710504258076684) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 792726996932493354) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 1071964470836232252) (lf 2617319431)) (node (lf 7046766601) (lf 1008889885857529880) (lf 7046766601) (lf 7046766601)) (node (lf 4362575921) (lf 14161330214) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564942040) (lf 1153029266276384782) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 116558836432926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1663051) (lf 1152999579059339272) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 127554758180906) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638247921714299016) (lf 9664225296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3959873587) (lf 864793387331960878) (lf 3959873587) (lf 3959873587)) (node (lf 114912858284177) (lf 9002947931467330224136) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144046262788341966) (lf 7231916400593078714404) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10551960965571011592206) (lf 7084261372214724771856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550665754) (lf 9371900858127027437632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 1153025967607234572) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 8707718980185845383210) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 7674728344649111994430) (lf 22541666230281)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 2097363) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 9932603412) (lf 1925315) (lf 1925315))) (node (node (lf 43433863553039) (lf 3375457) (lf 43433863553039) (lf 43433863553039)) (node (lf 25841409253391) (lf 7379562412976084877352) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 6125057697579801018376) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 114361155321906) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 819749701120606252) (lf 14295408773) (lf 14295408773)) (node (lf 7852236851) (lf 1008919572671741998) (lf 7852236851) (lf 7852236851)) (node (lf 1745107) (lf 93467883945996) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 1098968476816998436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368227) (lf 79169937850384) (lf 1368227) (lf 1368227)) (node (lf 4094124077) (lf 131954818023496) (lf 4094124077) (lf 4094124077)) (node (lf 1007691) (lf 666610814203101198) (lf 1007691) (lf 1007691)) (node (lf 1711434936395595836) (lf 855780690384879664) (lf 1711434936395595836) (lf 1711434936395595836))))) (node (node (node (node (lf 1597575) (lf 9445881521099197104318) (lf 1153035865627951152) (lf 1597575)) (node (lf 127005875314855) (lf 8855364976076177129488) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576082975) (lf 139653010145376) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 7010501416418004992014) (lf 1810525) (lf 1810525))) (node (node (lf 92919001391241) (lf 3211569) (lf 1153052360450097232) (lf 92919001391241)) (node (lf 33538124898341) (lf 7600833264370896437278) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 129757338239036) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 91270471270436) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 3244399) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695672361) (lf 123156577386536) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191291231262545068174) (lf 8560054936911655288840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302050988) (lf 17181474884) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 119307280490633) (lf 12483584058) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642841239) (lf 139650191573046) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 8781388846397831544844) (lf 729159) (lf 729159)) (node (lf 9445818464107210014928) (lf 1153018272770555942) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 9002893911361545863218) (lf 9463472261)) (node (lf 2751782921) (lf 7084306412609045069848) (lf 2751782921) (lf 2751782921)) (node (lf 140200551866527) (lf 1062965519932293132) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 9002812826777043746830) (lf 2089183) (lf 2089183))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 864777994974527518) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906181) (lf 6051162634893771505672) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 114360350015526) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 8855337969871575646252) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 1062924286098374664) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332299202606) (lf 6494001601647080685604) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12550660251) (lf 14228414548) (lf 12550660251) (lf 12550660251)) (node (lf 532505) (lf 927847081589702720) (lf 532505) (lf 532505)) (node (lf 1728711) (lf 8707655913298387664908) (lf 1728711) (lf 1728711)) (node (lf 134706416615636) (lf 8707655929791062081578) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 1062963868517138492) (lf 11208302727)) (node (lf 97318121824393) (lf 819738700165857304) (lf 97318121824393) (lf 97318121824393)) (node (lf 140750441922736) (lf 1728572) (lf 140750441922736) (lf 140750441922736)) (node (lf 876647) (lf 1153035863346249742) (lf 876647) (lf 876647))) (node (node (lf 9731940491) (lf 3293521) (lf 9731940491) (lf 9731940491)) (node (lf 1062946280693858444) (lf 94569274638376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15772278987) (lf 93467615510536) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461608) (lf 97868346441776) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3422724115) (lf 10939990040) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 927847081589604398) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353737) (lf 9003074032256896827400) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 9002803831672416895012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86441664369572064459407374) (lf 7379454313390888255504) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 131954281152576) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 8560226075896518934540) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 1153029268155433002) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 8781713133058793504830) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 1143997876692156440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111478853765) (lf 1062965521542905892) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810447) (lf 8855301938875533361192) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 7231862342004387381256) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 12751192124) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 94568939356204) (lf 3691192343) (lf 3691192343)) (node (lf 499749) (lf 1080987063388209198) (lf 499749) (lf 499749)) (node (lf 1744981) (lf 104463000387596) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 8560172045895129923620) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3020234789) (lf 100065222246416) (lf 3020234789) (lf 3020234789)) (node (lf 532541) (lf 1080977167783411788) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 91268994875406) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 1062946276330930224) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 286727) (lf 115457101795695841518534718) (lf 9002866888664269963312) (lf 286727)) (node (lf 1026915284316102818) (lf 105562780467216) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244527) (lf 16107044940) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827027) (lf 104463134605326) (lf 1827027) (lf 1827027))) (node (node (lf 84122371432583) (lf 3227943) (lf 8707908145663846449220) (lf 84122371432583)) (node (lf 129204227498123) (lf 131951596797976) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412670170696942895236) (lf 116009617293350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 1153011674492731412) (lf 7852630117) (lf 7852630117))) (node (node (lf 113809185431691) (lf 3178857) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 6272640657369000624136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 15972810812) (lf 7584194637) (lf 7584194637))) (node (node (lf 12282175639) (lf 1080958479508570156) (lf 12282175639) (lf 12282175639)) (node (lf 958485) (lf 102266795671606) (lf 958485) (lf 958485)) (node (lf 102762974708232082422267924) (lf 130851279847436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507191877809) (lf 8781587017975575740452) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597587) (lf 141304358772929) (lf 9003074054247129382960) (lf 1597587)) (node (lf 1035920284480454790) (lf 131951059927056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216672799) (lf 950373879711924232) (lf 69823216672799) (lf 69823216672799)) (node (lf 761941) (lf 1153011674090078222) (lf 761941) (lf 761941))) (node (node (lf 7379382255801213173892) (lf 3522875) (lf 1153055660595642472) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 864777994169073694) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135164195684672269221896) (lf 950373883738456132) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 104464611000356) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 3457393) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446953) (lf 11543101484) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 7231916385199915925512) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856929871) (lf 17181573200) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 118757524668552) (lf 12885450816) (lf 118757524668552) (lf 118757524668552)) (node (lf 135802505322663) (lf 954865381221695546) (lf 135802505322663) (lf 135802505322663)) (node (lf 679959) (lf 1153012773467504652) (lf 679959) (lf 679959)) (node (lf 1990771) (lf 1044926379994873894) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 1062953972912341052) (lf 11074117765)) (node (lf 57727649128485) (lf 6862963498122637312024) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019871287689374) (lf 116008006680590) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457348696) (lf 1044913185855340558) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476885643) (lf 3375437) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 900806791993557022) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 1152998479547695112) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 17181229094) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114910844559503) (lf 3473791) (lf 114910844559503) (lf 114910844559503)) (node (lf 132503030800529) (lf 116559775957036) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192777) (lf 8560145008904202862600) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 7674611236765148987428) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10335977612) (lf 16107724912) (lf 10335977612) (lf 10335977612)) (node (lf 34638710399019) (lf 7822347334334842257472) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 855760899175579660) (lf 1826967) (lf 1826967)) (node (lf 16443539668) (lf 882798990016872490) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 11208417415) (lf 3375385) (lf 140753058463804) (lf 11208417415)) (node (lf 128104984289417) (lf 7600923333064909127704) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 15570985064) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1153051256509267982) (lf 1876163) (lf 1876163))) (node (node (lf 11611021453) (lf 3490133) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 954855485616799784) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162629) (lf 107761266884616) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 127555160834096) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 1144019866924613678) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322158224) (lf 6051171644292049518604) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129722695761) (lf 1153019372147982372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459918) (lf 9371702673355143708688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1126004372998078634) (lf 1080973869248512072) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272217) (lf 8707908114877520871436) (lf 15101272217) (lf 15101272217)) (node (lf 17114816747) (lf 8781713122063677227050) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1138821) (lf 141304358953199) (lf 8707746005082144538672) (lf 1138821)) (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 123159127523406) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 129751902421006) (lf 1728715) (lf 1728715))) (node (node (lf 110511187370119) (lf 3244331) (lf 8707908152260916215888) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 7084306415907579953182) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503794375) (lf 116010422599730) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 855765297222090772) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 3342697) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416622121) (lf 1080956277062467624) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967751) (lf 8560036922513145774088) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315497005) (lf 129755123646526) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282224791) (lf 376867) (lf 12282224791) (lf 12282224791)) (node (lf 7852040213) (lf 109963377180726) (lf 7852040213) (lf 7852040213)) (node (lf 134705007206549) (lf 6272631652368769122316) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347153) (lf 8781713118765142343716) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 2483101701) (lf 141304291655872) (lf 1153055656837546032) (lf 2483101701)) (node (lf 26940786663461) (lf 6862900447727854010392) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 950349690724188172) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 8707628892800135020558) (lf 1810645) (lf 1810645))) (node (node (lf 7379454317793767399556) (lf 3375425) (lf 1153055660998295662) (lf 7379454317793767399556)) (node (lf 33538393350157) (lf 7084369466302363254814) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147973) (lf 140751649931332) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 129753378816036) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 3449251) (lf 44531361882121) (lf 44531361882121)) (node (lf 91882494649641645491191848) (lf 7379535393577343860780) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53331750412361) (lf 9002803816279254106120) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574767) (lf 17181769832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3959676955) (lf 927851487487967304) (lf 3959676955) (lf 3959676955)) (node (lf 1107986125593821334) (lf 123157785346106) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974871) (lf 8560054939110678544396) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 8707745999584586399782) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221798021) (lf 3195149) (lf 936856480001851452) (lf 13221798021)) (node (lf 3288670217) (lf 864774695634190360) (lf 3288670217) (lf 3288670217)) (node (lf 4362592317) (lf 1062965520469164052) (lf 4362592317) (lf 4362592317)) (node (lf 141302345441489) (lf 140747018305550) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 7822347315643144585246) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 639585917903945736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 104465013653546) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114910844559497) (lf 89619861717008) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080961228892078224) (lf 837769590141796398) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901283135817486237712) (lf 8707745983091911983112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788374758) (lf 1153014974101405732) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 120956615032972) (lf 7084234350616960499728) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638576115755) (lf 9371873836529263165504) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 1062926485121630220) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 1071950177185005610) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13745036271623) (lf 3408159) (lf 1099009158747635772) (lf 13745036271623)) (node (lf 1044928033423917192) (lf 9371810764144247308312) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1613893) (lf 15973638254) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 93468420816916) (lf 1892547) (lf 1892547))) (node (node (lf 17043571204103) (lf 3490139) (lf 17043571204103) (lf 17043571204103)) (node (lf 61027123601455) (lf 1144006672784932904) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551661581) (lf 130851011411976) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 17181311024) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 13087604776) (lf 14295408787) (lf 14295408787)) (node (lf 958515) (lf 113254932774958) (lf 958515) (lf 958515)) (node (lf 696403) (lf 81373255860236) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 1044925280483246116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 319523) (lf 8855211853688846254096) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 116561655005256) (lf 4362575931) (lf 4362575931)) (node (lf 1007709) (lf 9003083041655174840332) (lf 1007709) (lf 1007709)) (node (lf 1144052310303654074) (lf 801737494722134064) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1138823) (lf 140204310388927) (lf 8707800048277673082928) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1080943082922934288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 131955623329876) (lf 34638576148527) (lf 34638576148527)) (node (lf 1663131) (lf 6125057700878335901710) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499205) (lf 3391789) (lf 8781713142954398154832) (lf 110510650499205)) (node (lf 33538393350187) (lf 6715389548831227346974) (lf 33538393350187) (lf 33538393350187)) (node (lf 8486430125394151096454) (lf 116011630624828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 9002866873271107174420) (lf 15638241445) (lf 15638241445))) (node (node (lf 927820697673220230) (lf 3342701) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695688721) (lf 113260972589096) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405532717199) (lf 7010528434717234380808) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957302051044) (lf 127556503011396) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1677893641) (lf 13087719478) (lf 1677893641) (lf 1677893641)) (node (lf 4228309031) (lf 116560447045686) (lf 4228309031) (lf 4228309031)) (node (lf 9003002018649834406036) (lf 7674584201973245181964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314353) (lf 765703200144965670) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 1098976173398392882) (lf 2483200005)) (node (lf 3288670247) (lf 8264852997332330070040) (lf 3288670247) (lf 3288670247)) (node (lf 140200686117023) (lf 950367282910494732) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 8707655914397899292686) (lf 778271) (lf 778271))) (node (node (lf 2885804043) (lf 3547567) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723173) (lf 837756397210255390) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 140753327775852) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 93469628776486) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750796) (lf 3391869) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766697) (lf 102266124582956) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412305) (lf 882780298319200264) (lf 53331750412305) (lf 53331750412305)) (node (lf 110621361578709332567834670) (lf 134156391448686) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1532059) (lf 131954482479180) (lf 1532059) (lf 1532059)) (node (lf 450585) (lf 7600959383852160712768) (lf 450585) (lf 450585)) (node (lf 1777863) (lf 7231916387398939181068) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 7010555475006696325162) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617368583) (lf 3162383) (lf 1098986069003108412) (lf 2617368583)) (node (lf 97318121824421) (lf 10200924184) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702576) (lf 14161362986) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942032) (lf 8560226076996030562318) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797121270329483274) (lf 3490127) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8707655931444491223180) (lf 123155906297886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 81372987424776) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 129753781469226) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 936845489248256140) (lf 13087408144) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 102816619585683) (lf 12482723886) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353743) (lf 1153035862943596552) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144045712696983758) (lf 7674638258362913259556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10551960982613777399830) (lf 86871082516496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550600218) (lf 8855446067257749012544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 8707745985290935238668) (lf 5973385241) (lf 5973385241)) (node (lf 17114783927) (lf 9002866885365735079978) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 8560172060188781084734) (lf 40133852274697)) (node (lf 32438747504683) (lf 9371846792941266337816) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115941660810297348) (lf 2097375) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 114359142055956) (lf 1925283) (lf 1925283))) (node (node (lf 43432789794827) (lf 3408225) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049810471) (lf 864783492532666408) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 6272631650169745866760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 129754318340146) (lf 16846282987) (lf 16846282987))) (node (node (lf 954846693886673028) (lf 878301994438541356) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3422855189) (lf 13825065006) (lf 3422855189) (lf 3422855189)) (node (lf 1728707) (lf 96766418878476) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 140748494700580) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1400995) (lf 927820693310390288) (lf 1400995) (lf 1400995)) (node (lf 499771) (lf 9372026963314640552008) (lf 499771) (lf 499771)) (node (lf 614427) (lf 8707529813608332689422) (lf 614427) (lf 614427)) (node (lf 1711434936395464764) (lf 882802288551755824) (lf 1711434936395464764) (lf 1711434936395464764))))) (node (node (node (node (lf 1204363) (lf 9445881518900173848766) (lf 8707908134668730171440) (lf 1204363)) (node (lf 127004935774343) (lf 113259361976336) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823216705583) (lf 139654083887216) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321749) (lf 7231862345302922264590) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3244337) (lf 1153055658985029712) (lf 110511187435657)) (node (lf 24741897609229) (lf 8855211861385427648542) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 130856044576828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 93469494558756) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 131952670539816) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297806) (lf 8707628889501600137224) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307833233580) (lf 127557308317776) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84122707067016) (lf 13087752250) (lf 84122707067016) (lf 84122707067016)) (node (lf 135802505322675) (lf 7600923351756606799930) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 1153011673955860492) (lf 974937) (lf 974937)) (node (lf 9445818464107210014896) (lf 7010564480006927826982) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1153055656971763762) (lf 10000343173)) (node (lf 7046766631) (lf 92369177608216) (lf 7046766631) (lf 7046766631)) (node (lf 140200551833759) (lf 1062972117002059788) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 1153019370671587342) (lf 1826975) (lf 1826975))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 7600923336363444011038) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 6493884492663606050824) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 127554489745446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015053) (lf 3539325) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607917) (lf 109962706092076) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388905489) (lf 1071931485487333384) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735787) (lf 747687702123823140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550627475) (lf 14228676692) (lf 12550627475) (lf 12550627475)) (node (lf 335897) (lf 1008911876090331200) (lf 335897) (lf 335897)) (node (lf 2023635) (lf 8781442889593360089100) (lf 2023635) (lf 2023635)) (node (lf 16443654372) (lf 9002803834970951778346) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 13355786375) (lf 3408145) (lf 1071971067906097212) (lf 13355786375)) (node (lf 128104984289447) (lf 100065759117336) (lf 128104984289447) (lf 128104984289447)) (node (lf 17181450430) (lf 1826876) (lf 17181450430) (lf 17181450430)) (node (lf 106994141370981130044981282) (lf 9003056021156922195982) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 3375445) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349415) (lf 864783491727212584) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197963) (lf 96766150443016) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 11811651632) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 954868679756480558) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085524113) (lf 1153051256106614792) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946225) (lf 1153018272636338212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 105014032031887) (lf 756683907336044560) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610987) (lf 139650862661696) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272277) (lf 8707800028486463782924) (lf 15101272277) (lf 15101272277)) (node (lf 1040507) (lf 8560226092389193351210) (lf 1040507) (lf 1040507)))) (node (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 9003083069142965534782) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 113259898847256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125907571875973) (lf 1062972118612672548) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 17181081620) (lf 7315726437) (lf 7315726437))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 105564391079976) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 8560027915313891016712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 13153894460) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 107213927055404) (lf 3691241495) (lf 3691241495)) (node (lf 499733) (lf 15033172014) (lf 499733) (lf 499733)) (node (lf 64327135043605) (lf 107761535320076) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 8707745998485074772004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88255274378863047984037892) (lf 102264245534736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 13825065036) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 93468018163726) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 1071953475719888944) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p34278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b617e8ffea45718f43f4843d104147763dd91dc8b2f15d42cb52298fe23ba2913c8b310ea0762912c4551dc1164e2ba8592a44723fc47e522182c60d7a90fc17b23cd02be24885ce815b02b400680aea43b1684323521b8fc20fcc3fb52198e7e1d0c33e51e187fa478290bc72f100548560d280b900b247c28eac63523a9484e4a188f4a42321b40eb520f8c7e10cc0c781e4a41b0fdc3fb51d58c8e23d44a1886d1282475249bc635126d1b960c686e4a41706ec08281e2a41318b40e551d787fa473a470d1d711c1481e3ef90c123f2481647a920392862502900c1bd0c7e43141f48189031e0d8a8ffc8f5218147f60b981caa3f70dfc0cc51f98c6a1f3c2138800a3ef10e40c790c4a3eb176c32349378c46473c8ed89370b3e24e447b8646a3e706bc3f0863702fe0d5420c83d5114624e443781d6a3e305c40b68028a3df063c85f51ed8c7218b432a51eb891a13428f4c939126d47762eb856f0c3e47728f3c637081206bc0eb51dd82d647728f2c8e711fe24f43fb44ab8956478e47088c39272230a8f0c7f721c64302471c92f11c5477e2b785d323bb161487290c0a3b718d43ef91cf1002476649b91d792722512434c8e1127221a28eac1d70b5e20028e9c1830345438e871893690eb23fc43a51d1830e1f5c1d651cf8fbe1fda390c6390e4147360dd81e483ff00ec0ff51cb8bc218bc2ca51c989be43628e3c0bd2231220e03f88831262210a8e2c6bd0d76173a8e1c6fb0e9d47063f491bf8fae206a8dec6770cd6017411351bb8d221b728dcc6910e35456e8ad887aa36f031c30d51b59156247c44851b38dea0a2a8d8c6730e31245e0fc8916a35f1bbc16d51ad8dda0bf405b827ca3571ad412f915ca353044c8d3c0610b9d4696357874ea34702dc17a827ca34307e41cd8224a33f05dc8cec62f0399466e061828ca333222c43c519783f21ebc1b1519583f21ed41b148bf91e622fa8c9d15710f146460fc866506c5463e16080bd05114636160828ea3171244014518983f200641b1518783f219ac339822b00320d9a8c2c1f9002e007c115866d06cd460e059812301a146063ac8716a2ff17842e750ef809a43ba8bec89f121724b4485517b8dde1c628bcc1c1037e00a28bbc455065d213e499884ea2eb223c41c9114a2e719cc3a74835906a002a8b8c063051a19ac11551618d5e1df48b041e183c2044a8b7c6a90ec61b128b6c6fd0c3545ae4968912866b226c19a516988ce1a342bf8478a16b07cc85a420b83e61a5c10551678d3a45960f9820a891311a4244516380d2173a8b0c8130e9d457e8ad8910a2bb018c113515b926622728acc6a1040f07cc103511783e6445a48bc163224120fe41f8916a2af24c4441515583e6013c351820a910f1abc36e48399072221a8a9c6eb04f5454638b914f8de21bcc30d514d865e226e44189311135088633e8029044219f401487d9229706441d85149803e0a0c1b2514791360cc2106c1f30d421ebc106801106c545163d787bea28702d414c8278a2832214446c933111944c612b81f322820824330866322614506006800f044e19ac146513f8dea0a3289ec1f3001e083289dc1f3041944e6234804f0d46121289bc469009e1a8c243513583e61a5c103488b9262222a899c6f50e3544c61138017051944be2dd83b0a25b43a40e7512b922a214e4798852a2531784893c62f0b2d44964289123925a22f2890c7af06c9447e05a82a701b108160f98204a23b07cc02786a30411446e489887d925a21f2481c8391206197a88cc6fb0519445e1af83610022199410647218c56177c329471d8e3a198c390511583e2015c17a8216a227217408dc94310d9046608c80170235444656c8a2701e63042887c1f9036606dc1b2510d8f762882692c0550d56085a68bcbbb1a1b0ef453a4d079a1a341c68982e71a2d34366928d0d05c23422692c2f305be3492885c27104d21a5c36d51098b6a16cc0da91078192186a882c0c30dea0a42881c34101ce055a880c6390bca157c32946e58212436a371c6e50cc21b8a87fc79b06a543f631c85750bbe173a87dc23b045e33fa86dc1b103c512f631d90da895f12f425785cea1f31bec3a850f78dfa0a3287ac6f70e9943ce1f690f18fda1fac33e50c9a19207ac269c1bb0051133626985b7099943be23485910d3e1222876c1f30d46083251ac0f114691bde37c86f70c3543ae26e861b0dee148a51aca2d01ea28d2874c1b3036a00a2873c5e90349439647b86cd92722382365c6cd0cb61b2a871c93911ed438626b84f2a1bf137c29148d783e607d413748098c7a173c404861a9083210446b45a98b5e16a440050dd8c72154486dc48d0a41436624686390aa2147286bc7e91039435666d839519c1434e3f487b506c94346684823f1a551d5637d82908ea71d543358752a19f1f5c22350cd90020f9e43a88ff1291069e144828d036e1bf437f861a833f069c2dd819e87cb0f9c30c83e4a1971aa43768738a19306240dc81eaa18f1a4c36d50c5837a0792861c0a3099d430631885d30c3e191a85fc1b103c942f685e83bd076e2e3285eca6d0766297a85dc17f03ad42e6318854d0bb6192a321c6210c62150c2ed8642817702ec05f861aa16f19dc33190b580960832859c16306c542c60f681fe9b2b3654019802f198536566ca802d19f9) (ReplayFast.packedGroup 6 0x192a91cc4d709fd48460268484a3c31cb427f51df8fbe485a8e6c695090146ce24684c8a34700fc0218594a31b06448b8c05f0b9d454e3158650a293062c01451438a561c1c87dc4f109fe233c46350eb8c664a7a864c18f2399349631191e090db18c443649ef8c7e43220d3c1f7034d250e2ed92109273187c8ef49338c7643aa498c04721d924b62a9923886330c644f749298c76490a0ffc68f03fd24860fb9170923f07dc8d9491983ee4632488c1ef2345243e11c90fa920b00848a448ff84823492479c1f1228522de0f8915283b318dc0ec421383de084a325c6310c95085e0f78216842b07bc10a427d83e209f213cc1f104f109fe0f8827e84f707c413d428183e20a0223ac46708e911de233847688f3119c23c45878ade161a280c6330a0116162b785848b0315bc2c045898ade1622324c6310c91200631a880083bb18dc0ee41d58c6e07520edc63703b5200e31a88028fff18d43ff48078c6a201a283c6330a0d1416319850489ff18cc27f45038c66140a453c8b7114d23ae47f88ea8b6323fc2d8486391fe218a41bc92d106d211e4968846917724cc45d487b926621ea478c9331221232e49488ca90c324a4430483d927220f2464c9391191225e49c889691d3250c47448a192862282456c8ad124123be456890e918322b446048dd91e6237242cc8f310b1212647988489157247c4554835926220d2476c9311231215e49888568cbf241432f45fb91e217ea475c8ef0bf523a647585fa907b23b42fd45b191d216c2005c83d001520de41b800aa4eb1f8c0d79274a57b1aac10cc1ef04314aee34987bea57305fc0ebc63703ad4ade2ed86458c62191295ac3d9051619cc144801f06c94ace0d892b183060792402c63510094a2e2f4928aa44307e491051cb8aea472a8b4c03922d146b60f891aca33707dc8cd515d83ea45728e3c1f7238d1b9631f86e4a1b718fc86d510583ee4412890c1f922414abe35c90f8a1ef07dc87b50d78c7a435a86fc63b21bd434e0fc90d28eab07dc3aa448188d21202243c469090d1ede2bc87b682cf15ec0b3420983e60822114c1f5045108ae0fa822a851307dc14446578c72195a32ac6390ca9194e31c86528ca318e4328422783ea089a112c1f50449088e0fa82228b3315d42cc45958aea1652270c46d09c1120e2348482890b11a4242451d8c76147232cc6390cb1125e2358496852307dc148428b83ee0a2a147c1f7051d0a360fb828c8a3f18ec28f451b8c76146a290c63b0a41148e31d8522904318f441048198c7a206240ec63d10390d960fc836486cf07e41b3436383f20d8a1afc1f906bd0d860fc8360a16707e485941e98c7e07a20f1c63f03c5431631f90c483cb18fc0f241e78c7e079a40dc63d1035207e31e881ea4e710e4939522f8fa248ba8d5c1f5235544c615f9130a55b038c06e92ab805247c40c081a0a4ab18b431c9254a55318b431c85e50aba194a953c169039107ae31f81eaa17f18fc85f52a5891e173a951c63f0dca037409e80290312436a950c5410e0e426a94fc1d50bee140294ec01902ed47be31e843f23dd4a6e33686dca53318bc071817503914a5e31781cb039a05d40b7929581ba00a2949c63b091a173a948c8a310dd482e31f920aa2d71c4445ed16b1179233647f88cc91cf239c49e48c3918623228f1d1e309490426082810900514a3e0c192528c8f18c4323528d8c2e1c02942c63702f6075a497c52f2509231649788c4a517060c04f81a09283250c31a894110014a263f1863508361f3c40051d5a3aa16842cf90cca37f18fc21f91bea50f033427b45838ade160a942c48b095120ee00588f3107547d631b91f4a23307dc88c50bb8c6e109c85d51c18c7a4702941c2551a0948e6246923891cf23fc47352818276219645b8864919f250c467527f8d5e1d324f7c327064a27ba89fc1f7227d49f69018922924f24a449350d19f360954868527b88262a5293cc553097922664948898a44f18dc18980f1244e115a93bd1e9116149d621090cd8c6a4332939c63f031e06f40f552718b9617241d652578c62188c3ef925687570fdc78543a9875217341d550cda19a075a937c173030e178c0d1526d8c0618141f451f78c7e47da8e0c43b238149ae2898118a4d318e44149254a4cf024c0438028a4cb18fc0d881e30dca04140a291f1034144a62ba9128914724e445152638ade11c42c05261807a03aa90ac62d036218fc0c185e721b6073490a81caa3fb18bc8fe525f8fa21f5433e51278aea449a92ec5f923f1496e31c855d0bca194245ac8b7116949664a388d59252235292bc801240a191a92ac5630cad494e31f843d2189485e31a8429242d49461c38198a49f10b422d524d8362483a925c5790c35492603b8ce8a48f02ec0145245807e021c87491f101ba0732921c55b0a4149063ef91f8a43b01dc0cc48fd8c7e23f28e6c63f0866473402c81e8a39b18fc219920f239a06e401445c58b8a173447ec42f218921b645788b3128623fc43688fd243a075a8fad1f502f624040eb8877916e21da91fcf09070a3a927b3c38b1ecd48f647c886b925e21aa91dc62d0b2d48e63a3851aa46f18f421b881b0c320792908c631035e191447a894302f6107490852358c7a10dc85f5213a42621b2919c5130ea148c63f387e50cf948be2bc87e50f6d)) (q (ReplayFast.packedGroup 6 0x5f60be941ea5cb063497251e18a7a135c24591e0a6771ccc7085237904e4cec32a85b90b7648da99dc6050c0610dc99d9465886e206aa31c4d71079518638387e10ff1517e0d984e10c354f8e9f181dca8bb06cc0e5545b836e072a9cdc62508e24e6aa2cce7506e239b2a2bc0e705b923ae475893ca8ab049c70948d38916234a8f2d1e50b09514e08e8559022551463f38820a89f0a24a1e544d90fa2142a25c5d70c4e1eec998944991c624ec90654478e1e1fe2a22c2d3220a0b72a21c6d90ac21332a1ed43d288a510c7da82b51b51511614a82ab055236aaa21c29d053e36d2a1ed43d1ea636441518f42a87b50f46c782af1e89510614a82ad05523f32a1fc29d05423ff2a1ec299052e364aa1dc15f03254a76006929ca873012ca1bc6a1227550d6007801f02ed50ce0268488a8631f3c52f48d380ee234aa17c17f02fa28e2261c6250b0912ce26184b30b9d50b630f858494e7174c2eb85d514e5507654185db1829506e46484f6a81f0a741548fc09ecf503ca0d8f672071506e1ba83791eed503e7ca940f20e5505ea0b941c928325043225417a82e0dd4a0d542b8d3a0b4489d541d9e12507477c542988e2160a473c8e7239d23864709240a84f1ebc859542587d243dc1f25423801e0a32a10c07719e1507e0bd8ab0a83b0dc4759541b87163a8aa0bd4171de150662ab8656a82f0de47525415859244faa09c5f10bde4332a08c6270c523002a07c371207d50369888b7aa8170a1433e5409808a05daa03c5e50ca9501624f8f1ca807223444e54019aca33240968e00a7ff12342a984d0a7fb153432453fb8146061c87353f988fa05d48e553f78b6e19429edd3db09914fd641f87109283250447a53f38d6a08aa9f8c00f014d4bc62ea92f08017230400553ef818600a29f6c091005124860618920a7d710b422e53e98d1a20ea9f3c31702714f9638384f6a7c74c8c28253e18fc6107c40053df817a0a329eed0bb11e94f6e0218488a7b311b430d53d7a76e2ca29eac429277d4f4e30f8644a7a316dc28d53cf87ce20129e6c317279703c409c53c98f7648329e3d1fb239d4f1620f9320a7871f7c3e78801084a2a529e0c423277f03c40ed53bda46220629ddc6ff01920a329dcc41d03b14ede0d784210fc647529dac69d2767011c89d53b18dde19f2906c7e12419197e32f88bf08e94ebe3f483e8a75b449423a534f81e64d3c28153ab81e604d29d4c0f303a94d260d79348a74f082400682268e97230444047498e961d2433e53a58d3612120ddc1bb021e078a9d1c4970b9d4e86238908aa5a305fc968539f8b0a4bc447185f512761fca9cec0f326014e6e2c092ef09f14e664668948a72f1f844745355a6aa0752863c693218e24fe33687be914f0f54453893ea72b488c32353938f5a1efa9c8d1a325af05cc2f192d6a71f1fa4410538d8b9213429c5c18703494e26246851aa70f02340c281a0a70b17d427b5383927a4e069118648a6ff135c474537d8d4a4dee0248482a6f317340d1537781e607629bac48b24714bae30f85d30a7611c49755373821600a2997c61f0ba64cba9b8d2130c894dbe04e819ea6db060c90586e523e14dae04e81a4a6d30d643db53678f9e4b8a9b2c6d90ac20d1c2668273009a4d8e3518488a6c3060c86d535f830e068a9aecf1f1d7a08d4755535b8b9a06929acc8d511f54d5e0c181a4a6ab16b42805353835e4ae29a8c18525554d3e2fb81d4a69b1f7c39687ff0b561412932c18324c94cbe0b4932ea697017413541e5887e0792255c4710c4a12ac2c1534988424a129a3c04909094d163da90b2a54f239c3f94635819a4a9a2d8c63502fa1f3c2d889490ffd4d0e27f92590ffd234e0bd80f3033221ac46953418222436a99fc0b901d54cf631681cca67717340f253038aa64c0a99cc5e50ca54cd624580f3266a234a99bc18f21b54cd646284a8a57f05ac95f9330a66701340e453318c4e05ac997c7bb0b094cb63eb843f10414b460d792d0a65701640535329887a4c9e3f4881aa64b15f423892ff21154c8e46a8872815f018405753218e5e200a98fc7df0ffd4c762fa87fea4bb02ec07550bb8236480c92e90baa2a7177c8a9531b8cfa4c6626e87410a354c5e374867f0d8e1c444788908a62b4bfc842531387c6186a988c0f10852076c987c3e710014c360de81eaa61700fc05353098cda1ef2875c0c32231234e43888d321d54bee21392fb23f14c1e2d684a6a60b00f40758017014d145e37b851709c14c0e246851ca603122c28052ff8086120a97ec62d220145260c89148a5f7252497cc87503b543968728580a5ef23d408d81d4a5eb481432352f3a4b213fa978c4710b0613c4977c8cb11c94b9e372814101ba038c97352ed8a0a496440152eb8b061b3447b8644a3c7189423891e30b051dbe27f876f1083210449548c381c60742252c4a5118613c2974c62d22594b9e86d92e5831200a2971c7df10014b860f181bd08854b7e3838770a5bb176c32552db8b76436a96cc1631de94b5e31792d58b2a165c3e3c69f09091f063e386650f814b4e3168652a5a31f8c20c90cca59f135c28052cd8bee1402965c68521614b2632290e50b094b1e0c48166a58b1ae411552c38dee1d4241dc83b0cbd4b0634a8484a57f21a40cc514b8436452a876c04f21d94a7e08d924391ea) (q (ReplayFast.packedGroup 6 0x14a429d89ae935b26d429789aca9f3178ca7c55b788d211ac04f85e9099556d62b080a49f3734246958f5904663e6aad9c2632b2d56c60c385ceab5f0b0c38d4f639ec60dac1b48f729ec73d8c1be9034923302f448c55ad820e137c28e52df8ab2195a953c627254e16128d9c54525bd16562a991b2890f18ac2ca43d38b22121a1e8c3d30bf20f423fac7f50bde1feaad5c62d20fd56a62f785f923e9569e4a58802ab4b003400b80eaab4701249d3c69b091132e6006800f023931ee35a82570d2e4e9a61fcbdf0e662f3261ac2890516003cacd4c3198f630d461882b7187d329665c8ca5056e3212636cc5f18da0adc62955a183f207dc1f65415817a505247fc1ef11fd567ea4586c4ab3b07dc14786750051538602394e0ab37198c1045599817a0a22acbc6972b2b011c10455938d6a0892ac8d1930425563e0d79284993b1a5c1328041041131ee63d82b9056a3272ac6c8ed120d2ade20a840b156d562e43f884900f9562603f8c7f909221fa63dcc7b057631faac3c6b52375561626b87df2a1146ee3c491baab071bac13e55818d720892abfc06304452e8e2148ba2aafb2d7407989f2aaf71ba43885579807e02a2abbc05d044d55d602e8222aae70174aa5c6b5044d2a46548954aaae304840684a918c7618fc07a80f115214b463e792d0aadf12642b2556d90fe214c068556b8fbe4752aa9c0552aa555a63318290aacf097402e95658d72089a10cc0550431558e08f8118aac318ec31e8752aabf1bb413e555d8ec6556e35486c6aab3015c1809552aaaf01740145555867e20aaaa9c6ad042d55463558216aa9f1e0c3a9554d81861d529e9c5d327a5552e31d863f151a03cc57255498d8e551e4778888aa8b016408a552b816e0b8ca95832caa871d643a955418d7245728ccd19904f954fe0618063023941fe2f38654a0570dfc1c18f749faf3f5c8038fbf05f640aa7f6c41f08522a627ebcfed20fe0b947eb4fed85c20bbc7f6553d833650eaa9dc03508ea44940695539805e42c2a9bc69d058e1c7aa9ac6f50586466aa99c68b2a62446e88d8710a91b1aa4342948d2a6148ce37786b90ef248caa98c033216154be25d9138aa5b1bb417283312a57500c13e552980ae1aac17483311136085a32dc65b0cba1c42a93c8c11095549607381c6a53f03cc29b929f03b1548e3998802aa43122c2978500aa3f179c0d14f518b9a206440d86b9074a08aa1cec38306da3d420b2c165073a0d8a5f0c5410a6a151c5f0551d8dde1c5aa8dc51b0a4605142b6551980b6066ca78551788e214f484055158e8a124c28d53ab8a5a4eaa9cdc5d52735544e2ec852f0c8954462ec864aa78b1f8c9e2550f80c652e2a86c59d0b5a191490981d6aa17063c21981e8aa1314d439695070ffe167c2d5864526b213faa83c9471292235491184ff0b3a19122cbc1730c5e178c2ca85970d3e4a640e480dd090a027c9a881a0aa0b36d47a982b91ff9540e1458291017a0b72a80c0430d2a130424254ff8dea1a74163871aa9fb3cc477587691e5553ee54283b7173153e60b985949e7b126436d4d099a12091c11d825319e9342679e824d046a3422a7bd4f729f2400a79ecf3d19f153e67af82b51b8553dea7b8f770556374aa7bc2a9055e367aa7ad4f51f963dbc14a8ffaa9eb53d414b82a91e9153d67ac829d1f7553ce3a385670f4953c601f80aaa9df058c1b354ed9b160ad475a54d9a9da53646d582a11b25536615394d8a9db373c7b8829f1f9953aea7582a3056a3d2aa75cdb1053a366aa74c2a720b9539e09f814d0a39539611a823b1ea5538e3ba91baa9c31a7410452c98ba64b22a6fc865120153766ba829d1ae1536e7b68dcb05563fe2a6cc2b91e893d7602382049e9b3d347c8829b1eb9535e1e78edaa9ab1bec1454f3d84823cf2a69c261040951eea3d8ab0a9a32ebc1aa8b98a99f1a7485a54cda99a3d941c38e80a99b0e141c18e8ca9971a7410354c98c56177c32a53ff8db24ffaa63c6210c89531631085410c89530e088810f005153060938e148017002c23b54bf83ea07cc13654bd8096013c2ca54bb8cc61d42a5cc22b0faa1ae441054b78c5e164a9eed3dd0c8d506ea0d88f6a96b17849ff54b38c5e516aa58c1b703994e6626b872d09ee4e643ff54af8f5e52b634c87bea9571efc34f8594a953180c30283eaa94f471411554a58b96063428e94a389be00a2a50c6f309c1527e2f084d09d870ba47614461904a10dc230549d808a01242ca48c38c5e05d446152f38e66122c26b92f3100d526e0d881cc821351cc084534587d64d141f25297a1d24a5a084c10909a751cc0f481e7031a134aa4cd25f103d525e0da81b328570254044802883a3011ca1541c7838e18140e847f78fc21fdaa4ac0b9022d4f962a293e4a9271fcc0679384a923176c32352a3821a055c0ac80e32545523e0508158a91b1b1ca45c8ef11015226115826ca90f3b7476f83cb1d9152160de81e6a90716ec2e584cea9031254085851ca8ff19cc3e154438142510aa2cd47f28b20ddc1b98ea4a8ff39cc77883891d4551f63e79256a3e70fdc8f949398f7624e294ac0e3252951ee1aa8ab8a8f31d2c23a54778ac2056a963c1b9258d51d60c488fca8e7062485f54718362072aa37c6c728db01fca35c849121951a6289856aa8cf14a4a0fc4d70a05) (ReplayFast.packedGroup 6 0x59be7e98fc105523d3ab36c62f0c3559ae1a4845aacd318ec246917ea95718bca559126accf10c486b534ba69609cab32c41d2b1d598e871920cacc32094218833f08b9578e21a95e2acb71f84b2d565f8e2619f2897c5b9225d4d2e9a580a6a9e753cc3cf565d904a10c422f565b87f2511ab2cc431264d595e38780cf09ed4efe0bd93beacab4db4945415f8362057c85f5653821a436a0afc1e70172057ab28c7df128159263eb8435030e071c0cf81a30bd25922b27c69b286559360b981c729f218bc2f195f12ba247f4024869f25ae1efcafa867b21d1592e2389084ac9300f422d83b10292097402e80a8a50324042a1928093331c3c4cc50e58a7611c48728644ac8f57d487456458d421efab21c51f0a4612342b656418c7a1fa488383eaac7f01741155493a3d22324314870f292558f69c987bf06b20fa2b1dd1390b31283629d8a0cac73178caf856378922580ab1ac3f504ee0f5a045c08b09a158ce1a1924eac6317e40ec562f82e64b5c8d181a0ac5b06dc07381cca4eb05ec93a5227835e0fcc91348418e6258a44208770ac5715143989629108246cab14c731283d49de93b8456ac4f00340078112a3d717942a891eaac4b0c6418f8adcac47135c07981d52c434c8c280561f864e0c8456e53859246249490188c9100217be2f79384ac3b05bc0ba8028a7db17942a8848d0992134402193ecac372334495561983ee4ba405e8028ac2f1b4436b9230a813072ca0481cc9c5f3924711829d1c5d58560da80e10399584e23585770b9d517e00f857b28bd58463858770ac1f19a433886db297d037e06f80e500514d462dd9350ac1b12542b24f4d9e9a583415682951fd1583681382a11f7d582e2d985c103454de62dc9378ac13061403556078c0618640e45605836a137c06555c383f207d41d7499b813e266cae1560389a2132c34a8488ac0318bc2f195f2abff016401e80a8abfb17a4a7c81730976068250dc5450a8214ac50d40858ade189441e40838106000404255fb8e5a57e64029259283d4e5e0d79396abef061c9b555f5830a023c0d055f3a9f205ccaf8869f0392527424255f182e6449aa3fc66328fd57be3eb87d106c557b62f285510ca557ae2db8652a91f1584a4755e98ab2194c2db85bb0a3a50a630b81e2831b1894a14415f831a057c0145533857254caa94c23b2a5151863149460a57f175c95f45178c02145a97dc17f25f512ae2ea84aaa3c717548f14d258f763492913c411244d56be37a95ae910f1a4c44352c98c3e4b22a9bc6f52a6d40ae1c3902aa87f0a54a1f53c182fe4f0296fc62d25bd0f4e34f83d2a9c71abca714f5180ce3d42a9ec05b2a79534e02094d2a663030c14441e5831e0792496c5d7266107fe31e892c83db07b40ff518f83ee463aaf3c2c3123d1ece3d986730cda1d443da8820abcb060c47e44878bbe121aae0c1872a3d47563ef841523a922961ea88a5114621d44a295c0a947148428f84952945578e412845cabc31f543e89231243220728bfc57522fd577e297848b09fd145e0628516a1f7135c87d514389ae18a48a155cf837a078a9f3c07727cd56ee23486790cce18bcae7552189ae5482a8bc33d289153361f99460a44b113c912545788a6410aa24c0e705b126667f09017052e41724c1d4490702260a4c2c33d28ad260e83583851ee11fee1b7906a83fb07f43fd834308c51fee0fe95bb08d253e433c86670f8a19d40138023133653341a4828d0ff60d8c4c281b707da180c0e68149029a570c4c147fb83fa117cadd846929f219e433387c5030e10b44cc87fb0b72068aa66c46303fb199c00a846d08d6008c337801d03fa0cf4073845b038e1fec92781b7085e10c40e6822b0c5a20aca66916505ba1ddc3c7851b023a055aa66c09d1f2309c43ca815a83fb199c00a866f003a44ec0fe809d26de0d0c13487fb249e08aa0fec667002a44ec33a871f08d253e433c87c5131a26fc4dc896f03fa1eec3878f90a8933e441be906a933719bc33386e11e821b724ccc679004e0d943fd866f003a4dbc4c28227075d26163338015227619e401383650ff6267c4cb83552999260e33a86670e3e11a44df89b91366271c4bf95168ff7260c0b4846929f21004a24899b130a189c3dd858511c624ec3fd870f133151260b4846929f226fc31387e1130a47963dd91e4930b174c2ea89c313664aa4aea4983931a260c33a80230522005433395df067a039c1699165013a056c3c78716930756ecad5816908d253e44c1897b130a187c2e987bb28921612aefc67500460cf4073829105b1577631487f30bea13dc4dbc0cd038d25fe4bf87070e1e26224bfc9b70e1225faaedc1b708624ebaaecd1e90fe54e662959398a9f318bca7c55d78bbe18ac2c955c788da19d4235866f0ab2571aaeac46908d619bc33385e50abe132426580a10db9574e238870f1bad574623486790cce178cae7c7bf0b2557363f7861aab9717544df55c98f764a9a848d08f202a1d7c84855c78e9e146aae2c74f0a453e6e13082089e831584adb490f9a123e6c4878f41048a343aae1c46908d617a42675483a906439aae0c1af2b7f108440095bd8b5e075aaddc33d08c556e61a28462ab6307eca6c82b729d50f761ee861aa6ef540c16a50c38bd211a423586d9218526d63eb95b0935f10849bb49ad935a)))) (q (q (ReplayFast.packedGroup 6 0x1602b0fc4092c3d5e461f89790afd31724035534fafd24d3a8e5d1cb26955c7eb8f847b23954d3e29b934eafd703ccbf5561186465842bf5d34f2fd316b428257e781e24f9a9dcc1af27715f9631d9515249719f4878924aafc717c4322535581e64d529dcc0f127715f862498928afbf1b3c26657dd8c3e5242bedc35702cd491e2e08185248d5f663998b62afaf124c2e757d587ce0772b45c6212d154d6e2dc935aabc3578440d57d3836e5682be8c2a11d995f3e75a822f1d8d0f4e02683d2af9b086c035486d90da115abe5c5b70a395f2677784551e155f1e3ca8f0aaf8b22b444457c388aa3b729cad39511655f06025820491e323c448d57bf99e63ad41198ec6af7b05440ad855502395eee0bf840f03b55ee60a8815b01da1494280561f881e587abdbc2392aa5113e22784531dbd523e1a3948eaf6b3c9c4098f0ca44b489477e57b383f207dc1f257b1809659e2bd7c5e70ac64b4abd6c69b0d32164abd0c8d910ee0752298c531091603f4bd057aba336055abd4c41923e95e9e04e834702b55e9631391e4af47185c0e657a1883a1cc49f157338c4e5cca8d3c065234d47d631191f4af3f1e5c419579dacd620ac22f408ba316022a9f9c09d067206941398269030a4fcabcdc60121b1566e02380bd058a566c1465799a2561c42bcbc3130271589633380288277152409d561f88222d3aaeec8c923d2577218cc3192c4a587c4f1579585060fb24d7c1af135d5e4e1ff9791863e115abc7c0bb09c15e369138a50af1702840ad578980c6044ab9bc4f12e6e1fcab9fd73f0e8e155c30086030a36172440c53758a4e4dd2bc3d29d26154f2e18993caaf0b157c390571fa7f25c7cb0e57838c46191abbcd1c12ef220ca287c50f0b9d17be38780cf0bde511a94fc1af08124a7a967c529259d5e063bb938eaecb1d1cbbb4b7daeca186a5bacb7d0e8e2dd2bbfcdc31a62048471c53ff81464ffa952c7d925495d9e07984d72ecd5df6162967eaef70c4c1928ae8a4bb0a4c92e5779905e1e0cbbbc7d708764e3abbac69b0901165e2f4817327f257d4a7c84690b2d5dce1a09476aee312342aa9602ac8f462c2674597a1d2165aa23c62907fe511aaf8c62924355746a7c862f0bc605ccaf895d10d3e1efc33d93f92c8e165a529c0f101e6294abacc4d701e65d62bb7c4d510795db641c8850aed7038c0e357698bca1544328528785aa0b4c3819286ae9f44e4ba78484aecf076c9919758aecb1fa4b2083eb2ec71bfc27057618a5a4382bafc313026d5d7607984d70c5218dc0d784090fc207642d1886f0b4e20f2badc5570e415d662968500a73b14fc26b939caeaf1c741a887071dd15d56316962ca477177c91d57538b5648e2ba8c5e5091a1544265518b88d6462aba7c69b05a921062a2831710815d362ef949d0f8d5d2e1a88ee8ae93208c8e053db8aa212342f293db23d55d1e34d869109915d164278844ae8703848a457418a8a033c38584f6ae7f208ca0c45a38c6e168ab9ec7d71031168e26b80f30a5a588c0ea85a32e7720f44375739883a2d9ab9bc46f0f72575ab9ac5590e415cce0b591e4ae630a547bb572f90464952883d107034d596e314965a910723fc02a8882ae535ca4014572d81ce471aa24c34128915cae29580fd2c515ca68a4821b0112042c24a806aae4f14ac07e81dd264658a2b92c7552db206d430d572389ae233c47485a324715c86334867b0f7d24fe330893eae3f4524b6b48a7914e4832b8ec6670cf21efab8dc6772e331c5c16a56bd8cc25af2b50d6a11f115c5e33786790fb6584aae6c6790cea11b4ae657158cce19bc36d571388da137c8f855c58cde11ac33a846d2b895c46334867103ea07cc36d826aae1f0034075570d8a461e0c28e570b81725c12b84c18707615c1e16594d2ae0b0164089570387620ea43e98364a8ef027ca3b570182e653e40cf80a300864b5ab7fc33708c55bf608c8e00a6c7013c9b156fb89064decb7cc04d038d5bde3bc8818adeb01dc67956f3815a33cab78c04b22c95bbe24a8028addb131c37156eb83660d9ab74c0b902255b9e33186650fdd5b960b18364adc750e4b70d1392bad5b7e111822500ce47123e3c5df24761f1c24356dd8976468c24256db8386186ab6cc0c905215b5e248917ea36319948d856d585523e4ab69c089043609a227cc1f303ee0b4a110c1f906ae088227ac4f50bda13e2b68c1d1039d5b3e2dc85bb075d5b36231845b086220aa960c4b925815b2e869861aad9306dc3f483eaad8f143430d56c58d361bcc38b56c3aa2e585414856c18dea1c5ab5fc6910db65af63358716ad771bd414856b9809605dab5bccf32983530477756b590520cfc23156b38fe2428ab58c3f71e115abe3d687eead5b198c33987bead5703cc28056a98ce60a42b53d68d29595a9602c80a4ad4739ec0cb8cecad43090c80f569f859a1c72b4ec26b2c7e09cab4dd4a928b55a66160967ead2f1a7cb4ac04909114ea60bd93a8ad271f5c40f5691859e1c72b47c7af2c895a3633286730e2d4e5e31b9396ad17135c29487332a0e2012b44c49109a15a1e2f093fead0b14a4a63536581424d92b41c69d22755a064128462acff02f40755373820e4dcab3ec28307d559ee3309164acf31a848b256778f1e055ab3ac62f2c7744a4b1d56738d321ef2b38c34908c5) (ReplayFast.packedGroup 6 0x1c82ae4c1730bc6474aa6bc17329653c4e29595fa9df73c4ca6b8efaa8c7350424f9058a7e7008c00a80ea8043008400980eaa5571a7c9a3499b89ba148a36ec019003e045a2cdc7630ed242aa0bcc09f21ce0604c48818502f2266c06f85e9255505e604f819f21ce061c2e5817930b6166cae8833d0bd24d949f982012ee2580c2af845b2d9a100c56b8c0f180a2dfc60d9863175d166e07386dd013e0cf4ae8819f26ca439cc2d85e93122056c2aa819f02d257dc320833d2d9a166c55c8ad9159a2b543f085d30e0e57222cdc18502f2188c19e86412d9a056c292815101da067c0b481fd02e2591c22d870308065dcca318bab0b362e52a31d4630b3606bc5c9972716a5518e5d68ba916ae174c3dd97270bf24a9a36ed891013e17a44cd86dd0302061406f92ab867a0544a928171312a4aaa475c4d70ade23aa2cdc7e10c6206bcc41886f023623d432293d30b363004a318c0aaee7305c5d88c11180e2b642b793d309ae4e5c47a46dd813e17a40d0817113366244ae8809f067a17a436e9773274e133c24880e725560544c4ac0c330495dcec489772b1270fdcc0f5773813e17a40d0833d01ce2614a8b816d02a26234061918aac8f0cf407395172556030c0a846dd8dba1a5c34889848dbb027c2f481a12ba250cc8b286dd091e133c36796bd13091b7604f833d0bd20684ae894333122039c0b6977302a2609436e80c32c8d624619e81f303ee039c169588f83e607d41344c7f98fe07b2c46d15522ca1a5c2675863835e5c9aa0dc4d70a521c1ca0d8648a9bf537c09b585fb0be618aa93c683093e020ca93847484f309e4c45d141042962260118021002e4a5a8b3d16705b20812c43c93d24464f4ac42c183246958960f9962522c918d6238818d0c6a13cac41c1af02fe10640ee588180a600b4090807eb0ff19fc35584a10ece1b1a442c68311fe11d445d8884b0fb3a9414a8eccb0f75114025916722ca0b64331982181860a42a82d50530412df63f4863d16f912a62d085ad095161e603c853f19d141ae31694708b8f067c0d281710b82171c0c2906ab0ef18fc0d893d8aed705c4bb54503919e480c2815875882a1f7c40183e7250961ce41394c8b0e306c4a4d933f03c55d4e90188cf0e665d4c3ff586f8a36147c24a8112b0db446400b8226b0d701041055869848e54c2c33c05705d2085ac32c05d04b202aac31cea104a23ab2c30c1b103cd5416c30950505520aac6e75505b0c236f415a9504b0c30adc15c82ad1b696086c3098211b220aeca82582185626082c30cf5b1b360abc7b8585f8486092c77353a3a38a4e8ac2ec6fd0515616e0c190e6b0b318842a18648a6ff18cc310937e9d373a6c1c18f94a7cf152c9f353718a864dc49e05857836210bca3a945b2812526c0ba815e8a0b1f5c41045038a0a140c2d5931cabd30434af486010c0a1474c19c5cb03c517b629b97a111ea60cc2f6585583b607642d685af0bee17e42839259100d0bee3f4881884f71bb417d827ab0a706dc8cf5851805a19fc277984f893e11d2c26c0b704f1612e1ec8754b0930b1cb4158478c5a49a2c22c72d1e61610e3dd91dba3ca167c8ed58418dea466ac13c82708bd601e0d7840903b15fae20a97eaa5931eec96457eba406046cc1357e383b607642d097e2af43233c08d97ea8bdb192432585ed2f415fb63118648ab7b14dcc0388f52b795b6600d8021022558a629596288a2f185c28b542d8ba650b2affc5d32fd94da63e99368831b17540c655f5827a57fa8c3c5e92be9221e3be88868dff1bfcb6c518587360f648c2918705214c9624c9324a3ab188c8ea52f38a4e4bca94bc8c3252d52960c494a4a4035ecc90054cd8c525332b31c6232cc65e0ac1fc7af0f8958c62149630b07b188c47b983ba3d2605a5bcc0f316f156fe0d7920302361f8cadf582397661f7cc118b56b0731eec5d6583781e603c45bb56ab8d72470ab18c11b2c62608aadec0f30a6e56f432585f10bda16740ec93232d5560d60619788af431684bd0563181e258c2c19c5f10c915e8607997a10a054d3e07985372b7a192420188f51042046c4678723269d60c607e89fab05f103c2088b52b05b0ff422b582ba1766072a09c5a10b3e504ac14c537300d609e0ec81db0bf216a249cc169127156f629b8649300e23d2402c11b2406200c40285f92b79609616c916705a5608e901811b085216a49ea58218566364ac0fc6230ba64792c0ec8f50c91606e9e092130c915ae60b196b8b0331a5c85a523da47a0662c0bc7f307021fe2110c359044160563ef87f8b027279403b8b06b02315ec2bc8362a5f3548c4a480fd25f1603e3ef8802b01b219c435811b11f26032280d3590a0121d69118875301b52442f89284884f176c0bd84270f9e4f74ad485f121994e069c08948b01710a4a915809803a008c23581130a39601e467811b01e64b360ed81d90b5a4b32c02c17b03b5600e9e08b82b003176cbc157538a525d4abffc5b30b6a441abafc0f12ebd5ff636a97fcaefb011cbbe4d49824235225c2c41d170938ce208831301e238cabfec6cf0cf95fe638784f687e30fc4bfc53d98aee4f62bfdc2a31f815fe61848456afef188c3fc506ba1d2186a7e8d06b1fa20a6c80056f78f1e5bdabfac74710655fce0db81ceafe31f8431197832fdf438c3fc57ed8c3e)) (q (ReplayFast.packedGroup 6 0x262c07382d68337060403e819b06560c544a7418180fa06040cd8315065627ea0cdc07d2b56208c51383131701060604d807d2b56209c41185e70c5a626c97e85590302066cafb809d063a039cb16844106420c6c2ba81732c724b5ca5e9607079e431c136432195b205440768c07176230445fa8b9b3106135c24593232f710c76593831516950c6e114831515522d4c5ab941116f606bc18cc7bb3139066e0cd8315064e2bb20cdcb81061e2c7a0c0c63d03624acc932880d27b1026e03e8321061256ac4118b8081330c6459c809915fa0c8c4ed409986360c74502407d80fa18f404c9125318606040cd809b073a02fc270867723e10e7603e8181038618f404c91252b56209c31698cb073a631204dc5e7011a026a0cdc5e70136066c046c185011a06920cdc63d0bce01f404c9125313615642a88181318656ac41398c51046026c316819b2c1e5c4c2e3839d901a113a0cdc63d317a5c4422791f11026203405c85230b7a02ea0c0c5e7034618f403e8099224a56ac41398c50306061c1ce81830b82179c04d93870c7a01f404c9125318656ac4118b510c5a626c05d818101d2038c38e910d0336514c700419b9dd22ab4078870716e506060c085e7270e18b4b0c92470cd207cc33b97110b8218b405d92fd2e3203aa04cc62d3136179ca7c95bb02e658e4a4e94ab255619ec3d692e92bf901f604d807d318e1f04bc7809b00fa631c3e08eed313656ac41181c700fa026c04e98bd02da028cb888099011a43a40cd85e70c5a5b2c62c863d0c36202440690d324e15b2e31e98c930225b2ac65cc590c3563261b78edcb18f028c644407d80fa05cc0e3407d813656ac41385e700fa57dc8928dc13189587e3dd8c009b831eec697c3b3172d01f604d87c1045a56ac41181952c3e3804551910d1b8234bc059802d00a601f4422884f01a2034c149871d144e1c2c813561f8f823bb404d85e72b56209cc6288232c3e626c2b498c718b214444da850d2c1e4d5c31685c7073b20343f4839cb18f1f04bc7d8c31dd95bf61d989fcac3f4bf4c4d855126ae5bf43e08aa3221a3bb29abc5e726ad44963e08eec955b1eec56a4aa39aee048466f439d9dc208a6b0f8229155a101c5514229880a103455241e58c7a202c05d98bf0c35026e04d95ab104e067c0b981e481b3449406c40c5893e54ea04dc0c502d248242f380c5313608a404d808f096a184c0da81b7036658944da835f073926d631e89b4a72306148b840c5818a08a61148c898c5a179c9c84229ab56209c0f2c7c11dda63141dd87bb16350316c4d95ab104e179c25a84bb29f21f040628eed0c2618f4c628e71033608a2062c5e73136023c25a80c52b5607949044393af1e186a0f2c16d03360792114c44f1022173a0f2c63d18b2173c3ea88110fae203caf782291dc20ddc76e839316a50316c4d95ab0bce18b402c8145318e12d425d855129f203043e096470392066c0f28115018a316440441e5833618f494781e5217e488440885cf19120dbc64558c780b255e473840c1818206c408a4f43854e3d0ac62c7bb17a5125e25a805f092d4ba63168185248e4ba2c61c7bb137d2d463dd8c16969f2d54553841916a10f3e31e94b9270e5b7a1ccc3cf05e60e645a758c1b182436c22058c1830e060c22052478302491ac5fc6f70a161382c5ec0a3011a5c44b898568b1771e6c1a858b98e5e1ccc5a156c783be5b1aa20c6cd12591ac68e0985d29aa2062257c6b1095e1b8aa1fd8b9288250fc7da58b99ea63dc414d8f44ad673ddc1188faca14f5acc853513584c644d2c5bc163216610b41b2567d805245e4b3e58b58e824e229f1c48b0a6603cc9f158b38c1e4a4a8c9c02f0432464c85855318d160ae4a9858b18306573ac57c72d0a721f7c8d989230fff233c90192390b561ffac56c62d2936072c0afc04502bd62ae2ed9256b15310bc22f58a78a821922c52d1d928c1628e2ec853b2cb6531e87194c6914b1f8c0d78421114958d63f09634a6431f7c99055078e66135ca839522a72b4e5422b58a180d2089ac4fc5790b9d229e3f088a6b13b1f841aa83f7114d626e2f392d2b13310e495954eb831e42fa970c185011e439a912d06d1eee0a847e951758a52531c9bf88f4a2975ecc3f487d707d6452c8bc465f88ce197a227c44f244940de8ba89109ecb204c3a94f618d6a457273ece7d1cea0e1c7844e7d86fe0e0473e4ecf89ce127423a4ec38bce1962746c75d09fa153a745ce811dfa0f141e78ecc9d030f141e58ece84ff1bac13f438d825613f44fb437ba5c211221bbc3771dd63b0c708437786ee0bc41808eb886ef38041758dfc86eb005c00780a886e70dcc1bb8e8b07160dc4746437386ea0dcc7ba837b1ec10dce1b9838d1ec90dd67408e8306ea3a12745c3771d160de474a4377871e0e241bb9036a9b304946bb4e91a9b253ac15d82a51b1d00e63ae957a806f00e401b803b1d2100e674180391ed531fe0188c7f00fd216605b91ad01fe2164449488991122254c4bc217000a09f2c4ac61903d562460bf81dab0c71d1c92f93bcb0b7179432856f3823e01dcb795259a4b2548abb9c16928595dc60b495c0ac8f0164a4a463591921b3431a56218372078aafdc57d08e25bec67355e98ab257a2a86c0fd08220764a869620aba358e4a7c869f02e618bc2f1819f2dba) (q (ReplayFast.packedGroup 6 0x24c628e875682bb1a549a3408182ba02041528703052622c44988efea22b1aac88a58518d521b1c483915705ee23fa88ac6c72a8e445242dc75d0d5a13f407f8739115a216ab51d35b2e1135be1498d6eaa93178c2c951598f3620ca442c241110939ee3cd8eb482bb020414d82a52fa21c0c14998dd11623b7c0238e7b045a0984131825719c63c0c75d888505ea381405c815c910b1aac24f80310d12221447f870b2a9139ee38197d11cf6637276cc0471d6f0a4c1024e7b85263d744584e6f852643b2040c7032fa23a7c766808107023b626b7c697276520d60208204841b0a4ca69419789324d1a0aec13f01d50206149915928721a84a1b93b3045a00ac02780411ade6334c6b913504ae065c76b8e7b1e3261f479496a31d8207c405a84670d560154040884322ae20d410c815d0722083477b4197854e39bc7688ed51d6e127cc28819700aa35fe460884b010135be11682931ade632c6c28d7f197644d412b86891b0635cc24f86ab00aa065c0408845109622ec47784750e161b1a458c8b11af635d41528d84b1bb3a7c75782a51d4944a6024848522521222c6dd8db2fa30adcbe858db9dae0a7478258d799da0a9c66e4f9b80823e6ac6ad8d51d3e0ad476658d585460a7c752587d9e52127c78c48b99daa0a8c78148b191623b5c1518f0491630aec1538ecc81830a4cc6988b1018261f434e88b9216a013c02098d5053239bc7688cdd025a635c76c857f2cea2882c6bc69d31ad635645880c130fa634c34e829331aa3624c6bd6ad0e3d635645880c130fa0a4cc69869d216a0e1c6b7587db0fa35d414a8d70b0fb0aac14c8e9e9ce30a647664ba79af60a5c6ba48b985265a0cc6940c19162634c1498ec91aee0a7c75080c11172013cb4148b985260a7c750869d216a39c438f96ad1dda3b8c2bf862f1442033c60042778ce61c7a060cd77053e3a84149869d216a072438e871f0ce61bbc77587bf1aee0a7c75082932d063bb46bb829f1d420a4c34e90b52cea1d640db8e71001a013c0208ee319be15fc51080cf154604bc8b48ba71c023b9445c827701821e2c47684fb21963b9a458d8d531ae22c414b987cb1b3126405358d7b1aa3b2474f82a91d9963560e898d3b1a2634c76b82971e09634e158829b1d9963467648ee9054a3b7ac66d8cd0566633e1538ec8b19b3b5c14c8ee8b19735dc6c2829b1ae963263729294b18f175cb9950cd882a20122d3c5a70b4a43329a6c877129621cc46a80f3269957ceaf983e7242d16a64a2886f0fc616a48f352cd91a221bc96644778d1e11dc3a5c74b03d962f631781c8b15b1784056589d80c6045a985d30b014e00f40e45635ac6a0632c4bc0770a6604d2c41d2e50b9d613e3eb83b0af7358c442e93ccaf1f033c38784f4ae330d0c04e8150a5db1ccc976565789ae595ab65c865027201b487356c78626115aaefc7cf2639544e86d801d0046045a98ed5130e6623d44679203263a577ab1ac8df119e4dd2b17c33d08b558660de861aa6270f84989560f860e116aafec49908e214fc6c0937b1e2957ce07881d988520762a6fd4df0c91541e209968a827701dc09d545387fa3c2a8f2c6270baa479237cc6990e2d138637c84e0a88311c49cfc70f1e314e6ead5807d10594e1e9068935127a046c91191e726831684bc15291a52258d2991c1af23e94ba6a2088f6a4e318842949506a48f06c421798aca24b4d440d2508d8b2e4b5a7f6c41f0e661f8c4034fd98a261d4a6cad4a92961346e0fc81f507513226341984e963f06f43f4843d07d52bf635686ed05ee625a488d1571116445432e8910940b3584852849f211926f67ec849f1a3526de24f8f7a929f00c46ca48b19d923b7c14e8ea0901341c47e982f71f591eb605190e6894b06149a043f1880e0fc2193cfed15290c761f983ff166d01f6193807d07fa3c24ae887c083371f04784407dab56208c3dc963916a2066c03e95ab104606dc3dc9639064e0ff43dd8c010e0e18b40e696911e09066e0cd85e70f7258e488695ab10462d4403e83070c5a626c2528aad0306436c07687b92c721eec4de8c0116f60c74b158c0a894b0c9c3dc963930720fbcad5882316a201f4183840908ae22c48f487bb299a300220cc6ab079f1bac81b419b8bce56ac411819b3136149403e8327029e4bf40d28187079e0ecc5c943cf830e067c0b483b317362e3c5cb87070c52063497888e30bea24ec1fe87f8864f01f4c4d85252b56209c41185e70c5a0f3c0a392fd26c20c9a1e7c07d313656ac41388230bce0f3c2a88419140e2f0c5ee8bcd15861c1c079884116c910660c190ff014606921e7c5e72b56209cc4d8525104618b42b489a5063a0c9e1938bc317ba2eec56187070c520f3c2528bd32c5e57cc0c381a9036e2e345d08419313912964db939a879f18a40b4817317a617549cf439d8d863cb2193c7b92c726312190c187076206940d1831b80ba55e204dc18303c501f618d809b00fa56ac413882306410c8e0b497a48643281c5ee831716c90c7631e81b12566060c0f1810f10222034b6381112c2615ec8f88029039200f40d0431b813601f4ad5882710462f7497e989b0ab214945e18bbb179a1c1c31484d70916066c5e985d508e212943b1914283374bf40c0c1731912067a04dd5ab1046026c0c0866903e607dc33b819b0e2e) (ReplayFast.packedGroup 6 0x32a44d9452f8a6e14bc4ab8f4113654786011801d104a4782475c8eb086e4ac28f0c437022e5192475d20f11d5430e414907e9de73f247dc82a91e8d16a620281b10c7e0f0c2bb862d246e57322d3c7311c21131e20281fd270110164d484c7138626ec2028ef3137e430447a92030b4e27243f1840b2a46264a2d3c9a9098e270c4dd84050b4e257c77989bf218223d408d921f12d20ee48f789968b4f3bcc4df89c30c3e174c2d389c721863d044b78957064a14dc32289010a6e16a494f89688b5306c40c181e301da5b2a2d3c9c30a6a47849e944c7937626a420285a712be4bf4954807d12ae271c4e49381098e25a22d3c9a9080a4bf42d389350236487c4b485a923cf0ee44cb45a787e64aa44e39461137110164d484050b4e271c4dd89c3136614d4a8891e191ee47a4a6689b891d7060cb8b45a7880a271c2d389a9137626cc4e491e7128e23548f089b88b4f26cc20289a91376169c99a8e81138e18cc4b489bf13721f8431494cd035e23aa99bc6750cce1c5a99ac07d0c5a005401398771d024cd49a9880d266e195a9a9c62d30ee005401390bf0b764b4c99bc14102ee581a2d3c62d004600742d39877022e4cd686d98610b7620348f645a780fa26ec74095cb12be25a44ab921f10e621840bd81af081214cc03b80f327c64cd409c8763138d10164d489bb080a26cc2d39353266e01f4654895ea66f208c011801d266d4d4e31689bb078619d433c87ef30ee26e44ab975d12d132a624589b912ae25a42938ca88b4f5cbc2b18639078618cc2bb89b909ae18b4ae687210fc206a40d889c9137e169c4b45337a3da16ecc6e44059366270c4dc89bb0bb25a1447a88cf2a4203b408d862109ae14bc4d49337132e10149f4935312d14fa69b083b912bd4cde9f4933712d14fa60d7950d13254ea607a8992a6ff063c0f451bf8532362a872cfd320060a6c8364ef38bc256ea243c4872872575a298c1af0a613a062ef95ba995306bc0bd96228e5710fc8df818f31291c9e9268b9a8ae7174c87245719dfa3a0477940fb835e4ea207bc7070236188c3f085350c6606bc0ea80f701f64dfcb91941b0ae215cc65487270e5600d49f45513b1f22512748d5b11d214e060c19512a4374e0494445a382f6168a2d3c6250b4d479e20599108b43479c2d0978311ea23dc450921aa3cf188c1f987e1081206bc8f3886f1146486e8f483d506de486a2d4c18f2a25169e20585a90b4e20f293ac7c924e95016a028f2eb2231f8c3968802b21f1fa4c86c6390c5a06dc9ec590b88e23542b99c5d707fa5cca222c1b7088964263ef8d24b0d70994c3558dd822e436ac6dd8db31b92f3e212947c935b1494adb89ac8c17184430585ce925f1764497473d979e1cc45b3473b8e76197439e565f8822101c56d9273176546d638a965e850310ac8da8280915b22b444a485b8dd2216a8a1c48b08e2450ac43c6a1307d4dde339968d26ed5d2e3119887279122e645c8d8291d318cc26b88e92e9510ce21b8b8308662d4cc8492893212642cc7ec62731f9642e5bd990b2b92295ac85c433076e2d4ac84c42f16ad641e0918cbab20b16ec8f659038c5a195ac80ccdd19c20f2c671570f81725c3ca4a41c9a6f6632c0e458ffa4465fb2c7ed1d9279163ee3dd942cb1f347a490658f7af06167c97158f58dca4a5ac79c1832ca563c667d82391e7d50fe200943e8127024c0cf58ef8ba62502a12d425051a19cc1b158ed876a2b72c75c66f221708ac88558b98e5a1ffababc4252d154dd64a388d526e95cfe3558278a31b46348d180a4aa9f208cb9f55078ac61c82a55c35907594e662f1817329554d36bdf8adca5f71f3ca8351ffa19a47fa952c5e7105247b2925c5b923d926be2d091e6898f14e4c75441b88362cfc263989b0a4a18b4af692fd25f627c49cc8aa12eae2d149a689af166d131e97e89f125f606dc31695ed25fa4aa4c4d807d2b56179c31c975731da2ce4a2d94d70e3a1f040b881cd27e60084075967f017e131c9a28459164e553c18b98b91dd5131e0c393fb085a439c10283eb0976131c30887ed0d4a4a9492558ed889a4c3ac75c41513d95d5e03e8b4cae97231c27b5399830606c486d9471039a05c499f5349a5c25252987d2a9273527b6396934d01e6615220dcb3f25f6106c97e87590e3a4c3c4f68b3926920c5459353498e0e1d64ba5530fa5fa2d0459c832b0eb25d5a97dd2a916953c4e2d5930e88372cfc5a092fb0c5a4aa497e95ed169618a492692370e0e2d344f8898b131a2cb45a287df315e491c3e78b372732106c0918f12a5f72a845a08a4d0bca18b497e92a923da57b43298827169a27c45a58b450a4a1f7c079934d315e4bec9a48307165a493c59b521d8bba48729f3c43f2d2507760bd80f127ce0772a1bd4bd286d4e8e0fa81f304d5458e8b193a2b1c3189cc7058e99d7e092c74e4b25884a106c59258e78cda1f641b283aca7cf444c9f358e5885a117a9b8c62126e132260188c888327007401381932c25638e1158270b1c317542c258df8d9a50b2c6bcf991c620bd47da4f9f848a3a72108c2111f3d63362bd85750c265022c65c04d090551960f481e70b9a1864a324f9f882e3e7a9c4c553271161c60d8949b30e201140e54d4d88e23532c3ec4eb2a651c6e377877b0e355f46c37811881031c0cbe8808131b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4287fc14721fd572e029812700fd571e3c7856c8cb7196c362557384ba55caae2c575090556ce02b82ff0425236e09488da90b7049442d48db89ce236a39cc6ad2ab25f1439c4ffd852e373a7a5cf4b319e36a41528db49e9736f47de82a31ff9363e6c782ab05660a647a54d8f9b1e366c14a8db09b1f0a6c1568d8eab6344e4bd88592ab23175c953493787fa24da653c4ef194d561633086630e9d560e2ea83fd2f49554e2758caaaa4f02e4bc453cda2264f32a90c5490a9a2f9aa86c5752cd9542600e802302254dc62e99370a4c7175493154fd8fbe5e9295fc17b00ee4afaa70c53f0a762892a4fd49f0a8a1504505549f941215345f25479877a2a1aa34c6010a351a9616782cb0d494216a348ddb210a13ac8455469a8d2426c2748deca8d3139c2778de4a057030c0894e9588825cf42234e859d0a40ac74183851d29470e00c801f022546be3a791c3235d3a16815837d07023a128c9c6ad2325519624c93a4a19f433c220544d87ba553245bc213228222da1efc6ed05ee0f7a746c6ed05ee02d41efd553228209f21eec3df07b9216e02b885a91b73b3c24e912311b63a3242dc3010166216a9d7c1bd275d354e24f8d52a8831e34b48541f81720504289989ca8371e1ca34485985fa21625a7c229169d0e36178838ca80f00c4a935335862e4cd2909c03b242532a63148ca88c6717743194477807611da9f4c187309d1ac63eb86b09d9f1a2476753e3855661a22b9c6210ae511e63478478a0770a6c81d494f80da253a9ecc13d2e154f2626e98b4a7530104c3253a18f564aea97cc46d25f14e7eae28084a703571c04245178c1e145a9b4c2cb2b654d4e16894e081930324bb1430b86260c2c59c533b8df65c9299ac0f52c554c862a29610908303d442052fb83825902978c62525e14be6c048084a56f189c9e4529f8c565d3223cc03b08f14a4620e9290a5372174430811b11f65f8a436c1af0c460fcc43652398fd64da290fc62f0911486e05a80d8a4271a3ca3c81eca3cf14fc2a58710a3c300140019591216145d602495a3293e4e92868c68b216140ee17180b72b05343e06a944d2a61035601984eb024a035211ec23d21a209441278d0e847b08dc11f823d1a553d062e081e2943b14a450e4f0f83ee003c01180c309a53bde79084ef1e293b5e43e8e638d1654e2654c52d2cad27b6a7e89ed0ebe1d8c79449ed9dd21d6c77349bb831e5c0a44dc32f113608524d6c36b1d410e667878ef71dae0e64760494d9e723c9c3ae8f3491a7199494d4757a4a61734915474d88264c82108c225042119be21492f88c6714cc46945ed8bca47b22e2c5772b9916a62dd95ba8b4f14e44f6452f819e377a263c5033039119629486210b3e16ac32293592471118607e87311cc51016128824b19f10f3631095848793484cbf641d981fa076207bc7911e4d02161e489b901ee02144cf89bb080a270c31c85e708c226cc29383cd12d2060c8fb928f2e2d0f3607b89bb010a267c4c983cd0cea008c337801d03a604747058563138e1d442d344619e825752202c9bb010a267c07b83c913260f344dc8469004600744d68405023a53e44df8e0927a611c447a89b3119e1182202d5e5251e26a44e491f725f6265a1e6c0ed01fa62c44b443c9937226ec042899f01ee0f344e18405136626ec294895f0bb602144cf968511ea233c1e489a908c247dc8f343c99376176cb4288f5119e14a4042899f079211864b480f71376008c00e8993023a03f4b958e0b0ac2271a1e4c42f0b8a52144c980ed07921c8c399922b139110161e689c3137210144df862f2c5a26340db85290c42257c2ed84d72d0a23dc46481cd019a5fe2202c3cd138626e497589b908e211a433a866702d254944c6871f273d0f364dc84690cea199cbaa92fd1d02263438f89b3288226fa07bc0f7010a267cc8687e91392255c4dd8675004619bc00e8993022e1d5c07a933a81ef255c4dd93a90046007408b80f68793188c95b88f5119e101207bc3c912d2255c07b895f138626ec29b8085133e188c95b88f5119e0f343918405a83e26e21e6d4851c22264c21e873313910f2607b89bb010a267c4e189570bda255c4af83c9036e14dc31e87e927b2187495b88f52f4260a43919777080903de4ab8085133e26ec234938112d203dc4e1853729f226fc9e988f52f4260a41e68405932e108c4c943cd8e465ddc1e4c9c90e66264a07bc957270225a400e8023022a264c4dd80f30cea19bc03e89c90eae4cea042c405137616a44e18623010a03dc4b4924d132e0f244ab91e10a6e486c4e443c9a49a265c3f089b91326105c1e4927113910f261a4846081ef02142d489c3137606bc07b895f23ea10744c940f788d253e4297974b137d02162d489c30fc225344dd846908ca19d433389c713721c5c04281af01ee257ca7c89bf0ade174c8ba40f78e0e188c3f0949102f623d447b80f72bb102164e387e10b52270c4dd86231372135ca8489c90e0e199c33a87170cf210141e18633004e25a492684c7086e48d41b3895f0b76176cadd9685137e23dc8f4808528c20f241e6903a8b5310142d492a50e9916a64af85a90e9b271c2028e81137e18b44dd86750cde199c4dc87170e0e32a441389c90e9a6112654c9c70e0e11a4a0393a1136516a6202862d137620a42d4925524b6) (ReplayFast.packedGroup 6 0x1ede1748f9686b719ec3e9802906b61eda803d7cf1ddd3d0e2ad851c9b1f14f423884f4985f363c61740c785124cc406381e2870f0e1c8034e9b85160a24331913c9b5350dc2c94d918dde1dd48d24c2f985e364415c8f429b2336441508da89d0f3a6c1c283871d0d437e35093b2a063135c9784ef99e523c6424d8f209d9719849844ea7837a116a751c0bd051a198c9d94e8f836e0faa736c6b52aee39b2745c43527d139cec74823f04623ab2736c18721ce1b8a629c2c129513146308850495e74714abb4887912231444438e7d0022465a0dec1bd15d610b419b889115e6314473e83830c5e621a628c891316e509c33296f11d652bcea58945b0596509c7594aef8e5e4a62575c33711552a36a6495ab02ed22ae44888ab1d66245c1c148ab9d1622464558ef111220df41c08ea32f623be2455c36b06de0da41b68f091d4a5ec473a48919de20dfc73948879cfa59e41c14729821e437a2c7c66d22e509eeb18872f12461dc20f4c3e5232a0faa0dec1e904f651cc8fb81bd057e0f948cb9030837b07a413d91f7037a51cc7598383232e4d1493682c1293509ee0f490311d960e0c13d858f0f8109ee0f48b0f1d1e0cdc22f81e920623b2c1c19427072243bc75383c3067a0cfc149888706fa3a7c4488e9d05e627645758ae30a8a3aac4558dfb24d65ddc7588aef04f61ca4c4548ab85e661348a095b29123117c0f48e8f1d960a4c19b83c31d4e40c41c190ef284e0e44443837d1d3e22ac6fd82f9112122ae19e96152f11224622f81e91d1e3b2c149833707863a9c818838321de509c1c8888706fa0cfc575833d13b22b8c2a28eab151a264c74f8c5318a2058cbd9844d1bf66134079889115ca22ac21587fd15e606dc1f586150a463654b0a80e92ddd2bce35c850b2b0a2bcc87896da910f3b347528eff0d1e07b443c888b04f63c1c4438f031cda3aecaa08e0505f26132736c2f323c25cfa1c1ce6d1d4a0e0c73a4e6d86fa0dfc73650319d663b2e16582bf1b293ace91f838106fa3aca747c1e924da0f94587c2c12961278e58789e30a82277a587c54d0a862c3a579c6b9235d07a619b81e905960afc0e38571082e2bca745c5711cfa448400896788ae3012cb72866522c9105e2b88e8b24320f1c76541e99d4e0cdc5768af3082e107457881e9152526ee7b489bb070a0e0c82589171d1d3a9e77e837d1d4d26ee7b4836b206107a6a39818f03d226ecc73915ca53349f48d9523b8c2a20542914f598492093c7ac4fbd81ea4bb27adc82d0cad343e31194cd0a824e0a59dcb3b158d201e28d851d0e4603b4bea880698fb0434c304c7583624a62632c10d02ad31860c181a098ab23d4c2c4c3b8c8605ec97b4c2f9b1e3d6c7de829f1b7930b622b88af11662e16901922331ed2d3e3ae87651dd12abe15c8d0e845308a45a78aaf082e108c55a4aaf970a2aba611c28b25f60a32610d5d7242248ea5f3c43d275d2f963ad957a97c71a2401a847497c31d6c98b4bb58186045a5b4cb3b19d2382c0938ee496772cec095813319912cee66f81291c012b1e7728ce9025a36024d5c7810f0e13422bbc8210f0a206a069c845109e034a265c685049a42c2083c5cf020e184c2ff813f028e050c99985752c06571213ec6ed05ee09f2083c1470b9e041c63243df816a08cc14f83de820f173c6108c2d028e17fc0a184cb0ca6041c30785751846318c24e84e917ce2f8c5da8be517c2146c0868c7516d21c8c563841123fe31844098bea820f173c6108c2d028e183c2ff81430996194c1a1833d1846318c24e84e917ce26ac5818b3b17ca2f84083851b223255040408c5518d609042bb8c66985b04fc6164c218b9e04fc61685cf1842050c0a384cb185e329c63a879718ca318c61183470682127459d8b0318d630ec63380812262090462a4c218b9e584c3058c20985f1e4463a4c2186820d1c88e813f0286051ca0e98292e4a30bc62b8c21054e0a7c63e58298c1e15e42ba87810f1a1a54617848109121c0400997fca83b0d041a3911d02862b7461dcc2318a231d4126879718cd30be2ba9363068215e48cd866328661f0c7424c21984230f461782a115ba310c12687971875220e0168882a07704fca4a41e180c2078277bcef71b010cc614d812705c640eca018330a7a3185430193d10ca540cea0e85d30bae2a123fdc7fb206560763559036a9333a14b729416a4333a2c77847e58fca1f9c90c9498935b26b476e54c78a82531ca304cb19962342a5ebc70717ad5fbebd68716adc35914b7057a9afde191281ac54d2e953fbe0d797a89f8740d47f782e505e23f0ac04c6950d26164abfcc011015149de93b87f8af6f19fc37486c52b1b563439b4cb199623e9a517ca2f080e28b2bd0c7bb172d5db603194a6aec7012c10555539f320c047ff4fc39c7660847e152ff84823fea658c24d1e7d329eaa98ca7196132d625d92fe99570bc41984c4f989e32d42bf8caaae9b1d7c37484ef0e215cf611d9656ae5708ecbb69656ae4b15d42de85b3274e5dd402184d0aaa713a4aa957238a261e0c7b257178ef25472b85c2592aed557e172955ead9706940bb566d8b8216cc0d256578d56619ab20c043274d58ae34282350d561b1ab11c4990159584617597b68aef1abc2bb55d98c2617fc0e753b18f762d1a2bbc5790aee1a449d855cd8dde)) (q (ReplayFast.packedGroup 6 0x132a5f1c4ef17c53b3e0188ecea7c71a149f157fb80924b029e4c5532791145e3048516a4d7051c93546358c4a18d2afec57d2bf9452e21d914aabf71264afd56f389325bcab2fc4132cbd5fb61209850afcf1804c5f54018a965f9a06ac0b301a92f863548be0954750045518127320d5f863ec931b8b921f4c98d473989fa0c0439c57d791aa4c0266ac12319a95f56c1b8aa901ea2b42be7c3c1162113763a0828509b95ea631d87d92fad4d663999358a603135c980526588d611b4932579b95164edc5304305841e0c12bcac19104360eba4e9c41313a55e162a1982aa603149c980518d8aea4632a33c36d114d30b62098c2ca6b314a49ac94669e8756b47a153758e664dd4a9157578aea5eb48a85359a6b21922ba0c51d0109578638395e0ae7f0ef451c5737ac423d0a1ebc3d705ca200a9ffc5e927fd5cc6209840b15495c9eb7783b086130c24c685725857235eaa35c40d2d8d1b2e20996c681071b2ca358082985b0c4c6165721830a021c0d256f1af365da2b77c5cf238a6282b61c191229245e4bca458591ce1612b50c74724f159beb938a1eacaf11c4564563b8ae62e92b1bc6610dae5a728f1c48b0a4e478a192d63706260c94576563793f60c3c4f2561bac360c4c18f8b26ac3727ec18489f09ceb1f5c3f4843b0aed207673a8eff0afe3c223f3c81d0fce6082986d30d245548b6718922d1f69586621e90d6aaa7554c7185329a6524c3621e85cd2619584e16a934d05b11d4633686730ea157862a08770a4ef0c543839276ab6701dc2998138a6434c84b0d974089bb137438055b18e0e4bb2ad0cf35059e362a9c2d385236509ee18b827aaaf71da478f55118ce219dc3a8550b80820b4aa5ec7cf2ead5296b21856aa91f185430b83e8900f06bc3f18421100d1f963f295e0a9033bf478584591dbd51be31187e107ee5ea2a14c54d3035503e20396c6a40b4814bf6536b87fa30b29a1d4f7282a4502932c5230109468ec7f893ca2c710a43978804a18f431c8b18f6f057636628b1c2b705723732864c70f0e12301a863cde71f120ad48314b1785ba0b4cbd696c08edf03241ee45f3ab3254122d8c3a5074e458a230c62b24d21184c398c1f0c5649a4390855908c23044bc28bf509161f7c29285b10f9e1c9c56c907d170116c6230862b24d25e145fa87210ab230442458c0709ae1f7c29293430e662e02230c5b10e421564c39862b24d25e1458b96e10cda177c29285f3182630243838461173a1dbc1a183b715164dac04e818531c52c5ebc2862b30e61c8429292690be615646098c090e0e11845ce876f068609cc04e83b715151dbe60484d70e0e2fe4245876e88c361cc39085591826302426b978517f2122c29284610edf2c84361876f0e622e0a230d7850c5649a42f9940f27d261cc9c087210ab2177c23091392dc250a424386732d8511861a1846104e62b6c8d190c88be718ac2ef90c730123082230c343182609cc3a98b83028a11822d8d785281e18ac93493e930e64e0439085590bbe16c493285f317da2ffc56886290e0e4bb45ca95c1271657dcad8814f2dda2c5c36196a0a5db1f7c8fc983b128917ce2ef87210c5649a4c3993812f0a503c2d892650fbe14943ff8be9159a122ca3745b18fbe1c8429297850b6217cc3ff8be914f6122ca408ba9291e2b34a858b7301da107c976548f82f614c45b954818be65e1439085250ffe2fa424585b10fbe47dc566946f96e641f621480fd25d917ce2d8862b24d25e149f487210ab261cc5ff87070be651bc5d5842d23ee2b443a98b77085241f2a37c3f728c224d490193c516ed17ce39085590e5e2dda2d8c7210ab25e1429285b114fe0edc5ca45b18fbe1cb43ff8b9317d229ec3e7848b0bba4d0c2f985b08fff1cb43ef86290e0e135c3ff88c7126a5cdaa14c62b2f0a44e4b168486a83b52f4ad896792c75503e334972118414fa62ef96a72f5a30823a5d857085e5eca23cc74b08f14ebe31f836306be60443da9618a7071d14bf0534d808e082a999c53b2a214c266a08f77049a419a94ccdd320da0a9c7e94f43821a156c94c87451e860034009930925f60d043bd87852232089c999930929a6011c0a95333a34a071c01e98db26994696022803f02a53d0e94c87410e8e63cc0868db10ab6469433481f303ee19ecb2985bb0b96063c7a186010c2a185c0f395a108860d240ab87bf262e05dc88185930e3e4d1ca1f948f31da25d298bc6690cf61efc0f981f906e54c260ac803d02ad4bee6d883472856056297bc3bd077628fa94cc10d0ab6147c4948617306546960868029294a50a4a4051958c0a0fb2779cef3234a0a748ca51a5a34a3db23edc7ab0fb5165e071809f0bd24ab42cb9636a4c755fcaba8150866b0ba419a9656a47f0154355946e9a27348c14e8d12a43316dc2dc86bea3c33f3c1788e2ca35f46bc80197fb1b8536c62368db09f773eec6dd82a31ff546fe14c82af1f9546be8df8fd3055e36ca8d2cef3052e3d5a8cacfc9052a3fe28b9d173232a0a741548ec8a32b3a8414b8e9ea2e73a9476682951dbd4506b3791412e62400a8a0d40f052e3d7a89ec46b08da146c04250e788d611b4042855b1ffb146c7e6d0eb277614727a5c62524c536c62358f43010936ae7a58dab1b620a647fe4db19b563f341578db09b570ac4159829b1b55) (q (ReplayFast.packedGroup 6 0x5464257597b8262048c7225261817a4982c9cc2df11fd63c6c9c8d231b6a04bc7fc4bb99772149c5e4574db1aa35eaa11d42331e23e628afc54315ed0cce34482f10ebe0acc091974d22be0ccacbcc7ab2c8948b61629598a3c347849165923b2463d4c691824d1ff5652e0ca958ab22f645cca58d22b2ef0bc466758d7b1ae338ac36c6b930d964d6149828cb12b1dfcc4a57c5b26a5f12cbac3010dd2035abf4c5cd2fd165ce724829b1c5965c673180552b1165be03b8ce2b297652c7fc560dac1a3b7aa74cfc929d2372ac08ce6329166042ca6c4990ad962563579894ab1700bcac58e62b1af35ec0908e04ac231d7cb08517180b645c28a6c2e9229a5cf23dbc7b731ad508ec78994d1ea545a602a93bc9d27448c8b4420799c635ec0978f00840b081c1028663284515fe2bf8e92b2d752c4cb5596d802e47043aa526da4da52c2cb5d6150ea965a67d28fc905ee417a8d4d8832351527e2a5949eb2cf0d340738352b2c31a8c0279165067644eacaad95532c208c47b759659ee60a847e74ae185fa2b8281dc0632075658ecb19051094234dacb1c49b093a34eacacc53f0a862c12831d95920c534f667d8d3d05423452cb0c23f32a96546ca8905cadbf4bdc1df8a6c99635b7c65847e7a1ae1f9a3e2d50d0f89657e7248d690572386acaec663243d656e40c82fb30b965667b782a11f955b7eb6f8235048233eac9dce1b054238b2acfc685049a567c26556df9ede34ec1198fa6ad2764ec31e9693103e16e4b6f5957abea154cb2359559f4e092c79f5953a0ba3db415c8dca96df2dbc4fa853716e165467e482a11ed9653e2ef941c818b02cc09080c481b313bc06c594d8466348abe2d7c51b69652e0948e30b293005c00780aab2830a0c9725939b28264e2ca3c2930515620e31f9882b28b4b9486d41eba5ca07aaca1c4b5098a173a3dbc7b71c5a0b7c71447b785c61edaca0c133025a372ac9fc6af0d2e1b82498d54d0df61bfc498593daa1a1f02c8bd9171a7204ac667592584d61ae4b4e560db24a38129a5d34b04e5036e8a483ae81af1ab4b06400381ae000c06d593b8b7e184440c53bd805a01fa35fc5b70b721afc9de41e181860782c9cccc1326f04c46745935b26a33040918cceb26b049c0968d68b26718ec28683dd304164c60d98176b25f56ac2f680acb25b1ba439c592b8476342ac94c1331e0131366508c970afe3132c93c88b15f95846b0882eb229964960938ce2a3c3478417282e31c95648ec918cfb04a63dbac91c247048a34eac78d8f1048a08bc685592189f6647e24c8568aa43126ca90591d89f61cd288dc68b2236398ac8dc49909096466a45955cb22f04cc0938e44b22b047c089515b9cc6456c65559138df64f7ac88c4a12fd94f7e16093de917b00e401d88bd08e944ae33f8be522562454001885301ad4fd616291c6941b016450648898dd60b7c9fa888881a700b405980d33101551e47f954730216436017956d0995641e0318bb4866b1db419a58ff89f66272c7cc24705be63de34286ab2c56241c484915710f6085c00090b0b1e71de48bd58e9910223bcaad552189ce484a2a3c547143b150ca904a17943a285a8bed17d1955639e16f86ab0d8e23bc444574581ce0a32655c1271955556e3ad955aaae355c4ba295cab1c709848aa58dd846a58aca459530b1a30afc06181a6b19f1a741668f9ab18f02ccc6353ada75a036ac63c125318d036601a80d908e963361499682941b051405445478a8e150450657a38c025e8ac63c49b318d44ae06d912b0071631e27486832a75031633f84ef018962fe149871c8a8f285c2a38a08b16b1a6c9a358b1845a3d82c50c23520cd55c60599570a57b0e5c95e589d8932159ac4ac51321f1622e14980eaaafb00f4b525463a8c6419a836d05920da374a531c6fd3041280e29e8a14939f273c5318079147927564ea957d01e203f450149d593aa2afc07a8aa6acaf15842cb94768baf2b34b2b8ad4898705ac2eb84c2b0ff1bd4c34c6ff236e0a42c33c7bb20e560563149814b0cb1c1c55e48d189ae2342c2bca1908e2283ab9dc1af2e7545b637f916c97af2f5c5df439981020e629aac6fd0fdd4c1e03b85dd118a21ac98348d18c6e20f443788d126a961460408f0485570aac75257259e0a5c94752435185260d429a5c03d269555263ef98c6906b20d4102804b033d44ce149913284ef199413b54378bc643b4a1b9548af5b10949b353cf8852076439993ce97831c243878bc0a2675414a1e97ad22655556aaa845eafb30bcc7da4b7981e22de2500d7d913b601ec50057d980ee01d457a4bcb97961cbc3968b5c97975f645e5582ba1e260aa983d3072439613e217962eb09b1f7c3f08bb2b08b107c9ba47ff8a561ffa98dc553263659a2afcc7330a5a03d4afc562981ea4c0292cd2592c5160ee1178f76ac6f080cb1b5833810a04346d8939eaf8b348c0908e30adaf1bb402a86ad05ee583610b97c50e6d4ed6149829505323a949da8d7aa74b4e9416e46db8aea5b5cb0685ce896712cc36d506d89de41b27a8cf5104dd5f5ebeb8872b057502c1f5582980ee01e4520486d881221b2475c63f11d55f9e30797e68e9757943a554a3a27a528a5f2c67f17c9236e01888da955f02cc55740d585720352a0dc1472835606e2ff98ccb0230904c3f44cb805e) (ReplayFast.packedGroup 6 0x4624cf2920715b61f7c5588acd15aa1f3c2a198eea40f4dc49038b9318aa2d4a903c7df0f9e05fc903940ca6e330645ce937117054626510910d33ca174c51487df33e225144a486cd23d2488caff87f30c8a139c50c4c53b3e60cfc629882b110e117a629c1bd067e06dcaed87e9086246241f58c5311a70afc85988d31ce567d658e83b5173167ce443845ab3e34d9c4fe516da2da0a42b9dc6372e76563acf7c7671ff55a26a0b92211d0952ae0489688a7431eecc70441f883e3bf21e8c36f05ca0f42946c6d7274252ac94648a787ee229a434c869243967b6bbb954124e53e367c682491ab50f261e493b8b3d749f498f568f835e57cab2ed65d2d995556aaa845a98a33a2c97085e92aca3144b4759e988621fa497659e7847e3ae2b37ca19144e59bc4fd59e58c42187c6004d4d94f62a0c53a86c31a9942ee5d68bb30ba6187c85d59e381d205c40e359e18a865d2acefc56122054fe641494c8a30f05cc9fc9186b3bb4aac0e359db8e0e51bacecc3f71761531ea2583f7182a531c6005187a30e43a2a2ed22128ba0d7acebd7a12d6140d68f98ad913ae40d456a59d59e021db478158678a82250a65cc3f730cd025e04b815102b6155465c53278bca580a0f4d25f264d07060e0801f03d1542ea859824a3130894111866d23113156b188c54b1bf1eecc6f894498a7071c629945ab3a72fe460c92eb18114dc69b88c08a5db008c00b800f003e59f247eca8725da29ea2d4c62f11fa16a43a54bcf979e2aa2bc2cb9d13fa58c45a956c39516297c53d978513a14bb638392eca73f54249cf568f830e18f43eb96ef1d154e4ebd9820304025a3ccbc93932d860eb2946d7b30f2a1df43c486d1227a19f4c1590f1050a4a32ce8c363282d60566718cf10fe233b2b3ed7b32cf948f62ed817b247a52428d1d1a33029673ea148b56b37766ec4eb52f585663fe285dc64711ea4bd4adf90bb170d4bd655c92f51561673656c8b812c62307ace5cb2d27ba2d32bfcc0192ff1131e5548adb098e2b42ce4c33f2bc5671e9dc8b52ab2746d426e9592b35f0ca4cd744c781ea131acd7c31715bd577e5c38b57174a2eccaef8baaa0331d6c80c5957b0f60542b9bccf31dde04b46c55593840619f20f4c28303d14c1e2a49306898f14dc39984c69e87156cac985cb03123d0aac9c10d24165cdaa12d42503d14e9689c93a4a34715048d15581ab02564c3cf58b9b17228a2ca7cff5060638c2c88c757335e2c7ac5cc9ff251227f2bbac5b52ee914ae29598b88e7b1d6439e58f98ec26442b08c2392c21453611d914cb1ef052ccab56df845a5b7a069c12101a55f9e11a98f6852b0a54c7c57b78d525edab6ed6dd1969239e29388e6a93f047ca4f57cd8c56653aaadc67f2ab55d060c897cc89bb1fb426e46098c125f9aabec13d2af956de0a5813d2e82038c06e9944a4ef18a493b53e98c564fa2108c22d04214d663109358a47f090491f4597ab6e165a736ce6d2b255ede3ad97b6a4370a9c90d56f3832a5bca1adc67906b5220e1208882a32708cc8c944a98d8212a2c76c33d068663b2591d3c516454bd697a928898cb156c63259c596ae2f3c5c34bbd8a6e2ef2cd2c293289d2e1649a8b851279102e20599a4b357436ccd59860b38710fc959561bac3621b22f7d85921c661642a188f7119217bab0dc2932c354dfe21f937eb383094411b8ebea52306bc9489664b37f020479a59bda3e62982cddc9ff23e627f2bcbc7bb15055dd62d981a730ba4422889d797222660128e6c3bd14f5239e238862511cd23a638788e8a1f74734bba87a4995f32bc65b84ef18851606314858099ab335466348e7891643ea2c0c4710baa1eec4738580a05f155cc814e6b9cd6048c81755c38ab24202990c4d70e5a4c82aabd5c32aae036acdcc3bd12bd4ea69d483aeae631054b9859b7836266dc00e930ab36f06c498584c1001a006c02c9944aee32e6cbb897a48ff318a40c692f111c617d449d87f88b4718a40d785a2b36b179c9c55549876e55245cb58458fc66112cd9d2e5217d5b9eac289ec8e7b2f2c39e545f8cc65b9ca2f59b19dc235f40968ce4a5db18a497659a588426692cd7d0eb290966b62038aaab357063c22158158e0e6052cd4c6252ec114be2a2870b0a5d4c6e23d931ab34f1ddc89e59a5883e2a9acd1c0ed300966869ba8b7ab33f337c771849f1dcd66767928eed026633c22c2c6270b09666e1a392f6b33318b485f85bb0ca54b6e31692db0ca51b2eb1888af0d95665e1de8a56b32b2fe429f8c08b32366442905993940e2eec29f8bc2b323147c2db998f8c02194a61fcc3f16c96636cc6807500f229d2cc6ca0f00f701ec4e85813a10e3df41508fda947f604c51f598bb0522c22c74c68531d2132acbdc02f049a56262509589099544ae275912a93bb150c4ee5963b2c665eacc4c2c730812ee63308bb8b30f1a74168871eb30b285c51154e1941e538450c4bb98cd61c7a5dbcbb90a7614a45db598381ce1c725e4c52d0a862f22b23c13d2c8d66061649260b28307440ad437b83ee134c1bd9941088565ee82d8d39093e413aae2c2df05ce3f129f8d3f132f65712cbfc04122c965f614c8dcaac430624b10444583621112ba0c46b08da5d029f8d3f11ad1571671881251ff14fc66da812b1b95130600b93f0895f130402186df2b8a)))) (q (q (ReplayFast.packedGroup 6 0x10ce1aa807316fe270c4e083d702fa18f43eb99c92bb667a4bbb8c1b06b21c8c18b8c05266a46cc607892512561d243668863125a500460a971f17e510962e693c487af0d54039817d150a49bc5bf80f1084a3074aaa8429085a2ebc0d787df182a1f043dd83f7256e32e449a84591142480c1eb9000884b05f43eb843533923a2c8e8964908b63a9c60d816d066e434c628831b1cda20845f9954100f21b0c669435580e628920ead2e9292106163ef83f7314a485a039c073030a0d5431181d5292223d408d9823276e59945c141d5884a07521cec62f1a365fcc07480e122920e749c99674873b18bcbf980e9036e3a14b1e928d0d3e472a0eac0730c460614a4888f506aa05f4926882b339a0efc1ce833727d607521cecaed114e2c82039c18506aa28a431193b713fe28640be842d0fbe5244c1e8707144e0cfc4fd862329221f7cc1e8707144e1c14386895512a223e443588f50236176c0bd84292ea64a14c029257100a287c0d581ad01da03e43e687cb0e460bc4ca7883b24f247ec0398a0e830b0e741aa862302fa0614212979b1156188c93790bb276e4fec8f94425867e493c0be439d86aa05f44e88a2924de1f7caaa8403085a27fc0d78a210c4644341fb9467303d0756311949111ea046c0ea8bb12cca2e020eac623292223dc8f488f50236176c2a681d516ae676c5b941d582f603c4b3281d5175217e4338435582fa10d422d833706aa18bc4558b0f2d910d560be843508b60cdc45587c102fa10d422d96c9057e3aca0c2c82b02fa6394219417d82fa18b4b5a8355173606140d892372936072c4cb89fd132a2d4c5c98b9d02be0c5c39785450e0e100c3b8927d301d06160c2817d2d6a0d545cd862d13fa2ac41ce8b9d084a2e3c03b854b2f722d4a212d5ed17262e54c5789910b4d0e7641385ed2dfe5bcc5c7418582fa5ad41aa8b9b0c5a58544cb899514be678c2f38185176605cc970808d0f822e3c57886e32f420e720c2d51f030a314a1aac3b702fa18b41aa949b01d2033491b96b5151223ac53a89d1150e295c5458a7b0a961c1c21283170e5e1f3c9c24a898c5a57b45e78a7f13a22a1c52b933514f523ae0d885e72b5623ac66a4a8194fa2a2452c9335150133560d892b126c2626c9ab921508b25c445064bcfa6924d825d9d1f118a50d561db835495df4f349e048fd9812304c60f933517050d560be83552d6a2bbc54588fd14712bbe0be83550c5a5854b5a99e30bce5744c4d8525179e2bbc66a816902da1f043fc941133c65a240f98bb30052353604688aa976726e44e395b112d11fe660f8c0918322ecc5fc870707ee1fe266ad51f030a314c4b489c925a2267a577c62d2bda4b840428aef18a7482498b90e8979f05f4ad585e733c60d5431696152d6a516c575939f02da00a404683b5110e3a9a577c16d23e20d7c3e081f3282d2bae33481f303ee19dcbd9871708b20b521aad6b500fa61cc41385ed06aa5bfcc9796fb0dc62a1ccc68d4c933b0c5c39795e09323100cb0748d3815a642a0b5c7bb02d65642453c54d0fbe481490b46718e0e605a2e6c31715dd17168c391fc88672bac2314355837a118a108d77f19aa049c0968d6c82fb229c469862f02fa18fc0d8949b2c2a072c2d480e902de0844aaa85c5080610cca7d8355309a0edc5ce899517266514a61927117290d564ae8a8b286229ecca294c32d1629fa108c62f0362072c910949b01d2585431f8575086e48d4c30845b0b76172c2e681bd2b7646a4338899d132226541aa821082fb229c0be903502fa229c3118c530bb65e0c47a811b179e176cbc188f52f0a176cbc188f50236188c9ee9189145140d65128b99285e30743ef87cf240d2f3e4eb8bcf1561314eb618a3882fb229ca7d88a702fa314c2ed978311ea046ca6389fd206a2ac2a63c8a702fa0edc629ca5f337a28e20bed6610c46314c2ed817d2f0623d408d83b713fa2ac45a98b9b172603c438381d50bf260f29ffc33f2d01481e56b931116fd2f3e8c48427179d4626c018adaa06b671c5c344c3955a2b3451c84c315a9314e52f89d1150e28e4a148a5691a7229c81988d3206a0cfc415845f18a662a48c494faa06b234c453845b206a10bca7d90332313679490390bb338a0fdcaa49188a6e30edc5cb51899506678453d50bb98123064cf08bb2a06b229c469845b18a7100c8c494fa91a7234c22f8c53066e221a469c8d315d6314a469cc5308b20cdc4539035038e4a7411181bd067e576c46996c8a06b314c85d845f086240d285dcc5305820b2c3e084592d925a2281ac7c105965a22629c8a708b6118cb2e8437104a40cc81a8a85175e531c60d48a798a64dc419b845b08065c0445390bb183a2e6460a8baf31fa4d9a85dc3372e02116c20199e5240e42ec0c187ad23e64ffca069367172e67845c9540d928a25248f49223256e30049998beea7ff3064cca974aa3e760e45d6963b175142eecf292070f8242ecceb91f315aa67845665207a21a62e4a8989fe914f62149b8833708b6100c629920715ae3054a688baf035e189c3dd88a6a40f62149b8833708c6209462990358f8266ec9038623206a2ae4ce78bb0a6e3314c4555207b3ae2e1a629d4d72bca314c19b845b2cba5b342019189183a28945cc8b7f180a30543dd93670f9e57e44a28c0f0d9a4ffc7a58bf2a313) (ReplayFast.packedGroup 6 0xcf422d809727fe112c07395252ed607f40b684f9304a05a4141926702b6149496442efb09e01ca143c427032618845c9409780e60cf404b962f086e118c0d880e7039a18b441541bd82c2655a0c9c5db301a52440bd819911ea01b408d99a302a1061652e8c0131be49020bec011004e058c06d4161b292542c14886f50cc665fc16e409782c205f4039833d08b6549407384f908c620ac21a8813012e06140c9862f118662240b783370399064e039833d08b6118c4158435030a18f440880970bd6064c0be84032a4a039c27c981b253a50d491081bd2876173cb7d8321292e073430e82ef050e2a145d7944b18290bbe3e0947b155a175c81e4287a3e606bc19f91f506da0c645414185812e01cc19e845b08c620ac409843502fa039c27c95252ed607f40b68173030a488427c987b32ae60940ab9267050e149405791f32e962c6c1da8b96815f53445bf8baf07ee3f0a04bc073067a116c231882b102210d431e817d2a4a039c0bc8097037a4a74a1a82ee812f01cc19e845b01ce025c2318811086a18f427c95250aea6224057436d97362d4c5c3986714bd0cfe53d8b931fde2ea20dec0e730364a74a1d81bc82c301cca92833d01ce13e42318827270218b40e686170c320cfc0b092fd08c205f40bb804b007e2614cab96bf04e50cfe31685e7248a171a19bc337067e05440ad8565021663ac9b9433f8c2e525c235951b01090cde073987b32ae60940ab94f10522159402f899a815f05bc2f0918b2b7645fcb0e953d015e0542190c15102b6144408e42ef81425ef20ded87b32ae055cca194f0830b0274b8c815b26e615920bec073067a5d54b66407980f2151c5058a031445036634480d8827754249324079943a0f5a039c07900e60efc0de407980f205f49268073064228e2039c07900e65ad40be924d030a493c09d8adb15522ae4566842515b104ee0be924d13ad01e603996b502fa49340c2939f00f204ec0ca83371156606c0de83370c5a5854b5a8639085a06dcc7294b115d603a416082cb06aa0fac1f287ed06ae0884a0485df301239cc1d196ee830b10d4c13413b80f205ec0be80732d6a18b4927845b080610d409d95ed030a613417781af2b1e21bc43888a323d221ac1fb83d506de0db43fb921d0c522fa2177cbb1174a608c5ab885d280106164ff8a29144e27ec0c28a18827705f492680732d6a01e4927845b086a100c08c8753027660dc47e8e051c22676439683f7175504ee0bd89ff035e59ba03cc0732d6a04ec1778337037a0c84543833f0dc629d405686c300f2356c41384591516351c2148a56867f18b42f695ed104e2a043ef8a57306e29fc53d842924b10c8619b80730c5a58540be96b5249a57040c385e72b5601f4c4d926f336a05b422c939f0f8232d4b768d1b23e24b8402e83212e061f643e981b729621a94c1542ef827605f403996b5249e116c21a833f05de2a1c1ce8a8a85df01ccb5a817d249a116c21a939f0c5a5854ae082ef2e220232177c17d24de5044039989b0a4a57040b68169336a061ccf196b5249a116c21a939f0806493c1ba87c9309a1fe440089450d9a47a41e882ef2d1e2d4490642ef96e62dec1778b6c87a32ea4c1c8ba51e962eb219fc17d249a01ccb5a813b249e116c21a939f0c5a57b419f8a81150e0e7652b8a61084a29ea19fc62d2c2a5ad4cf195c127f64b840b691f12c4a19a40fb971a827701cc316961502fa5ad431c924d02760cdc4e895d12b82061c2f395ab00fa626ccda910d0f8205b422c939f2e0a5bb465a8c711a362bcc8f883b12e064b8402f87d90fa606dca58856912661a9433e413b80e618b4b0a817d2d6a4934927845b086a4e7c09d89d124de28844ff8a291432283c177c3f70b0102362f3808d23e104ee4e895c125c2254c8f84073827605f4926807315ad04ee039817d249a275c566854308660cfcaf18adb0fbe2aa42638a390bb6190c47a88a1240604ec201842d10062ae41fb83d12cc504ee039817d249a275c5668433067e150c2638a392bc6188c2538adb155211741df8a9302762ae41fb841e8277275c5668a390c8623dc36684c30c5e240443288f910d647a447a92030fbe25a44b38623036e0e740b4816f02ea1354564921d260e16bcc0b98ab263e13bc177813a89ab154c9e486d9091a178426494ab08f600a426f97e4898f4934937924f15aa5d2c55c44a7898e275a1e8c3d129010dd60be83752aae62dc2b89376886701cc0be924d15ae2b644eb854d086628e485c88fb124e129c56d8aa9133a2b32253c17d249a01cc56c89d715ae15342198a39217223ec49384a715722b3438385db28dd129e926977715521c8c18b91b3159910ce9268ad915ae49bc56a8aa927a623d447b92030d9a10cc56d882b278a639455c4433a4de4934b248aad2ee50f5ea4f8bf10a7e300a1aac0e92e8501ce1aa83d702f601cc31b8b7f01e210cc5d787e1035e1074b32887110e621dc46288611296169c60e93110cde57cc401859f0b5616946078c1b0e46301431485fb09aa4e245f980770a7e129c27281348b4f01cc5bf835508662ebc20e817d3392306c18b83f7290110ce0398b7f06aa0f5c0bd8433183a1f7c98893d52c6219bc2cf887710ce237c49a8c0f1296477c60d8c050c5224b460a85a724a24f1a2d3c06d00ea01dc58e968717e5)) (q (ReplayFast.packedGroup 6 0x15bc31885250b5e261c4c48b3d166a2d0c944848d128a144454f98ed254514463f187cf0a2116be29284c30692167c2cbc31d12f625e45978b3325462a642138a470b2e51da2a3c31d165a1f3c2a389eb164a16bc2a18b308b5f0c742e985028a8f167c596451182fe06bcbb7880689ff0c742e9861f0a222ca427f89e90a9a191447a9203164513fe2888b2912ee25d42618b2b09fe2a5cb2a944b148913fe18e861f09fd14463ef859f0f9e0c742e9861f164a25042a08b3083ab0c7430f81d5149913fe9eb831c898715f418e8b41276215ca20dc8f52c622c9a191c939063b2d242a3862d169a14445508323149a0c74ae0945b165a4b4459b431d96920c7459c862d064629348618b4b09862d1c2a38b4d0fbe13fc0b493b1254e1c1c5a043239692144455084c3168e0c8c95f841a8a232d2418e8b39131a262c0d89215241e15a452644c396920c7459c84c3149a14442d3caa10b4b06c49078569876e2cb2288c32316920c7459c841b0986293403b93f916961c8429285470ad22d3227fcb49083617542ee8b47098629320a0c62d293666640a0986086472d2418e8b39083612642a3862d169a27c4230926916962d0438e96fb168e14f4383851108e2570c5a2431d969216943ef831d064627c42b1872131362d1cb998a4c864713fc18e85a5064610545a487df0c5a0ef4526989b098614942ab8b47168250445a2856f09ae03cc46892cd035218d227fc41b16910c765a4841b09320c8c2268b49273629345a58547105a169431686551eb63c2c292831d09fe52c45a28559260a169a27fc4150fbe1cb4245880330ea251c2fb88d509fd0c8e1fe83228b4f106c3278a4d2dea27c2191cb490c5a0c8c0e581b115410c8e1918aa102d22d2420d85a50fbe151c31681b1039a2c9c20985a7306657a42d792e731ea4b4c5a385d12f4916be4be93751301169e5a4862d08361264cdb8a4d083665bc4f8432387fa16945a4841b09862d1c2ea87df0c5a2a8419194708b4b2d342a3cb490a8e2ce403e83bd1499151e5a49873104e151a2cfd8fd251115a6bdc8b268a8f1f049d88f3a8a231ffc3969143168d140e311965089ab5fd441743e7b0160f9cc2a44c78a6e176c2819242898705cc20d81c709324a7a258d9b7094f0ff4671445d887a644221bc3b3167110cecf2864686eb0c1c1ba839c885b439414b82b11fd5109625884bf0b9d107e912841f1f260a947a7441f853a0adc7f543e182e651c21ebc1f728150f566428cb3049a30aa1e8c3af202a407c3ae9020875f0ebc3b3876120490ebe80c9016873b42443b2876b21410dd63b1876d212d0db66c98f7109d63db219fc2a51c310cf619e8d670576388a19ec2b7056a35aa19bc337056e0ad46c243379ae20aec757432186420aa415b8ee886433a841588eae863335dc6bd82a91ae10bbe42780d485731e3cca0428787c25ffa0dec5f3287d064e8768da8830b6354a6e974c82f33ad479a82b91b150586cc589e6812f05a491e407382f201cc04b833d030a039ca9284f902c23d0c926808526da53ea0b0c09700e60cf407384f908c654940c2816102f2064cb1981bd175e2a14a258c15311205bc4e192972856086c7c841bd82c201cc0c99633012e54940b4833d08c620940c281792bee5c0460e8baf0ba21f7c1fb97a51829064e04b80732cd60cf423188250896025c039952502d20cf42318825030a05840bc962d183a18bc60a936517e62b5c5cc87bb11c263820c2c09700e654940b4833d01ce13e42318825037a0584311818503263d0c92686e5010a4a5c9b2828705de577ca259370850f05840398193012e549419e80e709f23d0c04286e5252e4d942318169104a674a0c9c185012e01ccb358403067a039c27c8463104a54940de816108960a1c3ef819314722ae4554896928962b54461988902de5ca4566927115a1064e1438073067a025c0de95252cd60614311840302d2039c0c982ef118605bc8cf81a92ad50bbe3ef8a6131262a0a143c09700e60cf40de95252cd6118c4128623080605a4073828703262b6a143c073067a025c23188251515061604b80732cd6100ca928169067a118c41280e7037a05840bc96332c5a0bbc317903326ca674c0c28a39076e2ac20c2c7df0c460a1ca188185128214ec53a41fd8c461f7c5c287f2837b058404b8073067a4dbc04e988f08c6039c0fe97a72e321e543c782712a2e018c06191f082c305840bcd6b5012d05860398097067a05e423180e72a4a4ffcb3584f908063074cfa924f30f6655c5d791031b6200fc3f185610ab61e3c9d281612a322614a7c9245033a15c460a85fd0bfe16c41d787c931fa20020bcc09700e60cf40bc80e72a4a0c64927987b33be06f218cc073012e221cb35417980e6025c19e93ff08b605e4073952503fa05cc27c936d08960c64190417980e60cf422d80972ce24ffc0bc842d030e0cdc073952503fa05cc27c987b02d2655c8819245033a156c3c785fd0bfe16c44c28571075e1f24ce991f316f6302ca068fec866f061c039833d08b610b420180972ce24ffc0bc80e72a4a07f427c816932ae61ec922819d220617f42ff85250f1e2bcc9e9898511ea15c490183af0f924b8c2be99d2864301cc19e80972ce2039ca92976b03fa05b427c9263304a0a0c933815b0f2a08f458d431980e6) (q (ReplayFast.packedGroup 6 0x7cc27c943d03a90b5616a943f03a90a3603981d50cee07dc0f98669051909a6b0a81d481cf039c0ea413b8cc252ea075c8af1166046c911934103b5027e00a81f727dd021600a85e9013e4492013c015267a071c0b890e8804754940ea401d84e260641344015810a3a044e186232b7617844d9846929f2257c31780150cea009c0118667003a5c742cc816901d626a403981d5227604ec4b4923d077e0edc03b896f132e255c1a196332b3a0a3638f943e82770214add85bb0c5e19d433c85a9246a1fbcc3b40eb810a11a4a7c99b8810b630c04286670cf21ef479d408581d6021409d828d0aae669a146d337027703ac0428675051a04ecb8a95d50aa24be489e9161333104ee0758667010a4f6c4d980eb051a04ec226882d1372643c09d8469133e0fcc4e3870720a611c44df428d851a0c2404280eb0aae047c97c80270c5a626c0d89408861302140758557227a18b44ab80e732d65122146c13b01d6199c042846d0cea11ac0ea871f051a155c7fe913d0f0a0c244c9428d827625fc33386750e3e07541ff8f04827726a409d828d00e607544e387090cea199c38c85f0851b03ac03986750cce1c644dc89c703aa0214413938127e6255c2e6852f0aa226ca09dc9a901d620a4075902f010903ae07589a91326270c075808508d219d433389bf1372174c14687171066271c95094c50e0e0c5447a88f711f6422c90191e9124e11c43a694cd2bc226cc4e4899f0e461554b0c813a851b270c4df85d313720214236978311ea480c14693891366630c2b9428d810a1c8c3a389c90fbe104c40140eb938603ac03986750cce17ac38c801500460a342f98511068613fa2f9c67500e6008c07585eb0cce1c6414681d50cf21ef4042801508da11aca7398c322763d32075c5eb00e619d433387190046005407581d5051a22c22f8c6790cce1ef4c6190ac8bd717c40398667010a005433a80230be6154c075871f0bd626e22f9c9b300e6075400a86750046199c075871f0b9b11a44df89b90b9a255a2f8c08500e6439c1a4855b03aa19d4333871f0be226e403981d5136614ec4cc45f1a1ce19e433387bd08d20054a21820931863d322f5c073010a11a4236846b227a3ff484287850a21173606795d28b8f39ac6f945b185220b6a2d7c1b12679169e201881b0fae08a227fc20909fd1696c6981d48b3f126c6a3459787e6503a2b4c2b71ebd151e21794a88a2301cc0ea80150cce44ec61744ff8cea008c14682da85b336ac16c81d4885b10b48728fc1054a40a2261c4372f863bc221bc36906de3c22213d9e50c91106e385940687c302047828ecd276a3b7a16dc2db1d220752193ce9706fe412a185c30b154a2d6420a8b5486170c2c2088ba286172aec2098ab483af1024cd641d586162d1c0ea94d706162d1c0ea81730c5e49bca2e81d6863b188c9c3430b863a430447b86cd061615f4191c7c11cf90c2e997831c83cf230c84641d7a86e51620eaca4d03ae07545a641d783ae15a421d97772d921bec185857503cd0c2e18e91dd168d079e3178c2283af079c0eb8b3683cf0ef42d38b3883af0c742ed978311ea046cb328b2683ab0c9c0eb81d5168e0c740f3817313e229342ed841b2f05079e193831d0c464edc0ea8b470c5e072c0db8b3683af079c550831d03ae188c9db8b3683af075c0ea94b3168d075e0ea8b4702e62934193832313160c2c0ea8b4702d20c742ed817b2b5221d4c068199129201b4401872324ca4a5c18e817b084e176c0ea8b470c5e1ff41de83bf16722b741a181590a4a192c47a811b03ae17c41f081930b6e5d04ce543e1ada62cb2193c1e715410c8e0f383e1064649ec59c432383ce07545a3817307c228ac1918327076e2a5a193d633077e2b72191c1e707c20c9a185c1e70616100c19181f903ee258c21083e512f10c8e07681d5168e05bc0ba81e7063a0c8c1f0c429164d0c2e07681d5168e05bc0ba8173063a262c185895b14864dcc525935914910c2e18581d5168e05d40b780ed03ce0c74191c965152a4dcc54e935915350c2e18e85db01da601408d88f52f05079e0ea8b47063a0c2c37287df0646176cbc188f524060f840f39653241642fc042961d080625cca91898083cf07545a383e1063a0c2c19185db0362063c21b81e7080651f44ba897731e910de0c786e5021a041404284c32c390f860d881d5168e18bc0e5432383aa2d1c1858c7506460f8494592d687c30c2c0ea8b4703620c8cc5e80dd18ea0c744ad895914924b94ca28a432ca603b49ac8a4a864707545a3817314990c2e2888b3909fe0c2c191831d1396290c52383ef18590c2e1f08511167213fc18e98991396290c209830b26d50f8627f81d5168e18bc21b83e1148910de21b851189fe07545a3862f063a5724926895b139629143a587cf148e290c9f089492446616452444ff8b4a2ce418e89f107fa30b459344c3876e25d2191c1d52b922d1a0eac1d51672642418e41d583aa130c59f41d589fe07540c385e90646068a27fcb2d063a174c30f93dd09fe151c47a920327862cb227fc4ff2bca151c47a9203165a5eb42888a428a8f430418e4511a5d25f7418e44ff89fe151c59685110b3e1f7c3e7831d0ba6187c59289410a522cc2288c4c3063a174c30f85110c8a23d49019289166a2cbc1a485610b2d1446261831d0c3e) (ReplayFast.packedGroup 6 0x1c56149871e851f0a4c14742dd85ba075216bc2d703a9080e10181d48c4f1c540ea42d385a607520d3c293034d0ce619c81d481cb03940ea4283850607520e9d133162e0752057c7e32e75024e60d80af144e306c0e9807303aa271456c8c1f180e1fe439380931761074e60d862d03a6194c2f28bf51836074c390807303aa305c60380cf2bf9074e60d81d30c5a02bc03981d5183e23a45d8945b296205a40228627150e23345fa8077180e4c1438e870f19d923362a88c070e3a4cfc888870f1c1d189e3ef89c50b8a2d4460b84010c4e47948e78bf5127a15444668c0719523042474c7df138a149403981d5035e24cc54385c5182e15bc313893917ea15446038c11019e23a249cc9c50b8a305c03981d507f21f7c2ea97710fbe47e44a291e92cb6301a499c07303aa4a445c045899c9e204c72045878b12504c2c3492d8c4e1eec20a87df23b524ae9cd8832924311b423045c5ac7253e40b985c533b923f629695f90b563ef2475c2b11bcd23866bb82b11b0922cecc68a3e914f0a947db48a3852e0ac47f144ff80e613fa450d157324d0c860e296da811b0c847828ea5055a3b7a00ac0150119221e00a98c88b8b00542e24355802a0d521ebc01507ad21d600a959290e30054a6141e9802a07a2433c0152cf9218e00a931a86f700541bd46bf802a1afa06dc01501b5217600a9882906b0054ca241eb802a07aa40dc0153055201e00a97e08fcb00543f24805802a46d2400c01528551ffe00a91248ff700549b947f9802a491a3fbc01525c91fce00a914a8e9700543a547ef802a618a3e5c0152ff91f1600a97e484430054110415f802a057a3e1c01526a11d2600a96168e5b0054b0e4719802a4fb206fc01501bd1c1600a91488cfb00548bc4675802a4a5a084c0150211134e00a84d28ba3005497345a9802a4db22d2c0150e91140e00a926688c300548f8444b802a497a218c0152461106e00a912c8707005487442b9802a43c2146c01513dd0a2e00a90f2837b005433e4029802a00a20a0c141181211840a08c01015e007403981d50e121f7c0b58a7a828302bc0de814108e201cc0ea870b08c24bf4b7d984700e6075438e840120a5050605781bd0a7a01cc0ea870b0282611c2308c1915aa1c743ef828b18161564200905c851714f4245907d16f506f697e846117de02bc97e801d00e607541458a7117d61c240de428b80e60754057870b25fa007453a8bf9037b1f7c0b541418b5e0504217846920d61b9492692fd308e01cc38e828d037a56dc7ae90b50cc2442a057d847051602bc039840103a90a2e97e8bf4815f4bf4c2384612df601cc0ea871d180e305c238870f20a5024e94491d92cb502164488eb3284e0e0a00ec01500e60074049816d02e605c42368085252a02bc38e82b9068620d416d828b07eb198c3398704857301cc1fa81d4815f0d2420d4085812605c40b9801d00e65c8404385b30b6a1f042188463010a106c0e181c5015e0ae48a7871f0cca5262057c431003a06f4049846d010a05c4218841b003a01cc85a8719015e20d2042c431002e024c0b8801d00e60754144844b287e021416c444b80e60754b419983289d10c604981730895024e049846d211a01cc218401d80e6535c00e8431a6de20d43e08e84803b535c0db846d08620074225c7c100e60d0c41a83490e3a0754864898288631cb499e441b88c601cc33a9683216e20d42d482d887eb541416c8835013e5c6200ec01508b610c42018463249e11b40b681692ed6535c03981d52d9a595c1fa85d12e424a5433a9683106a0b6404e801d12425c621fac40107ea106cce987df2f4a300429d8bee87eb10041fa841b982a53f460e43f5b3a6140c3ef87cf2f4a2e5a057c0150cca02749ad936f02da0d24b7280af2f2a4a5416c40af802a4dbc9b696712cd62094225408580e64ecc350869d0cca198c02381f301ba021484693630e5a075408f85a50e321f0c0cf88350686106cb6694ef015e3f445a887090ff502beb66807303aa02bc1fa91f28f871c6403993b30d3a07540a498d28e5b00542f392d32e42052c956471980e63a8a2d2c0730e32471c2d2471980e60d0c41a45a580e61c742d2470d8e1a3e2414e8fe28e1b0adc1528f488e0b1f0ca4c45eb8bd6654a371c07329a517ae2f582b70576365a36fcf8d04964a0a352c29719ed19ee80f8ffb057636ea33cc8132b0906f603981bd03a919d603981d5287a541437a878f2f550ed61da8b8c8ce301ccc6d81d48ccf126436f464b88165ce4562464987020df47bc46378d3260fa31ad2f715fd187e00a99b28bfb0b2c12b95948bf700bc11999708be701cc2f981d48be317c419b45f39e163ad414e8eda8be3579c0c245eb9f0a0ad46ef4337866e5c9221acf010576360220dd3fb032a08b4039871d03aa17ac41584351d16116c12e825f0686443403c856d144e424c8419099083635522f5d3fb08c60d0c88680790ada427a2e6c49f110516a68cd97188b33198c33987c48a6b1bf4c9e45118a6a14442cc852d0a6e300a2ccd9850a6b286c2cc85350a7228522ccca1b142614be2a68bfa8a23303450b854317f913fecdf81d481030204790429f9db63ad414f8d8a89f31fa4be9446d8cf607cc33481f90f7e505a235c79305b511a62d7813f029a4b6a1dbc62d25a60534a58430983ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c2ab84030f9229fc9798a5689632394465862d2552065403b84b0934b2394a2988ca9327063446f88cf260229fc03b95fa91cb18b40398829320a264a465c8cb11ca2f4c5938bde91cb16bc83589a502be100c9548bbb17861f7c4658bd30e42155c5e6937516c9232e3168bc30c524aa45dd89a53326281c83585af008a03340b481b10afa0634238848311ca232cbc790e101c22f3441a85570222626c536930b00ee352a593c82329912c966898cf8915f046c457979294a70b644bc943c8cdf05ec3374a35946a294c5164a0180d600a236ec6dd15b9273e50089ce96470f8c9aa4b1b9b123c940988eec962f016404f4b078c025f2a091c123160e35940988e00960f04aca6c4a3f93062564c374275897a5fe4a51411384ea030c58b85570c72626c31689c10226185c37f897d23861c84a0441138c72155c13a80c30c5a2704c4d8b171566553451f81b712fa0b043c281cf0226454c94e4ab39132146a51fca3f0c72155c13a80c30c5a2704c4d8b1703ee1becaa681b712fa1f1408997050cca189c16e8ab30d2e52d4b704a3f8c72155c13a80c30c5a270458b93d901ce5df4c1a986f2832155c3be826d121e1c848f5989b01ce279451f937b332e0c4c6948b071a56126c6934ab3a53a5fca4e0c983034e16f44e042758aae07dc13a89830a3a147c86c85b7092a2564499800f313618b420d86510f0a1ddca828977286909d613a89478aae22662db92d284eb155c28e82750aae663a206c0e904020b7213ac5570a3a180437f85e50bbe09d448294b1019a27ec5b98b6d2bfa2dea13ac5570a4209d43be87770f0a179c2ef85e50a3a180437f890529625df4b7d8899081a3b9422a8f0091333b8c22a8efe881b10347508ee91dce092ca90440d86260c161de89d084eb155c58b954f25be0c1413a88990822104c206965f156522661fe904c860b179c52b85df0bca27ec5b98b6d16f601dc29f8471262a355a13ac5570a42147426f984b089a2c5caa784490806179c96f872304ea2c6c54589d106261f7c401894711320c14b674b1b8aae2c5c28e85210c0217942ef92df0c2e2c6c3bd82c10676073cc6590852f9d2c6e2ef85e521f62c6c592845506262c8c82c4b259c72404c0788b23b0ae288258dc9d70bae0c4c8094b178aae18e431692db0b5e41ac32980c30222011439085b3034e027c3e082c515eb058ca0b431995ea14fc57b42ab962e0c6415782aa962f0c6476f82b51d412c3e66d8cdf045e3362575cddf056236e256ec0b900c600a256cc67d07d92b466c58f3505663bba304c7a50c121e7a42ac50b09c118d6b6f8634895f1a54257465b89d604c4001885110aa242c41f865a958b21f48684abb9e02360415a8eaa8b3b046c47a887311aa5a142ce92ce8ecb2aec3b2876b21552aee84d875f21390e1e1c38e88956b5c1408c84df271213023f2c44b2f021f92552cf81093e340a550c44b05f52a7e1218d2a953b16343e0406980d2529a54dd56d21612a660b8846127221ffa287c63b0a1d2a5e4508878952b00fcada94f082473b946c081231c1516863f086230b412a4e8a7869b0e292a261de8a609503039c1a0815a94e31584bc54a4d82ce00a2032c1750aea1cb441a806510b90dee0d8863f0dfe543453181e3031e0dea525c7b92c722ab2524c0e713b1291e33f86ab04821b1a453c697131a262c16c43d187a2229c80282971fa9229e15888a687a3411c7e2829b1fe90e763fb81e286eb0f441ba876907392916023804102a9290e341849f247d03ae20880f101d65b1a22ec3fd12590a4e149845c86ab0a4c8bd4277852609da0eac35503a90a1e149828687af0f5c0ea41938526064a515d63703a9288ea2281d490eb21d40ea41c18382075250ed2ed03a9219e43381d480e701cc0ea4a1b85262ee250bc293267d2856149942494270a4cbba4a0b852661b2102c2930409280e14995a493e30a4ccad49ef852649824f5c2932b290dee1bd81d493d365ac0ea49e7852646c24e5c29331e5137626e81d49037206c0ea49c9ab4207524e3c293227d2716b0981d493870a4c7e649c185263ff2243c293090d26fe14990de93730a4c74d40c78526031a4d9c293237126a6149959881330a4c04c4805900a07524cfc2932f812666149970e932f0a4cc20471b85261c6a4cac2931f35264e149987093234a1c0ea498d852644d24c5c29327651ac614986b093130a4cc5d4987852661724c2d87b03a9260e14993ba80430a4c0104981ae9e07524bfd44903a925f6baa81d492f70a4c88349798526533a4bbc2932dc5247e149891e92eb0a4cb3f4973ac5a075206fc0df03a925be1498c7a92d30a4c64e49658526565a4b1c2931869257e14994d492b70a4c8754959852644624abc29329952556149933092a30a4ca1c494b85264c124a4c2932569250614990b492730a4c8cd49338526471a482d10303a923a6149911c919b24140ea47f98526445a393c29321ed1c7e14990b685a30b440ea42cd859a0752100c20103a91c76149913a858b0b140ea42cb85960752167c2cf03a90b2616481d481d303a40ea42c7858e075215fc2bf03a90b0e16181d485830b040ea4285850a0752070c0e103a90826149820886970a4c1a5434d85260d321a7c293069d0a2614982888e271c4c0ea43418682075219dc33b03a9) (ReplayFast.packedGroup 6 0x566c4b181c7164e49b203cd53722621164039834f2efa09840e38b2900f205b44dc8941232249b203cd77d0512071c4c18b2724da257c4aa94a500f210d414489551306257c03c94a51e410a26316828926792ca603983a9225e4e2c593c04b02c6614c4dc44bda18a3c3c3fb4289a96206d414440798a4a144425e807893c7278c60d8b0d0a8a2782591cadd0411024e320882701252b760258047038d2ae67c182b7211d2ade7558f21056e3c02500c5c10b7a15ec5004aad8b6e16ec035433f9c5e64ec15b833e9557654455582a5056e3d1a555cfe1053a3e12544ccf7054a340219fc33f1c5d2a0e6ef82a31fc129c601f838294871a740258208945728ac6d782bb1fc528ae15282a31bcd28567f39069053a3e3a280c9a9036e1402504cdeb20d20ad47c7415f82be41aa4e9cb7915a603d4555499393060f744ae470d8e1a418a4c3c70f141111ae235846892ef0a5c6dd4975854a37b24aec983130e46dc14449458dea160219ec33d32bd24ee00f8011311524d60e88979038d24b6c69892d055e0aa414b8e9f03a235d2496cec905460a746bb81d11d41247ebec8ff48a8f151c8a048e5807a01140cf48d19282199485948a5938e003cc244863923e0cda3a5c7990f160722263c733098d151e21681d1235d10bea3a924d036201cc3a5842f0a8e3c3c50a47d38706072a2d6c0bd3269167606494a105a906360c692ef1b1d14060e581cd008a25d20edc4d70a52104407e859d03b65f8c2d685008f9710f4a424595a79215d42f096692f521f4c43187cb0b291b7631098a687c707d436e417d803e05f2143c3e3050d222619d8a2a866b08ec19a481ba2ce11a2401d50305a91f760188a428f930d1c53847b5847e4af23b7c527206119be3da8b228baf07d456e44dd8e26137216bcc2f05ad1606c9a807288d350f416941f983f21ebc0de444585362222209c23b31cd0f9e0a0979c860b5ecc40d42dd81fa1ccc1f341a9afae601208ec41513a5030606092552b560c140609255134a56acb9f80c12b560ef452b83fd0d9503060608113023a113423487c90c5a18e41fe81a9082a04641928c470ede39020d4d2a9089a11a43e481a903025cfa0e4d50505b906a61fe862d155a1f04a58937b0bae415a060c11d089a11a43e48445018206a41fe858115aa5744b9f40c1818211343fe84690f9207247478449023a18b41fe86cb077a27442f3989b27161e0c2ab879b2962591c8f040c188d207240db97d3023a0ef452b989b241217143c7879b018107260e4811d08d206dc209989b24121e3c8fe846d01831f040604325afaa287cc1889d6818318b40608269002a0c9477692291dbd104e0e487dd023a113423487c90826155c08c866f2faa380422a8e048827113423487c9023a111420981c90fba200c33797d5114a0c4c52b8aa916ee05ecc028f132ecd229608c97d507fa38c2401c44d08d21f2408e8445082607243f587ed0c2a1f740db862d2a2a234428f87230eee200c16a894503e647a43e2944711492346a8a96d92c4e1f144528a1705b21a74a1e48a5889a201416a82030c69072630a87dd023a113423487c9036e18b422287910f0a1e6cc4d88a50b6e17942ef851b0392046433797d51c1638242738e0e882710542098aa8914b1e6c969466f93a2287c4eb866f13f5047631684692962038c2b192d30b6e06dc0e5872112e65ebc0bb8163023a044c1f6861527a2539c3bb98d2823b5ebcccd844d0ffa11a43e4862d036e072ca5880dd12e618e42b192d30b66069c471872101c65ebc0bb8163253a04743e085bb0b724bf40ac93a9282d1f2625891f72f5e42f2234c62d0ffa18e43e4906b0b5e06c425895e901ce158c23492d3142616cc465888728be23423e4c7c91512239422283ef114a56fc49a836f2be12396b9887fd089a2ae41f984471df91f263fe989b2f5e1e6c258844d088e113a22ec603232911163e491cd2f5e12c43e085e718021ff4226961f08ba05a490481b7156e3c449af844488bb117456648e388924d12468c639128250fc8a78714919719a40f986770e2a50fa3e4d2a9030247321bdd50706f506a695481a88b0b58c45b641a98fbe12c45648be9141e18a42c281a91a1915be9138b6c835326c45f4989b0b8a4824292855717de06a45f6856f11a116162588ac9136205a41fe83bd125a29d42e28bee896341ac2d792a902d2239446589a510460dec258941117f22fbc4d8815f08061f7c1fe984289631f24258837b134a208c47288cb20d616bc022862d25521f042ea88e331361e0c2ab879b0b09238e83589a50962208c47288cb02d2238c8fb90bc91c76134ac145d588da06c404d94351069161623685d5008a05a407688e302da2b741fe87bb0b0a41bc7d5900105d62e0a471d9b7132629ec1fe996e8f9312c41bd9411134a208c47288cb20d605a488698e111c624ec8eb8a2889630dec2588a2086f7269441188e520d616bc022862d255218e42ef87210aae1e3c3cd846d02be1f24c45806506f6260416a99792bad0dee2ba876f06f51f2607080bd12ee0b52258c9a511ca232c95481b10b5e18b425880e101720ffc96d809b0f3666dcb0644b1934a208c83585af008a4aa425887c931364b5c9598557180230642018c0b0fbe66823e4d06b0b5e29ec541895d1516177c390815f00ca)) (q (ReplayFast.packedGroup 6 0x2eea3e3c62b261e06040cd462ba7364c3c0c0807d318a03043dd8c188b6318b431c81c905aa070c064866f0c350ede3fc8db882eb18bc006817503a50b7621482dc83a7071c0e5949d0705064e390862b2202230c2368675002e4fa40c980190f8e17142ef985303a60b64b5496e08327177c31583b7029a064caeb8c212272198c2d84193ad5a0a4416d819306725072147d95911a214ec4f041618c5a5fca03dc663051d01d64e780c102c201ec508807514ed243672484e71c8523560238a1691a32c144ee8b02853b34f454482b7053a347a03dc161305201ea45dd89b0f3656aa445ca07018228a22f5c79b0f2217aa437cb130a7e2c2241ece15024a362a40ac74f33a11f4e6518c83056e32da37dc3ff140d1b8eb5696888d7f0124b4c4671849a08d468846319eda1e6c7bb4607b2ca28522fecda11ba264b46e743b5876a0eec1d98af0876b0ed457f45bfa2be2bea2d9c0851311165624f8909121a22ec4248c89019e45a22b6c073140618b43e94343a4960d0a27fca8d03664cf21a1c343003a198c27f9659328e01ca1a1c46d0685118e1518eda8687118c1a1801d0b2a19c21a1d1ed068615b22cad65900e6257c4f843438b6601cc31e85fd26d2011c4f586bf0686622c31680bb102a11322b6c56d1032186499e456d80e626548f692370c5a195c99e8b2315ba49ac1c182571559159623988028a0f235428344738df61bbc16a445f87fa275222dc0ad023227544e78cce82bf057c2d7444d88be021422d41a580b200a208ec1a5023a2742217c61306df45c41c1427f830e165496b411d81b2047449b41a5834a09fc1d989cc84ff1f7cae48d251441069622686410ffa20bc0d289ff04ef0fcc78541a5b132274206cc7b901b1041e0d786310c464e5c3f088f5107a5e0c43789ae81b358e4886408f90ee1c8cad340118b8216cc00881a53035004637180110596083400880470aea15ecb36817704ed004600886132679004606c80110aea183c047913718020dbc2de827f0aca16cc2df85c10c0e15b4083852309aa023c2ba9137195d0dbe2ba8c0104fe1e6c657427f994e30dc61e84e71871036630985ff01b25b4211fc26306990046008823f03a2576211fc01101b325e416640118aea15ec06c80110aea023c89b95d9059609fc4c58c4d0cc60a949ef8c56802300442ba808f226e08fcc438c4e84ff26fc165423f8aea15ec06cc04b02ee184c2ff966d2e0e0732008cc6b0aea023c89b801101b2095c8988c5711a25764bd8842f047e325c1b48c90847f095cbd8913118ae00d4277827f047e323a06cc5750af617042d9891900960364b65423f86de328206cc919002209844cf826112825ec42ba808f226e0afc62b80d908e611c411f827f085d08fe2ba808f226e61ac11f427f816a447c426888b04fe0f2c3f88c9492835ec42ba808f226e250464b4919abb2004630985ff0022072c165871f12ed0046165891918ae00441528c5c8023246462b82cb1926326c1e583ff1742004465b49198596011c0f99131017a24644aa8663132a28024bbc6130c224f7c1f6496392ae0b32496c57526c523464968c9b054e30ca06cc8d1192e036461948d18fe232b44688c4092831fc4656423f992e32646198c8709de08fc588492d854a0a8c61e48d1806a13bc90d8be28f5b09448bb44d381c200a2217cc330fe231021ccc0cb0051023e04786130bfe073206cc0b501b1023e13b80470aea15ec2e081770f5a15d42bd804702ee07cc2de85ff0b663b64c468269011e118213bc6130bfe072a00ec4d30dea01cc00e842f04ee1c5434c8398885f10bc042845e885f01cc217801d0555134e03984d3085e294c21781c689a701cc269869d16460d14c5f44d3885e134a431cdaf12ee3732415c6770e291fe67fc82b51ead1d3e57a8e848d4b3f24cbe8ff88be7128491f4511899a568c8ba84910ce9116659282a90d4a33e2217d415085d0e661cc8e84885f0f84a0a81d10be510162eb827087cf095420243e1810a0d240394399b16e505a1a4c92d07c10216042839908b20f9a042c399002210bc03980851352218a042c343069201cc04298bf066d0216c899777010910be0088073030a00441cc834900e6660cc6d4399802201cc1cc842f0ff22094b4898da8a03147428f84930f0a1d3a217c39900e626a42178073073202f428889833226140451f879b2c86280cb74451180e61fe441285010732004441594150a2120ae22c80730ff2209400898db00e6279cb6494ad29311fe61cc80110ff201cc33893df135206dc05e8727130631b4a86947f1d6514462b58511156d1fe62808791105514064148399002218b403996910a0219c2269c18500e50ea6a39887109a50e661d48073073262fa1d4c07300220cda1ccc01100e60d3e3c88336802300441a28791073201cc76c834e873301cc1a2820480f3127c64480311afd0046008801d95ba6334039401180f2095c00e845900e62344008969b0ff20e62008c0790686007403983a9003e0044c4588b0875301cc03c825708b20ea4468801d2d360d94332898b1161234603c825704c211640398951009623441d4912f02c64e2c73794b702ed234600e845900e6250446883e49283116400e807300f2095c9108398869f22c4039407980e62b7475b401d88b201cc03c801d0686) (q (ReplayFast.packedGroup 6 0x125445d8321014e4d7cc60436185aa230c26e87e92eca1d1cb50888908962a8441083d9282e51643df866d2d3a1e5429094a3092a05b405341e18e8e262c05c89af0676230c16a836103c21d5cb8241e1aeca15e419d81e104d915e63f4950f087a60d20f0c4dd0fd202e43a3863d0da21b5c3f7844b037a1e5491588210af25ba4be883d903c21254300922f0b9e2a74a2d4361935e0cec16a8073131602e43a38a630dfe0d849ec95272fa209b43ca8e950fcd0d864d7833b05aa608437f8a630e8e4cb4339833b1186262c31e840d036221c4a86857b28fe0c841b08372935f262c05c874709f608b43fe87591e0a26bc4aa860705aa107c374879b0f2e2aac38686a90e6a2474485955b09420a7401e988a935f02e414996273115262e0e483370675234617580d69127553c41184b102320c947274859864a27445078a1913ae287c4fd84110351214e042882c8e371e1c7ec4511802a2a1a092d1ad1126214c05984fd024a0344000885883bf030c0ef83dd22d90f4e24c83d2890b25941624343a2724d8c1a1917e876f536c1db82a9055e365a17ec0e70e36052409f814d01c611b4cc194410e2a1e4428886f50de6121428f84011fa6393c838996320c20bf427e8b6a8fa70374073854713161f4c20f8ca5326a18144c187272a1a0c84a3f8e848a8f039c23686630a8e4f7c1a38ed931b6052409f814d068e198c9ef80e70ef61e3434d851108023f4c727907132c64c2457045478a8e198c06e97448a8f151c073428f851e23444ef854916192456cb98e3091bb107c49981788a9f12843b0852505820b0c6c9836d1ee204bc5f2854f11ba24524cac12f225516b6023871d0cc616b41a449939e123ccc1588eec811719d40b780170115257619b808d12ba5a64c6d495d866e011474246058c0a184c0db895c92eb25d47f582bb1b6525d61518974931315142a18c1a92f3127c7f24977893248420d2c03d01720692456c14906951cee17e91ad09fa22b439d46498166166a2b6c56d214a428c3af90228b3700cc54d456d8b3640a43ad8769205913fe0179588847f08fc166444d8cd219dc38b88c2870b18b4b9a8904868716e49c6401d803a00520e9d255127506fe134872d03a505060e399310399040e3248f69070a412a025c01f1306257439381bf0c3500760428073003a040c025834302822a3449d84fe82070074236834302822b742b681c6803b0074042862d20fe606c0398639089a040cc6d443194361c54218873f103125cea748a8305760a946d6495f936e33a24a1d09b212a1da480e48cb973e2afc533894316b9167e2cf8ce920ea127c83c459f8b3e350c25090768b3f12742cf482983ee232a081c99300e5040608080050205024e41480928b6316c40ac4945855e331248cc2b1057632fa431c91910c524de49b876b33dd24de82d87691ff1218e7e88863204d24667e882b1052e3fa2431c2a51f7d16067dc82a31b710f8643191bf1f75021649b83e1017a02140398945011a011c48c8580928325044af82af05463b224afce711dbd25065d38d76926f01cc042801d11c323847828ee9055e3612470c9370576238249bcedf056635ea48cc6630e39241688781cb02c65022472c5cf296e12b490848bb85221d54a2848a39d5a39e41c78f2c904f28bc51847f9846a6072153cd19054e330a16bc68305ad1f1e5e48bbe898f03d426347659bbe37743ad8de08e173834708875b1c1d1b2624a867c8c570ecc5cc45e7b20e09b22d8c95b0f41020e24f94070e16020a282c5050ece1d847c745059f0a1d6c7c3445f80e62b7c19d8b62851b4b1421f818f05190d0e4138342881721c441a439fadfa281a034c0690b9d0dbe17988b686371eec78440d38942034a16bc49f0d5616543644193818602e416b40278eca40a4816875d2039008e316863901ce25cc0e686130c32009c0cf8add0c5a039c0e68027061206cc011801507060c6c0c981768637158c540805912090b4e20185050451067e169987f03910606185864b080e102c5c140278c5a25cc19c88aa802b56acc4d85e700fa18b49cd930f0ac622ec3c785570302230c00a819f0f8218ac18d977d29623534013431ba82e16c4650837d1901067e2f3862d0c72071c0e5960b26f2067c472836e802b4e6c45d95ab31361e3c46185e70c5a18e416c88e5002a072cb05937906de067a00ad30f03021f043158f09273622ec315930f03021f04776989b2736158c45d95ab0f1e230c1cf844f0f0618ac98781810f823f5c16c88e50aae1e5425885e70c5a250413487ff002a551418d845f15be397c11d8e2a873f18ac9cd930f03021f0445d95ab31361e3c46182d911ca5bec3ca85e70c5a246403687c70ffe1fe478d839f04d2127c45149198c564c3c0c087c11e1218ac9cd930f03021f04ad5989b0f2a0e7c22a89191e590e7e315939b261e06043e088bb2b56626c3c788c30bce18b431c902719163efc152836904d23fcc00a8a99073e0ed248cd89b2736158c315930f03021f0445d95ab0f1e230c16c88e50aae12c448c894108be24da4a0c2b11e6524de315939b261e06043e088bb2b56626c3c788c30aae1e0c2b184b10eb201f43168269002a551418d8e691c56112412886a905d60e4444d49198bce18b46ae87ff056209a2461c1f303ee0b523fcd30f07fa) (ReplayFast.packedGroup 6 0x1e14192c1c92c8e508a12ec0d7004209740e482d503260cfca118f613245097606b802106da0eb403990ff0f2e097416d84790926655212ec797084a14d465840d780421d64782825d064a0db403980d7075a43fc3cb8527084a14d479f8fa91f4a3e9c68584a131d114d605c957f22ba5e2481d95150c2a4cb2293cf0505b611e420f8493aafe4cb4c1a441f9e7e3ea47d2854f1b410eb67d6957f00c64f9cb74902b05b50db61a5882502f2107cb3389a881af0c9412e88930ffa1d6478283ad01ae14943cd87990c6241c46a090671cc621e444088ed11de124cc7f8a4681af0eb4192825d0ffa1d6478285bd0f2e15fc29a86e900a2035c17b85270c6233ec7b78f4509420b041b645278dd2035c17b85271a2a0b042bc45278d161ba406b82f700e6398c8c9911b10f20e4447684930a4e3f2416090bd040e652a293c52d0a4e17ea2decf7720e241846a086e92dae61f42cccfd30582374a29ac3ad064a09743fe87591e0a14d4a4a82c109f615fc249891d123620e44468afd1f923d147e598111a2915fe7b9905f20ca604469f4535875a0c9412e87fd0eb23c1416d8bb509f6137429a887911da15e4249905f30224192249c6e9092515e669f8d391982153e374987c8a6b1a2ca989539198113763188cfb1ee6153c7b743ad864a097401088931e0a0eb43188f771ee614941478797093210947b7836d86da2f821d6c059064a097401087591e0a0eb43cd98f720e20b6c6e986e9176a54cc2a9906d008628321d6c059041e0c9412e80210ffa1d6478283ad20be418437486ad0f2e109416d8dcb176a54c427d887911da1cd21d6c059064a09740108893075a1e5c21282db01862ed4815828f27921d5c14844258c7a591c9ec95f52afa17a40ff848d0992060c307842510224aca1d6c7591e0a328c838879d0dd261f46e9964705824f64afa957d101217a49e486d5030625ac2259292864b09740108f050e8e1e143c087872a823ddc46e906720c23eb4c088d412c8e01645da82da84bb0c9412e87470aca4a3c08c425d85aa0eb40c981c903c200843fe87591e0a0cfc12e84dd02325ba427d80511e0e1ba435681e90e6a348c76b891c89bb1d5c0c982d5052211e499686e289271ab439a44798fd2298a1d6c325032a07240f082d500423c1423c83ac867f230cc7b96472e0a57d43d093c90daa0cfa23cc7472a82591ca4a8fad1f323cfc68580510f06562c1b0c1331f490c9616a802106c20c941d6cebb2afe60d4cf68a6326590d860e480212afa078403987fd1e0a0974345832506c23ffc6919193072242f21b0c3611a7e0bac57643618eb201540f48f06864b072416a88c30e8e159408c9495087a003425e425d8ffa1d647bb8f5319f601540f48f730f06204c7b68f6902660b9c52441e98dd22342034c7050759015e37486ad0e2223c439b40018e6e0004562891c807341c47278fad006f015ccba40219316008403488c305aa02f40f080370aca00e4206815d836e05741928e0482bb10f40f540398e7e04641b0843d0efa1b5c0f440379316008403482d5006e0d843d0825d1126078405e88c3045a1ff43ac8f05081a159c24c803902ba12ec1a284791ede386c67d917d2ab511e623c8e4722b634ea23cc68b0dd21aa4aad8907121223b443d87372a7265da1a2cf531ff663a4691415d89323c140ae8f531fee3fec0f6948b2ab5057637487fd068a0bc40ae8f6f0d525634aad4345868a386a1b0d6470bcd0d167218e4d0f7611da0aec7fd05e205740f697b720a1057644088ef2ab63c0a01cc499007202443a7802880733dcc7ff822d04da34fc1f18e63005e392c43f88492b9500de12e8893131601a40f082d511860084116863d1e0a1b643a485670192057401b8c9f20be3dcc83790550642139c2bf8478806f262c36c806903c2057401082d50192230c3a4822d0c7a1d6478280371dfe139c78040378dd200dc7ba8c791eda3dac343832100723a0c7498912806f1a2c388891310fa43440f68037192e0c8219fc291089648aa12ec02100d20b544c580c9017a18f412e81b10eae14d4148425d804201a416a898b03c2032420680bd118618f43ac8f050232097414887e9036e64f212ec073045a18f43fe86fd050a51fc169950d070601447028f071dfa65d4220821b1d75078616a80bd0c7a25744c18361326901a64c5833b12ba124c19d895d068a00844c588930ffa1d6420f878522b21e5c3038aab0e1a1aa478286e9045a266419f84fd0e721cd448e890b2ab61264250849b25560a7412e8fa28043262c449874703c25a84034834506762574010893b2556124c20f833f22b21e5ca51803d15563c1414e99630252261a249c63d017a4f7c4c183618e4e18142cc406983c25a843a3898b11860b5405e83610af25d943f48069271e435c2dc85c90faa1f44290970d133606f43ca8601291e09b485994b9001a006496a919726f901a6449898b03c20d8416a88c32d421d1c03485c90faa1f44408899b037a1b5ca794069817a15e43a382fb00d2137429040698e8e02f42bc82fb07b25d94986863d0b6e172c2de8493092a01a413686d70f2a28fc28f83d70c0248bc0df87c08af31d1c14886ff0dfa266c28f85c9103213763ca827286c30b5405e96a10e8e18f401e89ef00e60d8414886ff0dfa266c2db85c90b7a)))) (q (q (ReplayFast.packedGroup 6 0x78648c8d2c8327064c97a8dca83270aec575415da02e0abc6ef4129856215a206bc9752531034e3c28f6480f3090403c4093878e0e5c1b740579bb60a8c7ee403982560cd201bc759006e024c2f692a527f256e4b7d8a19141e288445988d2806f00dc411888a806f222c00a8a072a9e18b492d84b110b1008600081f30e7e1d1c0108039006e04644ad80c3304208043fb9252806f1d6444980010e861d1c010822d1e1620943be8783102600e49fa803727e2015c722904305da515c4f9405780024fd43a388931e0a034c2758057208a391c1768b6e81a735a40ae8dc680af3c1433f822d0eb20acc32d40379e0a3fec7fc8ff51b6a13ac01b8e3100ae3e64b8580d31a45015e17f8b6e806f3c1433f8db51ff2641c01b8f991a4663c401685f280733c2c40987830efa00843a3800111261d6478282d9008e00e47fd8ff90cfe035c1f1803700ae3e64aa38d2281af3ed47fa8ff9045a38c417c89fb322e09647cc91150a6615245ba40399e16204c3c18f050072035c14d891507a23f24176812881af00e478588130f061df441280210e8600043ac80d52e16645c0c981e10b120b8406b41e185c627ea0c9ce2d1f8a057617680d788a627ca06ac0d51f9638b47cb8fc9025654a206ac7b705b2011c1168f0501aa3e9406b83311c51035e06b8129825627ea06ac0d520b6391c0958911228d035678286eb0cfe1aac2098445206e12647228981121900e63a382d91e161df4000804707c6008401b8270804300040108073104a2b44acd842c80431d1c01080392a8200dc06a812904a664aa094c12904723eb43be8fa6825335043be8d3a81ab400c7cc8d230efa4bfa01cc0210e86000401c877d0f063b7c78180d513f60c3c50340d79c525c2c66740d58476645c06a970b1c5103560958f00807300843a387430002224c8018e4f00720354833877f20c204ac4fc89f70a5227d206ac25304763504b858fac80430084785403985d20b8c7d68fd32b0265b4ab240218e8e1d0c00088931e0a1df43c188130042550401b80392b362bb468389e500ae57141b04057923e3e6201cc03731e2279201bc0592c8e2ed416c402193ca4fc4c8b959b2e161edc56f8ae515d214dc7fc8e451f4a416c7e4831f0831000644987fd1e0a008406b80011e16209401b81c903c200e4074815c8073224c78287fd0042035c0008f0b104a00dc01c80571c62333c122960d13c9015e449802101ae000478588251e0a1ff401b803900ae34fc7ff8245024e279202bcf051126008406b80011e1620943fe803700721a2c0e481e10eb21ba402b87a132460354a9c887910f623b444e8cab068a3fec24c86a9323a159a06acd2305e22bb202bc8250ffa00dc01c8795322e015c6918d3905e20e344ec852128461254aa540578492279201ccf531c3633ec7b9812705e227ea01bc7592f3e1e148ac834b006e18c470d8f730e7613f426e8f44806f0d2c01c80371a7e333c69c86e90d521cec27e8d150e6a0b0448d82ef198100de1a5824d0996220447780371c963914250955a806f09341a5805300ae00dc82f40578696132c44088ef107e21e4476824d060e1ba43548be52ab61cdc39a862909460c0c07a89db272a278201cc68b1c8e419482d86e90e763f2c1608dcd01aa13acbcc4037825213fa000c021000201740c995650071000601b800101ae008444987fd1e0a3eb479f8e29104a015c7cc82471f4e1df43ca825d1f520e347d240579f5a1d64bcf878522b20d2c7d38fa91f4a1aa4374873b09fa3e5c39a82c112360bbc6d040378002035c01088930ffa1d64782803700ae1e14412915906da064c7148fa91f4a107c39d82c11f2d064e31e95752aee1f5c330866d0d7a064c2bb86030c2207a457989b50742505c8c687bc83d301740f4820f1d963a12107c5e3315907a601f819d0149064e02e83a507365164a0b957922fe1ef202bc63d19463eb4ab3957500ba55dcab996930f3a1f5c35e83a50736173ca2c819d152900de0e4803d0002035c010815d007238a401b8f98807355d48de9777100500de57682f105da3ea48249575237a10ec401400181ae1ff43ac8f0500ae00e40e481e1007a057413a8001006e3c1a000ce4b1c621ba435681e905d600020aec1c905aa02f446180d70e8e05742b24039841e035c3fe87591e0a064c1178f771c9e00e4833878711ba1aac8308aaf1ba6644c1e78fd2845f064c10780d70042224c3fe87591e0a1e14412915906da08bc3558275064a392c82f8aaf0bfa0b041e78fce864b1ba401b8e4530fa35a41608e2d05ee2ba44ec85492fcd09d670d80371ee5015e02b8193075a1e144498193075a035c01087fd0eb23c141b6807322b208bc11a86311c363dcc39d885b1e8a0b046c9422f9c8e419482d885b0e7637341608fca8327035c01087fd0eb23c143cb87990f0241c4727906106da216c39d859880af064c13a877d032609d43ca81c903c2083c06b87fd0eb23c1412e822f1ea6554c7ff8ff90d16015c27395011fed08be1178e1b1ee60e347b64275b076400a12ec1c9007a230c06b80212f8e09d20c9d4e51ff608bc7b740d78042035c12e820f064a10940e482d503260cfca11442581ae097410784250f2e6552212c20f2d650c961078747064a1e143c083adb1423dda12ec0d7004209743a395411f5a) (ReplayFast.packedGroup 6 0x185c03980152811008e03981f3034a18e424a80470ff6012c4538022809715ec02582c4892b155c24a986b02b512563cb865687d7496c3be8557091a146c36c934d0c2e1b64bb181ce86f707cc145835d10e906962ab81a50f121dd432c86570b6e51a21adc073088e06042cf425d80e60fb41f58359089106962ab81a53205074e12e851e834b06943bb97a30aae2aca0d2c7770f2206948f58557316a074ca0a836d330e1bcc55941d380e606943bb87912a9e155c16881d301720dec4a3851b0c02185430b80e901ce00542588721092a072c2838511100a4a743e0835a8a23549c90c450780e6005485e44958aae1ddc4a3998f0a350dee03981f5297e243c4b680c112e1074e2ab8777332106960398557092a00f40d2877703a60dec00a80a686f712540d287770a0e189c93c93db06f64f62283c55703a600f427f8a1724f1074e09e9990834b12542ab9153034a14449ed81f305a24d4c27f81d3100256b42db8658834b155c334862703a60694b7892df09fd12562ab85290a4e189c24a915327b6141c29a84c1015a0cec3d184690eaa5e1c0b045358aae3b0a283c5270c4e155c24a852903e6633c3d18745100a01cc2ab804122a64f6c01b89a5002a4cac28387c1247242f224ac0730a4e189c29485570f221ddc18485350082005431680a724f24f6c9c4805909be1cb420d40a7814e4cac24a85208a6b1e443bb85270a52155c234999100b24414269902a8a4f155c29a86590cae16dc30093190a361c5434e85268a6b155c3c88777332214d434e899708d114d62ab85348a53155c294869d060614d638a8899263114a603992df0f220c243bb855708d2008c37a9935132e003c00f94a28a4f1dec9a145118aae144409e8659160e195a288c0730aae454c9ed84ff059e00542ab915327b64d2c056450780e6553c22381810aae4024728812b20f513fec4d894a88c7118c6c544dd9cde11a2222c78926850f8e039882e86370c6c7378eb28637020c73790ef05af072ca2c81b3036e44820dfc62f037d08361fe831a818b18bc0e281d128b218dc7424083888a1374222862f01060314a3f89bf27be636a062c083038a39f2041c07309fe111431781c711620cdc38f899f12a244c4737820d131a08b416b8083326a50d4a41807d318a0f8c7968cf11e3603146c4408387f60ef477f8f0319c6635c04142d79b0a3b046768f1905ae3ca227fc44509f213fc56e871d0cc624e4458813f11a913fe27c8445066e636c09f893909fb5ab44ae44f9888a1376c5f8791041d11162228459811a16b44704445869224d4a0a82aa80eb01cc03a40dfb02a1e3c67440cb805219f406f82830195110e3b796350eb6478a20cc07306960afa1b6c36d082b133403e42dd9e5e3c9c24d8f1c83b31c1422440a3814601f207ec2dd0bf203f416e81d9279e17d443985ab0a0d0f8e6648e09093e38321e7d677039109dea31878f32c5076e0398b6480431ddc010407d882a343413b8ac903b62e9422c95c900fa2fcc3f084151a4a2fba13bc277082a0f8c1e7856f141d0f8e0ed8ba4879f076c5d283e3082a10241e78bf3264629d21f1c46d2ed60f3c5f9841503b6079c2218bef0906316c2e98be91dfe041c27197f0879f1164b9781db174a00dc22c954f17da1054bae8be884ef11145fa41db882a0ef403981db002a29d20edc44517ea09dc27c841517e60f8c0db8a7515922db4b008be917de076c8608bed11ea1d1cbb2811b171e5eec9e080ed0832283a13bc415088a09dc1e78bf687c709dc20a83e3087a10e41d98b9089a725f425844a381c2187a1f1d2b307c50cd6076833488bb1d6422e4445882a0ecc22244938fd210f45f38c7d0f664802222c445171d11e620893be88bb0ffc38498bf1e091116222845984ee2fe2222c44523de2b22222c44500fa0f8a222c07317e61d6420a883323822e94436831516d909de03982770ffa1054416945284ef09dc3fe841501820f3a13bc0730ffa09dc4168f0b088710541f98ba484ef01cc3fe8415018220bc13b8ba4888301cc221443f80e60304288442587f23c1220ac07317750f3e5f98bf9136206dc1e78ac907c6105450781e717de43048ff88f50e465fac076841917da1ccc5b644198ab624a428f84950c025c4c0e54415882a161447a4415b0b22fa21f1c0731a2d0f3e1e78a75077247dc5c743cfb1320ecc5c743b580e64704bb28832875b03a426943a580e618b4a75843f1eb50d46039835087430fcc780438d836e2df2010c78500410cfe3c4878b067d0dbe01e804103910db677994f509421164cb14361836e5baa1a6c1f905150d167528edf039235ec3c487771e063c1c342824727c6522c8b7433fa0b2350424e906084172b74105432787020c9a19ac1b103d50cc61c18a4c864b06dc145430f80e61f1c2a18bbc860701cc01142f980e60d32178c74b150101e6277807885df07cc0fb82e131b50ba603990bc85c701cc1da4193a8da556a0aec19302ba3c12045c5e101150b86334882a8567104420a8b8280f3015403c42ad80e61102151c6030c320732094c99f02f102169a182a3025202147bb412982525b52151d003025240a213ad35331a5097606197d0848b37b473381211abd08ee22e94b0845f0abc1598f04810b0ab47824073810a01cc107c4011e1507a632180cf2501)) (q (ReplayFast.packedGroup 6 0x27ea089c6fb014e289c512865b13a2047451499c313ae0084b0d89fe804347040109776814f1d642e494530cb501d61428283044100de0fa800d002e018c0f54015808259ecb8540118aae0694008801500ea00dc05392d303020c0c2db89830a35029e16a814905b501d603a808fa55201f203ac11f093201d40898015034a553c2ab801d096202b4260858903b6140428f8a3f02f610a419d840d27aa029c3ef808e80eb005400881a50aae0b5416d84ff06760c9a00ad54f0aae18e400a811300ea04f400e862d030200dc258807d0e9616240ed85010a3e01dc0788429184e33446a2851728990606181972d051104f603a975b002206942ab848d0bca5d44b0189ab0092072203ac0150aae18e4316807506064b4c4e093d1221101d63168557002a12c40e98617003a5d6c0e681cb33224a74b7440158aae1c8400881a505b6155c00a937b0092123499340158f8200440d2801505b60074074804b8e9e05dc7424023803a01d200ad75100fa00440d2829d0022069416d82d50aae2574555813f09421274cc887813025004631681f3034a553c2ab86390046012c008813d03020b2c3d084b10e82145c28c96e927b2549c03091eb068601f41ad81b70f8a080c11e801483030694011813d0096007425881d9054e47ac02c8ab520560602153c13d009612c4b13801d265644e403e813d0962008c2ab954f29620d6a0ecc13d0962007402580230aae553c8a9976926c6470cb13807d26560d6c0bb816083031e1416c413d8606004602580230aae07cc0d2801102160604023813f027a1c8495496fb0b620e0c0e5807d12a20e14cb141818022012c01181a50aae03541a3814311d247ac329807d0b6e060498c89388023012c01181a50aae235406a834b04c247ac2ab81a50046012c46a80d506960984008863900fa44e4c688181b2c625cc515849b09420a9c6a740d58f42256c16c404b8046155c0f981a5009606043d0874103b2035401b8319008e4fd4501989b311619f426f91c909821f1489c99170d42121c1c2c86307f61c4218cc0d5006e076401181a50aae06043d0874105b22cec4e19935091a007426040d581aa008c0d2855703021e84025954f02ae29140f993f502b257a404e80890cfa194c2db851d0c2a2b6412e838481ab07642ab818101aa291475b40d58046155c06a831883b3012c26981d880e701cc45647bd80e6209a11fc073047d0e7e039839e8f6f01cc46547b380e666ba169c07305a51bee03986fa88b701cc22d45bf80e616fa31ac0730c691df603988e28eeb01cc495409980e60262325c0730c95169e03985a6861701cc18544d580e613523b7c07333551d2e03999928e7b01cc39e474980e630fa3a1c073176d1cfe03999668e7701ccc32473780e62f5a39ac07317811c9e0398bca8e3f01cc7ad422980e608a238ec0731d291c6603990ce8e2301ccc62470d80e65de237ec07313411bce0398afa8dc701cc4d346e180e6268a368c07312d90d2e039834a86a701cc1a946c980e62f1235ec07315ed1ace0398abc8d2f01cc5e1468780e62efa32dc073140d19660398bcc8caf01cc5e3464380e62d7231bc07314cd18460398abe8bf701cc5ea45f980e629a22f9c073171117b60398bd08bcf01cc5e945c980e620ca2dec073151d16b60398af88b5701cc57f459f80e62c022ccc07314c916260398a6c8b0b01cc535457980e6296a2bbc07314dd15be0398a3c8ad301cc5d0456780e620c2223c073088d153e0398b5a8a6b01cc56f452980e62d7a293c07316c114860398a4e8a3f01cc561451580e62b02288c073154d141e0398a30889301cc224450180e62f7a24ac07317190fae0398bdc87a301cc5ec438780e62d9a1bdc07317b50ae60398b8a83b3008c0d2855703021e843a0804b03e60e1c101820103b2147436487c483b301cc1bd804b004606942ab81810f421d140f9838710ea080c15c82010e82553c30b84df0a2a097408993f503b21f04c62923908920fa41ae92fb163600da02dc05b00ce09c20ecc07303e63084cbc81f921fa0764a47437b870e080c01181a50aae06043d08745009607cc98191c90e324f6c30b816f06f64fd40b043878046155c06a8303063301cc03e85572a9e00dc193801530f22f0c0608c08802b01cc01b954f0aae005403a8ce910de030418c432780e6005405641818096155caa78181070e0c9c1f582bf06765f340398015036e0f44bf943eb80e60c9c2ab954f00960e1c0c09139002218e42438015036e05844bd83d1ad720fb2193c5572a9e012c1c380110c72011c165832724b90e1e30a87ed0a3a14049fb43278aae49543c299908097012c2ab83270f0a195a193c5573321060692d878521b9012e0118557034a553c3d0874500960b64af58930809706942ab954f245a012c03992db0302111c1e8404b8046155c916804b01aa44e4039807d034a553c2ab801512fe4b6c056835a81ab12342f291550991012e9548073227201f401181a50aae1e8491687452a9e1d6400a897f25b60604390835b088e1f04b859787070e0c9c06a40238aae0fac011804b006e1254132826316d1125634b86e1327e1acc290404b80460fac34b855727061b841a3826502b1008e2ab80230efa195a011c5570046194c2db97a30a35008e011855701721c8425891c32fa2) (q (ReplayFast.packedGroup 6 0x127c14c428f863a0a3c2b098be863b0c74193c0d5064e62fa14cccc10532345219ecdc905323f1a193c789235d0c760e884dd01ab62fc18e828f01aa0c9c2b0807d010a44e40ef432782aa256c3d140d5863a0a3c3c780d4863b1bd4147899702aa1e2c4d9428f80022384be289971281081e1038ede850f00048018d41010a049c46a8e4e85030cac3d9423d99c63c0c24f8efe8413348c1408ffa833b0a6c0ce4207825a35ea0dacdc90fba373206ac155132e03520cec67f082500be8338d4104823eb2011c087005e06740e88023069639bc1374023810e008c017819d1e161e4478287850eb20cec0da8f0109320a3a0dac1b51a1634ec69f8d392ab62f8448384eb114233041608d14836b06d47d48fa51f4e556c4ca89091b4221ec1658e631e7d06d67818001148e241c484915710f623fc73181b532d210647b641b5840e19fc16582c10afe63e47a2419d805e021c3ac85250f361e4c3c390671a823eb4782907100aa1aac33f819d0676067caad97ed120e3f4c8ab82190f6a0e5482689492071067e18d9462833b1aac6a0875906960674acf8630833b0afc1658fd31d1a374a017c08706820d1c017879b029a1e4c2b0817900fa23a4a31402f868e0d0408f80870eb20744474819d20ce35047d690611eee1284342802f247d06761a3834103a223a408f8759034e1e143c882db0bd6431c6188605033a24e40e381cd0cc6013490f419d9e0a107c33f8119067a12842fe802d247d008e04380230ac60d041a3925503a223a40d38791003a18b496982db14260a1c10440238046023a08ccd0b1a7e34e4c968cce8047008c043879b03a2126489c826f003a18d2011c0010022021c00e862d134a496c08c807d033a44e4137845b0182224c01189d3199d0676a3180878f2e3c2a03dc63500f608f41f18087089e204c455977705c5021e03d823d07c6071c0da803f02e6067c3e0819d063a0c24388808700022c6c3c787830392267c8b28665115618f40e3816d29625ddc14185ff06c62a64408926c810f08f40e381b5007e067c0b68b17063a0c24bd18087079e267c06588aa847b071c0b987c1036a00fc0cf816d162e0c24be4823d0e22171c83982e306fa0da40008f95207e140c2b8835911990c760e3807b0b925f2431a81730f821c4479d431983921a6408e42958b4a148a091c15702460002144d673282d06d60a8819f036a071c144895513090a261ec889084ef0f8cbe441b582a206d403182e32d4618d20dac151033e030c18481c708c218d20cfc81b15ba11a20a8c15104ed01ee99e861300f606dc31686390c3206d40cf4277954600020dac1c715ba5ec40da916484135b3c17441b595ba007431686a32bae050203dc1b7036a071ccd28add1486082403d82d8847b53dc5218ad0838b1f5c42940adaeae568a04cc1a704ee4d4c0008edf1d4a02b4b06828919c664a4017878f01320b2476681c51e061a1496588791102455c47688ef32723aec9198f070ec60b94aae9921219507160d382771dbe00040568ce332521e3c04c82c91d9a03a414493531d4a4b0477f81ed10f2538cac38f0711423aea056c1a704ee3b7c00080ad0f120714702812b2dda3c020e2c789007a1dd4b5240ad838a069c14a807d015a088400e95c6838b069c14a8eff26a63a94781868504ee3b7c11e8499063211dc0f6888111de557478386ef0eee071437c881c838b1ddc62f8c5d034e070c0e2831d03ca5af42b395ed21e90c76780933913c50c6613b89ef04e90a56781803d26a63a9413b8edf000262d4b209981093212ec7668f0133aa0a540958ebb1c0a07d42e296a4834f069c073827506325054046431981ce038c75b427584ea45ca181c68909ce45ac76742ef9f8e236c71642a788960f8a144d3532846561cc9141a7829a052407180dd01ce1cfc62f8c5d0f221e5cc2881a703a265749ef42858e0e1662140c49f1fed09de1a582ce847b3a941238f0284433c0477f849b1e05077e19f827683a31334cb1807c818f0374372822101c6187c41a8887027e0434adb85d10fee19d407380c703a2271c8b940c7818e4d8c6b784cd00fa1004cb140c78af618fc2ce82d503be031c1ec81c5258d088617780e68427158403e41ff8e424d8a0ecc1d9069623a46c1814d0292133403e81ff0426127478b421383b20d2c6c1814d1e3d07fe0ec834b1b06052467541d98596360a0e9c42b115220e410a82130cba001414041a59c0e04846be4181893e01f208ec1c92d8211a2048c09100f9044e1fe85671e150366246807c814f179403e4065a0d616bc31686390aea177ca64880d102202ec0324021b0b601f2000c001003a044c4e84001944a196c0898001023a28a2000c11313a200044eb80a7144e289432d83fd01b20c744ff8021073d000632d83fd144a00044fe81130cb6274408e99c31451044e1de865a8003044c4ff87e10001044e32d8a25030228a494783b913a1000632d8a25030228a408980a7144e254c1dc89d12b92060c5108a190ba6000478297f70c4e1c4c49e844b24464f4cb4294e1143e17a4c5981fe8003289432d83b913a228640c08a292b92029c513870300024d8c51087c1221a5d2c27390568227196c08996fc83030ee408e41138df6029c513811313fe008409ec3e31e15044e089865b144a600448088b507e2) (ReplayFast.packedGroup 6 0x606266818083534abc16c41858aa201f2089c5dd10d2160a086c0f3273a06a446c845310ca56ca084c0111046304a065c2d300a5031e6cc8d672e7a363204dc0c7013601cc06591ef038e0c242d482e88137026c06381c703e616a408480ca8137031c065809b03620734317810d09260fd4c10410d819647bc06381b1039a18bc0e382db163e5a34a778288813706c4065809b021347bc1744105810a229456840cb818e06c40e6862f0f82031c08680730612071c06585a90362073431796b902264cf41f1871120e60da481f40cb818e043403981850f92071c18485a918ca044c0b481b1039a18bc30e933d039211a438180cb079e1e3c8828997150247dc01f81d7021229cc20181d10f764a9c3a187df0d91032e063810d00e60c240e397a30dca021408296210ede054401f80ca820b031c039808508d207241848185038e1b94082910523ee3d9c0b190b3100219b41789488821b031c0d8933d03be0734317810d02261f043a9856707d61c4439e90ae83bf06c486d818f01360ba2089c113018e077a089c073018e06c499e811283bf06c499e827683b30ff409e41d7980217ec2f685f30cae52f429441d180fa29cc9d088df0d9a480c47b864506f64d9c15c41b5a45258320d3cea119b2049c6fd419f99e251547764193a82a09d20c2c0c700f505e62f4807c8253501467940e39dde3c9c3b68f2e81ab0f9c7ac8a9f19fd022e7908f230ebe3b9203fc1b707d901ce1a0807f0f2201cc4588341068e08141a08073069e01fa041c3d906e501ce03f879b0f2e1e143c88341068e04fc0d38073011607dc8c793df0cc6020a045c07f0f220d041a387850f2e1e6c09f81a700e623a4c6d4087844a0e6ca0b407380e60334266807d01aa022cacd808703b1035603984cd00fa0334071959b03b226f415280d481c7133403e8ab901aa0adc4af40d59aa64202045c08b0942126c67e82b71a9d022e04582b71efa3e2c67f88db1c41022e6ac849d210d021e250849b1a9e0a9468c408381c606dc9a38489243e022c0e5407f8682020c03f8087088e014c200904c8107020c06a99bf0681046666182bb1a9d03560418341068e1f4c1028178810703541a09415010652c206bd4ed1e1503561a3896306820a7c2a382fc80a7014c325830a81570bec156881e810f0d041a382e30d621004011814901ae633c14f407f86820d1c06381c7133e01fc05580c7293618bc1a082db12aa24e48fb867328fe205203fc0c7038e0d041a3807f12ae16a404340ab86820d1c055895701a902ae1a380c7038e0d04055879b025102ae1a080c7068e436c0a993610dca071c8d280ab066e172c2dd88e912d2132206ac0c70f26054c0a181490f261e441a0834701aa16ec2e58183053e1bd44e399492e8e1c5206ad5cf0be1021e3c98341010e050cb1081b1038e00fc8cf408782a654d40c2407f8cd219dc18482e106821c5a029d73103ae0c2a018d10f039900be805849f2029008e18d80d5005e00c49b481d1029a0d4406a8031005e0c6c9b481d1029a008c1a5403181aa00bc018991300a61e04c28869106a9014e06a802f00620c6c0e8814d0f0e0d42018c0d5005e0c6c02981d1029a00c4a0a84fd27bd014e06a8053010e0d42029c0d5005e04fc0a6803100fe08b412f94151e0a014c08c8d3f0eba34e2029c03101aa00bc0a6807f27be1b9ca0a8f0504be08b409f831b1e0e014c8278e431f461d7439c407f834e3c2a029cf05027e053478088db1c0900c6029803101aa0d440189983005d014e752802f01aa3c1430382a11fa6014c0a685b280a73c1415080d5063600bc14e8fd303a23f243cb82ef027e0d42017c02f00a662fa017c02f066d014e01780d50062014c3cd817880a700bc01880d5063607443cb817880630c6c02980d4805f0c6c06a802f0062014e3c9878d03a100c618d80d503be00c44c681d08063149406a830703f600bc3818053057a225c4928ce3051e368402a831b1b9200c408f81471ad2064c6e681b5093e090403f884322ae55643b8405381aa338c147802f00a608fc18d80d503a21a741a8811f028e390c7238e292b5e272c2e68e2d05ee392a029cce3005e1a74147831b00a6067c0e8828713963aec14c830105ea3f3a14cc121110622e2143c31b0479067e0178193847e0352029d4ff005f338c147831b050e035478281d1005e3c2c11e80531b923e8c828835104820154016807d023e051c2aa88830326390c17f905501a64102029c07d06a2047c0a3855500a62f8c460884b033e391c714824122d1067e5f188c11096620411682f880a700c46b48dcd1b42014c120888503260bfc6e880d31b8d00be18d828703a203543c3879b1e0a0a3c671802f033e41648338dd31f5a41c42ca955a850f0354043828701a90a3e06a913130a2035412b831b05f225bc3c981d0850f098c17c4023845a095c01141df86a2035622c80d503be568c2ba98b5009262fc414828f050e45d43c486d912ca0212143c0d508b2077cc5a8561050d0a3e34d921f0b8612441c18a928413133c03e41df88b203541479983051e116406a81df00fa1584bef8209288607448dd8084851f0a3c22c80d5050e62fc22c42878f1e0a1a147c0011e02338c0998ede84130744a21896481ab238406a8469051e44e4147807d01aa0c9c1f08209067a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0c9803901ba08cc06687030592026415c832b062e1bcc35e85bf0dba18847558ed311ee23244c884f509b2136c8cc81ec8133010403d8099032603a401c80dd0c4e08dcad1921f0472090e1fb820c8473516c2c88eb2846f08dc7558f271e2a1e243bb81ed0d1e3c7cc8c8f22846f08cc2df83132ef6150c571419380720374020823304820c7c2df40dd80f6064c0734039808201ec9a980391e0a3c8422a80dd046616fc073959b04e903769a98f2101ba039c29f86bc81bb4d4c4b288e91df100e60f9804100f600e406e80e712ca23a4158822081bb033406e8f0108aa04ae35e95fd0b5a17142b78353249103763b5853f0a9214cc15c8b0d00222c2a01cc04100f600e406e80e7025608cc1058f1f08aa16fa119c62d014e194a095c20b1e0503764b282b11e0500e603d93530d820dd4119803901ce03744ac82748073010403d93530d820dd4095827514160ac44ad831f1e023aec01c8e0482570b147668ed308aa04cc09585bf19ba08e46ff4233808201ec9a986c106ea0a6c0ce80e7046608dc75e8455026604ac2df8cdb1bfa08e600e957c846f550435c841684673c0475d812b2a8238120cec6eb03390106020822d048609d44e28237046608b4128408b81162d3c775876b1e6108de0208243046e0b54c358238846f08b41249353046d09260208239048661ac2344239845a092411c825119be121415c8329096112161168249008212142528239269a1082252c22d048609d402084a50f122712258c24305b208b413a80e6895b5ddc10644a58492401cc358040890b08b4121827500821e2c4e244219976337cc9b8000867b5914776429d853a000211ccb0f04670cf411982391d410cf61248f9f1d71090e19e8237849208dc75c82431d3908de11b82311d410cf6020822d090a01ea199cf350fe23cea124c041066608b40208249067a4d340a843338d6a08b4abb424980821ad411683331d420924abb8cde882f55dc0ac433db16201020accb6902b10cce116807b0666064e0c9808c866708b403d80411ec21ad407395770486069a127d1bd052102a621082b88083093c0208ee704aa02a466f4041b0be08b40208251a6a601ea127d9c133ce3b9a054c01530bd01061168251094a105cc2f8455049e08dc6758ebf00ba089c02086b906ea3cac0548145029638346c1952f06663c5a054c6b906ea01746338c69014a02a419e91c5030e55d220bc2511e510dd61ba8416894b094478144178f420ae21f2c41707ca083204cc0991e1511ee316847a866b026c06680e901c20cd4a6f40218c5a208c17080208933039c0e3420d8ad20ef4106449387fa3c12248c043077111ee053847a891f0b8c390420d94c211b42e287c10ad2083423685c517591236c7d87bb02d215cc0bc8c60890f1e24c3581c88907084c15c44818802008a23fc38501b20e7a23ec33b0571002e27b84f30d12119c005447b85c6194a23cc4a51241118e05391ec87d71f8c47e42b985720faa17bc0d90a390ae615c82f688b71f842d1411f823e6362054c11f0151114e08f991e8897047cc4e442f823e6532052c11f014910ae08f988a8853047c2b54115823e045208bc11f022d0d4e08f96228697047c1a9415b823e0d2a000c15b0001054e0a9800082af055c000415982b200021b6c36d0001084e10980008143028400040e781ce0002210c55b00010ce62ac8000828f051c000414d829a000209fc13f00010bce2b18000828b0514000414f829e00020a4c1490001052e0a58000812b025400042a586720002044c0890001042e085800081cb039400040dd81ba00020a1c1430001026e04d800080e701cc000407587b201d20e9c2f303a5024e1528092851b07d4146441f8c2e182213bc2771e0509061208f008233046469b401584b2005220cc60d085d06763b4819c8827118c785425d8fd6097202bc05720b10feebd987e487eb644c4f4427584ea25021d2c3e107490fc60fb84bc82fb169c0294025804a05f20bac01302e90f9e0a686be87c3026c25840a9893202a21e7c49909010ee624c848280fb134403e439f899201f21cac47d00f90e162a9807c86f712e403e4373897601f21b6c55500f90d6e25a807c86b312b403e43558db201f2050c0a100f90d46369807c869f1b3c03e434788f601f21a1c47f00f90d0636a807c867f12dc03e433d898a01f2193c4bf00f90c762f0807c8617124403e42ff891e01f2057c421015d0bf6ab092c285f707cc43a42f988da1ffa15cc01d05710bde2e4945285eb1044457847883cf079c00042f1ad9201fc21d90b28317062cbed42ef8eb21722171c07d0abe0002170c55d00f9027604e800081fb1ccc07e42d39baa352472842a185423baa15ec9371e090ae6a3c83ea856f2cec0aac15500010aa616c809f02a10a86677812d1b0d0a7e3528581055e0a5c6d6429d99be2b1c0978d76853350541b6428f937a126c2508d1885133f7c7ed849d1a3900be266807d05120a3c0178d28851f126c2508d268513133403e90151a56127480641e183c2008a143c2a91d5109de75682a91dcd090675582a91dc906960d28ce4847f575ca04422f82421d920fdc3fb004507460e881fb045e3fda102c67b045e23ac6e641e183c224644a241fb83a208bc15d900e83bf0d2c03982f883a336dc6eb82b11b91) (ReplayFast.packedGroup 6 0x10140ac403380664e8c01c9363063a06fa01cc233010210540518039057226242a68687077a29e201cc033082a096405193a3075a15ec074838305a20dd41628203046603840018081007211fc1cf81bf061e13842e585c305fe113c409803b28fe07e41a683312d5e0c8201dce7d02c6130a01cc5b9063a1f0473e802505d100ce9d18233010209cc04883ad00663a947568ea10eda115415c830f0e9e00e423f831d0f8100e619381bf2d2d00ce07493a304e602441c183ad04d608cc3a7803305920dd42b292c500720d5c87780dd135900e6c92818b0ac900ce16a80c506fa072c0b1836b1de1000e04099031e16000c77780f70072024c0988d8b00760234168803280773bbc0998cf300820994a808eb52f923c740f6868f007621fc45f80a508ea0d544c440a58a7e1524343409380063bbc01c80f718ee3c2c07381c705465e8c184800102ae00fc02c80a10706543424882dd04ca00ce1be8eb480070294039803319e6000c0498d8b02a600b4a9a8edb082602d415282cd01a23ad4428884d321a211c797869123563b1cbdf88a100aa4ef479c86af0ccd024e03996908007029403982b90006056c07340038102029403982b91e6a1d9c797803319e63c2c6c581c7057613ac152800310a2448c7678f1d009a43bc34a8f3b22ca0e2c75a4033814a01cc15c8c771e1602040a481431b16071c70a80b30066253479a8767057613ac79782a50d5e12bc78e86892a76024c33340338292362c0a18e150166633c75a80d700660b0c0688edb109a049479c95671d8e08c448840a58102083c0c082b9014a1c0c3c6877b059a0b3c31389c91e5e3ce475a81c7025e33cc01f80b704965232052c20f03020ae419d8f0b0102048c6c581c7107a04bc679803f00b202940b6809f07020b6cb3c8f3a82473cd410781811e16020416582c11d6a3b6c375812319e60c0c1c58f1d1e7643bc0c94123841e0b2c75a80e103020ae419d8f0b024638549ec957d2c8e11e40c9c3891cfd048e79a820f05823b6c37582cb1d6a1a2c0c082b90102064c79c879d235a540444a8f1d107e479c09141938f02559c79787f91d8d0606c8180810a9a1514602415b929a644ccdf413f81420002091c68b09ce22f207bc08b1ddd02dec8d82dc81273c2c34886930665020611b8047016e024c04080f72d3d024e05b809304c20b3479082cb1e02071cbd88248812702dc1668f21008e3b4c7808ce9027e3c7c091825503fe3c9c8aa833b04ae0ae475e875b00aa3c8c04997b50acd04fe05b8263041504ae11d820c82473c7c67481811e2902de772808b016e064c1688f2119d200e41008041008e3b4c780812304b63af416f805507020dfc1b48f251cee3bd448b942707860e4445b41238326056477280391e0209c42eb837f06d24b6473b40b79dca022c01c8201008207cc0238ed31e0209641328ebd1e3e0b7c355838106fe0da47928e771dea058c48b942707860e4413c80b1016e00a402c8e0a808f048c11b8759008e04fc15f82c71dca064c790803904ca04aa09fc047086a53fc7904123808e360415c813f1c16048c039812119d208e415f826102b508e6023813f02462aec1618f271e420ae46c08eab1e021e5c3c28f1f1e461ba41c58f250472092ca9942399dee43bc0e3413f8572011c6c08f01027e3b94a9a80731e420aec15f833b1d5608e479186e91e4e1e5c1209533038e3bdc87782498fe23c92120cf1f1d56030c9ae824d00c655fc674991523ee093a11cc7851e4d04fe06182b9008e3c0418380390116064c02c813f2a9a08e408b87451e4e1ddc0e4836f05f62c5c1ae83691de908e602383070326022c01c8f01012a08e4101838106d20dfc7928ef51cee01d4a134239860e0ae40e487771e4d04fe18380390116011c0c98237017b0b1c1328374808f092411c80bd058254d409f8ab7008e10aa11cce0b049208e412042499e023b9404582c506fa3aaa120c2c1048244c4a0a8ab684830b0475e94151e422adc9b497071e3e33a4442831b1e2908e6a0a82c132262adc791913106023af211bceab06fa3c020c9cac7000104ae3b5957a81bb022c164837508e6200c1b780390122023407184d501b9038e3f483e281bb03240fb8383017a00a42bd80e3073e16d406e40e3819215ec2e180dd8642062cc92408d81c61e9415c408b81160d24a0a89970245022e046803911c2634c05e895901160dd404cc3550571023601c80dd013245cc04686f5317e1c5436b812a8133116406e95370d3a2504023991b03260a5c04c41939da2126c24e8ed512d2337206ecf0104820ac414b8f212a6e3b4a04cc22112d2008a01cc03901ba45cc04686f50e2a00e406e8241011a0264348812b8d3609dc110849b050d037604c804100f6033407380dd0a92064c18986d10255064e571896b2bfa2b9c2e28353249228ea06ec0dd06265dec57187212bfa2b9a06ec6f30d7a1c84afe85ac813300e4020823301ba026416a8193062608dc11c8ae30a862ba211cc3a1041908de1898ae315d2150c7808eab08a23c341ec83711de9064e01c80991186010403d819301d2038406e8233019a1bcc35e85bf30b23aac48088650a6a08dc09a80ed01e220d42de4237808208cc37986bd30b223dc36685bf1e0201b41c5838931f6667473b84770b5a164478a40998082)) (q (ReplayFast.packedGroup 6 0x37c3f881271c1d023602d86a3009e646c8aa921f26c6009c01882cb011e00ec1ac952f03e60c7407381bf2e82006416290ef232e516c0dc820c80770b2c01d80e680b74554351804f323600c41aa802705964d8c18e81f300b654bc0df807d80c609c202dc355063a07cc0df830b012201f2018c05b0b9200c2019c1e513d900c602d80330572009c16580e705a215b40188093011900c615e80311285024e2898428811b016c01982b9004e039c168809301ba3c1404680312a5e426a06ec7690ed64254730952f024e356a049c05b0572009c16580e7200600c480e952f298234c2046ce67024e357a02dc6a3009e646c11986a322aa013c9b1991b004e0b4416582b900660c740f983592992214c0df805b21fa203c4f64033804e1a8c027991b06f60b2c01980e6806315142a683fd0d0d009e351804f3236009c166803106f6540404640318126009c166953703e6013c351921f26c6085cc8d831d22aa0374b46951d2fde5b143788031025e0c2c04897410a460adc1b1842900fe026c10682ad021504be1c1839880630c74b4681bf063a0c2c048806100fa52c40e68031041a18340d886db0e32042e2e48efa81bb009c3898093059a54dc9b186a3009e646c18e921f22aa24b40f981bf29620734048860d036203740a84093a6c61a8c027991b091e16bc01382cd063a45540f981bf03fe02440c2956302a1009e351804f32364d8c049848f22aa024c15282d9040607cc02786a3243e4d8c10b991b025e027c085806304e20d441aa837b0b9243e401382b8825f45541018093054a0542049c20303e6013c351921f26c6085cc8d831d22aa24b41039961057e098c12b82150436024cb0280d900525d04bf4885d041d024e15c81f3085204cc03e809319d20c2c1c182fd025d086e10d949b2ac5086e10b831d0c760364438807d24d614340df94b105461c0406e4215809e1a8c90f81f322aa4d8cc8d8203040e098c10b82690429085e00c816f083508562d7831d00520c2c03e81852ac65d04107d4b104170ab411481a4840f0024101d3630d46013cc8d831d22aa07cc04881be81bb018c10691a70e320a9c06e8efa83f30224000412f845e04ba0f8c21b043a19f41eb828b07360c120f7c3850571074e21e820c83831bdc35b81bc8373521cc8081272c1a37fc1e58e0280e701cc15c41a9887608320c9c79b057106060c08414831f0c94106418b85c20ae20c0c28f0511059e131834a82b742fc0c792b305d105260a48f0a82b3112c3ca820882930b4c1e28e3f1b8a04846994141a53a50d408b40e381c60fa2099c2b9131214e429741318676080c0e4412f9cb6395c3ad8e58825b004415c40e589220ee40728000825700fc08f41258eb20d2a091c6530102152c053408b81163b7a07bc0a70c5a0304084865081af01340a040c581961c7416940b5807a047c00b842a81270bfc03e402d8786288a004c08d00f6024c004812b2e6d0026091807b00120234b9b82070c9a0ae409280d70542024c05a8151018a0b6447089ed0406080407b8eb91aee3ba40f786ad005a1ba49608ee309de1a24096865f0fe21e9c19e412d98b2114c79e866b127e64cc7768593089e1c4207bc12d0ebe3612062c2b900f653fc4a0820101ee04b419580c525825a9c6c495d70e2103de4a0804101ed04960468125024601ec0469737012604ae3ca8270824b193cb9b41238b925cda07bcec91d723a346bb40d7816a023406b87790d3a547206ec01900c25c0c1af40d7811a054428980b500f60b64470954d0402558c1f897232e6d024e04681512e6e024c2898783246606a2049c07b016a096c00482a1011a5cdc049878f057203140a899891dbe3b2406e80d7290e04aa06ed9b1078e365410640d780c60e6cb5e822a818b04b43b18d8281270544031807b016a096c004808d06120b6447089ed0186080c10082b90052045cc8a838528e606240dc991b333e46140498166816f15b43cf82b8816b02d475081c91dbe0e2c1b88eed295e3b7205ac07b039200240968d7b1ae20e2c1b88d89295e35e2004c0c519be338c65d82af011a054410080b7058e337405a800919d6035c66d923305420b943b1955f28061eb2004ccbb19be338c15780b7058e337405a81f104020234020825b19b6115416f973701ba0a8435686ed04fa223c41c8217042a00241c890d52582339c07b87a70f5e240c3468cf081ef338c859837f19ad03763c581510a265c8c377927f33621ff41e3839703a502de6798ced05b2337c0468151016e62543ca82a10ebe0ae205bcced05b2337c6718cbb055e0804046804119d619fc3b482b90f0602dc1508cdb05d61ab4253832f113e242c36240d799d6337c6718cbb055e023402082c719ba33cc16f80b50d560abc0a883090f1e0ae43b182a10a265c8ccd883c7041a23cc13c888f072220e40e0955100a200a4a398114818b072466c8ce307160dc467894af19c102de0a880c319c60c240318117322a0da41d4918519c1024e0468151039204b46bd8d8508aa024c1388063013e058c1b48d788127096cc4a8d732c22361a046c08108420a7409980008077020401980a50a9214fc5b8831307fa3b7a01cc5c9000500ce0198233010200e41aa82b9131215346024033806600e6119808100822c742a18b10806703a401980190122) (q (ReplayFast.packedGroup 6 0x143a019c00d004e00ca006c01f00d600441b98027070a0034ab1869f006e39ec0d3403781c61e6c7b3401f812600441bd8027003e003433186650d3e00dc03a80871006043e3cd810e810f2f9c043410fa14e419a043c3e31ecd01d645196e502b610e485940378022007c00683430d3e1984049808d00d60dcc013803700ea0724098879b22ba1d6475a8d8b1e6a63747634075804e0044049801f001a1a7c1a186690cc6021c2518075282d021e013801106e601ac0468093003e003434f8343006e0e1406680ed0a4a11bc183833b026e217c43088c911f6109c58a8b0d33522c6201bc669036200dc070839c80eb0b541ec8802806f19843ac81c902621e1c3cd80b7048a00ac1138087006d00ae0158da71be235b418097e680576374a468fb2801b00441c2875901260234035837b06e6009cb4a848903920034007802b0f0e0cec3cd811700ea02dc965888111de58ac08786850d8e1aa4855410f8cfe1b1caad86a7044e3eca00fc06b0852007c09740b79c4e34140908d9e803f06c400886690686007c2e0857b10e2078a00fc5c900220d0c34f86690cca0dcc0d8809300d60dec1ac833f004e02dc08795850e564ca4099801f06ce3d9a099c85d102e07aa087c02700220cfc1b9835906f601ac04985c90d3e0d0c05b866903621ca41ce40b78cd21994289810f016e21741a581331d0e42cc7b3413384de0e9c0ad412fa8665a540e340e3ac1a0e2c0cf409381c6024c00883850b91049e23681bf2e82082a049c0932c9e568c0e340938022038c1c2869b06b2024c38b86ef1335024e049801101c60e14035834b06e60dec19f802704de042e03181f5037d024e00883950aea038c1c282b90c761a6c046806b06f60dcc013810b059218bcb5b8093024e175c0d99150824f09b41408fc1204634c47af8f9d205a2a5c265410b8022038c1c2869b004e0472071c06b00220dcc21487930f1e038c9d3857500220dcc03584290f261e3c1bd80272d6e042c23580c3022e018c034410b80d6004419f837308521e4c3c780e3274e5adcab1863f0e2602e431781b12b92045c1c9801b234e1ec440287d905d1038e006800f0092045c10840dd9dc233940938e0681ab0b54ad184688127024ca0d877905a9031634d9716811b01ac008837b06e6009c046802700220dcc1bd80d4811b08b41a5879b0dbd01ae008836d04260dcc19f80270136039c0e3804d00d6023415284692a7e0542046c0e7011a4e2c31a408d838e088c11280170032019c35d82f902ee467c30686da80d7004407381c706f60d641b9802700d20a940a3808d1e1601ac16d863503ee582423082830485023600882130b9101ae013801106e60dec0738069028e071c02683590d36593c90f817302de09a4236802900d60644174406984da01ea008c0270022039c0e3804d28ca0b6c041826929620a443318068810718bc1dc40698022039c08540338b923d9a008c011004e03142258033010618bc034808d01c2065c33286270d3e18bc16a97fb036e15d431d80dd07ba4c4c0718f6681bb107c1f1870d1029023601381c92fe61a6c4bb4083804e016c1e78627039101a601980c5004e01a40cb86630c4e200a034c033018a009c0e4846b0d361c4c3c7991b008660841084033818a1e4c3c3879b01ba01a431780830d3e0f4c2c581973236073cb0396dd001a003c0d8803280d3009c02d806905b5020e06e80c50f26009c04182db011a042eb7c991a811b18bc0464083818a0374106879b0106009c1f381971df61994b728e8481bb009c06e81970d3e3aca06ec0c50f36009c08583cf0d3e0372085c1b7233903761dc804d1d0d020e0628793004e0374317805b07720f3c16d800f009a198c34f80830521037606287870f3603743c98011089618ec013810b0c1e185428684df025e45b438e82db0092065c3348834825f03143c3879b01ba1e4c013812f05b6073c1ec83d31ecd04be00880c508961e1c3cd810b0c2a5f4c26f85090a1a037419d802707ce016c0cb83ed0cc2199434f91a12c720d4c0b28e8700d61cb2085c0dd0c76009c0e6805b032e543434f810b07b63d9a085c3ab0419037630c81b703621c7206bc3d51522312a062c011085d023e6218c2902423122046c66304d20a42008c0110d36646c1e785df02e901d66f48e610242356a008c01107a61a7c0cb81c68067645406240118c5a0074008805b006501a61dc83cf001e55a202dc049077100ce06b81c68023177c893804d32361994008803302de009c02d83e7299201a442987e905e101a61b2941680b7177c893804d3236198c316802705b609a4a58829080671e6ca6440118c5a18e401381c905aa0124c8d83b90cc61a7c2ba85df224e070ca6480330022208c1c9866f282d00ce01381c900920ee42ef991b0d3e449ca6481c30aea5fec31682b90066009c0e4804932365fecb7382b880771fcc1418075087601a2018c75b1e0d009e8aa822d009e1a8c49681f3243e4d8cc8d802705a20b1416580e100621d641aa803b083e1e94a978385016e039c18e81bf2d6e507c02d8edb1e6a3cbc0ce8ec680b7006405b8c8d200640a48118d311f3a469c52386ab0d6e241c8ab821907220fdcab193af041a06c4145403b8d46013cc8d8031004e0b2c07382d100b6023c01d85252a5e5834046819f036a) (ReplayFast.packedGroup 6 0x96012919e82bb01cc11c814907a20a241458133282a0572145c07308b10a2603998d300e624d48b9415d827e14ec0ae42398fae01cc14380850d6210b434e8238827f04fc03d42879052039c184428385060f442808621050e02a424186590e92119498e428785060f8c001428384b604b4316872104661404141820301ce1a5c3a486590bce1c3c47342838d2e611432c42818846624201dc7d7007508be0d4822e80eb0a6403a415d853e0edca9b815c8483052c03d4087810e0902106c0a7073d006e00d820c8127024c15c40398eb200e213fc38d041900ee01d820c83e307c410641678eb2059a13ec7590ccd09e63ac842e84ef1d64ab742758eb2114a0acc159057103de07b82b88043008415c42718eb210a2137c2f1041909961a082b8826304c415c4263890e0ae212ec47f0571096e17982b880ff01fc10642558eb20c62029c3c300a5042608482b884a34a3c106411d8eb2047206fc0df0571093e1a282b8849309741064245876a0832121c445057109061e187bc84770f0c3db423988620ae211bc759089904ee3ac813a82c30584106423184fe0ae2060c0c1057108be15c83fb041908ae1f082b884531df410642278eb25732112c7590cf1088e1eb820c843f2874106421d8526083210dc7592d5508663ac8736842f1d6439a42158eb212ca109c305041908463ac8726841f201c15c420b85725d941064207841a39d415c4205ac320832101d4b1041907fe1e189ba83eb1d6438f41f38eb256120f5c7590b1d07861e1954c83a31d648a841cf8eb23f620e2c7591ec906e6c4c820c836f5f4c10641b5adee0ae20d3d3190571069615c974904190686386820c833f5c3415c419d8eb25af20cbc3c30dfd06463ac968c831349cc1064181a38208320bec3c3122d05de3ac92ae82eb0a2c106417387861d520b7c7eb041905963f4820c82ab1c4c15c414990460ae20a3c799057104de3ca82b882671e3c15c412f8f060ae2093c77f057104863bc82b8822b1d1c15c410f87860a42085c627057103d63c582b881c706dc10640dd87b6083206bc75910a503561e1844681a70f0c220406187860ab200dd2530f96018408b40138036004c08f400f80b2047c0078114819703d40788610818b127c66340b78e121092056cfdd12f23482049c1e103a22b4424f87950409008e1fc8022811b404c698849f2045021e20e84090a4101d60aa8997004600bc14b818080cf0a0c1064063a2e2047a026c34f057100ce07985108023004419f800d0c5a1954170806310a600440068185067e18b432a906b02b601340d885af04d200cc31c83593036012a031c08700c6004419f800d0c5a195413482e3030a0b8431c837b06b2009c03a808d02760fd416d96950aea019a046c2b900d701ac04780f101e6190a03ac0750571021e008833f001a18b432a826905c20b8c0c2863906b20dcc013808d2d76021c06a85752eae1864062844d037e02b40d880cb012502b60c881c50b9d024eab182ad01b9023e28886b3266a1842043c011067e003431c82e10c5a061404682e306b20dcc1a582cf0b5e071cab181272c9d018e008833f001a18b413482e3030a0b8431c8373004e018c046820d010e0b3c2d7956307de635a046c1b7015a52c2043c69b041a5aec06a857522a206c4ab183f32c19018e008833f001a18b432a826905c20ae40c2863906f6009c03180758b3a27b40e485650ea604ec0db880b2a1a5a52031c0333036004400682e105c60cfc3168269057206141bd8359004e018c03397d500d7558c38540678c5a195413486392a221d4c3a8885501a60fd4407880b05b6173c30d81d506c20f92031c62d0caa18e483585af036201340ad88530097203440883930cee2172018cf0300623c1201bc757041900ce00e800c805747dc106400d804e3acc006862f004e164416b401f802200340358373004e0dec139833b085218ec46b826f003e0e541a3857506b20cfc01586170366070c1c185d72252019cba0821f0b9e1eac14a87da80570044006806b06e6009c1bd8273067610a431d88d704de007c070862f072a15d41ac833f0056143403185d70c361cb4c8a8189258e182c1d1976c80570044006837306f6235c19f83592c9a06fcba082e8803f009c008833f06e60d641bd806b01260034317857503920b6c19d842904de042c8ce863b0c2e18640db933b0a45003600f80270f820034024804a803f0034b4a86690cca038402487c100220dcc19f87c303424e2c8598032801b021c013809303921f0400f808d00d600441bd8373067e198401b8759070a00343c3833b0f36043cab180d7016e0914047802b044e4684112806707465c9a01bc6650cc6009c04982db00d610a401b863b00ea581caec97f330d101d63328037004e024c33182db00ea52c4c1040758cca00dca588665002201ac2148027012607241a5801f2dca01d201bc01100d610a4013809303920d2c1a182db003e0d641b986010c06071c09085232b0a00dc0d280e30b9205f2071d26d02c6219cba090b2806f009c04982db0f82007c035801106f60d641b9833f01c600da090c01100d6007c1bd8373004e030cc8a806304dd038e1ec8032810f50cc0e34075841a0dec1ac8373067e0b6c37f85230eaa003c2449585006e17240a440378e32204c91d808f1ea2)))) (q (q (ReplayFast.packedGroup 6 0x60c1bf81a3003600da039c0030ffa003c09e405b801e40cc219804c803306c431f8f410641005e00b8019081500de00187fd009a003c000830f2592075a00dc183037611e2001c01b0006162200dc0152b92000c00d85fb009a0004364854327a6240443288f70d9a4d84076848d0f7601b42b983870272028c188859e8037005412895c90f821c44b584003809a005400195c90036670c12887e11a4a34ba00dc00f03b1000e1dd801b148201340008a7d0bde11f44b0862314b20c4c001401b809a000453d9859006e006c00a4037920222d4000859714ad000e1fe804d0002616448088b50a86005422b90031ff2100c0088133006e0cd40018f04809b003c542801500e601340bc81c7004257243e0800f00b6301460a84710f760ff482b4073802a474c026d36102e211b40b6887100424acc201800f000230146078b7f07662e648f781b907d63072010c00f07a100560108075009a0ff400a8a4b2c9a066a00ac075002a06bc20483ef0b41005603a83fd000200540bc854900ea59341d987c1001e3c2c784808107c601ccbd0401580ea593419180150f823aca00ac3fd002a1f049c58dc11e1100560b687c1001e3c2c784843707660f8c77897a12bde06a400a970880fb150c040404d804201343dc9639001e1eec60a404d804201d4026800f0c55013603a800100fa0214913804d041606a410395631c65013603e8085001e593460a800100ea061c2368c1d056603f4b1886cb11be0dfc2c38c05181e11bc7a58179009902160078b7e80fb003c56b4075801e0f440ed80010a3e01d434b985911ea046c9e0849480eb1a5c28f807529f211bc2f1862f08da0004310985911ea23dc08d88c92772038c8ce80cd293a5d84118865880eb000400799e50d2e616447a811b277201d43eb824502ca4d3c32c407580021a5c62a850080e7003c0d0404d8c7609740f780d904ca01340d3820f00e500860078001004201d42c285070aee166462a852080eb003c5428001010a01d451c800114ae0c4c03e8eee80eb00041838a7b0a86020404381ef0bde00960c98147000211f40088353025100860108001001e009403a85070b3214842a19859010223d408d93c1034215e203ac0751471021e0009563146a38040c98e1480eb295c010800f00ea091417440858a8629ea03ec411000203c4040929b03264f2cbaf806d019a002203ac02500021044ade8a7e804b003c5424021801e00040108a370b0a489c52a4021800200842a180250a0e0f2429040258002008400085430102021cc2c8901116a5e4400888f723d21f841f985972fee316c77f8a2d09c6041a010c599146629441f980ea801f01d4000801d004a08ac0078589087e2a2c0108533029204b4ab18a351cb9003e04580c100ea0004042852d00fa003c012822b01e604b4ab18b8306260bd471a83c108fa2c82045c07d00ea003c28080fd03b502160078c0901821a5a007c075000201f40798025003a08ac0968021029214cc03b8d57001e397203ec22b159a009403a80010a5a020203ac025045604b4000807d00ea184456580c101ee2b4c29f80770292454c6ab8acf0922592a03ac07d004a04b4000865917fe030407b8109182614fc03b906107e601d203ec01d025a29fa012c01d025a009403e8a7e80eb00040c0982f306e444c5bb4025804a01d400e822b2e7d00960c5848b00ea030400080f3004a5d6408688d910ee601cbdd801d1516069452f402580ea03040c5801d000230240a4807d004a2974bc6818080fb0ef403ac697025a19640c5822b000201d49ce96290a2101d60c5801d11b221dc432807d0b12000403b80fb00e901f6115851e80eb18cc9d58169019a0582039d89f037900de82c81931fed006e0008037022a08740e98165043e006a012c48b081e05fcbb38a7a803f09cc135805d023d000600f80730002096c03a807d01cd000e2778db4800301cc04580e700f60a1c00f8025000204fc0fc8003012a0e0c13181cd07fa088431780e4804b022c0068483010a01cc073807b050e007c1fe8f0b07c6093c09b8add047a0ba43eb8024810b01cc073807b003e0274042408b80e600ec00f81fb00e6052c03e40858002120c00683fd1e1604dc11e407d87fe022a016ccf3026e33aa00fc01f005a0ba203ac07304b602f200fc073003e01f4046807502961004045407580e60a1c0f3807d2b4624d40428243026601d2046c28b003d01f6039828703ce01ec0e3809d02e2294c0008105090604cc1dc8092803f0074039828703ce026c01680e700f6071c04e816900021494054848307a267942ec864511ee1b3400f8127026e4d6c0558711285a075a00fc0e700e601ec04e815100fa01cc073807b003a0274000801f090605440e3816d02e208b414384610552027c058813301ea04840568a052a5a0232061c0851e163bbc14b82b11db654dc79a40bd850e01ec0e3933d000207e4538402d805a076a01dc8e1128254dc155402d8d2e0a0c3eb8073050e026c0ae80e700f6071c0b4802d05b20724098840d00761494054848304b606841e8862125d64ccc47a88cf004a054407693010476079c32b4025838e027404482590706009201dc00102ae02f40618173007500b607382a3038e01cc03d87d7050e055408581b5045e00040fc8157013a00fc1c1802d04b2) (q (ReplayFast.packedGroup 6 0x1c6c1ce40d381ae037c071846d017a03a416580d30d7207c4224821281a7037c0698e85228a5162069c0e101d2035c03880df01c611b4316801d0c7208a40ea981b01ca070428580db0762037419040c180a6030203cc05300f2030616080bd8c5a080a03cc16704be099c071846d0c5a007431c807905b603a4070981b017a1994336867302de09240c7839320d60e740b18870817b18b40728011257618b400e94172bae241203cc691288236440608c25190e30cc62b8c7907be327a029c0bd01aa014c1f781ff077a009c0b3826104ae0b2c1669041208a34d47d08dc700f23c1205ec46d0c5a06c483585af02be09a407482cb01a60e741d280110e3602f4316801d02fa058c11f40bd803a3d8c1de8a5700b22a2a05bc05d00b2022c93e80bc800302dc000406b80d60002047c08f000100c6018800082cf059c000416da7ca00020aec27d0001056613c800082af09dc000415584ea00020a4c2710001048e0918000824b0494000414784aa000208ec11d000104fe142800082774c8400041398886000209bc505000104d611b800082670634000413182760002097c6dd000104b61138000824f08940004121a346000208fc3af000104565778000821b2674000410b8a560002084c21b0001041e39d8000820b086400040fd842e000207dc215000103de8b1800081eb084400040f184f60002076d277000103aea14800081cb07d400040df83e6000206bc1eb0001033e687800081970f3400040c183a2000205ec74d000102d62988000815b077400040ab839e0002054d7b900010296c57800081470714000409f833a000204cc8410001024e0c88000811b4cd4000408ba3660002043d461000102169fe800080fb477c0004075a42e0002039c177000101c6aa1800080df1c94000405f8ec6000202ec32b0001016e186800080b31cbc000404d8e0e0002020d181000100ee29e800080731db400040378ece0002019c761000100b62a08000804b151400040218ee2000200fc6c30001006e1778000802f1cc40004015862a0002009c3170001003e06b8000801b1dcc000400b88ba0002001c0010a96149411980388003000c00687b90026176cb3180150c5e004c00185db00025e0c4808865001a006c0718203039611b4066858d21de0efc007800b0a6e625c09a806d090206fc1858209013216aa005c00f002a18bc0018001040603342be80130bb65e0c480886511ee2324311801b00e6150c0408135002e01dc038806f187607bc2fb81ab035a1bf4005400f80361a5c07680130006176c000978311f221ac00a862f001e038c0e58169077e0034877858d08da23dc31187b90036150ca498081037e005c0bd923d01e2487403681ef0616117c0ac96b6802f005c00d851e802f006c0098001006e006c34b80130c42000c96e88f723d200343dc920d0056013200ac7c1001b0034009c01b004100360268003000200cc03b819500e600340f48307007602d400a400d8066000c0ca8001001a005402e8352801b000c0ca800f0002006c01980a50102009403b85db0c46191c4808865001a002466d802d19be03348a68134801b003c000801b006602940018195001a020401280130c46005c1c08f0a802f003c000801b014a000c0ca8081089601dc097813306de047c02f8059033e0ddc30086170a22025c0e54013801e000400d8033014a000c0ca8081072201dc79d8cf1032604bc09b813306a601740208eed1e6e3cb44c98ec50d520bac44d400d806601cc009800d0002003c00d80a50102007c001819500020d4c23e800f089604cc1b7811f02224dfc1f1400d8006000403980330036004c00f8077001e0294674800d026e005c1c0823c802f000c00094210065004e0198073003e000c0008077032a004c1a98016803f000c0008077001e006c05285db0c46191c4808865019e04d407698a30311004e0018001006601dc00980179ac60e046a0401388fa004c0018001006601dc007801b014a176c311864711f221ac46281951d0e05a401f81990952007a009c00100060654019801300b6080400b811e80bb000c0ca805d0001016e0398003000200cc03b800f003602940ca844b1aae01d402d8fb100bb017412c811f007e3a1203ac003000201dc007801b014a355c0ca80cf016a379202dc00f000200cc225822d00e60e4400d80a50006176c311864711f2231447a88cf08fa407403a962900b501d6001800100ee006c321889b0d5624ba00ac003000200cc03b800f0036029400a407380361a5a019c01b000200cc01bc5430d2d00ce019803723de0132019c001010207bcab180331c2a384c70281330fe2383a019c01b0002032c0198642809b000c0ca82e8806f01340f7803700361402026c01b009a1a5a02dc01b0cb1013603e8000806f006c001800103b6131c32c401b877a000a00ac0df19e5000e0078001002a013400187fd006e016c0bc85490102112c00d83e31e160dfc73f405b80060134000858907fa30b452b403780b601cc3dc94b7006e000c3fe800f07c60134000858914f60ff42a185ef001a4182039c03700060134000858914f6188c8eb90e330b1016e01b80030ffa003c1f1804d000267943e0805b11ee47a4bcb907300e616642fc854306fe4b22039d79723ad00de03983fd002a572403983f70372) (ReplayFast.packedGroup 6 0x13402e8021001a1aa45c191d52fd64b8c03781fd0bee06b40d580ef0f521a0427884f708ce00d44c7883a806f00bc0978901116a0054208982c805f00bc01b809b155100de0178aa9003600b4314804d03b60214067805d11f6249c0108723040a2e0c1fe8120805f00b400d802f006e514c01c92dd27a61624ae485e68073514c009802d009a23dc47d91e9124e008408687230a0208141fb8086806f18a428f80b7010a2b6c0678901030222d455883fd28d500be04d851f2e7e026c4b381e7005e2b52019c093058609ba017c7bb009a00b49e992c911ee05a4aee40278bf617e428a852900ee02a200fc1410ba9001600880490855000e040800500da026c0a78145050e01ec0e3822d0142027404a808902d20e0c99e81cd0c3a020c317801f00063c7401384710d6648f42cc40278bf248f428a400380da17b434384ab08e24bc499280032026395402b84d92a563f7200fc13f020e48f4082400581ce052c27c80fd2135000e27c82c90006001402f801f0d0a091c0178649006e00e40138de51be200446ed81ed10f221ec8ab889d2e7a00cc6d38dd500e6042435c81a906da58fc0624027807200bc00f800509f20b24a9b82c3028e01040218011004d010e00184f9058654dc1648005003e00bc01c81470d0a091c324838b1bc5010627c8685048e192402f838b1bdd009e27c82c32a6e0b240a38039003e1a140028247005e192437a8041008607b443c887b22ae2274b9e8033004e368a020c4f9058654dc16481470072007c3428005048e00bc324810910260104021c38b1bb1010634282470c9207b443d889d006635f201cc4f9003e1a140028247005e19241648d7a806f13e400f8685000a091c017864900be0b2400180391ba2372c6e980111b9207b443c887b22ae215c44e973d1b4200dc0398dc709f60bb40808409065900e61be801e806f028c409833907c500ce22882ed065900be002805f005e00cc0a28e11006613e4161802f003e090404a8089028a0b24a9b81f7006e019c0148039028e39341c78df502c60de471d4039828e0e241b8838b1bf2058c71e4037806600bc002801f048e1a140a284f9059235942cd80b102e500ce27c82c905861b0403d84f92a6e0b0c139402f8006011a00fc003003e011a013c1270081007e002805f2a6e3ac437a80792a6e3aa4013800509f20b24a9b801f1d3a00cc6b8401faa6e007c0a28dfa804f007c27c82c304820254044809d028a1bd403c806d000a54dc039810906720a347548dfb09f20b24a9b82c31d6a051c409844f02060bb42a785270a4214446b881c709da025a00fc00500be13e4164953705861b0400f802700222a940a8923300d1009e00f95370dea000c674849f00f23dea00fc6f50d82007c03c8414803f001427c82c92a6e0b0c360801106da007c01380731a1200bc6658cfd197a33d4019c0352e56460a017c6c1129e00bc7138d671c2e00cc2e68e1e80670b9c0518e1c805f572c421884522ae213c8c180c6804f017c7c08d031c4a367401a82532ae1007e27c82c92a6e0b0c019400589f20b0c00295371d41001627c82c3000a0b246bb400589f21bd416186c1005e009c27c80db016213e4161802f002202cc00f80051dc5007ea9b86f509f20b0c360822d049a007c4878ccd06da55fca9f810f0055001605980050d8213e4161802f006e127c66f403789f20b24a9b82c306da31fc666803380f609b404d953e805f13e416195370592051c34284f9005e02cc06c402f89f20b0c001802f1c6205147fc402f800613e41618e0109f20b0c0a2838b2035000e01c80c1000613e416186f52a6e01e47aa8ff707160dc480894af1fe1009e03c802e800700e406080370066403c02780270392000c07340338006030402782c1057e00cc01b80431bae3dfc34280510286559c7298faf016608d42cd4051806e149436080d51a9d010e02782a501820b0415f8033006e034c6cd8043198a65ec02880552aca3692021c04f057e0b0406080330a4a010c0a189e92f4618bc90f83b905ee04c2069c04f01a602cc06b80db8d0a0366125859a81af013c15f80371d5d034e02780c1057e00cc01b80d31f26388c0f080530035034e02782a501820b0415f8033006e3c1434283890716034c0a195410ce2166c0e3800521de65ec6ae40d39bee43bc7324033806600dc2929089026e3c141c4838b1d3243bc854404f806e00cc02780d332263cc2069c003006e00cc06080d312b62824737908881a7013c01b8f050182149436081df01a6375c15a8f7f04c2046406ac4a10829034e292815331c60cda027c0c1007200dc292811f201e256c49981c90d46013c47482b70006646c05040c1807200dc29280c101a6035408f895b1c6e631c4998dbc81ab000c360846f0a4a126c20a80d30142077a069c0c10a4a126c341803701a603541608ded0466006a06ac003018200dc01c86830936034c0738dbc8183126c3418039006613e416182c901a603046df40d3800613a401a93ac818313e416495370dea0b0c360846f0a4a126c20a80390082027c06080df025a03641068245003658fc7ce8dc31ebe08d427492128183027c24d852503c204b40cb82f680f31a6c02040538c5a039c101403180a618b403c80c101a600c4167820281a7038c23680d30c5a16bc13480e501d2))) (q (ReplayFast.packedGroup 5 0xc841c994a10cc619ac33b86730f7e00242e780fb11ca125c007802300d6039a007d4a1019201fc03596b9029a1672004c0c9008a000c0028501101a1c14030826e800b00443168639036241ac2d7804502b6001400491ed101a003c86d80190b82172c05f804a801f00440ad8005001247b440988110b5e026c31c80b9022e469c63781db002e1962004d06b0b5e011404d801d0bbe007a002c09b0c5a0394007815508c5000e00185890ffa007400283f702790016008801b000a026c004803b000600740298521027e141c02d8059004249f403e40058036002401d800300220074290813f0fbe01640098021000a248c3e792030af201d401585068013006c0128009006a001a012c01b08f6001a004c01b0006002400e8521011a18da004c7fd07c60022002c01b33d6022a001c7fd0022000c00791ec8007004400187fd0c5a03940d885bb0c9e078c00d87fd002218b407280030b5e026c05c8005015641ac0ca91ed2992029c0aa8077022204ac6b08d5100b211c42944009803600943fe814901ea01c484e40038036000c013801108f6009402680090c2203c4321400980361f7c314847b0c5a135c052813b02160c1c13488c7026a05b406681c7267a002403d81b3007e024401440278036000c01d802702ae0202013c0030ffa006c31680e502aa00ec0078659009a0004a6484d702d24bc42f340038a3e000c01a8011800e006a001c63b004e006c01d87fd07c600bc0018195010231cc01682a32f46071c6c5803900223c7409484ef09da139479a80af013e024c34880e3036e088c0ba815d2a1a5ae4152811c807313e407e8f34805f006c01d81590101009e31d81950ffa18b40728339007200bc00d803b004d00e600d80770c5a05ec0ca857d0c4a11c4afd8113196a05a46318f1d0396071c32780e3007a49d403140378672020201ac1850465006e34b83bd003629ea017c00f2991006e00d801d1809006e320801b28a61a5a000c62d0932072c27c800101c500b6073814d018500360d7841d0159001e003801b28a5001e1e8800700360eaa003c0070036003424a81810a0200bc09788f501ee076a006c0070dc61b84017802d003618a402681db01d6108c09788f511ee046c46492b9050217dc0d681ab01f213c427b8035106e214406884f91e69001e026812f11ee47a400383fd07660ba478287f52f42024c9cc4007806e00bc00d8181056600345c1812f11ee232447a9203001600b4314804d01964754bf592e3219a07f42fb81ad0f9a1ea403784f109ee119c01a868d01a22144426890310ae001c07f400d825e23ec49388f7119223d4901802d0c52) (q (ReplayFast.packedGroup 4 0x1c02940038002006c02684930022001c0b08001024a004400583fd000600c2003c001003600141f987e1080e03b2002c00100220074ccb400382ca00ca000c011001e000c2808007000a00742c48001001a0614004862d003a038c0c084ad30360794101400d800218b40914009801a076a000c00508f60ce439085e700120002007c01b092a001c00280130076004400e8589001e00da009c011006a0012007c077022a076a004c01b003a162401d804d02d24bc42fa816a800f006c00380030a02147c002906b0b5e05a40ad80cd006a002423680648013006c2f3804d02650016004801100060014280862d003a147c32c858902f6004c23d800f0bce15d400b827e8027006c316845b01e609fcab18c448013004400485df0025002600485750027179c00d804d00221964007809903b5003e00d800108f605a409c4009802200740048589001e11ec009817b0cb2005e05a81da8027001428f400f800a023c00d8011003a005c2c44009801202f400840098022000c280862d0c72194c32a88110012072c07181b300260554236800f0b9e006401e841880330044002862d0396038c236802303aa018200bc45b0cb1004e24c814b0045003e185835b00460eb2004c0110c5a18e400180050a02195440680bb10262044329801d0386) (ReplayFast.packedGroup 1 0x41fe8001000a000c00a8ede8007000400d800b00060134167849280070004008800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34278 : (runProg 6 (evenMask 217) (s34278,get4 s34278 0) p34278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3234 u64 64),(R Z7658 u94 94),(R u1 Z3 1)⟩,⟨Z921,Z4859,Z921,Z921⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R (R Z5825 u60 60) u102 102) u124 124),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2315 109),(R (R Z7056 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z165,Z3496,Z7819,Z165⟩,⟨Z1068,Z5041,Z1068,Z1068⟩,⟨(R Z1778 u102 102),Z6342,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2524 49),Z7191,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z324,Z3764,Z324,Z324⟩,⟨Z1167,Z5381,Z1167,Z1167⟩,⟨Z2018,Z6789,Z2018,Z2018⟩,⟨Z2731,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z542 107),Z4342,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R (R (R Z5581 u60 60) u87 87) u124 124),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2176,(R (R Z6926 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2873,Z7471,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3263,Z7679,(R u65 Z29 65)⟩,⟨Z982,(R (R Z4891 u60 60) u124 124),Z982,Z982⟩,⟨Z1588,Z5954,Z1588,Z1588⟩,⟨(R u45 Z2331 45),Z7077,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z186,Z3589,Z7843,Z186⟩,⟨Z1102,(R (R Z5219 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1856,(R Z6594 u94 94),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3825,Z354,Z354⟩,⟨Z1216,(R (R Z5416 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2047,(R Z6817 u64 64),Z2047,Z2047⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7384 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4561,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1400,(R (R Z5714 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u43 Z2214 43),(R Z6950 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,(R Z7531 u94 94),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R Z7769 u94 94),(R u65 Z64 65)⟩,⟨Z999,Z4951,Z999,Z999⟩,⟨(R Z1619 u87 87),Z6094,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,(R Z7137 u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z231 65),Z3641,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,Z5271,Z1124,Z1124⟩,⟨Z1879,(R Z6722 u94 94),Z1879,Z1879⟩,⟨Z2628,(R (R Z7316 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z383,Z3880,Z383,Z383⟩,⟨Z1243,(R (R (R Z5485 u60 60) u102 102) u124 124),Z1243,Z1243⟩,⟨Z2063,(R (R Z6855 u64 64) u94 94),Z2063,Z2063⟩,⟨Z2816,Z7406,Z2816,Z2816⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4698 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u28 Z1430 28),(R Z5764 u102 102),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2234 107),Z6980,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7577 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3395,(R (R Z7786 u64 64) u94 94),(R u65 Z125 65)⟩,⟨Z1027,(R (R Z5009 u60 60) u124 124),Z1027,Z1027⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z6262 u16 16) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2506 113),(R Z7166 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3708,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1150,(R Z5331 u87 87),Z1150,Z1150⟩,⟨(R Z1939 u102 102),(R (R Z6768 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2678 u124 124),(R (R Z7335 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4118,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1302 u90 90),(R Z5546 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2094,(R Z6882 u64 64),Z2094,Z2094⟩,⟨Z2846,(R Z7435 u94 94),Z2846,Z2846⟩⟩,⟨⟨Z767,Z4794,Z767,Z767⟩,⟨Z1509,(R Z5789 u102 102),Z1509,Z1509⟩,⟨(R u107 Z2270 107),Z7024,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7619,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3238,(R Z7666 u64 64),(R u1 Z11 1)⟩,⟨Z932,(R Z4868 u102 102),Z932,Z932⟩,⟨Z1575,(R (R (R Z5836 u60 60) u102 102) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2319 109),(R (R Z7061 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z173,Z3506,Z7827,Z173⟩,⟨(R Z1089 u87 87),Z5053,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1782 u102 102),Z6450,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2528 49),Z7230,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,Z3794,Z331,Z331⟩,⟨Z1203,Z5389,Z1203,Z1203⟩,⟨Z2023,Z6794,Z2023,Z2023⟩,⟨(R u62 Z2749 62),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4356,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1324 26),Z5666,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2180,(R (R Z6930 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2877,Z7479,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3310,(R Z7684 u64 64),(R u65 Z34 65)⟩,⟨Z986,(R (R Z4902 u60 60) u124 124),Z986,Z986⟩,⟨Z1592,(R Z6026 u64 64),Z1592,Z1592⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7086 u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z190,Z3609,Z7849,Z190⟩,⟨Z1106,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1106,Z1106⟩,⟨Z1862,Z6637,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,⟨Z1220,Z5443,Z1220,Z1220⟩,⟨Z2051,Z6823,Z2051,Z2051⟩,⟨Z2792,(R (R Z7388 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z618,(R (R Z4580 u60 60) u124 124),Z618,Z618⟩,⟨(R Z1407 u92 92),(R (R (R Z5729 u60 60) u102 102) u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2221 43),Z6959,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2895 49),(R Z7536 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,(R Z7773 u94 94),(R u65 Z68 65)⟩,⟨(R u28 Z1003 28),(R Z4958 u102 102),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1623 u87 87),(R Z6166 u64 64),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7141 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,(R (R Z5282 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1884,(R (R Z6732 u16 16) u80 80),Z1884,Z1884⟩,⟨(R Z2652 u60 60),(R (R Z7320 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,⟨Z1247,(R (R Z5500 u60 60) u124 124),Z1247,Z1247⟩,⟨Z2067,(R Z6862 u64 64),Z2067,Z2067⟩,⟨Z2827,Z7418,Z2827,Z2827⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (R Z4728 u60 60) u124 124),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1469,Z5769,Z1469,Z1469⟩,⟨(R u107 Z2238 107),(R Z7002 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,(R Z7599 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,(R Z7791 u94 94),(R u65 Z130 65)⟩,⟨(R Z1036 u92 92),Z5015,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6276 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z7170,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3722,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1154,(R Z5335 u87 87),Z1154,Z1154⟩,⟨Z1956,(R (R Z6773 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,(R (R Z4244 u60 60) u124 124),Z459,Z459⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5551 u87 87) u102 102),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R Z2098 u102 102),(R Z6892 u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2853,(R Z7453 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R Z775 u80 80),Z4801,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1515 u94 94),(R (R (R Z5793 u60 60) u102 102) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2277 107),(R Z7030 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3147 109),Z7628,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3244,Z7671,(R u65 Z21 65)⟩,⟨Z941,Z4875,Z941,Z941⟩,⟨Z1580,(R (R Z5847 u60 60) u124 124),Z1580,Z1580⟩,⟨(R u109 Z2323 109),(R (R Z7065 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z177,Z3522,Z7834,Z177⟩,⟨(R Z1094 u87 87),Z5201,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1819 107),Z6506,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z7258 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z344,Z3811,Z344,Z344⟩,⟨Z1207,(R (R (R Z5394 u60 60) u102 102) u124 124),Z1207,Z1207⟩,⟨Z2029,Z6802,Z2029,Z2029⟩,⟨Z2757,(R (R Z7375 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4410 u60 60) u87 87) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨Z2201,Z6934,Z2201,Z2201⟩,⟨Z2881,Z7484,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3315 u124 124),(R Z7697 u94 94),(R u1 Z39 1)⟩,⟨(R u28 Z991 28),Z4927,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1602,Z6044,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7109 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z194,Z3615,Z194,Z194⟩,⟨Z1110,(R (R Z5255 u60 60) u124 124),Z1110,Z1110⟩,⟨Z1867,Z6658,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,Z3866,Z369,Z369⟩,⟨Z1224,(R Z5456 u102 102),Z1224,Z1224⟩,⟨Z2055,(R Z6828 u64 64),Z2055,Z2055⟩,⟨Z2797,(R (R Z7392 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4610 u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1411 u92 92),(R (R Z5747 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2225 43),Z6967,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2930 113),(R Z7556 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R Z7777 u94 94),Z88⟩,⟨(R u28 Z1007 28),(R (R Z4971 u87 87) u102 102),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1627,(R (R Z6234 u16 16) u80 80),Z1627,Z1627⟩,⟨Z2482,(R Z7151 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R Z268 u14 14),Z3682,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1140,(R (R Z5295 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1888,Z6742,Z1888,Z1888⟩,⟨Z2661,(R (R Z7325 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4037 u60 60) u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1251 u87 87),(R Z5522 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2080,(R Z6868 u64 64),Z2080,Z2080⟩,⟨(R Z2836 u87 87),Z7423,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R Z4748 u60 60) u124 124),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1487,Z5774,Z1487,Z1487⟩,⟨Z2242,(R Z7006 u94 94),Z2242,Z2242⟩,⟨(R u107 Z3037 107),(R Z7603 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z152,Z3463,(R (R Z7795 u64 64) u94 94),Z152⟩,⟨(R Z1040 u92 92),(R Z5021 u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1742,(R (R Z6286 u16 16) u80 80),Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z308,Z3741,Z308,Z308⟩,⟨Z1158,(R (R Z5360 u60 60) u124 124),Z1158,Z1158⟩,⟨Z1964,(R (R Z6777 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4310,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1312 26),(R (R Z5561 u87 87) u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6917 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2864 u64 64),(R Z7457 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4810 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,Z5807,Z1521,Z1521⟩,⟨(R u45 Z2301 45),(R Z7035 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3176 62),Z7636,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3258,Z7675,(R u65 Z25 65)⟩,⟨Z960,(R (R (R Z4880 u60 60) u102 102) u124 124),Z960,Z960⟩,⟨Z1584,(R (R Z5861 u60 60) u124 124),Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z7069,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z181,Z3540,Z7838,Z181⟩,⟨Z1098,Z5211,Z1098,Z1098⟩,⟨Z1837,(R Z6582 u94 94),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z7287,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3818,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1212,Z5403,Z1212,Z1212⟩,⟨Z2041,Z6811,Z2041,Z2041⟩,⟨(R Z2782 u126 126),(R (R Z7379 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4524 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1371,(R (R Z5699 u60 60) u124 124),Z1371,Z1371⟩,⟨Z2206,Z6941,Z2206,Z2206⟩,⟨Z2885,(R Z7503 u94 94),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R (R Z7704 u64 64) u94 94),(R u1 Z44 1)⟩,⟨Z995,(R (R Z4934 u60 60) u124 124),Z995,Z995⟩,⟨Z1610,Z6078,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7117 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,(R (R Z5265 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1875,(R Z6700 u64 64),Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3875,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1239,(R (R Z5470 u60 60) u124 124),Z1239,Z1239⟩,⟨Z2059,(R Z6850 u94 94),Z2059,Z2059⟩,⟨Z2810,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4640 u60 60) u102 102) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1419 28),Z5756,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2229 107),Z6976,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,Z7572,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R (R Z7781 u64 64) u94 94),(R u65 Z115 65)⟩,⟨Z1018,(R Z4978 u87 87),Z1018,Z1018⟩,⟨Z1660,(R (R Z6246 u16 16) u80 80),Z1660,Z1660⟩,⟨(R Z2486 u80 80),Z7159,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z272 u14 14),Z3688,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1145 u94 94),(R (R Z5307 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 Z1898 45),(R (R Z6764 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2673,(R (R Z7330 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z404 u80 80),Z4062,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1293,(R Z5541 u87 87),Z1293,Z1293⟩,⟨Z2084,Z6874,Z2084,Z2084⟩,⟨Z2840,Z7429,Z2840,Z2840⟩⟩,⟨⟨(R Z748 u16 16),(R Z4785 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(R (R Z5780 u60 60) u124 124),Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z7020,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),Z7612,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z160,Z3488,Z7803,Z160⟩,⟨Z1063,(R Z5031 u102 102),Z1063,Z1063⟩,⟨Z1756,(R Z6314 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z317,Z3760,Z317,Z317⟩,⟨Z1162,Z5376,Z1162,Z1162⟩,⟨Z1969,Z6781,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨(R u26 Z1316 26),(R Z5571 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6921 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z7466,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4821 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 Z1528 62),(R (R Z5815 u60 60) u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2311 45),Z7051,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7654 u94 94),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3235 u64 64),(R (R Z7659 u64 64) u94 94),(R u1 Z4 1)⟩,⟨Z922,Z4861,Z922,Z922⟩,⟨Z1572,(R Z5828 u102 102),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R (R Z7057 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z166,Z3498,Z7821,Z166⟩,⟨Z1076,(R (R Z5044 u60 60) u124 124),Z1076,Z1076⟩,⟨(R Z1779 u102 102),(R Z6346 u64 64),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2525 49),(R Z7193 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z325,Z3769,Z325,Z325⟩,⟨Z1168,(R Z5382 u102 102),Z1168,Z1168⟩,⟨Z2020,Z6790,Z2020,Z2020⟩,⟨Z2734,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z545 107),Z4348,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2177,(R (R Z6927 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2874,Z7474,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3298,(R Z7681 u64 64),(R u65 Z30 65)⟩,⟨(R Z983 u87 87),Z4894,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1589,(R (R Z5966 u16 16) u80 80),Z1589,Z1589⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7078,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z187,Z3591,(R Z7845 u64 64),Z187⟩,⟨Z1103,(R Z5223 u87 87),Z1103,Z1103⟩,⟨Z1857,(R (R Z6598 u64 64) u94 94),Z1857,Z1857⟩,⟨(R u113 Z2558 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3826,Z356,Z356⟩,⟨Z1217,(R Z5419 u87 87),Z1217,Z1217⟩,⟨Z2048,(R Z6820 u94 94),Z2048,Z2048⟩,⟨Z2787,(R (R Z7385 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4577 u60 60) u124 124),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1401,Z5716,Z1401,Z1401⟩,⟨(R u43 Z2216 43),Z6951,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2891,(R Z7532 u94 94),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R Z7770 u94 94),(R u65 Z65 65)⟩,⟨(R u28 Z1000 28),(R Z4952 u87 87),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1620 u87 87),(R Z6098 u64 64),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2456 u64 64),(R Z7138 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3653,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,(R (R Z5274 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1880,Z6724,Z1880,Z1880⟩,⟨Z2647,(R (R Z7317 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z385,Z3881,Z385,Z385⟩,⟨Z1244,Z5490,Z1244,Z1244⟩,⟨Z2064,Z6856,Z2064,Z2064⟩,⟨Z2818,Z7411,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4700 u60 60) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1466,(R (R (R Z5765 u60 60) u102 102) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2235 107),(R Z6981 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7579 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R Z7787 u94 94),(R u65 Z126 65)⟩,⟨Z1028,Z5012,Z1028,Z1028⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R Z6266 u16 16) u80 80),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2507 113),Z7167,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3710,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1151,(R (R Z5332 u87 87) u102 102),Z1151,Z1151⟩,⟨Z1949,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1949,Z1949⟩,⟨(R Z2679 u124 124),(R (R Z7336 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u90 90),(R Z5547 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2095,(R Z6883 u64 64),Z2095,Z2095⟩,⟨Z2847,Z7441,Z2847,Z2847⟩⟩,⟨⟨(R Z772 u80 80),Z4795,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1510,(R Z5790 u102 102),Z1510,Z1510⟩,⟨(R u107 Z2272 107),Z7025,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3121 45),Z7623,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3239,Z7667,(R u1 Z18 1)⟩,⟨(R Z933 u90 90),Z4871,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1576,(R (R Z5840 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u109 Z2320 109),(R (R Z7062 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z174,Z3517,(R Z7829 u64 64),Z174⟩,⟨(R Z1090 u87 87),(R (R Z5055 u60 60) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z1789 43),Z6486,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R Z7239 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z333,Z3795,Z333,Z333⟩,⟨Z1204,(R Z5390 u102 102),Z1204,Z1204⟩,⟨Z2025,(R Z6797 u94 94),Z2025,Z2025⟩,⟨Z2750,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4358 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1325 26),Z5667,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2195,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2195,Z2195⟩,⟨Z2878,Z7480,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3311 u124 124) u126 126),Z7685,Z35⟩,⟨(R Z988 u87 87),Z4922,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1594,(R Z6028 u64 64),Z1594,Z1594⟩,⟨(R u109 Z2356 109),Z7093,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z191,Z3610,(R Z7850 u64 64),Z191⟩,⟨Z1107,(R Z5234 u87 87),Z1107,Z1107⟩,⟨Z1863,Z6638,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z363,Z3831,Z363,Z363⟩,⟨Z1221,Z5445,Z1221,Z1221⟩,⟨Z2052,Z6824,Z2052,Z2052⟩,⟨Z2793,(R (R Z7389 u16 16) u80 80),Z2793,Z2793⟩⟩,⟨⟨(R u45 Z631 45),(R Z4590 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1408 u92 92),(R (R Z5735 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2222 43),(R Z6962 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),(R Z7537 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R Z7774 u94 94),(R u65 Z69 65)⟩,⟨(R u28 Z1004 28),Z4959,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1624 u87 87),(R Z6168 u64 64),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7142 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3675,Z244,Z244⟩,⟨Z1133,(R Z5285 u102 102),Z1133,Z1133⟩,⟨Z1885,Z6733,Z1885,Z1885⟩,⟨(R Z2653 u60 60),(R (R Z7321 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z392,Z3886,Z392,Z392⟩,⟨(R Z1248 u87 87),(R (R Z5503 u60 60) u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2068,Z6863,Z2068,Z2068⟩,⟨Z2830,Z7419,Z2830,Z2830⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4736,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1471,Z5770,Z1471,Z1471⟩,⟨(R u107 Z2239 107),(R Z7003 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3011 43),(R Z7600 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z139,Z3434,(R Z7792 u94 94),Z139⟩,⟨(R Z1037 u92 92),Z5016,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6278 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7172 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3733,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1155,(R Z5336 u87 87),Z1155,Z1155⟩,⟨Z1959,(R (R Z6774 u16 16) u80 80),Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4258 u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5552 u87 87),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R Z2099 u102 102),Z6897,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2856,(R Z7454 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z776,Z4802,Z776,Z776⟩,⟨(R Z1516 u94 94),(R Z5795 u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2294 u124 124),Z7031,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 Z3150 109),(R Z7629 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3246,(R Z7672 u64 64),(R u65 Z22 65)⟩,⟨Z957,(R Z4876 u102 102),Z957,Z957⟩,⟨Z1581,(R (R Z5851 u60 60) u124 124),Z1581,Z1581⟩,⟨(R u109 Z2324 109),(R (R Z7066 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3524,Z7835,Z178⟩,⟨Z1095,(R (R Z5205 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u107 Z1827 107),Z6518,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z7262 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3813,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1209,(R Z5396 u102 102),Z1209,Z1209⟩,⟨Z2032,Z6806,Z2032,Z2032⟩,⟨Z2764,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z559,(R (R (R Z4412 u60 60) u87 87) u124 124),Z559,Z559⟩,⟨(R u28 Z1361 28),(R (R (R Z5684 u60 60) u102 102) u124 124),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2202,(R Z6937 u94 94),Z2202,Z2202⟩,⟨Z2882,(R Z7485 u64 64),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3316 u124 124) u126 126),(R Z7701 u94 94),(R u1 Z41 1)⟩,⟨Z992,(R Z4929 u102 102),Z992,Z992⟩,⟨Z1604,(R Z6066 u94 94),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7110,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,Z5257,Z1111,Z1111⟩,⟨Z1869,(R Z6688 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z3868,Z372,Z372⟩,⟨Z1225,Z5457,Z1225,Z1225⟩,⟨Z2056,(R Z6838 u64 64),Z2056,Z2056⟩,⟨Z2807,(R (R Z7393 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4612 u60 60) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (R Z5751 u60 60) u124 124),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2226 107),(R Z6970 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),(R Z7565 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R Z7778 u94 94),(R u1 Z89 1)⟩,⟨Z1008,(R Z4972 u87 87),Z1008,Z1008⟩,⟨(R u28 Z1630 28),(R (R Z6236 u16 16) u80 80),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R Z2483 u80 80),Z7154,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z269 u14 14),Z3683,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1142 u94 94),Z5297,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1889,Z6743,Z1889,Z1889⟩,⟨Z2664,(R (R Z7326 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4038 u60 60) u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1252 u87 87),(R (R (R Z5529 u60 60) u87 87) u124 124),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2081,Z6870,Z2081,Z2081⟩,⟨(R Z2837 u87 87),(R Z7425 u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z724,(R Z4770 u87 87),Z724,Z724⟩,⟨Z1488,(R (R Z5776 u60 60) u124 124),Z1488,Z1488⟩,⟨(R u43 Z2243 43),(R (R Z7008 u64 64) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),(R (R Z7604 u64 64) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z156,Z3464,(R (R Z7796 u64 64) u94 94),Z156⟩,⟨(R Z1041 u92 92),Z5024,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1746,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1746,Z1746⟩,⟨(R u113 Z2515 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z309,Z3756,Z309,Z309⟩,⟨Z1159,(R (R Z5370 u60 60) u124 124),Z1159,Z1159⟩,⟨Z1965,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4314 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1313 26),(R (R (R (R Z5563 u60 60) u87 87) u102 102) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6918 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),(R Z7458 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4816 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 Z1523 62),(R (R Z5808 u60 60) u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2306 45),(R Z7036 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7641,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3260,Z7676,(R u65 Z26 65)⟩,⟨Z970,Z4884,Z970,Z970⟩,⟨Z1585,(R (R Z5863 u60 60) u124 124),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R Z7073 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3545,(R Z7839 u64 64),Z182⟩,⟨Z1099,(R Z5214 u102 102),Z1099,Z1099⟩,⟨Z1849,(R Z6586 u94 94),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z7292 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3820,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1213,(R (R Z5405 u60 60) u124 124),Z1213,Z1213⟩,⟨Z2043,Z6812,Z2043,Z2043⟩,⟨(R Z2783 u102 102),(R (R Z7381 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z593,Z4532,Z593,Z593⟩,⟨Z1397,(R (R Z5702 u60 60) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2210 43),Z6942,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2886,Z7507,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,Z7708,(R u1 Z45 1)⟩,⟨Z996,(R Z4938 u87 87),Z996,Z996⟩,⟨Z1611,Z6082,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7119 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1115,Z5267,Z1115,Z1115⟩,⟨Z1876,(R (R Z6715 u16 16) u80 80),Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3876,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1240,(R Z5473 u102 102),Z1240,Z1240⟩,⟨Z2060,(R Z6851 u94 94),Z2060,Z2060⟩,⟨Z2811,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2811,Z2811⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4664 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R (R Z5758 u60 60) u124 124),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2230 107),Z6977,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7573,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3390,(R Z7782 u94 94),(R u65 Z116 65)⟩,⟨Z1019,Z4992,Z1019,Z1019⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z6257 u16 16) u80 80) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2490 49),Z7160,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3691,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1146 u94 94),(R (R Z5311 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1899 45),(R (R Z6765 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2675 u124 124),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4064,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1296,(R (R Z5543 u87 87) u102 102),Z1296,Z1296⟩,⟨Z2085,(R Z6877 u64 64),Z2085,Z2085⟩,⟨Z2841,Z7430,Z2841,Z2841⟩⟩,⟨⟨(R Z749 u16 16),Z4789,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1505,Z5782,Z1505,Z1505⟩,⟨(R u43 Z2249 43),(R Z7021 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3047 u124 124),Z7613,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3489,(R Z7807 u64 64),Z161⟩,⟨Z1064,(R (R (R Z5033 u60 60) u102 102) u124 124),Z1064,Z1064⟩,⟨Z1771,(R Z6316 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2519 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z318,Z3761,Z318,Z318⟩,⟨Z1163,Z5377,Z1163,Z1163⟩,⟨Z1996,(R Z6784 u94 94),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4328,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1317 26),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,Z7468,Z2870,Z2870⟩⟩,⟨⟨Z883,(R (R (R Z4823 u60 60) u87 87) u124 124),Z883,Z883⟩,⟨(R u26 Z1530 26),(R Z5818 u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2312 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7655 u94 94),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3236 u64 64),Z7663,(R u1 Z8 1)⟩,⟨(R Z930 u90 90),Z4864,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1573,(R (R (R Z5829 u60 60) u102 102) u124 124),Z1573,Z1573⟩,⟨(R u109 Z2317 109),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z167,Z3500,(R Z7822 u64 64),Z167⟩,⟨Z1077,(R (R Z5048 u60 60) u124 124),Z1077,Z1077⟩,⟨(R Z1780 u102 102),(R Z6348 u64 64),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2526 49),Z7200,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z328,Z3773,Z328,Z328⟩,⟨Z1170,Z5385,Z1170,Z1170⟩,⟨Z2021,(R Z6792 u64 64),Z2021,Z2021⟩,⟨(R u62 Z2742 62),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4352,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5653,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2178,(R (R Z6928 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2875,Z7475,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3299,Z7682,(R u65 Z31 65)⟩,⟨(R Z984 u87 87),(R (R Z4895 u60 60) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1590,(R Z5994 u94 94),Z1590,Z1590⟩,⟨(R u45 Z2334 45),Z7079,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z188,Z3595,(R Z7847 u64 64),Z188⟩,⟨Z1104,(R Z5224 u87 87),Z1104,Z1104⟩,⟨Z1858,(R (R Z6600 u64 64) u94 94),Z1858,Z1858⟩,⟨Z2574,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z357,Z3827,Z357,Z357⟩,⟨Z1218,(R Z5420 u87 87),Z1218,Z1218⟩,⟨Z2049,Z6821,Z2049,Z2049⟩,⟨Z2789,(R (R Z7386 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4578 u60 60) u124 124),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1403,(R (R Z5722 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u43 Z2217 43),Z6955,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2892,(R Z7533 u94 94),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R Z7771 u94 94),(R u65 Z66 65)⟩,⟨Z1001,Z4954,Z1001,Z1001⟩,⟨Z1621,(R (R Z6106 u16 16) u80 80),Z1621,Z1621⟩,⟨(R Z2457 u16 16),(R Z7139 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,Z5276,Z1127,Z1127⟩,⟨Z1881,Z6727,Z1881,Z1881⟩,⟨(R Z2650 u60 60),(R (R Z7318 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,⟨Z1245,(R (R Z5491 u60 60) u124 124),Z1245,Z1245⟩,⟨Z2065,Z6857,Z2065,Z2065⟩,⟨Z2819,(R Z7414 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4710 u60 60) u124 124),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1467,(R Z5767 u102 102),Z1467,Z1467⟩,⟨(R u107 Z2236 107),(R Z6991 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7597 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R Z7788 u94 94),(R u65 Z127 65)⟩,⟨Z1031,(R Z5013 u102 102),Z1031,Z1031⟩,⟨Z1678,(R (R Z6270 u16 16) u80 80),Z1678,Z1678⟩,⟨(R u113 Z2508 113),Z7168,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3712,Z285,Z285⟩,⟨Z1152,(R Z5333 u87 87),Z1152,Z1152⟩,⟨Z1950,(R (R Z6771 u16 16) u80 80),Z1950,Z1950⟩,⟨(R Z2680 u124 124),(R (R Z7337 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1305 u90 90),(R (R (R Z5548 u60 60) u87 87) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2096 u102 102),(R (R Z6885 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2850,Z7442,Z2850,Z2850⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4796 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1513 u94 94),(R Z5791 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2273 107),(R Z7026 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3143 109),(R Z7626 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3241,Z7668,(R u65 Z19 65)⟩,⟨(R Z934 u90 90),Z4872,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1577,Z5843,Z1577,Z1577⟩,⟨(R u109 Z2321 109),(R (R Z7063 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z175,Z3519,(R Z7831 u64 64),Z175⟩,⟨(R Z1091 u87 87),(R Z5194 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1815 107),(R Z6492 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z7246,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z335,Z3799,Z335,Z335⟩,⟨Z1205,(R Z5392 u102 102),Z1205,Z1205⟩,⟨Z2026,Z6798,Z2026,Z2026⟩,⟨(R u62 Z2751 62),(R (R Z7371 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4360 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1326 26),(R (R Z5669 u60 60) u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2197,Z6932,Z2197,Z2197⟩,⟨Z2879,(R Z7482 u64 64),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3312 u124 124) u126 126),(R Z7686 u64 64),(R u1 Z36 1)⟩,⟨Z989,(R Z4923 u87 87),Z989,Z989⟩,⟨Z1599,(R (R Z6038 u16 16) u80 80),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7098 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z192,Z3613,(R Z7851 u64 64),Z192⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨Z1864,Z6646,Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z3854,Z365,Z365⟩,⟨Z1222,(R (R Z5451 u60 60) u124 124),Z1222,Z1222⟩,⟨Z2053,Z6825,Z2053,Z2053⟩,⟨Z2795,(R (R Z7390 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z633 45),(R Z4592 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1409 u92 92),(R (R Z5740 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2223 43),Z6965,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,(R (R Z7775 u64 64) u94 94),(R u65 Z70 65)⟩,⟨Z1005,(R (R Z4963 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1625,(R Z6198 u94 94),Z1625,Z1625⟩,⟨Z2475,(R Z7143 u94 94),Z2475,Z2475⟩⟩,⟨⟨Z247,Z3677,Z247,Z247⟩,⟨Z1134,(R (R (R Z5289 u60 60) u102 102) u124 124),Z1134,Z1134⟩,⟨Z1886,Z6736,Z1886,Z1886⟩,⟨(R Z2654 u60 60),(R (R (R Z7323 u16 16) u80 80) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z395,(R (R Z3962 u60 60) u124 124),Z395,Z395⟩,⟨(R Z1249 u87 87),(R (R Z5507 u60 60) u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2069,Z6864,Z2069,Z2069⟩,⟨Z2834,Z7421,Z2834,Z2834⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4739,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1472,(R (R Z5771 u60 60) u124 124),Z1472,Z1472⟩,⟨(R u107 Z2240 107),(R Z7004 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3016 43),(R Z7601 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R (R Z7793 u64 64) u94 94),Z141⟩,⟨Z1038,(R (R Z5018 u60 60) u124 124),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6280 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨Z1156,(R (R (R Z5337 u60 60) u87 87) u124 124),Z1156,Z1156⟩,⟨Z1961,(R (R Z6775 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u49 Z2694 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4274,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R (R (R Z5556 u60 60) u87 87) u124 124),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R Z2101 u102 102),(R Z6900 u64 64),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2859,(R Z7455 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4805 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1517 u94 94),(R (R Z5799 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2299 45),(R Z7033 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),Z7630,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3252,Z7673,(R u65 Z23 65)⟩,⟨Z958,(R Z4878 u102 102),Z958,Z958⟩,⟨Z1582,(R (R Z5854 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z179,Z3525,(R Z7836 u64 64),Z179⟩,⟨Z1096,(R Z5208 u87 87),Z1096,Z1096⟩,⟨(R u107 Z1828 107),Z6526,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z7263 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z348,Z3816,Z348,Z348⟩,⟨Z1210,Z5398,Z1210,Z1210⟩,⟨Z2034,(R Z6809 u94 94),Z2034,Z2034⟩,⟨Z2773,(R (R Z7377 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z565,(R (R Z4502 u60 60) u124 124),Z565,Z565⟩,⟨(R u28 Z1362 28),(R (R Z5690 u60 60) u124 124),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2203,Z6939,Z2203,Z2203⟩,⟨Z2883,(R Z7488 u64 64),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R Z7702 u94 94),(R u1 Z42 1)⟩,⟨Z993,Z4930,Z993,Z993⟩,⟨Z1605,(R Z6068 u94 94),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7112,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,Z5258,Z1112,Z1112⟩,⟨Z1870,Z6694,Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3873,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1226,Z5460,Z1226,Z1226⟩,⟨Z2057,(R Z6848 u94 94),Z2057,Z2057⟩,⟨Z2808,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2808,Z2808⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4624 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5753 u102 102),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2227 107),(R Z6973 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R Z7569 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,(R Z7779 u94 94),(R u1 Z91 1)⟩,⟨(R u28 Z1009 28),(R Z4974 u87 87),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u28 Z1636 28),(R (R Z6238 u16 16) u80 80),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R Z2484 u80 80),(R Z7157 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z270,Z3684,Z270,Z270⟩,⟨(R Z1143 u94 94),(R (R Z5300 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1890,(R Z6747 u64 64),Z1890,Z1890⟩,⟨Z2666,(R (R Z7327 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z402,(R (R Z4039 u60 60) u124 124),Z402,Z402⟩,⟨(R u26 Z1255 26),(R Z5532 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2082,Z6872,Z2082,Z2082⟩,⟨(R Z2838 u87 87),Z7427,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z746 u16 16),Z4774,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1489,Z5778,Z1489,Z1489⟩,⟨(R u43 Z2244 43),(R Z7015 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),Z7608,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z158,Z3465,Z7797,Z158⟩,⟨Z1042,(R (R Z5026 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1754,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z310,Z3758,Z310,Z310⟩,⟨Z1160,Z5373,Z1160,Z1160⟩,⟨Z1966,Z6779,Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4322,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1314 26),(R Z5567 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6919 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z7459 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4818 u87 87) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1524 26),(R (R Z5811 u60 60) u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2309 45),(R Z7044 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7652 u94 94),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3261,(R Z7677 u64 64),(R u65 Z27 65)⟩,⟨Z971,Z4885,Z971,Z971⟩,⟨Z1586,(R (R Z5867 u60 60) u124 124),Z1586,Z1586⟩,⟨Z2329,Z7074,Z2329,Z2329⟩⟩,⟨⟨Z184,Z3546,(R Z7841 u64 64),Z184⟩,⟨Z1100,Z5215,Z1100,Z1100⟩,⟨Z1850,(R Z6588 u94 94),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3821,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1214,(R (R Z5409 u60 60) u124 124),Z1214,Z1214⟩,⟨Z2044,Z6813,Z2044,Z2044⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z606,(R (R Z4542 u60 60) u124 124),Z606,Z606⟩,⟨Z1398,(R (R Z5706 u60 60) u124 124),Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z6943,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2887,(R Z7511 u64 64),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,Z7716,(R u65 Z62 65)⟩,⟨(R u28 Z997 28),Z4942,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1614,Z6086,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7126,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1121,(R Z5269 u102 102),Z1121,Z1121⟩,⟨Z1877,Z6716,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨Z1241,Z5477,Z1241,Z1241⟩,⟨Z2061,(R Z6852 u94 94),Z2061,Z2061⟩,⟨Z2812,Z7399,Z2812,Z2812⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4682 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R Z5761 u102 102),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2232 107),Z6978,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7574,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,(R Z7783 u94 94),(R u65 Z117 65)⟩,⟨Z1021,(R Z4994 u102 102),Z1021,Z1021⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R (R Z6258 u16 16) u80 80) u94 94),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2495 49),(R Z7162 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3694,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1147 u94 94),(R (R Z5324 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1930 109),(R (R Z6766 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u124 124),(R (R Z7332 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4110 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,(R Z5544 u87 87),Z1299,Z1299⟩,⟨Z2092,Z6879,Z2092,Z2092⟩,⟨Z2843,Z7432,Z2843,Z2843⟩⟩,⟨⟨Z750,Z4790,Z750,Z750⟩,⟨Z1506,(R (R Z5783 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u43 Z2251 43),Z7022,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,(R Z7617 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z162,Z3491,Z7812,Z162⟩,⟨Z1065,(R Z5035 u102 102),Z1065,Z1065⟩,⟨Z1772,Z6334,Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z320,Z3762,Z320,Z320⟩,⟨Z1164,Z5378,Z1164,Z1164⟩,⟨Z2006,Z6786,Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4338 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5577 u87 87),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2155,(R (R Z6924 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2871,Z7469,Z2871,Z2871⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4846 u60 60) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5819 u102 102),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2313 109),(R (R Z7054 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7656 u94 94),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3237,Z7665,(R u1 Z10 1)⟩,⟨(R Z931 u90 90),(R (R Z4865 u60 60) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1574,(R (R (R Z5832 u60 60) u102 102) u124 124),Z1574,Z1574⟩,⟨(R u109 Z2318 109),(R (R Z7060 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z172,Z3501,Z7823,Z172⟩,⟨Z1078,(R (R Z5051 u60 60) u124 124),Z1078,Z1078⟩,⟨Z1781,(R Z6366 u94 94),Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R Z7201 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z330,Z3793,Z330,Z330⟩,⟨Z1201,(R (R Z5387 u60 60) u124 124),Z1201,Z1201⟩,⟨Z2022,Z6793,Z2022,Z2022⟩,⟨(R u62 Z2748 62),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4354,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R Z5660 u60 60) u124 124),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2179,(R (R Z6929 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2876,Z7476,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3300,Z7683,(R u65 Z32 65)⟩,⟨(R Z985 u87 87),(R (R Z4898 u60 60) u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1591,Z6006,Z1591,Z1591⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7081 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z189,Z3596,(R Z7848 u64 64),Z189⟩,⟨Z1105,(R Z5225 u87 87),Z1105,Z1105⟩,⟨Z1859,Z6630,Z1859,Z1859⟩,⟨Z2575,(R (R Z7299 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z359,Z3829,Z359,Z359⟩,⟨Z1219,(R (R (R Z5428 u60 60) u87 87) u124 124),Z1219,Z1219⟩,⟨Z2050,Z6822,Z2050,Z2050⟩,⟨Z2790,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4579 u60 60) u124 124),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1404,(R Z5726 u102 102),Z1404,Z1404⟩,⟨(R u43 Z2218 43),(R Z6958 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2893,(R Z7534 u94 94),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R Z7772 u94 94),(R u65 Z67 65)⟩,⟨Z1002,Z4955,Z1002,Z1002⟩,⟨(R Z1622 u87 87),(R Z6134 u94 94),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7140 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3671,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R Z5277 u102 102),Z1128,Z1128⟩,⟨Z1882,(R Z6730 u64 64),Z1882,Z1882⟩,⟨Z2651,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z389,Z3884,Z389,Z389⟩,⟨Z1246,(R (R Z5496 u60 60) u124 124),Z1246,Z1246⟩,⟨Z2066,Z6858,Z2066,Z2066⟩,⟨Z2821,Z7417,Z2821,Z2821⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R Z4712 u60 60) u124 124),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1468,Z5768,Z1468,Z1468⟩,⟨(R u107 Z2237 107),(R Z7001 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7598 u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3432,(R (R Z7790 u64 64) u94 94),(R u65 Z128 65)⟩,⟨Z1034,Z5014,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6274 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7169 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3713,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1153,(R Z5334 u87 87),Z1153,Z1153⟩,⟨Z1955,(R (R Z6772 u16 16) u80 80),Z1955,Z1955⟩,⟨Z2681,(R (R Z7338 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z455,(R (R Z4242 u60 60) u124 124),Z455,Z455⟩,⟨Z1306,(R Z5550 u87 87),Z1306,Z1306⟩,⟨(R Z2097 u102 102),Z6886,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2852,(R Z7443 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z774 u80 80),Z4798,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5792 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2275 107),Z7027,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3145 109),Z7627,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3242,Z7669,(R u65 Z20 65)⟩,⟨Z936,(R (R Z4873 u60 60) u124 124),Z936,Z936⟩,⟨Z1578,(R (R Z5844 u60 60) u124 124),Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R (R Z7064 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z176,Z3521,Z7833,Z176⟩,⟨Z1093,Z5198,Z1093,Z1093⟩,⟨(R u107 Z1818 107),(R Z6498 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z7257 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,Z3800,Z341,Z341⟩,⟨Z1206,(R Z5393 u102 102),Z1206,Z1206⟩,⟨Z2028,Z6801,Z2028,Z2028⟩,⟨(R u62 Z2754 62),(R (R Z7373 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4409 u60 60) u87 87) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1327 26),(R (R Z5677 u60 60) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2200,Z6933,Z2200,Z2200⟩,⟨Z2880,Z7483,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3313 u124 124) u126 126),(R Z7687 u64 64),(R u1 Z38 1)⟩,⟨Z990,Z4926,Z990,Z990⟩,⟨Z1601,Z6042,Z1601,Z1601⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7103,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z193,Z3614,(R Z7852 u64 64),Z193⟩,⟨Z1109,Z5248,Z1109,Z1109⟩,⟨Z1866,(R Z6650 u64 64),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z3861,Z366,Z366⟩,⟨Z1223,Z5455,Z1223,Z1223⟩,⟨Z2054,Z6827,Z2054,Z2054⟩,⟨Z2796,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u45 Z634 45),Z4596,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1410 u92 92),(R (R Z5744 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2224 43),Z6966,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z7548,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3373,(R Z7776 u94 94),(R u65 Z71 65)⟩,⟨(R u28 Z1006 28),(R Z4969 u87 87),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u28 Z1626 28),Z6218,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨Z2478,(R (R Z7144 u64 64) u94 94),Z2478,Z2478⟩⟩,⟨⟨Z263,Z3680,Z263,Z263⟩,⟨Z1137,Z5292,Z1137,Z1137⟩,⟨Z1887,(R Z6739 u94 94),Z1887,Z1887⟩,⟨Z2660,(R (R Z7324 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z398,(R Z3994 u87 87),Z398,Z398⟩,⟨(R Z1250 u87 87),(R Z5521 u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2072,Z6865,Z2072,Z2072⟩,⟨(R Z2835 u87 87),(R Z7422 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4741,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1477,Z5773,Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R Z7005 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),(R Z7602 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z146,Z3462,(R Z7794 u94 94),Z146⟩,⟨(R Z1039 u92 92),Z5020,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1731,(R (R Z6282 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z305,Z3739,Z305,Z305⟩,⟨Z1157,(R Z5339 u87 87),Z1157,Z1157⟩,⟨Z1962,(R (R Z6776 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4304 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R (R Z5559 u87 87) u102 102),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6901 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R Z7456 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4809,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1520 26),(R (R Z5804 u60 60) u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2300 45),Z7034,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u126 126),(R Z7634 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3255,Z7674,(R u65 Z24 65)⟩,⟨Z959,(R Z4879 u102 102),Z959,Z959⟩,⟨Z1583,(R (R Z5857 u60 60) u124 124),Z1583,Z1583⟩,⟨(R u109 Z2326 109),Z7068,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z180,Z3528,Z7837,Z180⟩,⟨Z1097,Z5210,Z1097,Z1097⟩,⟨Z1833,(R Z6574 u94 94),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z7270,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3817,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1211,(R (R Z5400 u60 60) u124 124),Z1211,Z1211⟩,⟨Z2038,Z6810,Z2038,Z2038⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7378 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4504 u60 60) u124 124),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1365 28),(R (R Z5695 u60 60) u124 124),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2204,Z6940,Z2204,Z2204⟩,⟨Z2884,(R Z7492 u94 94),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R Z7703 u94 94),(R u1 Z43 1)⟩,⟨(R u28 Z994 28),Z4932,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1608,Z6074,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7114,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1113,(R Z5260 u102 102),Z1113,Z1113⟩,⟨Z1874,(R Z6698 u64 64),Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3874,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1238,(R (R Z5461 u60 60) u124 124),Z1238,Z1238⟩,⟨Z2058,(R Z6849 u94 94),Z2058,Z2058⟩,⟨Z2809,(R (R Z7395 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4636 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5754,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2228 107),Z6975,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,Z7570,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,(R Z7780 u94 94),(R u1 Z100 1)⟩,⟨Z1016,(R (R (R Z4976 u60 60) u87 87) u124 124),Z1016,Z1016⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6242 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2485 u80 80),Z7158,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z271 u14 14),Z3686,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1144,(R (R Z5304 u60 60) u124 124),Z1144,Z1144⟩,⟨(R u45 Z1892 45),(R (R Z6748 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2667,(R (R Z7328 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4040 u60 60) u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1292,(R (R (R Z5539 u60 60) u87 87) u124 124),Z1292,Z1292⟩,⟨Z2083,(R Z6873 u64 64),Z2083,Z2083⟩,⟨(R Z2839 u87 87),Z7428,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4781 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1490,Z5779,Z1490,Z1490⟩,⟨(R u43 Z2246 43),Z7018,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3044 107),Z7610,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z159,Z3467,Z7798,Z159⟩,⟨Z1044,Z5028,Z1044,Z1044⟩,⟨Z1755,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z315,Z3759,Z315,Z315⟩,⟨Z1161,(R Z5374 u102 102),Z1161,Z1161⟩,⟨Z1967,Z6780,Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4324,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1315 26),(R (R (R Z5569 u60 60) u87 87) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6920 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,(R (R Z7460 u64 64) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4819 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5813,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2310 45),Z7049,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7653 u94 94),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3262,Z7678,(R u65 Z28 65)⟩,⟨Z972,(R (R Z4886 u60 60) u124 124),Z972,Z972⟩,⟨Z1587,(R (R Z5870 u60 60) u124 124),Z1587,Z1587⟩,⟨(R u45 Z2330 45),Z7075,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3547,(R Z7842 u64 64),Z185⟩,⟨Z1101,Z5218,Z1101,Z1101⟩,⟨Z1853,(R Z6590 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1215,(R (R Z5412 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2046,Z6814,Z2046,Z2046⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7383 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4544 u60 60) u124 124),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1399,Z5710,Z1399,Z1399⟩,⟨(R u43 Z2213 43),(R Z6945 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2888,Z7514,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R Z7732 u64 64),(R u65 Z63 65)⟩,⟨(R u28 Z998 28),(R (R Z4949 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1617,Z6088,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7127 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,Z5270,Z1122,Z1122⟩,⟨Z1878,Z6719,Z1878,Z1878⟩,⟨Z2626,(R (R Z7315 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z382,Z3879,Z382,Z382⟩,⟨Z1242,(R (R Z5478 u60 60) u124 124),Z1242,Z1242⟩,⟨Z2062,(R Z6853 u94 94),Z2062,Z2062⟩,⟨Z2815,(R Z7402 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4684 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5763 u102 102),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2233 107),Z6979,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7576,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3393,(R Z7784 u94 94),(R u65 Z118 65)⟩,⟨Z1022,(R (R Z4999 u60 60) u124 124),Z1022,Z1022⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z6260 u16 16) u80 80) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),Z7165,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3707,Z276,Z276⟩,⟨Z1149,(R Z5330 u87 87),Z1149,Z1149⟩,⟨(R u109 Z1931 109),(R (R Z6767 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4112 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1301 u90 90),(R Z5545 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2093,(R Z6880 u64 64),Z2093,Z2093⟩,⟨Z2844,(R Z7433 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z764,(R Z4791 u102 102),Z764,Z764⟩,⟨Z1507,(R (R Z5787 u60 60) u124 124),Z1507,Z1507⟩,⟨(R u107 Z2269 107),Z7023,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7618,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨Z164,Z3495,Z7815,Z164⟩,⟨Z1067,(R (R Z5039 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1773,Z6336,Z1773,Z1773⟩,⟨(R u49 Z2523 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z323,Z3763,Z323,Z323⟩,⟨Z1165,(R (R Z5379 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2017,Z6788,Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4340 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R (R Z5578 u60 60) u87 87) u124 124),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2175,(R (R Z6925 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2872,Z7470,Z2872,Z2872⟩⟩,⟨⟨Z906,(R (R Z4856 u60 60) u124 124),Z906,Z906⟩,⟨(R u62 Z1534 62),(R (R (R Z5820 u60 60) u102 102) u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2314 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R Z7657 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34278 ok34278)
