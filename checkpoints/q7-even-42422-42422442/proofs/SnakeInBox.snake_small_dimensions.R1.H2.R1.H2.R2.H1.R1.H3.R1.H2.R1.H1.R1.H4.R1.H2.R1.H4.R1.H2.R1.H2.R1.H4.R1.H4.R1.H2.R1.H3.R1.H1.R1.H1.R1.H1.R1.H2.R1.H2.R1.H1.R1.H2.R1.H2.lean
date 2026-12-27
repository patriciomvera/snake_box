import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s35438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 6272640672762163413028) (lf 57349)) (node (lf 24741897609229) (lf 1135009369000722460) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 17046683724) (lf 7583965261) (lf 7583965261)) (node (lf 69826438324303) (lf 846754804398145544) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403029131) (lf 138551552344092) (lf 107763548586026) (lf 10403029131)) (node (lf 7852154901) (lf 9371720695450234617886) (lf 7852154901) (lf 7852154901)) (node (lf 8120967257) (lf 8265042167208377647162) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028053) (lf 6272559594774731063308) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10805764245) (lf 105564055535670) (lf 129755526299716) (lf 10805764245)) (node (lf 139650863194298) (lf 9298239963929923944478) (lf 139650863194298) (lf 139650863194298)) (node (lf 1585320401457315920) (lf 8855446071655795523656) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139548160517701820) (lf 8781587004781436207116) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125905692598437) (lf 756691601501437980) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906181) (lf 1116987273641377836) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 950367283447365652) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 1098981673104474132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7674647265562168016932) (lf 1335443)) (node (lf 130304812884139) (lf 1135017065582231580) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728707) (lf 138555109113976) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341966) (lf 6493992579054663139336) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 42334217805837) (lf 1134996726899245086) (lf 9002866888664269963312) (lf 42334217805837)) (node (lf 34638576115755) (lf 954849988058726430) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 9150593969139103825978) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 1062937482385784844) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 954870335869190202) (lf 1946378259) (lf 1946378259)) (node (lf 106115691323553) (lf 864783491727278120) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925351) (lf 1135043453861691468) (lf 1925351) (lf 1925351)) (node (lf 1148553160883421374) (lf 90169483231246) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1384489) (lf 837761893560287260) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1144008871808434220) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 1004399484933111844) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473729) (lf 855774099891798052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 129753378816036) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1117009263874179100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 1144019866924613686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 8707655911099364409352) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113260302033030) (lf 94568939175980) (lf 1044938479589195826) (lf 113260302033030)) (node (lf 7010609527555859234970) (lf 7379562407478526738462) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056395) (lf 1008911876090331200) (lf 2056395) (lf 2056395)) (node (lf 16712016089) (lf 6567806579146423091212) (lf 16712016089) (lf 16712016089))) (node (node (lf 10551960982613777399830) (lf 1135012670153392192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 9371810772940340330536) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 9372063005305799114848) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 134149948997646) (lf 3375389) (lf 3375389))) (node (node (lf 97318121824393) (lf 1116987273641295900) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929465358) (lf 14227767350) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 1044951123972915250) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 1044928582776586282) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 13086670876) (lf 6567833617236861780010) (lf 13356032135)) (node (lf 132504104607913) (lf 7084306415907579953182) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777863) (lf 1117009263874179126) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 7674728314962298044424) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 13087752250) (lf 13154877508) (lf 12013707411)) (node (lf 35738356244535) (lf 1116979577060163614) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980386013) (lf 9150593972437638709312) (lf 16980386013) (lf 16980386013)) (node (lf 17114816699) (lf 846774595876175884) (lf 17114816699) (lf 17114816699))) (node (node (lf 15100813471) (lf 139651063988300) (lf 15100813471) (lf 15100813471)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 950350790235832332) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 6494019607249497178132) (lf 3326245) (lf 3326245))) (node (node (lf 1400875) (lf 5100716060) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 12885524544) (lf 1712209) (lf 1712209)) (node (lf 110016824868412175078228012) (lf 1099005867393450088) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3490139) (lf 134153036365940) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 91270471270436) (lf 1106053)) (node (lf 59926672416805) (lf 927847081589604380) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096337) (lf 123159530176596) (lf 7584096337) (lf 7584096337)) (node (lf 13503521126143666995278) (lf 846758102933078024) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11476787339) (lf 13087522846) (lf 134151828045866) (lf 11476787339)) (node (lf 169332575600660) (lf 109961766567966) (lf 169332575600660) (lf 169332575600660)) (node (lf 16711885013) (lf 1080966172667117626) (lf 16711885013) (lf 16711885013)) (node (lf 1135043461982863588) (lf 7231790286609372577804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237129) (lf 13086851126) (lf 129756331606096) (lf 1237129)) (node (lf 1581121) (lf 94569274638376) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 9372081006510169096264) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884496544902529118) (lf 9003074034455920082956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412490009117514285188) (lf 864777994168942620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119311039013001) (lf 7600896322462261133356) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487591464) (lf 116009483894820) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408183) (lf 104463537258516) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 936852087592583204) (lf 1409359877)) (node (lf 130304007577765) (lf 123151745384476) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076821) (lf 102259682132022) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856946257) (lf 6494001586253917896712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 94567463469188) (lf 11275624488) (lf 8560226095687728234544) (lf 94567463469188)) (node (lf 105016045559987) (lf 1134993975837900830) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608356753915930) (lf 9298239979323086733370) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 6493992581253686394892) (lf 2039929) (lf 2039929))) (node (node (lf 10671579275) (lf 1080971125435793466) (lf 10671579275) (lf 10671579275)) (node (lf 12953460897) (lf 1144006672784998440) (lf 12953460897) (lf 12953460897)) (node (lf 1925315) (lf 8855446078252865290324) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 846774596010393614) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663433) (lf 954855485616750620) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 8265096202707324796972) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 1062965521542905892) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 1062939682751217700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 8560081975002093977638) (lf 13221798021)) (node (lf 3288703017) (lf 1117015860944044060) (lf 3288703017) (lf 3288703017)) (node (lf 974937) (lf 1144024264971190326) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 8560090965708674318344) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288457225) (lf 900827139401121836) (lf 9002866889763781591090) (lf 3288457225)) (node (lf 9224218816401005428890) (lf 8265006123018195828766) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 1144019866924712000) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 8707628891700623392780) (lf 8389615731) (lf 8389615731))) (node (node (lf 88521357615247) (lf 109956263641123) (lf 88521357615247) (lf 88521357615247)) (node (lf 954873085387358340) (lf 1134999473396219944) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241477) (lf 9372081028500401651824) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 103364831641620) (lf 3490077) (lf 3490077))) (node (node (lf 128104447402121) (lf 12885426204) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300559) (lf 16912449590) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 14966734898) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 103365905481776) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205152082650513412) (lf 109964249595932) (lf 8707655929791062081578) (lf 9740205152082650513412)) (node (lf 131954281685164) (lf 8264898036627138740254) (lf 131954281685164) (lf 131954281685164)) (node (lf 2023635) (lf 1117015860944044086) (lf 2023635) (lf 2023635)) (node (lf 68727597867123) (lf 129751499767816) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 1597516) (lf 15570796648) (lf 1220629)) (node (lf 69823350956087) (lf 8265069173412979130398) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 9298239982621621616704) (lf 778319) (lf 778319)) (node (lf 1711436586065756268) (lf 855787292689154060) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 116559775957036) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 122608164110348) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 7010555462912068419604) (lf 3326247) (lf 3326247))) (node (node (lf 90068884532266470469812234) (lf 131948911968284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465229) (lf 131954281152576) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091621) (lf 16376389748) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408225) (lf 12751994942) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 8707628904894762926116) (lf 1597573)) (node (lf 97318390292645) (lf 1116998268757737500) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353737) (lf 139652204838996) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 765699906710355976) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 878307491057238046) (lf 855787295105073200) (lf 1155085)) (node (lf 11437512784544503578646) (lf 131951999451166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843417) (lf 8855364999165921312826) (lf 1843417) (lf 1843417)) (node (lf 1135043461982748884) (lf 747685508469276684) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14563844233) (lf 136352529055798) (lf 130857453863016) (lf 14563844233)) (node (lf 175926223028272) (lf 105564391079976) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 1135020364117164108) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 846758103335731214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10847144912192706764834) (lf 954849988058529820) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560226109437932765320) (lf 9371783753541599313964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 14161510560) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 127553281785876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 7674701308757696561188) (lf 4630618117)) (node (lf 103915460010125) (lf 139646433067036) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 1144016568389681206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 91268592222216) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 878304193193394216) (lf 127555160834096) (lf 1171471)) (node (lf 103916399648923) (lf 837756397210255390) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056413) (lf 9372080998813587701818) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 8707601870102859120652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837756402512576650) (lf 1135014320964337722) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1614019) (lf 8264979106917989695528) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9150666041026793046100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 12617629710) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128485) (lf 1134999473395925020) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 9371954890327439704108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 116011094556710) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 792724804620124198) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 1597475) (lf 8560090982201348735014) (lf 2617368583)) (node (lf 4362477609) (lf 1135039055815114780) (lf 4362477609) (lf 4362477609)) (node (lf 679959) (lf 138546787221558) (lf 679959) (lf 679959)) (node (lf 1085498367919587504) (lf 936852085713534984) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435924489) (lf 1008913530458210348) (lf 127555295051826) (lf 5435924489)) (node (lf 139100906021037) (lf 9371810767442782191646) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321693) (lf 9150512907644345892928) (lf 6510321693) (lf 6510321693)) (node (lf 8523833451) (lf 846773496364531724) (lf 8523833451) (lf 8523833451))) (node (node (lf 105014032031887) (lf 1144024269602144328) (lf 105014032031887) (lf 105014032031887)) (node (lf 5302198343) (lf 9371900844932887904296) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 1004393985495842824) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 10738630676) (lf 3440927) (lf 3440927))) (node (node (lf 11342749833) (lf 14227767324) (lf 11342749833) (lf 11342749833)) (node (lf 113813078204559) (lf 12482871354) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 1728700) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 1062946279820984368) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13490004101) (lf 116561319460892) (lf 8707664936990316838954) (lf 13490004101)) (node (lf 3959873587) (lf 9371702681051725103134) (lf 3959873587) (lf 3959873587)) (node (lf 1630359) (lf 1144050653250650166) (lf 1630359) (lf 1630359)) (node (lf 8389599349) (lf 6051171644292049518604) (lf 8389599349) (lf 8389599349))) (node (node (lf 116558232961156) (lf 15033983072) (lf 107764890763326) (lf 116558232961156)) (node (lf 69823216705567) (lf 8855392005370522796062) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 927851479636213832) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 12617613324) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 138550008840236) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1044957718492545036) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 846774596413046804) (lf 3309867) (lf 3309867))) (node (node (lf 1053944578930204834) (lf 864793387331960860) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192783) (lf 123158724870216) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416036) (lf 6272523563778688778248) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3514795) (lf 1044949473497514064) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 8707655926492527198244) (lf 1597575)) (node (lf 103915460059301) (lf 927851479636181020) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080987069898670280) (lf 139653010145376) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 1044923083607834632) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5167489029) (lf 954870333990141982) (lf 12617908272) (lf 5167489029)) (node (lf 2040001) (lf 837756396002263070) (lf 2040001) (lf 2040001)) (node (lf 761931) (lf 9150539925943575281722) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 855771899526365196) (lf 8121147447) (lf 8121147447))) (node (node (lf 1777801) (lf 864793393975787578) (lf 134156391448686) (lf 1777801)) (node (lf 106115691421873) (lf 136350717116456) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925349) (lf 1135030259721961548) (lf 1925349) (lf 1925349)) (node (lf 140204310388927) (lf 103364831592462) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 126455112851618) (lf 1134993975837704220) (lf 126455112851618) (lf 126455112851618)) (node (lf 1663051) (lf 9150485875051465343020) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 134154579869812) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 765702107344224292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 107763145932836) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 1135020364117164060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134704470204565) (lf 954868679756480566) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 93467615510536) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 86871016292486) (lf 1080956277062393896) (lf 134152230699056) (lf 86871016292486)) (node (lf 105015911276699) (lf 8855274911780210950174) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826971) (lf 9150485886046581620800) (lf 1826971) (lf 1826971)) (node (lf 16712130805) (lf 846767998806310924) (lf 16712130805) (lf 16712130805))) (node (node (lf 1279072873654468620) (lf 107215269232704) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 46734412161093) (lf 7822284270745919422504) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 9372081013107238862932) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 107761669537806) (lf 3440913) (lf 3440913))) (node (node (lf 11342766245) (lf 837764092583575580) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 12885426230) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 1044957720908464176) (lf 7315742763) (lf 7315742763)) (node (lf 3539273) (lf 792727003643379754) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134610055) (lf 107213926793244) (lf 8560145025396877279270) (lf 10134610055)) (node (lf 11216124835161333661736) (lf 1144052852273938460) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974871) (lf 1135020364117164086) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 8560145008904202862600) (lf 1990771) (lf 1990771))) (node (node (lf 1225023082331226124) (lf 1335350) (lf 1044939579771912254) (lf 1225023082331226124)) (node (lf 1135012671898730668) (lf 9298059819944828796958) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8389369933) (lf 9150539929242110165056) (lf 8389369933) (lf 8389369933)) (node (lf 16980599019) (lf 8560081960708442816524) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104910) (lf 131954482479180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 9298239969427482083368) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 950340894631034892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178789) (lf 90169885884436) (lf 3178789) (lf 3178789))) (node (node (lf 15637815465) (lf 16912449564) (lf 15637815465) (lf 15637815465)) (node (lf 8191291231262545068174) (lf 136351925076026) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 14966833214) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359063) (lf 1098976176351641650) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006739467) (lf 131948911812636) (lf 7231979454286396899370) (lf 1006739467)) (node (lf 1089973376418857106) (lf 7379472335485979164702) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288981) (lf 8265006138411358617658) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028083) (lf 8707502790911056789516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1302679) (lf 16913031292) (lf 129755123646526) (lf 1302679)) (node (lf 140200686117051) (lf 9150593953745941037086) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 8265069196502723313736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664395965) (lf 7674728317161321299980) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 1144046259834699888) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 927836086473244716) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243881) (lf 14966423564) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 882808890990297108) (lf 3211569) (lf 3211569))) (node (node (lf 1417261) (lf 954865381221548060) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 15033172044) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930598572) (lf 8707493781512778776584) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3228003) (lf 1099008062188847212) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 6494001601647080685604) (lf 90117)) (node (lf 59926403964965) (lf 1144016568389681180) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192777) (lf 116562057658446) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 7010402333927667777544) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11476770955) (lf 139651063988252) (lf 8707908131370195288106) (lf 11476770955)) (node (lf 7852040213) (lf 10603642910) (lf 7852040213) (lf 7852040213)) (node (lf 8120901705) (lf 8855337977568157040698) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 6493920523659648335884) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237141) (lf 107215269134390) (lf 130855037943876) (lf 1237141)) (node (lf 1144019871287689374) (lf 9372026940224896368670) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123709890896033) (lf 9371954905720602493000) (lf 123709890896033) (lf 123709890896033)) (node (lf 9335178535360133824700) (lf 114358605185036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692565637) (lf 10603446300) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502109321) (lf 1144008871808253996) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 1062965520469164052) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506485) (lf 12617678868) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3375481) (lf 8707664933691781955620) (lf 1597587)) (node (lf 130303739125901) (lf 1144024264971190300) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 139654620758136) (lf 1990867) (lf 1990867)) (node (lf 1144045712696983758) (lf 7010501413119470108680) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81000834017453136196747268) (lf 1135014319085289502) (lf 104465416306736) (lf 81000834017453136196747268)) (node (lf 11585104751532957909018) (lf 1008893184392478750) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 9298167921729048674362) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 1098966279404814348) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959660571) (lf 1008908582051905594) (lf 3959660571) (lf 3959660571)) (node (lf 12953559217) (lf 92364077449256) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 9298113889528636407886) (lf 1990887) (lf 1990887)) (node (lf 9408965512754617893054) (lf 846773496498749454) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786663461) (lf 864783491727163420) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 8265069181109560524844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803273) (lf 122608164306980) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 882795697656070180) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 134151425392676) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1135023662652096540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 109956263641142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 96766150443016) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1006739465) (lf 107213926875180) (lf 1062952878098710578) (lf 1006739465)) (node (lf 9224227824150620029098) (lf 864777994974527518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1663131) (lf 1080969471202000960) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 846770197829599244) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399822) (lf 1135014321366990912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 900812289551695912) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 9372081019704308629600) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 738678309751390228) (lf 3391773) (lf 3391773))) (node (node (lf 128104984289447) (lf 1144008871808172060) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929432590) (lf 15033172022) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 1044957721042681906) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 1062942981286101034) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 107214866432028) (lf 846773498377797674) (lf 7305658333200028598407)) (node (lf 105564995944616) (lf 7379454321087469649950) (lf 105564995944616) (lf 105564995944616)) (node (lf 2023641) (lf 1135023662652096566) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 107761266884616) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 12886237248) (lf 1044949475376562256) (lf 12013723795)) (node (lf 35738356244511) (lf 1134993975838081054) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353237) (lf 9298167925027583557696) (lf 16980353237) (lf 16980353237)) (node (lf 16846315707) (lf 7010564465713276665868) (lf 16846315707) (lf 16846315707))) (node (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 109962706092076) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1004393985764278284) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 8707628896098669903892) (lf 3162407) (lf 3162407))) (node (node (lf 10994520700901422022666) (lf 113254932594716) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523156041) (lf 113262583201856) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 1099008065611399276) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539291) (lf 1540256) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 6494019616045590200356) (lf 1138821)) (node (lf 59926672416781) (lf 954868679756480540) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 131955623329876) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 7010429355525432049672) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624270987) (lf 89620801306654) (lf 7010564485504485965872) (lf 13624270987)) (node (lf 34638307680295) (lf 10603823134) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777877) (lf 1116994970222952506) (lf 1777877) (lf 1777877)) (node (lf 1135043461982863572) (lf 8707529812508821061644) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10805747849) (lf 116561319460918) (lf 130855843250256) (lf 10805747849)) (node (lf 175926223028272) (lf 9150359772062875484200) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764448) (lf 1008919572671742028) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544902398014) (lf 129751768203276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1026913085091496068) (lf 900806791724777500) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035209) (lf 7822257251347178405932) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205353373736) (lf 122606553661476) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 107762072190996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 1062952877159186468) (lf 2483101701)) (node (lf 103915728511117) (lf 131948912148508) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327135043605) (lf 927843783054671926) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 6567788562548890320904) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11543879818) (lf 13087604776) (lf 114361021104176) (lf 11543879818)) (node (lf 105016045559979) (lf 1144001175226859550) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827037) (lf 9372026955618059157562) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 6567779557548658819084) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550660251) (lf 1116994973108994106) (lf 12550660251) (lf 12550660251)) (node (lf 869299194305052832) (lf 7084387486198430908456) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925283) (lf 9150593983432754987092) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 97866064740366) (lf 3326211) (lf 3326211))) (node (node (lf 57727649128487) (lf 1008898681950502940) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 8855392013067104190508) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 14161313828) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 1098968479770247204) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 8707655927592038826022) (lf 7231862348606289805445)) (node (lf 62125695672361) (lf 1135030259721961500) (lf 62125695672361) (lf 62125695672361)) (node (lf 729111) (lf 113254932774966) (lf 729111) (lf 729111)) (node (lf 132507057660081) (lf 97865662087176) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435940873) (lf 107213927055404) (lf 104465550524466) (lf 5435940873)) (node (lf 9224227823600260169882) (lf 8855301933377975222302) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 7822347334334842257472) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 9002776796880513089548) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014166282395) (lf 109964249628744) (lf 105014166282395) (lf 105014166282395)) (node (lf 1026930679425286276) (lf 8265096200508301541416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 9372081032898448162936) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 855771900063236116) (lf 3522845) (lf 3522845))) (node (node (lf 11879653541) (lf 13422362652) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967751) (lf 17046683702) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 116012436914256) (lf 16846250155) (lf 16846250155)) (node (lf 3539279) (lf 855780696961564720) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11342520455) (lf 13086851100) (lf 9002803834970951778346) (lf 11342520455)) (node (lf 131954281685160) (lf 8855193846986918133790) (lf 131954281685160) (lf 131954281685160)) (node (lf 1827015) (lf 1135030259721961526) (lf 1827015) (lf 1827015)) (node (lf 8121131123) (lf 130851011411976) (lf 8121131123) (lf 8121131123))) (node (node (lf 5704491029) (lf 13826023502) (lf 15839232108) (lf 5704491029)) (node (lf 69823350956063) (lf 9150512888952648220702) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 9298276011418640646208) (lf 1040479) (lf 1040479)) (node (lf 1711436586065756252) (lf 936852085981970444) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 319523) (lf 1144030866671910996) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 123156845821996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 950367282910494732) (lf 16577847527) (lf 16577847527)) (node (lf 3162411) (lf 7231916391796985692180) (lf 3162411) (lf 3162411))) (node (node (lf 102815948431499) (lf 136347495350300) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412361) (lf 136352327729216) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 5239505895649074839560) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440993) (lf 936856485370658884) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 93469494558756) (lf 1138823)) (node (lf 103915728511147) (lf 1135012667535654940) (lf 103915728511147) (lf 103915728511147)) (node (lf 123159329751240) (lf 131956428636256) (lf 123159329751240) (lf 123159329751240)) (node (lf 140203907735759) (lf 792721504474628104) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946263563) (lf 900827138461597726) (lf 882808892869345328) (lf 1946263563)) (node (lf 11437512780695877238806) (lf 136350046027806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 9150512904345811009594) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 765699906978791436) (lf 2023543) (lf 2023543))) (node (node (lf 1777813) (lf 138551552344118) (lf 134155988795496) (lf 1777813)) (node (lf 175926223028272) (lf 11274911784) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 1117009263874179148) (lf 876647) (lf 876647)) (node (lf 140204578889967) (lf 81373390077966) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10847144904496058220550) (lf 1008893184392282140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262138234951729288) (lf 7600959372857044434988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 116011631378500) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 129752305074196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 8560145024297365651492) (lf 2483200005)) (node (lf 130304812884133) (lf 954876376337989660) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726246480931749908) (lf 900825483422728246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722499121) (lf 6494019600652427411464) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301854223) (lf 900827139132686376) (lf 9003074054247129382960) (lf 5301854223)) (node (lf 103916399583387) (lf 7600896314765679738910) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810587) (lf 900825483691229248) (lf 1810587) (lf 1810587)) (node (lf 1693419988264484952) (lf 90169349013516) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1279038238836817932) (lf 1144021520219095098) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630403) (lf 9150422822457658785832) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9298239993616737894484) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 8781505941087655018510) (lf 3293453) (lf 3293453))) (node (node (lf 57727112224777) (lf 1144006672784883740) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 9150666019036560490540) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579047833768) (lf 14161362986) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375433) (lf 103365234393126) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9597689991) (lf 89620801110044) (lf 97867675353126) (lf 9597689991)) (node (lf 62126769446953) (lf 1144046255204073500) (lf 62126769446953) (lf 62126769446953)) (node (lf 778263) (lf 139646433067062) (lf 778263) (lf 778263)) (node (lf 8892402629997261095088) (lf 1044938476770623496) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219405) (lf 1116999921515298860) (lf 129754318340146) (lf 5436219405)) (node (lf 139101174472877) (lf 7822320294045380313118) (lf 139101174472877) (lf 139101174472877)) (node (lf 6241820749) (lf 9298086860234290741312) (lf 6241820749) (lf 6241820749)) (node (lf 8523833403) (lf 7010555458514021908492) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014031999119) (lf 113262784528460) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893181639) (lf 8855446054063609479208) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 1004399483054063624) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 846766899831537684) (lf 3473695) (lf 3473695))) (node (node (lf 15637749925) (lf 15033171996) (lf 15637749925) (lf 15637749925)) (node (lf 131405532717199) (lf 116560715481146) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 1827004) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473749) (lf 11812470832) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13490266249) (lf 123151745048604) (lf 97867943788586) (lf 13490266249)) (node (lf 102266595197074) (lf 94568603549726) (lf 102266595197074) (lf 102266595197074)) (node (lf 2023575) (lf 1144052852273938486) (lf 2023575) (lf 2023575)) (node (lf 8121131109) (lf 6272532573176966791180) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 16107724912) (lf 9002947961154144174142) (lf 1237015)) (node (lf 69823216672799) (lf 9150539910550412492830) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 1008916274136842312) (lf 2089183) (lf 2089183)) (node (lf 139105067245757) (lf 7674701295563557027852) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368227) (lf 1144037463741677664) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 139649520484396) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1098994316951322636) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 7010564470111323176980) (lf 3326251) (lf 3326251))) (node (node (lf 1053936882281627786) (lf 900822184887795740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510223439) (lf 136352864600136) (lf 6510223439) (lf 6510223439)) (node (lf 9298240007368016167084) (lf 6493884492663606050824) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539297) (lf 1062963872007028816) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 96768029491236) (lf 1204363)) (node (lf 95119232770189) (lf 954873077803057180) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430984) (lf 136355548954736) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374758) (lf 1062937482117349384) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3020136461) (lf 1008913529518686238) (lf 7231979457584931782704) (lf 3020136461)) (node (lf 2039977) (lf 864777994169139230) (lf 2039977) (lf 2039977)) (node (lf 1007709) (lf 9298113878533520130106) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 882793497290637324) (lf 8523800631) (lf 8523800631))) (node (node (lf 972865490509791368) (lf 878307492936286266) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691421857) (lf 138549740404776) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990885) (lf 1144037459110920268) (lf 1990885) (lf 1990885)) (node (lf 1148555360443678942) (lf 936836692953399310) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1035920284480454790) (lf 1144001175226662940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 9371846803936382615596) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1310803) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 792723705108496420) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 9002947946860493013028) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1144027563506122780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 1008911876090232886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 846773496096096264) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 927828394254614662) (lf 1144021519011135528) (lf 855787295239290930) (lf 927828394254614662)) (node (lf 105015911211163) (lf 9150422816960100646942) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 9298059838636526469184) (lf 1728715) (lf 1728715)) (node (lf 16712130793) (lf 8707610877302113878028) (lf 16712130793) (lf 16712130793))) (node (node (lf 1279072873654419468) (lf 954870336271843392) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681079912863791333380) (lf 8265006128515753967656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 9298240000213807661152) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8707800029585975410702) (lf 3457297) (lf 3457297))) (node (node (lf 92919941079177) (lf 94563100622876) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 13422362678) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 14161412144) (lf 7449960491) (lf 7449960491)) (node (lf 3375437) (lf 801734202898137130) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 1335324) (lf 104464745218086) (lf 11208351879)) (node (lf 106114751766697) (lf 92369580261406) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038938879508502) (lf 1144027563506122806) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 8707718961494147710984) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023082331226120) (lf 548918) (lf 12752224318) (lf 1225023082331226120)) (node (lf 138551150198956) (lf 9371846796239801221150) (lf 138551150198956) (lf 138551150198956)) (node (lf 6241755165) (lf 9298113881832055013440) (lf 6241755165) (lf 6241755165)) (node (lf 16980598971) (lf 8707655913298387664908) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843072142) (lf 136352529055820) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 9298275998224501112872) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 87970326142988) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 846767999343181844) (lf 3195173) (lf 3195173))) (node (node (lf 128104984289417) (lf 17046683676) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125297806) (lf 138550948364346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 1098994320709419076) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424599) (lf 11946688562) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2885787659) (lf 131948912074780) (lf 8560145027595900534826) (lf 2885787659)) (node (lf 1089973376418857106) (lf 774706002426953758) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385289) (lf 9150449853951027707962) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320661) (lf 78074720927756) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237127) (lf 17047249022) (lf 130854635290686) (lf 1237127)) (node (lf 140200686117023) (lf 9298167906335885885470) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 8855365006862502707272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703836) (lf 8707745985290935238668) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3020234789) (lf 1135043458626453624) (lf 3020234789) (lf 3020234789)) (node (lf 128106595147913) (lf 954857684640120876) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 116011094360078) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244337) (lf 936852086518841364) (lf 3244337) (lf 3244337))) (node (node (lf 26941055131685) (lf 1008908577555300380) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 16107044940) (lf 5436448841) (lf 5436448841)) (node (lf 1135039063399366828) (lf 76974940848136) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3309923) (lf 15839002732) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 7010510435711887654948) (lf 90119)) (node (lf 59926403964941) (lf 900825483422728220) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223433) (lf 123159127523406) (lf 6510223433) (lf 6510223433)) (node (lf 110621361578709332567834702) (lf 78074452492296) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 13624254603) (lf 756694358199435294) (lf 9003074050948594499626) (lf 13624254603)) (node (lf 169332575715364) (lf 102265185058846) (lf 169332575715364) (lf 169332575715364)) (node (lf 15101272277) (lf 954865381221695546) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 846758103201513484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10805764233) (lf 109962102112310) (lf 134153572876356) (lf 10805764233)) (node (lf 1144019871287689374) (lf 9298275992726942973982) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123709622460577) (lf 9150666034429723279432) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139544861982818492) (lf 8707908114877520871436) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 774711505958748292) (lf 86865042718748) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595131529) (lf 7379535393577343860780) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 14161182740) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522869) (lf 7674701299961603538964) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 97867541135396) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 113254932774940) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 139654889193596) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 8560027915313891016712) (lf 1974385) (lf 1974385))) (node (node (lf 94567463469188) (lf 1144003926154002462) (lf 8707746005082144538672) (lf 94567463469188)) (node (lf 11585104751532957843482) (lf 1080950779504148510) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 9371954898024021098554) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 10738565132) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 1008913531397734458) (lf 3959676955) (lf 3959676955)) (node (lf 12953559201) (lf 954855485616865320) (lf 12953559201) (lf 12953559201)) (node (lf 1892547) (lf 8855446074954330406990) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 7674638246268285353998) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 900812289282998300) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 9150512896649229615148) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803241) (lf 1044951123033391140) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 936838893184614436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 6494019617145101828134) (lf 11074183301)) (node (lf 1450033) (lf 1144030862041055260) (lf 1450033) (lf 1450033)) (node (lf 729171) (lf 927851479636181046) (lf 729171) (lf 729171)) (node (lf 132507191877809) (lf 846774595607740424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288457229) (lf 837764099630121004) (lf 1098981675117740082) (lf 3288457229)) (node (lf 9224227824150620029082) (lf 7600923336363444011038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056347) (lf 1116998268757835840) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 7231889365801174908940) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777367054) (lf 1144019869408149568) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377182341) (lf 954855485617045544) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 9298276037806919712880) (lf 15906709733) (lf 15906709733)) (node (lf 3440925) (lf 765699907515662356) (lf 3440925) (lf 3440925))) (node (node (lf 11342766217) (lf 442396) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644899552838074382) (lf 16107044918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 1062965522482430002) (lf 16846282987) (lf 16846282987)) (node (lf 3408207) (lf 1098971778305130538) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 105564055535644) (lf 7231916403891613597738) (lf 1122313)) (node (lf 1080969475564863656) (lf 756691603917439006) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777815) (lf 1144030862041055286) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 114358336749576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 13087801408) (lf 1062963873886077008) (lf 12013756563)) (node (lf 69823350956091) (lf 1144001175227039774) (lf 69823350956091) (lf 69823350956091)) (node (lf 138553499295956) (lf 9371954901322555981888) (lf 138553499295956) (lf 138553499295956)) (node (lf 16846250171) (lf 8707664920497642422284) (lf 16846250171) (lf 16846250171))) (node (node (lf 15101075617) (lf 1080980471888609364) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 11543347244) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 950356287794053132) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 93468420816916) (lf 3211559) (lf 3211559))) (node (node (lf 10994736881380184383522) (lf 116553870131228) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 53331750412365) (lf 116561118134336) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873069) (lf 15839518828) (lf 132507057873069) (lf 132507057873069)) (node (lf 3318163) (lf 1071961175657136190) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 6567806592340562624548) (lf 1204357)) (node (lf 59926403915789) (lf 1008911876090232860) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595529) (lf 136353669906516) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 81372987424776) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476885643) (lf 107212987351070) (lf 8707664940288851722288) (lf 11476885643)) (node (lf 11437260579116744491030) (lf 116558836432926) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272265) (lf 1144016568389828666) (lf 15101272265) (lf 15101272265)) (node (lf 1117027414004498644) (lf 81373255860236) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1319061) (lf 123158389325878) (lf 134154378182736) (lf 1319061)) (node (lf 175926223028272) (lf 11274731560) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 1080977167783411788) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544365527102) (lf 130851279847436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026915284114751620) (lf 86866519113756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443769540) (lf 8264979109117012951084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 122606687879206) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 9002947938064399990804) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 1098981674178215972) (lf 4630585349)) (node (lf 130304812916909) (lf 136347495530524) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762974726248130400632900) (lf 1008908577555300406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 7010510420318724866056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 94567463469188) (lf 107213658439720) (lf 8707908134668730171440) (lf 94567463469188)) (node (lf 105016045559963) (lf 7084387480700872769566) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810643) (lf 9298276008120105762874) (lf 1810643) (lf 1810643)) (node (lf 1693419988264583272) (lf 846766899294666764) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12550627475) (lf 1116999922454822970) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 837761894768394280) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 9298167936022699835476) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 882808890587643918) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 1080956277062172700) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 8855446056262632734764) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579048063144) (lf 14966620196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227973) (lf 11007164452) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3506559) (lf 96768163708966) (lf 1105927)) (node (lf 4362477613) (lf 1144037459110920220) (lf 4362477613) (lf 4362477613)) (node (lf 680007) (lf 131948912148534) (lf 680007) (lf 680007)) (node (lf 132506789224625) (lf 855787292420718600) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219407) (lf 954857689941966892) (lf 9002947954557074407474) (lf 5436219407)) (node (lf 106115557187757) (lf 9150449838557864919070) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321741) (lf 8265069192104676802624) (lf 6510321741) (lf 6510321741)) (node (lf 8389615675) (lf 93467883945996) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357582479) (lf 927851487487967304) (lf 88521357582479) (lf 88521357582479)) (node (lf 1026937276495052932) (lf 8855392010868080934952) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 950349690455752712) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1062937482922655764) (lf 3359007) (lf 3359007))) (node (node (lf 97318121808009) (lf 622620) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858267791) (lf 105565599039546) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 127557510332520) (lf 15772246187) (lf 15772246187)) (node (lf 3375445) (lf 882802294725836848) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13490004103) (lf 113260637044764) (lf 96768432144426) (lf 13490004103)) (node (lf 1080969475564863656) (lf 9150341752166807830558) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023647) (lf 1144037459110920246) (lf 2023647) (lf 2023647)) (node (lf 7852679253) (lf 134149546344456) (lf 7852679253) (lf 7852679253))) (node (node (lf 14295408787) (lf 14228414548) (lf 15973449838) (lf 14295408787)) (node (lf 34638576148511) (lf 9298086841542593069086) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 9372062987713613070400) (lf 778271) (lf 778271)) (node (lf 1711436586065690716) (lf 1062952875548573708) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 131952938975276) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1004410478438940684) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 8707655917696434176020) (lf 3195179) (lf 3195179))) (node (node (lf 129205167038635) (lf 138546787041308) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434569) (lf 138551351017536) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 5460866824533992112136) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473761) (lf 1062957274937262148) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 846773497975144484) (lf 1204359)) (node (lf 97318390292621) (lf 1144019866924613660) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955422773448) (lf 136354475212896) (lf 131955422773448) (lf 131955422773448)) (node (lf 140203773485263) (lf 103364831543304) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5167489035) (lf 107212987531294) (lf 936852088397889584) (lf 5167489035)) (node (lf 1581225) (lf 138549069316126) (lf 1581225) (lf 1581225)) (node (lf 1777865) (lf 9298086856935755857978) (lf 1777865) (lf 1777865)) (node (lf 8523817079) (lf 792721504743063564) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319049) (lf 139648916504630) (lf 130857722298476) (lf 1319049)) (node (lf 21475369008) (lf 123156577386536) (lf 21475369008) (lf 21475369008)) (node (lf 106994141370981130044981282) (lf 1080987063388209228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578889919) (lf 738678309348737038) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 127004935774343) (lf 1080950779503951900) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769480) (lf 8265042159511796252716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 127558315409512) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 134150351650836) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 9002866882067200196644) (lf 4630814725)) (node (lf 130303739076749) (lf 1080977167783411740) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771093) (lf 105558217064502) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510795824) (lf 7010528434717234380808) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124955787) (lf 954870334661230632) (lf 129754184122416) (lf 113810124955787)) (node (lf 138001394393259) (lf 7822257243650597011486) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827027) (lf 8265042170506912530496) (lf 1827027) (lf 1827027)) (node (lf 1693419988130267224) (lf 6272640659568023879692) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10478164980977407000588) (lf 900827140743299136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 9297996775047603634216) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9298276022413756923988) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 104463134605326) (lf 3375377) (lf 3375377))) (node (node (lf 57727649128457) (lf 11543085084) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827885064449117683724) (lf 9372062976718496792620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052578913616040) (lf 116011094638640) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408201) (lf 936839992696242214) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208302727) (lf 107212987154460) (lf 855787294433984550) (lf 11208302727)) (node (lf 7583703081) (lf 1135043453861691420) (lf 7583703081) (lf 7583703081)) (node (lf 974919) (lf 954876376337989686) (lf 974919) (lf 974919)) (node (lf 1085498367919390896) (lf 12617580552) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219401) (lf 1144021519279570988) (lf 130853829984306) (lf 5436219401)) (node (lf 105565801365676) (lf 8855337962174994251806) (lf 105565801365676) (lf 105565801365676)) (node (lf 8389369941) (lf 8265096213702441074752) (lf 8389369941) (lf 8389369941)) (node (lf 17114833147) (lf 7231916387398939181068) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191075032088930599054) (lf 116561319460940) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 9150593959243499175976) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1044951121154342920) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 7010501419716539875348) (lf 3490079) (lf 3490079))) (node (node (lf 128104447385737) (lf 16107044892) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532684431) (lf 123157785346106) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 1044957721847988286) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490133) (lf 103366039699506) (lf 3490133) (lf 3490133)))) (node (node (node (lf 900812293645844612) (lf 123151745310748) (lf 1062952877561839658) (lf 900812293645844612)) (node (lf 133053390676130) (lf 6862963501421172195358) (lf 133053390676130) (lf 133053390676130)) (node (lf 9076798002143725928598) (lf 864793388137316410) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121131093) (lf 6493893502061884063756) (lf 8121131093) (lf 8121131093))) (node (node (lf 3691241495) (lf 16644595832) (lf 114361960628286) (lf 3691241495)) (node (lf 11732696719070832541726) (lf 9298113863140357341214) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1826975) (lf 1080973869248512072) (lf 1826975) (lf 1826975)) (node (lf 139104664527069) (lf 9002866868873060663308) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1400995) (lf 1117024662070427760) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 837764092583657516) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 9395920908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457325) (lf 7674647256766074994708) (lf 3457325) (lf 3457325))) (node (node (lf 8633913990596238000266) (lf 102259682131996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 139651399532616) (lf 7583965263) (lf 7583965263)) (node (lf 1080994218402152620) (lf 846753704886501384) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3162467) (lf 13959954512) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 846774597486788644) (lf 1335435)) (node (lf 130303739125925) (lf 1080973869248479260) (lf 130303739125925) (lf 130303739125925)) (node (lf 696403) (lf 138554572243056) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 10738532360) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5167620109) (lf 1080971123556745246) (lf 7674701315354766327856) (lf 5167620109)) (node (lf 16644571304) (lf 900806791724974110) (lf 16644571304) (lf 16644571304)) (node (lf 761883) (lf 9371900854828492554298) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 936836692819181580) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 102265520750650) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 139649252048936) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1117024657037197388) (lf 1876163) (lf 1876163)) (node (lf 1148555360443547838) (lf 1098966279539032078) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1035920284480454790) (lf 11274616860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 1008900880974053420) (lf 5167996939) (lf 5167996939)) (node (lf 136904835899593) (lf 1826976) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 801730904363253796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 114360215797796) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1008922871206674460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117540287063797563540) (lf 1116998268757737526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 7010555456314998652936) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113259295359110) (lf 11544059948) (lf 882808893003563058) (lf 113259295359110)) (node (lf 138001528610987) (lf 9297996769550045495326) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 9371846814931498893376) (lf 2056403) (lf 2056403)) (node (lf 16712114409) (lf 91268860657676) (lf 16712114409) (lf 16712114409))) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 8855301938875533361192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 9372026976508780085344) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 114358739402766) (lf 3490065) (lf 3490065))) (node (node (lf 128104447402149) (lf 1008900880973791260) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 622646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 14966718512) (lf 16040960235) (lf 16040960235)) (node (lf 3391821) (lf 103365502828586) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 1597468) (lf 114360350015526) (lf 13355835527)) (node (lf 132503030833321) (lf 756691602441043998) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777875) (lf 1008922871206674486) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 9002866866674037407752) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023082331209736) (lf 1597494) (lf 936856487249707076) (lf 1225023082331209736)) (node (lf 138551351550124) (lf 1008893184392658974) (lf 138551351550124) (lf 138551351550124)) (node (lf 8389369885) (lf 9371900858127027437632) (lf 8389369885) (lf 8389369885)) (node (lf 17114816755) (lf 9002803818478277361676) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140077751713934) (lf 138551552344140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 11543167020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 116009215295500) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 8560036929110215540756) (lf 3227941) (lf 3227941))) (node (node (lf 15637749897) (lf 102258474139676) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 139650460008506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 14966882372) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359067) (lf 107764757299268) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885804043) (lf 131954482479132) (lf 104465013653546) (lf 2885804043)) (node (lf 3422855189) (lf 7600833264370896437278) (lf 3422855189) (lf 3422855189)) (node (lf 8120901717) (lf 9298023806540972556346) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 6051198665889813790732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546515) (lf 102265520603190) (lf 134153170223166) (lf 10671546515)) (node (lf 140200551866527) (lf 9371954882630858309662) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348696) (lf 9150512912042392404040) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703804) (lf 107761535320076) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274378863047984037892) (lf 1144050657881211000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 1008900880973873196) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 1098994317085540366) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 1044938477575929876) (lf 3375413) (lf 3375413))) (node (node (lf 26941055131661) (lf 1080966172666970140) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 16643981388) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 720654014831771656) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 15973220462) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 105558217064476) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965257) (lf 139651802185806) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541573222) (lf 6124985639985762959368) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10403045515) (lf 10940039198) (lf 129753781469226) (lf 10403045515)) (node (lf 169332575715348) (lf 105563719991326) (lf 169332575715348) (lf 169332575715348)) (node (lf 14564368585) (lf 1008908577555447866) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618513108) (lf 7010429357724455305228) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1319063) (lf 10939367478) (lf 127557308317776) (lf 1319063)) (node (lf 139650863194270) (lf 9372080983420424912926) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976714764496) (lf 9298276015816687157320) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089087) (lf 127552744914956) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284316102818) (lf 837756396002066460) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107668971721) (lf 837764093791649836) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 14966489108) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 9002866873271107174420) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3424633) (lf 855787294299766820) (lf 872488965)) (node (lf 97318390243469) (lf 116553870311452) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 864793387331960886) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 90169080578056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9463480452) (lf 1144021518340046878) (lf 107763951239216) (lf 9463480452)) (node (lf 11585104749883086422042) (lf 1116979577059983390) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 9150666026733141884986) (lf 1007643) (lf 1007643)) (node (lf 1144050661371822310) (lf 6272631652368769122316) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 10671579283) (lf 1080966176089964602) (lf 10671579283) (lf 10671579283)) (node (lf 106115557105825) (lf 1008898681950617640) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990891) (lf 9298276019115222040654) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 96766553096206) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 92364077334556) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 9371873825534146887724) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 1044957720103157796) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 1044925284241702948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 8707628905994274553894) (lf 13221666949)) (node (lf 35737416605737) (lf 1080987063388209180) (lf 35737416605737) (lf 35737416605737)) (node (lf 729159) (lf 1135017065582231606) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 7010564463514253410312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435940877) (lf 878304193461829676) (lf 12617924658) (lf 5435940877)) (node (lf 9224227824150619963546) (lf 7822284265248361283614) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956932425629850) (lf 1135012667535753280) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 8560054939110678544396) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572064459407374) (lf 1144021520621748288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276696404162) (lf 1080956277062467624) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443580645) (lf 9372063014101892137072) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 801728704534691860) (lf 3473693) (lf 3473693))) (node (node (lf 15637749927) (lf 12482723868) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967755) (lf 16643981366) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 14161428530) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 11409817642) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4899282953) (lf 107215269134364) (lf 8560081977201117233194) (lf 4899282953)) (node (lf 131953275011240) (lf 7600815249972386922526) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728711) (lf 1080987063388209206) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 9003056017858387312648) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 13960183888) (lf 7748434236364146507923)) (node (lf 35738356211743) (lf 7822347315643144585246) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 9150666030031676768320) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 97865930522636) (lf 2072701) (lf 2072701))) (node (node (lf 123158188531870) (lf 1117009268907638868) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729259970569) (lf 113261241024556) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 950357387305697292) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 846773496901402644) (lf 3227943) (lf 3227943))) (node (node (lf 10994736873683535806474) (lf 123151745204252) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434573) (lf 123158187999296) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639725) (lf 16376291444) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375457) (lf 1098982773421408318) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 846770199440212004) (lf 1335429)) (node (lf 11068532859376786243596) (lf 1080969471201902620) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353743) (lf 138552693194836) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735783) (lf 738678308946083848) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 878304192522305566) (lf 97868346441776) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 123155906297886) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 8265069188806141919290) (lf 16711950553) (lf 16711950553)) (node (lf 1135041812513980628) (lf 738678309214519308) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220745) (lf 131954482479158) (lf 129757942218856) (lf 1220745)) (node (lf 21475369022) (lf 102265856147496) (lf 21475369022) (lf 21475369022)) (node (lf 1013431976446263456) (lf 1117005965339246668) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884494345342271550) (lf 134149814779916) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1368103) (lf 927828389891653660) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 9150422824656682041388) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 116010423418930) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 114359142055956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 12617809956) (lf 2483134469)) (node (lf 130304007577741) (lf 138546787221532) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762089264516544363790356) (lf 1116994970222805046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 8560036922513145774088) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11543879812) (lf 837761900606865448) (lf 9003056039848619868208) (lf 11543879812)) (node (lf 103916399648939) (lf 7379535385880762466334) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810635) (lf 9372062984415078187066) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583256) (lf 7010501415318493364236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 7822257249148155150376) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 9371954912317672259668) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 936852086116188174) (lf 3293449) (lf 3293449))) (node (node (lf 26940786647049) (lf 1116985074618007580) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 9150593961442522431532) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 1004399485067329574) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293509) (lf 765703206855852070) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 846774597621006374) (lf 2617319431)) (node (lf 7583703085) (lf 1117024657037197340) (lf 7583703085) (lf 7583703085)) (node (lf 974931) (lf 136347495530550) (lf 974931) (lf 974931)) (node (lf 1085498367919587536) (lf 882808890184990728) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288440841) (lf 1008900885470511148) (lf 114361155321906) (lf 3288440841)) (node (lf 139101174472891) (lf 9298023791147809767454) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389402717) (lf 8855365002464456196160) (lf 8389402717) (lf 8389402717)) (node (lf 8523833459) (lf 6567833600744187363340) (lf 8523833459) (lf 8523833459))) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 9150539916047970631720) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1004392885984198664) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 1098966279941685268) (lf 3408159) (lf 3408159))) (node (node (lf 128104984289445) (lf 13825064988) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967695) (lf 109963645616186) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 1540179) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391829) (lf 1044931881311469616) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11342520453) (lf 116559171977244) (lf 846774597889441834) (lf 11342520453)) (node (lf 1466419) (lf 9297915704756752678942) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 1135043453861691446) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 720654015100207116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408773) (lf 14228676692) (lf 16376103028) (lf 14295408773)) (node (lf 69823216705591) (lf 8265096195010743402526) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 9372081002112122585152) (lf 1843423) (lf 1843423)) (node (lf 1711436585663037532) (lf 1098981672567603212) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 136350985551916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 1044951121422778380) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 96766955749396) (lf 3244331) (lf 3244331))) (node (node (lf 837764100167843978) (lf 139646432886812) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465225) (lf 139650862661696) (lf 5436465225) (lf 5436465225)) (node (lf 139104127590573) (lf 720652915320127496) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490145) (lf 13154648132) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 8560081973902582349860) (lf 1335431)) (node (lf 130304007577771) (lf 109956263641116) (lf 130304007577771) (lf 130304007577771)) (node (lf 131956429430990) (lf 138553498501216) (lf 131956429430990) (lf 131956429430990)) (node (lf 140203773452495) (lf 855771899257929736) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1946263557) (lf 954852741804097566) (lf 1062952877964492848) (lf 1946263557)) (node (lf 16711688361) (lf 139648580960286) (lf 16711688361) (lf 16711688361)) (node (lf 2040025) (lf 8855392020763685584954) (lf 2040025) (lf 2040025)) (node (lf 8121147495) (lf 103364831576076) (lf 8121147495) (lf 8121147495))) (node (node (lf 1777825) (lf 139651063988278) (lf 134156257230956) (lf 1777825)) (node (lf 12953575613) (lf 131952670539816) (lf 12953575613) (lf 12953575613)) (node (lf 1892581) (lf 1117015860944044108) (lf 1892581) (lf 1892581)) (node (lf 140204578824383) (lf 792721504877281294) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 92370185240710) (lf 1116979577059786780) (lf 92370185240710) (lf 92370185240710)) (node (lf 8560262142083443753096) (lf 8855337969871575646252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 129756533358700) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244351) (lf 747687708834709540) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 104464611000356) (lf 9463472261)) (node (lf 130304812884109) (lf 1117005965339246620) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007206549) (lf 927847081589604406) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488242360368) (lf 8707628889501600137224) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113810124955783) (lf 1008913530189774888) (lf 130853695766576) (lf 113810124955783)) (node (lf 105015911276715) (lf 8264979101420431556638) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 8855337980866691924032) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 6494001588452941152268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1279072873654468628) (lf 105564055633984) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1613893) (lf 9371783751342576058408) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 9372062998708729348180) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 7674728318260832927758) (lf 3408145) (lf 3408145))) (node (node (lf 97318121824421) (lf 94561624227868) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947084) (lf 12482723894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 122608164405296) (lf 7449976939) (lf 7449976939)) (node (lf 3424585) (lf 11141382182) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 107213658325020) (lf 12617826342) (lf 13355786375)) (node (lf 7583834161) (lf 1144050653250650140) (lf 7583834161) (lf 7583834161)) (node (lf 581655) (lf 1117005965339246646) (lf 581655) (lf 581655)) (node (lf 1085497268139327664) (lf 7231979435594699227144) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1225023080049508360) (lf 442403) (lf 134152364916786) (lf 1225023080049508360)) (node (lf 138551351550138) (lf 9150485867354883948574) (lf 138551351550138) (lf 138551351550138)) (node (lf 6241820701) (lf 8855392024062220468288) (lf 6241820701) (lf 6241820701)) (node (lf 16980599027) (lf 7674638245168773726220) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627843104918) (lf 123158389325900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 9298167911833444024360) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1044957718224109576) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 7674584206371291693076) (lf 3522847) (lf 3522847))) (node (node (lf 11879653513) (lf 16643981340) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092566125297862) (lf 131953878499386) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 14161526846) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539285) (lf 855781796473192498) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 123158389325852) (lf 12617859114) (lf 1138699)) (node (lf 133052920774802) (lf 7084324430306089467934) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777753) (lf 7822284280641524072506) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 7674485122781442850828) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237139) (lf 16912769148) (lf 127556100358206) (lf 1237139)) (node (lf 106115691405471) (lf 9371900839435329765406) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 1117002666804346952) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 104463000387596) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 1135039060579942512) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 94563100704812) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 14161117196) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 97866467393556) (lf 3178801) (lf 3178801))) (node (node (lf 1053944578863022218) (lf 927843783054671900) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750395977) (lf 14227767372) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399415980) (lf 7010393326728413020168) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3195235) (lf 15570567272) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 7010564478907416199204) (lf 1597579)) (node (lf 103915460059277) (lf 1117002666804314140) (lf 103915460059277) (lf 103915460059277)) (node (lf 1745107) (lf 139654083887216) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374734) (lf 6125057697579801018376) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5167751181) (lf 1116999920575774750) (lf 8560145030894435418160) (lf 5167751181)) (node (lf 1531963) (lf 86866519310366) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 8855446063959214129210) (lf 680011) (lf 680011)) (node (lf 17114800375) (lf 1044923083876270092) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080612379) (lf 107214866579514) (lf 2080612379) (lf 2080612379)) (node (lf 12953575585) (lf 837761893560401960) (lf 12953575585) (lf 12953575585)) (node (lf 1876131) (lf 1144046255204073548) (lf 1876131) (lf 1876131)) (node (lf 1148555359906676926) (lf 10738581518) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 126455045701766) (lf 92362600939548) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772278987) (lf 1116987273641558060) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 1004393987374891044) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440961) (lf 103365100175396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 127554355527716) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 1080980466318344220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 1135012667535654966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 8560081958509419560968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113260302033034) (lf 13087637548) (lf 936852088532107314) (lf 113260302033034)) (node (lf 138001260109995) (lf 9371783745845017919518) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728667) (lf 927847081589702720) (lf 1728667) (lf 1728667)) (node (lf 16712114393) (lf 6494019602851450667020) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960965571011592206) (lf 1080971125838446656) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 9298023796645367906344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 9298276029010826690656) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 130851414065166) (lf 3522833) (lf 3522833))) (node (node (lf 11879653543) (lf 1080958476085461020) (lf 11879653543) (lf 11879653543)) (node (lf 100948774286038799349235726) (lf 13825065014) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 950367285460631602) (lf 16846266603) (lf 16846266603)) (node (lf 3457357) (lf 882798996190953514) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 10939187228) (lf 134151559610406) (lf 11208417415)) (node (lf 132504104607917) (lf 6862945487022662680606) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827033) (lf 1080980466318344246) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 104462731952136) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 12483584058) (lf 1044942878306795588) (lf 3422724115)) (node (lf 1564735) (lf 1080950779504328734) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 8855446067257749012544) (lf 15101305045) (lf 15101305045)) (node (lf 17114816747) (lf 96766418878476) (lf 17114816747) (lf 17114816747))) (node (node (lf 12953329823) (lf 139648916504652) (lf 12953329823) (lf 12953329823)) (node (lf 1646665) (lf 102266124582956) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 122606285062156) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 91269397528596) (lf 3309861) (lf 3309861))) (node (node (lf 8560081976655523119240) (lf 105557411676188) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092016033906830) (lf 109964048269376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 1099005866588143720) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391835) (lf 129754989854828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597722763) (lf 136352529055772) (lf 8707746001783609655338) (lf 9597722763)) (node (lf 7852154917) (lf 9150359766565317345310) (lf 7852154917) (lf 7852154917)) (node (lf 6510288969) (lf 7600959380553625829434) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028069) (lf 6124985642184786214924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671546503) (lf 107214866432054) (lf 114362363281476) (lf 10671546503)) (node (lf 105565935583390) (lf 9150666011339979096094) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401457348688) (lf 8265096218100487585864) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548161054572732) (lf 8707800028486463782924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 95119098552453) (lf 1144052856904466556) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455598217) (lf 1080958476085542956) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 116009215361044) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391797) (lf 1062952876085444628) (lf 3391797) (lf 3391797))) (node (node (lf 59926672416811) (lf 1116994970222805020) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223437) (lf 16912449612) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574799) (lf 6493893499862860808200) (lf 69826572574799) (lf 69826572574799)) (node (lf 3178857) (lf 16375873652) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p35438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7627982fb02ae131438e5275a4ea1d3294dc6df0dba14c2921c4230dba19928d8c41f23611d563aa924306214a6627986e105fa1c8a94bc41f087d4a563d1922702854a4e20f843aa5231fc43f7528f81c209ca946d26f09f94a2e0918136a513138437f52318b3248c28b9c5630a8a45ca943c0ab250b02747785283889613f2940c10d1f0549fe13890c6a4f31a7c27986790cfe1b5493c5237883a48da93ec6cd0dd549ee13890baa4f31c6c93bc60b0c1e14c2939c4eb24e549d642287e6a47f13ac91f527389fa1f9c422923f8e9a210c91f524189ba4902931c4ef24c549c6894926f861e49b63f792438fe21e8a3e7d2430f9d49ae3f39269908a210a933c4eb0d360ba4385524b81d6492a932c4eb0d360bcc385524185d64902931c48909be142a930c70b24bf210c422925d8f360c3a92dc1250d9a13b407a827105da0a8c3c888390e9e050292cc69b05d2491a91cc4ef2471495e1a98394a4ab20e441b525389da0b8c0928140a4a320ec3e88430a49f1fa489447b590721ed2926c6eb22ce44a23e8c8290fa1492e26b9249883a11e4218858b2251491e27586c7242a1c2c922c837248720e4423524189d61b1c90a883710721d3c423923f82821164385523d8dc21a7c91dc4f305f21c7291cc48f244548de21887d110521d1409b52358ac61c6a919c6eb09fa459e8b38836a4631a7c279858d0a621b7c305871aa45f107c34185c50a6148b625386eaa45719e433f8530a4531e8c89592278fe21d52912c8390e85488e270850aa4431abc90fc7ef0fe220b290ec2e72276486e18792198e9a485e422879aa42b1b1c3755213823e44ec09b92118e9a483e4228740a41b03e489b45fb89de17ea905c12902ad05f601a817c87430e848ad4573810646722b8c5730ae211d2904d1e30cbe008c298419d82e615cc0ce5207807e02b2902c0830149480e2a285aca403151c2d651ff8a8a17d28fec54d0bf102be04684c6815702ac00580aea3f7170c0f851f985c629ca8fbc5530d1147d62b481c3238d47ce05c805908e916d623084630b6947c62b1861aa3df01f40f351ed89be10fa8f5c08903e547a689180aca3cf1dac3ac51e5801202e28f1c1770cbe09da3d7c7e50f5d478637b82dca3bf16e42f051dd863a09aa8edc35700494766197842b067946a63ad91a904b1475e24384748873011c21c80f0a3ab0dcc2d751738c7616ba0cec06103392086023917290072084401412d825e04b401251d38ede1ca48cb51d18a4e186a393c727000d054e0a980b8901b157431685848e0b208440646fd8dfa12c4382434d86620d328e7c5630b5d47362b185aca397177412c91a9101547260b8804104620612392c5b902da1c928e3c05b033546a64198778a33f065c0cc80130a4207da392c07b075e1c92408c01501e120260b8919e8e4b177c404872523511cb639688108ec720c43b151c580f60ebc8cd81e88ecf05c4024855703151ca639487668ffb145439687fca3870ccc02e83d50ada0d728e0c5b903c946fe2f891bd8b7e170426351bb84b21d8c4188776a37305c42aa865f031a003413b51b78cbe1a223b6c76510661db28d7c1b702e246dc0c485170a3246ba8dbc0090016066c29081f2a36b170c0f951b3866201242ab834aa3631224220476b90621daa8d7c19b002607ca8d6c80f0e671f9439947318e6246ae41087aca3531dac0f342798cbe09e28d3c1710092155c0c451a5901a1d76410875ca347173404781f4a343038432f82af04f1467e2aa865f04f200340c647f98e521fe428a519d8b9207ca8cdc5df23331dac41888088bf7137c24285088bef17dc28c85faa32f05b40288192a32b1cd48c9c8450e9903062a786fa817f02fc00980c0a323197c346518fa31e464467a83e919f5464620083f519e1463e20383fb07de3432585c04f0abe064a2bfcb0b0afe2e628c6c08f098d462e04485c303ed462634a86b3230f0c4c8c2c82710521e7a2dac4ef0a0a1c6c26083d68b6716d428b85b2a30713bc20f848508e938960d581a31c494606277848f0a154576278915ca00305ac0b4816d200145fe041821501490dce1c0837308e945f62e4861ca2f7172c0f951798b8a1862371c6e50dc614c28bbd14502ba45d60948024872f0d541ab819e87230e5c2308390a2e70cc421c8553069917162e385c5098d162e3f4858990721f3a288c58b0a2216228b8c4d7085e45be09a916d8fa220a43a2516b89a204d427d91698e86459e41c87e89f9b0e6c1d94fa39f46072c7e651659d1e072c74a516389e611d438a84c6a2c305944c4515f891a13bc205915b095e141a229c45908a61c2a8aec35307b9456e1a984ef08160f628acc6e10e3d455e36d8702a2ab0a6414a8a6c8c4317240fb461f8c42148430f515389da0494369814322a31c2c8a7c7550fe221328a6c1230545452e2e684c685870acc04681f485830b0c26282c0a29316e42ee51478aba16ec304514581fa049c0ae51438c2a02f28a0c5470b5544fe12b8401227b027406c513b89da047c89551398bce17bc29851378256055a89ac2e1226709c4148513188de118c897c073072544b61388286a2570b9c893512989ce11e426584fca24f03d40a05125899a0ffc1d951238102021426351218a561464022818ca23f038413b511d82d205f288dc03f014d) (ReplayFast.packedGroup 6 0x2e248ca8b868f732d7c5ba87b916e52dd617282e117051ee636987b886df2d8453e836f16f22e4a3f7d34706150dbe5848a7d16c20dbc3f78b750daa118c22f871b0c2617f423b849109162e545d78ba9174616042748351173a0f8c1cd8339077a1ecc1b547ef892a1fba5c2c7f325161d2e3d3874a8fdf11dc2488b8526be1fba5c2d34517292e06128830b0f42207439d8ba08fdf4d745c2436f96c229f41b78b810fde2e4e53c8b6a8fdf1fbc5b74b8f8bc614c23f7c4e725921fbc3f887a316be47e41874b81a6662dac53e8b6116f32dbc27392c90fde1fc43d18b5f061e0b845ae4a7989c24b5a3dcd28d089249821b7cb6114fa2c245c08b9909e60dbc5ca8b8509c2141c9998123081e29e45c984ed05c64a521b7cb9909e62d8453e8b09173613842839333081e1ee4276811f06de2e3c5d28b9f05c646521b7c11f09da0f845d3825124520dbc5bc4ba785ce2d725cdcb0914fa2d845c08b6a97332c2453e8b6117022e9c5cc8b9b170a4bce27592f2a68b4d945c64ba7961229f45b0936702464d9427784e10a0e4ccc1f0840f0f7213b4171934509da2e9c979c6d325e52e9e5d3825106df02cc1b75367971e2e4453a858109060bac1289188a6cb2ebc5d8858109061a5436982e526c31acc4118843908a13ac421870aa69b13bc9114a75971a4ccc53a4b81a6c22dd636a8b6309ce11fc9a6869316ea4b242c0935a96eb2dd45c082e126c71344273830f0f461fc43f792b8a69b13cc38e871b05be184c937847f09a2139c96484fb07d62e925bac47f09ce2e3c96485810fde1fc4416934d16e94d869b08b9917362e14240928ca6c311fc9ae935f96e64a3626884e705ca4a329aec47f09ce2e3c5c892c90b021a549add21f0d654d6636984eb05de1a6c385535789a21b4c09182f124e749cc9aac44b089245429a9c49709e61b5434f92790e361b0c31d82d50df94d4636982ef25814d3e04e8e9c86df019c1b7534d8d321aca3d9c7c30f6510be20e842ea697027409c5349823e4bc221dc43b068217d25d0cb9b1742019c06e5229a4520c2a978c4ed25e14d1e912879c8e7316f496f436f86de036c3db88290e712e5e2be8581172d4d165d28b9f232b09440598143232a4ca294ac25101664a5418553438f861cd2982c4db26094ad624492b48e870c3c90d879d08b220e4930874326594d06129831294fb29f499fd33f16c148de0759236a67f48745ae533d81d604da99dc281026d4ce6333843ea66f0b04097919d82ea467221fc41f09c610fa5d0c09d17414cd60748136a24f13b41799126a63b11c408d5315821a3dba53fd2250e6d29f698a933314e529de26d931c8fab1fc43ea47b994fe29dc2778b090922141c12887b904da29ec055809d1dbd1ee61f092d7081e29e453e8a7b00ce0dbc04e87b901ba1cfe3d3873e8f8721143e1533389c24cc627781610922142a8dac17523694c5698a8a72a65f1a7c93c93238d86490c9185315a6464c52996c4a7093604da991cb6b16c21b6c99693171612098c128932321454cb617e8b7309a2139c16f830f0f461fc43f784fd089244a43ce88390e86125c93084a7026e03a45b492b5883e4ad2995c41d08fa03ac33a84d708614ca604e83e901b10dbe2c0848300ce0d441f7836ea64f1e9418a532585d20c3a991cb5d05d22dca988c4e726214c565b08b6b1612139c26893152643139c96487ef0fe21e8c98fc2510629206e40e881aa63b027409d531b8d421634361531988ea1b0c2d1835ca62f13cc34f871ca56b1a0495a531584a20c543d187f10fde13fc1ff8b9ea6271fbc3f887a306294c4693792c8a2bb10348ae521b89da486a987c0c302714bf63578837a5fa20da90cc30f2432494a986c2f122a313ac8a8530ba5d61aba930c4eb24c14c2636393078ce248ca982c09d02694c0e1bc8474a60319f42985221890244a433a9220a58b139c26786c725894bfe07584d70cea48da97ec83910494bee3a487f1107d4be636692f78ce21baa8a8d15102814b4627992d0a5eb12c425982c4a5e71a541729260a5e31d540a052ef879e02fa976d21706214bae2c48824a5d319d435752e78d2a491a972c12525c948ce2738481099e48ca972c2910f130a8c3c4879190721e42971c41d067210b23c3c8450f0d4b8693488228fb321143ec845aa5bf1a8c3528530a5bb49b418952db894e499221fc48b087d4b6633386aea5af13bc208848d0a0d1e963d387a4a5ab212c3e4c81d0f914b4e89284a502714b4636a871ca59f0274752514f89da0bcc8a752cd813a3a82965c6710d5d44ce34c9132a593120426884fca58f139c34c86d305de4b16385926b09f94b0e170830ea58309c48a6513789ea0bf489b52bf890615ec35944f988fe100c27c52bd8d8e4992952c2cf25494aee2f186d90df548fe2a58186a41f04dc907923ea56f13d495b514f8d8e453c89352b988fe101427d52b785ee44da95ac4e3087d4a0e422884324cd1d363cd87a3108a1fc43a687ef250605028f6c41f23d91d5e3d38756a567131437f52b185221e2e414878aa55f174c88b52ad8d421a74298514fa29e499290dd21b02814aae41c88370dd94aa6363925ea54f1b4c92f52a58db61bfa951c79b0f4621143f8874d0fde050424e84fca4bf0ba492f9266a42f485c42152a18f360c3294fc27f1f59)) (q (ReplayFast.packedGroup 6 0xeca9dbd32b0cea4c2a9dac4a30e114ece25384eaa763464c93492dba5b6449a8e2c48523894ebe3339296a75b0e7c30683d6a75716dc29a85870bbe1fdc40053a98d8e1a5438453a78b1210b29c9c12b02b94676044919ca2e31d443e39170a4cb0bcc9c99264a74b1b4c9d1c69509d54e862e283d307454e7e1a983d8a73b4c6c3dc86fea7370d441df47df8b0a1f7c4005399807a0d229cbc07f01594e56247850ea72721349138144a723123c283538f8b1610b29c6c4d109fa047c3f39193027d4e2e93584fc8fa71efc3e95389899619d49b75387885e16249c2c7e909f54e0e07e8024a7031a549bfc6c709d54df60aa812b06014dee99686eaa6f3174c31a46918aa60d2a345c6910a361a2a9bbc6d305da45429bac39b077d4dce25283bea6e314e488e536f89f6162c218536d81fa039a9b5c56f033d4da62e2861ca6cf02c41df53658ba21bf29afc6d50e3d4b262a4834aa58f137493e52b980924a8e2ab818ca49b464c3f38500a4931b5438d5237975e1c6a91ac39b077948be023834aa41315241a351fb86a60e328f7c039007a10f202bc05708e9471626f8506a3830ec41de919f8f861eea8bbc67b245d45c627492348877107c21d516b8a7a47128b0c4d7246d454e267924c89cf139c951474d89ce1d32712c4f522ed2c2e20e9170908b139c8b5483989964922419c481258d20c60bb92088e4b0814392482985e2454a413c4e7257105f62a1817c903b137490a481789ce4b22409c175233d202e0ba91fa900f05ac8f747fb835238923f8c1ad16151e9e0b691c08e1705848b0414389da050a280c4e70a01064e0b58192832305ac0c841e782da079a0f1c16d03c507a60b681e883cb05b40f2433b865e0cea19ec32f06790cfe197833e877f13a41df4431883a10c2216c41d085910ce20e843289ff139c27f44eb89d61c2a0a3c4ed028d04fe276813e828b13b40a2470d89d61c32384c4eb0e111c462758710878b13a41e243c389d20f0a1dec4e907790f0627483c08f2b1e9c3ca47858f4e1e123eec7f10fb91cf63f8873c8e931fc43a447df90661f7a393c8330e4d1eae41987aa8eb720cc3ad47f79066202a3dfc81d0f7d1dd640e87748e77207439d445b9052116a3fac829104d1e0641487808e5720e439547bd90721ef23bfc8390efd1f6e42287da8f1f21143c747998f32205a3f2c799100d1ec63cc87b08e5f1f943974515906214523f1c831102514563fa85148fc31fec28a47df8fee1452254c7e309511f763f084a88fb71f74254472b8fbe12a222dc7db08b5001e3958006a6bb1a54986c6d3024a4c3227cc4e709f14d4e07a814189da050227dc4e709f54d1632f92e181c609da94ac0f902ad1c3e275870ea25713b48954bb189e62ec2905c4f524154a3e0bb928ea41b13d4906522389e6488a8f5c17523d5471e0b991c68ae705d42b9518b82ea462a8c8c555232109e60bb8278872f05cc1cb517b82ea45ea8acc4f322b118860ba8620831b05c40c6418b82e2062a1a3c331068d19962118664858705d416140e7884a039a0c3c171030d06260b88188830b05c40c2419f82e6067a0f7c17503dd1436277850c8a1713bc285450989de1422283c4ef0a0d066e0b9819a833305cc0cc419782e6065a221c41f088510f620f843c8883107c22043a3866a0e8a1a4c33106914a36040911a86970cc41a543d989e20f62287c4ef0a1d0d76199835c83ef05d40fb41f182ea07c20fac17503e907ce0ba81f287b713c41ed43d789e20f5a1eec4f107b90f7e27883de8e4713cc391471b89e61c6a38fc4f30e3d09ee0bb827a84ef05dc13b427382ee09ca13ac17704e9447e0bb911e82b713d40ad415589ea05520abc4f502ad056627a81588e3b13cc38e472189e61c82928c6d5262d490e3519242a3eb05cc8fa51a382ea468a8d7c211235d451627a9144a47f03dc08d415d89ea0572884c3fd0ba6442291ac13f094a0efa914c49323f3168c3615195a5c21aba89bc5230b592ec63529234975f1a1433e92769753178c96f4ba789e20d4c23a4ba586f611d25c8c67717212e8e27784930822143a3d6c2550c6d1c1638287ac974313749454b898cee2e225cdc11f229d2e6641f87c18fe21f025c8c41d09ba2e425cac7d5107d1ed61a88fcd06da1ed43de4b938a9616ba5c8c6eb01d649425c7d2eb0d612e2626e9236970303e489b44fd89ce13f25bcc6990d5d2dd6366923294fb20dc3754a7589de058490648d18d2a1b1c26e88cf8ce24bf437548cd904a1aaa463c171247d0dbe1b7826516c22c2453e82d5118e094c84c48c786de2db23dcc6d90dae14c21b7c7b9092e0dba3dbc8290f6d1ee61b78b6114fa2c243dc8a750b4629e434f86c30d020b5433386d5262e0bfc46788c702461b5434f84f30e3613445ba833326a6233423c9236919f233c468935294eb2d843dc836f14fa2c2436a869f09e61c6c98b82d514ea0bfc5bac0f908ea12b4380863f04a236d253ac6d50d3e13cc38d86130c1e0ccc1ae801726a5231e46288c726a51ee65b08a7d14ea1ee45c94a818bd22e3a53acb0914fa2d843dc8a7516ea2ec427784e10a0e4ccc1f08a8105c62e025bacb0914fa2d843dc8a7505ca2dd4584830504a2098c16a909096eb2d8453e87b926662daa53acb91171a29d427584ef09c2141c08f82eb081e) (q (ReplayFast.packedGroup 6 0x3f8aaa4c045009210f2aa3c5250a521872aa2c19f0d4a15bc391549781ea1a6424082f3292e519ea3384fca46f1c0491b86feaa870b04162812f03e51d4626784fa893f1d4c3e4875109da02cc1a8845b093e0efaaa0c48509be142aa9fc4a3077954f632f953b8a9a1a22a9cc3250a1554de89c8700aa6b09d433186610e3954ce25884b3058d54c600480a6aa5f15c40cf552d890e0e52a95c03f008610f291bc6d5175248daa94c0fd02b6056407f9174aa4f4b7c39054ad808252b2a92c07f0179548e28d8274a4771b8491d55218b0e547e3f28760aa3b0ce42658fcd0f7a4e12a8dc12b02b1546623284710725545e33a8ffeaa2b149c34655139faa54467a4827d1f3d03f609380fd02ad20e633b8838aa1f09c455d550d8c2e0cea9b6c12726d9542e09286cd0f111e3617680f529ae04943c69227028d542617b8158a6cb1abc41b86ee908b09dc00d81f2812f11e426b83ff013a13ec42287e9094a1ef42c483b726ca10c2003c097000d1e0e33a932b01d61e0aa83c3cf082d541601b80a6aa070e6c1e05501a44a04eaa7fc27705894ede23e93b6a9fb17b438054fb88fa4bfaa6ed4d729ba4fa2a7cc6db058953de2709441a5a21b5435186ff28821c02a7ac67718414e0e07f9382a9e70ce404e9422a9e34d443c8884726b11e2613882ed0f12535aa77c6990d2a27baa76d3d30a1653ae231846525394f4e25984b105f64f4ca74c2fb0e394c2e337930a971f11f45c78430a9cf17b437e54e58ba61b3437654e3891a104428754e1867219bc882530ba61610b2a6bc0f529ad537e29385f4a9bb489c3c653778d364ddaa36d46d028d536e33b8f86a84b134c19c9424a9b319c45ba54d785da44ca97ec4cf25f953563ee883ea9a71a643ea54d18bb21bb23c1c78322594bf633892fca99f17b412154c9a9925344a679062a9a307ec1038ec2a99f080476854c9a02a532480754cd83f6082483a54cb8406425aa64c1fd1d59531e02294c58aaa0632a61d4c315060bc45db54c385de0bcc54254c184e23f5aa5fc49b09f952f693584faa9770e1c1bb8474a973159c2b28474a96f132c21854b58aaa1a323e9c4d3076e1f4c21854738a8e51caa59c16d03f605f2a58d0ef218e09fc817549ba9363f82a57d48309f552b62a88235031952ae19c842e972b2e5490a54a985e62f028cac6710d8e465427554a78d5e529690f84faa9471a5434c8c6ca943002c0f9549f8672508aa4ec07d03c5526ea4d8fd48a1b103c286549b84fe3e7aa4cc2232369510e0419442a92f127424d9150a7af07b429847d588fa19bc26a93d68f071f543c152fda5fa4be2958c69b25622122a4ac12309ba04e2a49ce6f1bfa033c78b549186a610341ca548f881213faa46c4811089501e2689406a9170b9c07a84e7061d51de2689477102d5196a32838ca91346640f3548786723bf2a42d2250271520e42187e68b17162c995524fa44a493aa37c12328dd520621882878fae1e14143547f87fe0274422547d8cde1abaa3dc4930b460e32a3cc4d7225251de3f49225280d4d963339364a8eb03ac33a93d68f6349543754007813a024c19d87b1000d51ce2a286fc8a2b157428a54718d8e2e42a37d225026d51b69df83c2a8d712bc2835469810607caa33d3b10fcd519601e834ca8c70cd42635461a89a13f2a2fc4cb09f5517630983d6a8b70c7c92854598cee49f2a2bc5770c6d515619c90dca8a7158c94d545188e60572a27d29b0e35513617681250fce464c9a9544b8b9a023c0f952db8f1a1e2c913884925b5512609282f10da649caa23c0410319511634a86aea88714640f945978b2e168429854418a9a1a32a1fc54d287b16f429847e18fc21ebc19d543b8dc20b129f1c0b327c60f02a1cc0b301ad50de059813ea86b174c4dd46178f621d8230ac6170c2a14c2a19d29725261bec07794318a9e0d2a585c33901d62c2aa17c129016a0552893c11f224d4f7e2ff86c724d24f7c38680b105be056aa16c11f028150ae1ae8474a8530ce488053c981ea4f22a13c0b32735509621687d30771508e2698fcd0fa610b28cfd19f076d50863a091930f864fb69f6813ea83f4ca431583b6a83b148c344541b86723bf4a0cc553068d1e5615187951081505e23e8b88a82b501c8b484fca827197434454118e7e210278dc0b31e35503e3708722a81b11bc1ca540b86a60f5a035c06b01f6046a9bdd22524aa4deaa04c4a3076d501e08f8136a80b4a4427f4ba98bd22ea2a01c39b0fb55006231847302354ffe0218348a7fb02cc0a153fb86a248d29c3c4cb08f20fdc19c9386a7f3016c0cf5275a4ea13ea9fbc6d527eb1a7c38d4ef9813a3be29f9c69b26fd4fc62cf85309fe3155c1a64fb58d3248827d2cff11f6a069c7d253ef8f921fb29f6c457077d4fae1f29234a7d30bb40929352a7cf17fc9f2c3c30782115c9f1c4a5027d4f861a98416a7bf49a43e186c70bfe1c2422a83c2a7bb16f42fa53db866e199c94953d9866e0eca9ebd30b08614f56021834aa7a711cc0ab539f881a4e7a9e8c33701d210f29e7c4870d060d0494953cd876e4f2e3df8746a79304949bb53bb8d2a4eea9e1c0ab0ba64f0a9e3c2fd278b1b8438e53c3813a3c2a9e0c71d0e360b7c2fe814507824efe3e48752a77b116435753bb8bfe1c2209ac4db244a1ef409a93b9894a) (ReplayFast.packedGroup 6 0x7cca99457f96122e5c2bf8bb2971b2e340d981a71c552e3682881a51c912dee5bb8b7d16f6211636a92d1118614cc28c80970d461c7c312863f04be1c0437e8553108a54cca9a906f21863b8439290bc96fb1b545bb88c3012e2df438080ab042a54cc5c5d535218d2df62f780aa923b2ddc968891d17522df25c3d01d20de08047704b7d83f22dee14a8266923b07e428c809711864b4435186d50e3e1c0437e855501562dec422c84512392deea9995351d552dde46192d10d461b5438f925125be16f43808b2f8dfa2cb6271868c964b2c945968ec304063ab2596c2052b012c96776902b040241d2591d2d10d4a0a540cc49e989020ff4a5349b991fa23fc96f49b78c76480a043c149010e02e2491c01f002202b248ed543253d23062a893f9031122be0198035005e3a22456c47926dd025e46192d10d46494445684e3012e147c346817104de52c23c2c0a70471025e461826f115a4bd427084e30f0a4b4435286a30daa1c7c92888c1052a0664457825f0c7e190c3228b090dfa1a342aa809727a624745be82711719247648e8b9f14f62e1ca6e8b76923b0ffc7d248af915a138c46088af118609bc97a84e10f0a4b4435192510656025c2f6823b296a1bf204bc91d04e226e45c38b8d012e2e2a48ed56b136e2ddc04b8b7a91830a5446088c321b5230646088c3115e0a861509076918b1cfc3f948c1918609bc45692f509c2138c26492d10d2623044628b2f118651d2460c8c304de22b497a84e109c6494480688c12add231692892d10d4a230cac390e89163057c0ab48af918609bc45692f509c2138c26492d10d4a1a8c34986d50e3e4944457832b052a057c4589587123a2314874491da8ea09c462689e918ce025c62f48c5918a2cbc2be8271164a2c8c4cf8097164d231680690232ade047c46082712af63182460cc8b012e3262458d29f0c4217b400f80830dfa49dc2aa8242915f230c13788ad25ea138c36a871f253e0844310800b003603c4194951081bb027406e48ad84de230c96884630daa1c7c92894410e0222b40ba8739066210f44578217266e4a7a457c8c3021a0caa456c26f11860b0496886d50e3e1c042de846324a2510406095650d2611a427988af0e72007c19a8ee9098e04c40af832b052a18fc45882711222243c48688ad11822182458d2d10d2649444968b2d1162248c43188c189a255d2457c171003a09bc46182c125a21b5438f87010b7a118c928944101824fe43c28693118217b405382391dd2096c462827112562cb44578923123a1334aba48c5920e4a1442f48c1918209c4462478584de230c968846908c61b5438f925109e607e499b878528821c0406085bd2afa4fe477795710c7e17d2ab8c1f923d25322777c6d50e3e230c38085bd02ea07d400f87389dd305949a649239246249439c4b2d924e24a439c478584de07e499b88c31dd202ac3c2832b052a04345968e8504fa0a047568eef190b15540c34b2d813656123c2c1f901563ba427084e3099255c4137933711864b4435286a30d2611bc23182950daa1c7c92895890c2618fc32186450dfa199c3468553071a1e14ac5809f191e32041f78eea8f0b27d45968c8502f61e12ac5c09f07fe3baaac4d58721d22cbca3ac9fd193e325c644809781d6025a597c57d16622684597848128e9561ea3985acab0b027c4fa4ee984de07e499b88c30daa1c7c94f80ab04e23ba4ac28ec29dd30a847749585938a560e0508bbcab0308348075571a4a22f1c13781f9266e55c2abfc04103091ce646192d108c61b5438f925128821c040608738a66f230c36a871f266e0b12a42d4850e9d55f62de855127f20632abdc4d108f203ac09b92250fd213ec1fe8c4e91870c9446140c189c61a140609292aaf3048c8b0556b82ca2df2ab3c4fb2a0345a409c5385a44a4e123c2d32b01d61f5c3c2828891870b3c16986d50e3e4a7c4614f9584fe3e52801d01b1d66082c82048c3a5a20b4c14a83232ad6400c4619567059e54045db55779ff608147e3557385423f1a8d1d1a30b920b0c2635501aa020a84836901304fe082484486f7210d540683e90a303f607fc0fe903721f252b477b54a5a94a1aca94fc5c903e1400e801956704e24b44231934d059e2f52801d56704e20b3c4e390032ae6559c46192d109020b4c191956b09a23f4c27e8fad0fd209f41039500a0071344ab984812ace4b443498fe909fa0a2c3f58fb70fea06e494f86ae91870b3c16988c316bd2dfe0d69002918755cc16992d108c64d3436a871f2ace09c45be8481136e048c26888c111861a8c3498295161255d45bf92772aba4bfc5bd5575890215f49ad84fcaae749441679567178e55c6928827117b155be4ff827113d5543e0e68184a047543c553500d994209c46344eaba01a3aac10182011dc93aae81182051d554036838900d041a3b02ab6c01b01e155ae2398463030a00ec022811aaad34a4c0785567859e54d47ed55658042008c96f4b8f8cea2e3aab1c551030d558601f80f0a7f3003c00892de827715bc9fc41338266127409d45658aca1a9aaafc48109f9557627185e90d0a1beaaadc3c1093213eaa48c5a72921556626684fa816b02dc05a8024aaaf02ac75255558086554e03f80a6a5a71fa43de922509a24b4aaa8c083014d553e209954d8cae0f3c328554b862e)))) (q (q (ReplayFast.packedGroup 6 0x137c94955b3866214b428e848b0d124a4aad5c0732b5556c630d83deab5f07340c455ad898a1c0280bc8f3200f17fc47d4e2f83161fee37a90170ff6401c0d78e2eab570cc41998495072556a609295a785e2569627595a388b20502ad0c2bb098d5176460823aa25f125419883330b4e44ba9fec6db098d254e17893fc929b0f84a3d895307ca0fdc4a6495392a60fac4a5545587c65152824c3350666517280bc6f51c7e405c0d29048a8f70cc4199947aab3f132ca808f7eab3b073caa1559b891210f2accc2170be9565e0758f48ab2b03e423a4f4781d6135c9094f439e8e09fc7a1559392720ce449d559192c2254419c896aab1f1a5491045bf975217c42df871aa6f310049bc51fb881a47eaac6c4df08794fc604d809d14f51bbe2ca93f08dd31ba424d86eeab1712449115589a4d64d62ac2cdb71a9d2d065a08a6105e62c82ac0c0432af7153c1a648f791ee23e4298556583de07c40059564aae305dc0ba82c8a933020ca4c556f8cca14c26a9c5cf0a611fc60b587f09a9f353c6a9556b8a4207caab2c5190311554e04181eeaa87152ca90c0410311547698991289b6f15a40cc4da3860e0b126b4cd691b46081c6db4db9841a379239cc4830e71369e0e494409aaf14842fa4d4f9a9e355c0d78da69a9f06c46a74da1871601d26a9cda11aa606cc6dc47258a7a1c92a58c5b903cd4cdea5893369a9f06d46a755118ade06626d7c5ff139d367e02d81969aa335446d78d53034a36826a8cd51034606a46a74d519aa206bc6cf54f7950e02cc5f154db8b6e177aa5ac2eb05e62ee2a58c4f309ea52c45ee82eb150952c627984f528eb0b8c1728a96a8e701540cd545f80aa065aa20c0550ad2066a58cc4b7095653f252dca5b162a2c74586949716314f2634d93c8a8730bac17482e51531509654b82e717954dbe27784f502cd4cde27984f5258b2f3454382f117dd41460279050a50b070402a856f0335493603e81e6a40713c4279861ea3cb16ec0f350c38c5a43062ae8586a17b0144828506f8b721d643b581e4a0a315840c9504f80a2157c0c9500d811218827d2c4ff0a02126422383be9f17168c2094f7f88f2517a777c69b08f24b12770c5871d731f943b44eab8c4a187a744c56f238d39f6248850a851f03aca6d428d851e11641464e4983f638ae015911c9c53170c10b91ea9c4346942ef4e1f8aba14e4a908d17805e4472682c37f236533ee03d81e699e302cc1f9924d0285319e240847f1a09317e01b955297672ecc67a83eb1a192fee1fe8bfa989b0f9c1f68cf297f70fc42018cf097670f941fb8cfa975316f42f84b978912138c3409292971717f41ef4b8787d250e25bfc43122da4c125bec47b28492dee2a2854d0d851d4623f875096ef11fc2804b2d80b65512469c6990b021ac21dec84b109a1f2494883bd088e13ea464c4d124de13f2461ced1202a083484b48c183e207dc0418242917b00f42a4838506951e162e18551043a17d22bfc21b008202b204bd2d10d46494446180970dfa1e142bf851d0daa2cb43804097852a1e142bf833125a2118c23792510daa1c7c35289b7012e22f428e85290bea230c00c801f066a138423984b31162187446080b907b2106c1c980230d46085ca99827b04520454087951291830cac08a88c0812f1e142bf8331002214a4011801f0a3a025c46192d10d4611bc23186d50e3e494431f85ed0c760a5431e81f3015a06241c694c9119209dc86088d30b022c22460c0b90726106c1ec48bd8f0a15fc96886d511861bfc294851d0d4a20c404b88c3218d1e1645e878511864b44352925104b6097cac388c08f0b05d44618171001e00743c248bd917a05d4461817702e2025c5c38b45801e007405649e9821e077a460c8c3012e05dc0b888a9203a23040b98177034e413a460c177218121162a785530df91ce61fb951c8deb1bd40d881ab036a387a37acb7b0366069c714457f8daa230c5bb851924a21c7c96886a30d4a211439c829513d2230437a8b450dfe1bf489c8ba90a9e15fa5a7cb4f21312dee5bf8e20969f40bc1038ef08aff230c14a832b25a211bc231857f022a0e4a5a2c6d51186146414a832b25a21a94237847308c61c7c928854d0aa61c04a7b84af096622c408a8393123a187420d83d90afe08ec1218b2381064794053457f91864b4435186d50e3e49440558b970afe550c94f94c893d351cc93b958691831a9435194b50dfa16f489c88c08deb211446192d10d4a1a8c36a871f0dea02ac89c823b0e02172404184b303ee0b1413b88af801a029a37ac6f50e73138c39c46f59186211404b92d10d4a1a8c36a871f0e7222bc37a86fc923b184c2098656915f16f489c88ae8deb494437a868d04861464457cb9721a1211659188c325a21a9435184630daa2ddc2999473018224745be884516f644e412d86fd0aa6155487488c30dfa199c36a870109c2132425992d10d461a4c9288b8b058a447c45789e90afa2d140d38f59181a03ac4eb4b459d72275c04e8d171a2610245d949e9918627544f4809d17f527a675c81a71cfa03ac60548af989a2d144f480eb1eb222bc88e875f0f5e3dfc3178f8f1f163a3420d83af06be0cea4f4c9af134e27a44d54b45969e2d144f48b4a989b26b45a98b4d168e0ffc5d9c0eb11592e2e461809717152e5e13b82750036) (ReplayFast.packedGroup 6 0x1364b3f848109fa59f43f582df0fea1abc34993c4acff5b94b3e967f2a825b6aa10c0b30736508409c56a984a22672b3ec6712cfa0c3c3cf844b2d515b96b7296d117915b96b6d9541182d5b8e9a38314adc31d2c3e546b58af6120c3fa86b508aa4afa129c25306295b6623e86752db14f3604e93cd2ba95b7e19b8390adb75b6c354868b0ce23ffab6dd6db1486487463156dd8ba6291ab6dc6a92a2f1a2ca8b56d9823e4582b6bc2e3061d5b561288312ada70b7c18956d18902522ab67c3392d9d210e1758842ad4b0e6cb5256cf88fa134c21651d781f6475a793cedf1c86030c79351878b024622421c6951086112c8c356cd84ae304ab59c0b307365acab65c25116a5481610d9204ad93094458a56c78a9e0d1a186c24706195b1636a96c385fe1c729b2c69926c95b0698e83d6a9a31364a6856bf86065af68658f8904fa40dab5dc6710cea34b2b5cc12505c65ae4225921aad730b8c092830f24365aa43cf56b7881e4712b5ac7fb16115a76246840b0a0d0d2e8d9969d06955ace0a293bf2d495ac62be86aca30f461c35756af8b9a0e8ab56c25706295aae1f48fccad1f02cc1cd84d909da049417186cd02865a3c3a784510e555aa63fa93bcad4f17f4a0756a587d20efaa13c3fb0736509ab51c79f062947b624291ecad4312341a9840b071d476e19991daad3f09345b9569d8a9e08eab4dc0e92b195a66242952b2cb95a5e04f8f0aa8cb102c1a9848d28ca58529edc7bd2d251ad63fa87b70d6a4f6c1b5569584ae3072b49c401013e175c1db45b58c26103c28685b50a0d5a3e276968ead2349dc38d568f873602cc1f49611027e1134395874ead1b0cdc33395b4ad1707ec81756898a8a16aab43c24706294aae187921b0f3a129c955568585d63062b41c6a50e455a063429296acff0b9c5e1567d89b25862b3dc6d529f959e628f852f0d1159de0209634a83b145ca0e47958f2a49f2b3ac51d0a5a1a22b39c6710cea34cab38c571033559be28e85250b59591e28b9646acdb149429686a72bf559ae28e85250b5559a6a5c85aaab6314941998529066a56c2b33c0530171361e6d68d8704fa37227f8c0491fe1599631e871aa6c31a5436982f126c1598e022818aa5b74b6c1798290acc3147c29585f4acbf065c0cc805f0ae1597624291ed0d225632b2dc37f23de0d2ab2cc5d7049e027c76d5657811e07da8ebc35723ad537e28d94deacab05c40ba823887730bcc5e143b5876a12641dc5653a9ba31b2b28d65105e20bb46365651994a0bcc616564f8af6441ab13c2f92c4e142a31cc2550afa18e22e0c5c10a9e131c37285f0a5930df496445c18a9e17042f8564d8aa2062ab25c5f71ff559262e185f0ac8f14842f856458a32149c344564381660efab20d63d2a7558fe2a980430699117e22f84c6ac7b146c29385f099ff11f42418cfeac770f94aac56398aa20632b1bc1eb058d4f061f493c0ac6b15540c551958d2a4652b19c31f1fc558c636a8700ac5f13c41a991d6ac5b0be48ac538f8902133433a938ea2cf459c93e562b8bca14c248ec91d0ca158a616f8096a7c30e4c9f08390ac4f118c9e25625867243fa9c7c3f706724e3c27d56238aaa1a22b10c055033d545628c9514ac3f19d4218443b890e10eab0ed1ef023520de41b86acac37206c3d0547585ce0b8c6185439a87251d455f5619861e486c3ce84a724aa4bdab0bc009001602e2b0ac48d0816495a8c4c2eb1086112c8c4561384a209345845611873602cc09f93bf077d583e1268314ac1b0bac90d84a724c15026376849b2811210e34a82eb06264bc43cd84a71085582e33896098ba61ba2b03d19324d2050c25393a2ac0b0494b01c2e32b8d207e3e0881eac031a6434a8c40abff19c433a8cdaabfb07d428c818cabf70ccc2108474abf3175c31a523f891603b491f55f783a60df402555f59dba10ac7415065a0ca082c0fe907ea0cb42941029064abe703dc073406381f6018aaf8d563030e155437d4e7f9cbe43dc0d990369bdb39fc6f681a91d054c76230931cabdf0e541c78549069957b6029803700e957ae24a811b00e60a72974c47d25d157a642387910545579e20e84d30e5521be43788710049217e430885f00491ab635684490d69579634a84d90ce2491aaf1c5ff0e1e4b54a8155e19116223401248a19142228c01255df81f601b408d55dd8d2a0bac92355db8d4609daaecc2e505c227baaebc5ff07ce18d2a55c4d32955519e2689466aaeb1a64aba54e589b253923c4c1250f11575626d934aa4cb03d4932538989024e228a9c67722a556662e1959899f707f467d4bb397f62eca626c3f1189922b626588ac9c9306bc72454cb83f6532a920c11f248156f627995bcaba71b1c93349b78ac626da458c0f9116115fe041857eaa1f00eca8755d1811207ba0bec16902f946860bb91a0a56f03e495b558d890a5632774c4911dd153b60b194ecab9f13849c855cd8da60b949d155cb88fa5702a2dd45b247154fe2ff953f0e1951e60759478ab931b1c1759272ab530a8c3c98791244e211cad455c78eaa050aae2c1652a814ade0af92b6ab871a94351929b24ee1c7a8ebc41f23ad4e86263808b274147061cd91c0ab832e242538b90ab7f04ac0aa55bd88420ccc24b869f08e956ee17088dcab7319d43388968ab6f495490a55b5890a)) (q (ReplayFast.packedGroup 6 0x5da63e191932ed1500e26683ff09fd4d0e27484cd28054ca69a19328af3f138c36a86faaf33107c211868eaedb058407c937d2f855c862d493b580e658521e0c3c3078211549da52d58d3e46049ca84b10c8a1c6a388c3f32eea1f9cb90979e878b05140a1845708b2129425383c525aa1c42a0fc3f32f32556c3f3976ca7c70e6c1f480b309b6027408f813f27c61d3c3a987bd0e76507abe1c0f902c2056abe0c6e10e355efe35e8547283a16c2393c32f0eca1eac393809506755ef6006800b055e08640fa852704f55eee0138535075e5ee61b3833aaf6f0adc31057b5843a58e2bd9c05900ba044c23a57b1996e32d42038cdeadef138c34092a4a8cf0ba497695d2a8c30b9c07a9348a627095c989948ea48f112492352fd8b8647aa5b9c48125f92d7e2408b5f16e25bdc33887eb0fea2de45ae4b5f936a2d7c240809716e6519c5ae4b5faf6229cc4da84d128c22d7c17c8b5d292e2dcaa30c48128c22d72bd8d2b705f62d7c5ae8b73136a5ebe2688832a7872d945b894e316da17dc9e157ad89a213f2b25cb650ba61894373964aa59b02ac966579785d65e5abd5c2ff24a15ea62ce859325354d5609286d326aa1402bcbd26923265e5abb6c1450286112cbb657758f86464cbba555b8ea6556c3e4844707855e7e27f850109325e7aa3ac4cf09fd4f9605991930f864dcc16f87210bfa4f929dfd3730fce4efaa1cd4752871234e24188d2a96f11e4a5b4cff890233faa55c47b2955577e24a95deacaf1734b2b5319a6364c625bfc4d716fd50ce2719432ab93133cae4449f87de127a585c47b16151ed61f187b4a2d705b48b557a78b261b0a8b3c4cf22ce5bc2bd2c65f0d1d5e8e05f8f3cab4f049493491930da6569abc4c0f52f115e5617382eb18c94efe05983f32f2a140424e8499088e050c9df9642af430224b7f579f88964f8ab90c49d09fd4f8e059972107811c8e05983f32f2a13fc16f87e70e46464c3e185fd27c55e761738bc6af234ec4bc8579b838609aabccc3f326e55e5e0a18145094e114a5bbc40516ed5e561f984ff26e61f9abc9d3730f35568e90d830f094e1ec63d8879ca97f464c934870d0e1e129cad144e785d61e6c3d184e724d24a44a5f8452ac9b08fcb2682389d5b082c75657918fce13fabc7c6c70dd93c9673b80cf1e495e36212842304ed54fe38784552a7d5e2e1799372af131a6c8a857878b460e42bc2d40510995e0e00c801f066602e41ec53738f86464c05981450286115c9b9561f8902587a936d26d0a015e062b586a6a8c71084a31577f849a0362bbec4090a0132de2028409196d5dee2b6861caef3404c82082051d655dde33a8b78ac3f132cb0f57738ce219d4631573785c65cda9f6c3f301661f0c8c984a709464fb29f3c0b327cd4f8ebb983f327c55dd605993e4abf3093cafc577388ae0f0abb8c6690ff95dbe1f984cd09f61f9c8c987c32ed55db624e84faaed70e6cbb4c0b327d9556e3a991930f921f9caad52eb8cea4cac97586ac854b0a94423458b8b1644a2bb3d4b90b5950560749414aecb1b54aae8baf248649dabb1c5ff14115d8636a955d2b855d7e3339444aebb4a5c22184872365570eae1871c854b1e44152575b9f5a068c7db5759a4c25cf6b9e830ead130114078514197625a248a086faaeaf08347e8575593ca0ce44f05653aca63292ba9c7990ed15d46074928aae9f0bac187574d887a1a4494b53eb86a22ddc3f387c327d55d2e0228184ae9338747d681a51f6d5d1e17589daae8b03d4173814480971254077804aae8744a44e84d1b89b6346aba0d2f314995cfe187869524c25cf63ce922526595cee17181250e9a5b5ab9cc74d061d5cde1738bb6a8eb0baca3a57358cce47b2b99c1a920a15cc68c99252ae5f05dc0ba82c0ae5b21141a6572b8d9a13543d856b1ad622094b94d2552c150db61a883e306d95c9e24096f10fd61a643fa92caae4b153c2a69292ae4719c45bc57218f961d5c09f571fa5f61bb29ecc667088132461cd93d899071abc34c8bb898ff14842f943eb98fe100c1f58c9098ff31fc1f88c82ae3b20b494896f6ae3719bc5ba571980a60092b8bc311268e04e2b8aca4314420ce45175713893204e2b88c2e72e1f03d4978570da43a2f22b85c4db014204e2ad4c1252b515c2690e8bc2a8fb11f4a3e570781e6486ab82c25706214aae17380f509b2174c9554953824a254aaeec4d50cde5772b81c09b027158160599604ac07095c0599602ae030b9c4e256ff80b602e2b7ed52b014d012e1a191ef2a56552402556fb8b6a184c20784af09620f5c237871aa813174c26e809d080204e43a3874b0f7e2104a0453fb87c64feab7cc39b27960ecab7bc4812de15bd61759194ade7135493e55c784ae02ccae356e583a247228c2d185061d4d2e9a596e4adb70c24b6d534ba69658641738bbcade3133c27e56ef899e529e24094a6addb19d4b5c532785ce2f22417d327105d5a8e3d287d6ac3319c4187879f0fea4ef4b0c849d24354ef622593bc8d6b1ad412b96a2add70f2c23a56e98d6a1e7a8fbc43d23ee4a5a9a5c30926965b6e16b8fe2ad37136437684a3076159fe97d8138acfb0cdcb4d534bacfe5b9426c86712bba59f491984a713b6120427e87e9244a4d2ab3ed6e52cfa59fcb6d95412d095b9e7e98e1d035e3eb2b3fd6e50ce2) (q (ReplayFast.packedGroup 6 0x1d4c3e480b30bfe0f02c48c48d081651aca054453908e1d3c369845324a5623e2a1833d0c2f185c0be588d80b602f2c3ed87d2955622e16994fcb113059c07c9392b10f4e0c23a52a185d6569c950475585c61d549f453238d3e4c8ac42c3f32f9d620e39f80d8b103047c978831108b21e6c3ce9269244a4cb4275587f89c64ad43408b970df6011ca18587d8f9a1f0c9fd570b8d3e4f125cccb990dd95346b8584a729a161ee09584c6b0f312943e95877813a602c39a8b86b0eb004c053587389b60274b5558718d3e4f1aae4c4e3098d4bee08f95c8903b4bec40e586f8d026142c36d1932859205640a8608b0d70d7c19c83fb1d3a4ffc7f5576b87d25daaa4fc4830cde527ab79c0eb296d231646284fe8fbb1b3420e866f0fba20fcb795421823e02741f49420b0d3602c3a045c78b8e0e8a39ec73d0f455bc622596f0b0cf152436158658a2e158c34786c2b0c70f3c30f57678a965d9ac30c5552cc55ee629b97b8b0bf04ac37082fd058d604e2b085bb3025201e3b1876b232e144c403585d83b216bac2dc1931d721612994c39b26520efab41c1992a225a0ac2cc5ed305d615e17e9250b0ab135433792e6b0a71b1c97693a2b0a3550408691ecb09f5e3488f8663098d6136ade89468f5b15f43d640818102029abbdc2e705c630bab39c017003a02f2b25c17702ea0b2aaffc42304f50dae1d8862706d553365bc8c34954b2ae41388aa4a99719dc3ca53c3ac262d84124824f1679344e33b8d128117022c05e4af3a67e2c1433b8af2a67f19c433a8af4a5d33a540618e12950b5cdc54182e115091cc639880a280af03ec02b502ba0563e6a805c205201531fe28b8c7ea0573ee41008e94a02b57fc675867719b12dbeb398d450cee34c25b6c6710cea303a5b5cbcd150e0bb45dc45c588ea1714bbd4b6981f20bfa5b3c69525d12d8e5b58a7396c626d40b08a7302ca4cfa5b2c2eb023e1b1c930845924352d8e80a8b6f24722dc45b284d916da4e545d1840f2a822d8c5b389b516d20ce404e847b0f6a019c14d8b08a02b2db4248850b09224d345b884df16d219bc23e89b516ca607c9e183e1081e2d8ca798b6696db2db473e84e12c962dc2807d00f299a532c831500fa02a40ac0ff900ea717190c9c5584b839e231ac24c2f9012d58de012812d2c6d51b61a883ef016651b2b98c11f17124cf422597310e814cf626b933cb08f0fd4bba5845892e1a7c07c84f502c239f425684b1096611d49fa91c302a9610e0b0981eb0831344909583f829e02fac1ec117020e11d2c0dc1cb303560ee112950eb07314fc1068d16aa13058ca84583781f20584adf53b389c24eca22ac7c324d248d422a8708975717642e98baaa48b4914a7255e98da60bbc13895e926b1375e6eb965f20b560d6333881cb0672dec2fa53b3a766573abacc69b05d25d62c18c06103354ece36a869f2cca49e437d538ba4621b749fa47958d9a09c43ca474d89024e2cae644e78f36139c3a6926908924eca90bd21726b14d569aa95a70fcd60be36d82d10e0160b617594bf254160ae9488816a3df47bcba6582989be47bcb2e582787ca55649a187e68fc30cbc3f0582584b21dec39490bca3a7474c40358238d3e1c826a9c569238d12ee2108423097612f46a9524d8b724932c10c3a706ca0cea3d3c76b0f4d607e248850eb03b16cc2a393450cbe16b4a5c84870d193eae13e82811f55606e1128186a6fb01ec862c5b903d140b60ce819b00be11d22d8c3850b6140769be83069ee3004c00580749ea73dc47a9902d050240727b8d0c51ee209fc7c050c5850609f486258198c56536ac0bc6c1070e16cac0ac7690ee6604e0c9800503cd6046aaa8c5f071d513e30992df289d16c62a485b0a3b712548ed802500da0e3ac07c2fb012d60360b28e7cb0171f0c8c9811f2ed55be626d91ed2b6a03a419b96f902654b6e34d92daabc70f9caf155739fd255cc7ed51df8406477ac04c1a5035e4132c03cf5104fa3f6ac02d3e10835600e8178f8304fa431ac00ce5506ce4382bffc35507251ade2a386b70d115ff600a801b01794456316863122295fde00597f6abbf002400a80f12bbd5fee139928f01c6046abfcc4cb099a134451357f781125932bfac2d30df92dce34c8b72a94b1204a5257f3a44a1fa427f4c9398ae324c92d8d26ab0b5614b2f57f18ece062c2a58392ad6319c4b5857ef8d325bbe33896eea71b12049c657ed8d322a3c54a8b731509231646280d8afd70bf409593c522b211cc8ce815cafd3043cba444f9890215ec27c921f0d555f9e0af80f90d3e4a72bf2d0a320b606ac0d481a321ee397c81b97e380765f862a5818aac3b122c077961cafbf197c13a4147824a03d41768146afbb136404e938529294c06271955d26021beabedc5350abe0da43178586afb314dc3f8833b0f561d92bebc08903ed5f561f99474a8a34cac07587d70e9604ca756c00b0179230e4618eaca7434e84a2857d380ce55161fd8e6481ff551459680ff02b92d7e3a588412429172e5b58b6f16be29ca0fac5cb03e95f46bc68dc6af9f5f3493595ccaf9b1204280573589ba489492a8ba124fa03a4b9a57cb8c264fdabe4c3d707b60d6c05c559b8d1e566c34457c784320612461d7c71186081c77657c7841a08247684eada0563ab446157c58daa4a22be1c5cb03e1) (ReplayFast.packedGroup 6 0x52fe89494bf0fe5636607c95bc8e570cc44b28b9712ed114e208947a889b13a4395844d2c85113e1728453089e1caac6bc0b306063cd2c6ac33112d62e5c4bf58d186626342c69c79d061d13ae349891705ca13aac68c971172e258ac67c3310022008c00f801910de2e5c44054638db6518ab95d47d0cde5cac412546389ea04aca3158cd89be56cac65c6d522f16326277848f2bf55f8e0ea97e2b18f11ec5c451a5897a12dc23a45dd8b6e14fc2ee91a51c5556b625995acb18b089464258c389c64a4ac60c2cf059a17dab15c5eb2c5562fe2708506b17b1e643b958bb891e1b0abd2c5552f4957f610c82af2bf962e60e8963499f716e467d532da58203ac99658b788121142c5ac7412ba94d96274839b0fb64d92c59c031014537be0628deeb16358d4361553180fe54c4a92555f9396273419c89d09d5b03c43d9c0091d590efe0298f7101790db61a8833907360db43d983beaa970c7caa5526b8da64e8c935955ea46f48dc1988b96b15f09c47ed5237891248daa91d523031562b604e8b7cb1571a0437f58a984d23b7a8a0c6d5228156a636995a8b14f0ce48535877b12e500ac34c09d280645a4099543787ea50daa9fd2690f8617fc1fa953ea9ab047c90d532987d261da22bc0b304ae4f8c22b9328a86f0bac1e053df87ce174c363978f0bfe115441a53658f760eda1e2d4d529c90f062ff83c101660f12976d3df10691c3623e866f26c91286976870c893f103c287445b893e116c2509436a60b047cc349304a93f0274a4f4e6f813a39bac52d5492989521626d809d023e521489558a381d622b2c4dc11f280e48440a0589988f255e2143c675050d625e8b495d4b097047c893d1272817502c3a757b9a2960b2a7d7c0f51f5d56be32f911ea26b1e1c89a4287a65603ac1435577805a5ee2a36c4730daa5fac09582fd27261c7c16586132ffa576a09fc13f0fce112c27d54538d3e608ca29871ca8174894aea539d88ea470c0ae5177a2ee1b0a3dac3390f694d460238348a5cb037439e830aa4f7043c4108392a46f2e5c34084e3108a4e72913c1992a221a9492451ffa44e4fa28ecc15b02b211cc26294e8a32f06646cf81970a4a0024a945179803e008c0989462a2cb1034a054ff9823e2e227eed35102461e4c3a4933c971f03ac5c74fc5863e025a7e0d563190a1bf25c7c4d7171d3efe08f946c9f77136ca104fb985c249ea7d7c27125c93e8e27186d5246d3e6620891c49e8b19ec93b45b58b6a184c78bc4b127e93c5615482749dc35f2405f462387b2188a75cc4c70daa45e26fec54927a900a66fe8029040a07fcabb81f91d723e7c7ee989b1f913ae67d68eb91d3645948d34eb9a88e47242ab8fa29d3f157c2c38eb9232d37f6014820503fe55dc0fc8fe31bfa3eb474f8e9523b23f3a74fc1cb3096472474f4e118fc618226fecfe3005208140ff957703f237f41b38ee11c2247240c2803b1bdd38460e58e109dc33e6c70783232b5d3a4624592929bfb3f8c014820503fe55dc6fe8e911f36472474a4e919bfa3f8c0148ee1040a07e48e481853076061c0048def0a2e066c748853b835a14ea6fec0292aee37f40168f151e2e075c7074f1783963c560ff8f9b1c2307447094dfd805207fcabb8dfd0abe3c540e595771bfa157c0df8f969bfb00a40ff95771c2237f478a81cb1dc355dc7d64e118342384401481ff2aee465c7708f159f3606e47d84ee183963eb2708c53d0eca3fe43b44dfd834214ec014820503fe55dc0fc8dfd1c2207347478f15006e4e5a708c1f91f363a5478b803b272d37f60fc8e0f1bde37f402093968a77157c1b3802d0a7a5f643f885d71dc100a6c4b8fbf0a7a55dc7cc85d103f247fc7a281d10396074c7088fc31f723f0401491df0a763eba7a2cfc5030a061c00680450a363eec7a2453b90023d14020853ab12f55dc7cc92a3809207e4951453b8f5614ea7ddc28104ee3eea29dc02d06ce0cf421380f10036481a014c1f92aee3e642e88fc323be01047dc94c51f8a14ec01487af100a3eba8ecc54b288d3ebe0d081b903a63ebc7e0855f06ce18c42c34029805207e4abb8f990ba23f0c8ef8041298a3f1429d91d906ce074c7e0585b83a207e4c0dc03b030956be0eb826280a3157c028985aaaef080c7e351ff83f232142aa944723fe072c7e151ff8396477a7fcc7ab0fca0cec2eb85869fdb10ac7f74fdf8c9247fa70dc55f30b5289e7ef8a27312a07e47f6950f1c3608147084fed944e62540fc85511c3a00ecad74a27944e3f7e7e382011f593ef623786c29e9b1b0c34e8276944f289c7ef989503f26282513cfbd2aee6254c4b9899144e1554c0d4a27840a3d347f88fed144e3fe27decfbd312a07e40e5832304c562860e59562aaef55dc2aa989503f2072c0c3589f8dee59142fc589d8136027c516589b8396469ac4cc551303555dec4a81f9312e5d7427180d12aee17dc3258ff4b12f07e402281cb03093f7e7ef82051f793a4ec4b8e9303f63a3ac4bc20703fa3e62c4acfd131273a947e981fd1f8d289e215809b013e289a7e8c1f901553f0e7e1820b040a3ee27e1cfc303fa3f428efce951d4207fc74951998a7e46648ef57138166047c04d824d01b21cd439b9769244a5c4aa5fc7a52585454617594be88a31344091809b2a0213fa227c451089e45421e0c757109e))))) (q (q (q (ReplayFast.packedGroup 6 0x227c22288eb090e0cc4271843d2526199c07492f312ce25e44b9933326c5259e14f90fb12ce24343bf879d2585259e14f90fb225a243244fc4450fb62394198889f12ce205c26887e9244a4a2c074896f12ea121c9294975902e1fcc3d296ad12c925be26888170fd2489494580e924aa23bc0918331090e110433392c72baa25724b3c48110e221f4243977d0fd21fac92a87f512ce2204a72886a92cf120419880110046007c00c84e32526199c4adcb7910bd227e22288e511d60044011801f0032132c43f887d07e2095c27f87f30f4a217c170831290ff132c09188170fd2489409c88170fe61e94961809d121111163ed88e5026223ac44f896f10fe048c222896707e6567c04e895a913f04c447588e50fb625ec44f897492f721fc0918011003e29e44bd895b26ee1b346ba489f90fe048c4be81612c06227a4bec87f0022007c4ad87b7814e4b3a222c4450f6e25ba488c4dd17421d2c420927c8f6f0a7cc6690fb14f225f44ba825709431b4c17285ff09411116243887f02461edc4bd86cd12b64a9c1f284452fb91ede198887f09a2138c21e929301d2199c94587450f0244b4488436b87e23dfc3f587b70fd21ef4265847f06a20e6c19c836b27d50f1636684e907360f129b1c4a92c06229a820c0f92cd9252e8208f0b0402421a3edc8e5026223ac9b1894b0fb621729bbc95b12f65a3c44f47dd89a60e6c3ee5367910221fc198852d0a3a21c434394e08fb74d9c008801f014e23a49bb98cd09b60e6c09184e9013a57543a087470fb61efc4b4833930e54dde14f90faa6cf4d9c9bb92f312c14dde26d81232baa50843a0874724d21efcae69873114e564424298cd02c24d329b3c011003e048c4ad897d09b65084369889f1aeb05846ad494ba6c623ac434812309d2004400f894b014e0e6c26d95d5013a50843a088930fb64ccc4a747db8d9a35d43ed536391ce2394478885d2b764d8a9aac0b31e794d0e83b909903fe43aa93ac1232ba9494e271843ca2175634a6395b4919b1bac92a88cca1f713cc27086d5266645e27f2d0e706363fd2737c8eb0a52149431285ff0c32105c885494daa8e4fda0a3c7e72c7504c614c813111d6051c4a68e6f112203e4c26893d07e613ac75cd78526b139be49e83f305da4efa4a6c1310532240a49dc01f0032057c07c80bd02b51d4e93a942c8e570cc40088023003e006444c8b97114113ae275887709ba135cc6844eb899e52fa254c12502462152226c4c50df5051e09888eb0532004400f8147112203e40b08867309a048c3698d5b1271051e2778903053e13a4198813d024a02cc0a38757089a250c5cb84e110ce45e449d86c5083a135c254839b1271113648180b3028e1d4c3e4874f024a1b3449c839b07d21364226444f816639ba098c94d089e13ac277872b02620b8c184829f11d6007c00c891309c245e405d86d531ad253622784eb0e5604c4092829f11d613a407a8eb907363f948959377129a1d3a7f2d21d11013ae64ae80f509de049414f84e122f24ddc36a8960929b13bc27091790d8a1b54af398d48f2b1a7cb61444f8e5604c44758795024a0b8c0088023003e006442f84dd089e5c1cade444f8d9a04942748917089e0e6c48447958e56496c09844eb8e5604c4275890d243a21da395c4eb11d61e5439598d9129a25cc48694f110ed3a6e33b9258929b636407c80110046007c00c816124722534441887d1102217c2299181272a574c435886909660f84425839b06a205543e49366929b63640b09239129a3a6c0918011003e356c92f89089ab713a41cd84db2baa027405387411ab61f6a74dc3310022007c4bc84532a8225840539591013a3a6a4a6c6d30d9a25fa3cac2e505c2636448b472b8c4a13ac47585290a4a636430c872b12e624349ac884f0f4a4d0414d88b68e5763640b092390022008c00f80190e56245c489885f09ba4f7c484472b82c248e414f98d906121e544bf88830d9a048c26e894d01d22e8475c872a929b48e44bf83312b1a25344b54eb9a44a1d2c3ce8841062218ac376479582c20a7cc6c83090bfe1cae1808fe4826313ac184829f11d6004419a84210046007c2928019113613bcaf082e10e5622743ca84e1026245e475c86d521f6229a3cac4eb0f2a215287dc3030bfe43ea3cac019003e004401188a11136578417087951132048c4a6c4d529951e5619895b510aa199c09184dd0f291cae01180110032007caf0833108a62254449885509b6027409181390e8a1d1c3c087bf30e60ce444c958d2b6a03a4333912c89d723ac275934306621cac4518b97113244a43f3926906120a7c0088023003e0064bd59459114d1cae47584eb26861cacb9d95bd01e6494c8c987e729051cae17188eb09d64d0c9aa944907e22534265872aae770b8c93898d4a687133cb9d93430022008c00f80192faa229c3f3926928b34d64af05343ab7a03cc0088023003e00649a195e105c249bcbea534385c64862275d8d909d54a9e1f293430fce51d2275c8eb254e133c36684f5092e03e4afd97d50fce1fa4934922524aa13ac37593590cce636ca2c896ab1b70cc4220975111054a9e953897f12264d6442692912907520ca5fc4d10996633aa41c8eb07e613fa953c49709ea03e4afd869306622e5c953891712161b4c172948322514a9ea5f92a731a9) (ReplayFast.packedGroup 6 0x4d54447460189ee105c00c801f017623ac1f9923d076202cc44e8e6f114d0ec61f98f3c865b23d4296802310ee1114095832d05ee226c36d82cf29fd0cb647288f5114223ac1f984f706620044294801f0a4a1f7c5cb97f9014e0cb420b8619076213fc3f3860112b22424174953e8c030fcc42e809d202e3c021d8c011003e029c1f9896112f2220c04e90071e010cb647a88a111f623d43ef8331172e5fe447583f309fe1f9c934832d11ba1a6c174870e865b23d43ef8331172e5fe447583f309fe1fcc3d287e90f7a1f9c93486250c06180445988dd05d2499cb6a84a30d9e23a41968851076122ce47a8011003e029c47583f309ee008c00c88b31212217c04e8f031f163c1a459c8eb11ea0cc45cb97f907e613fc3f987a505d25b5447488f50022007c0538331172e23ac1f984f71176168c2d284131166589445a48bb9e0e027442e47df91ea21dc44d43b18fbe14dc29a83b0916f25fc7378976914361c4222487f92b239bc4b044f981f2007c00c84f890ef23ac0988877099e0fcc27f87e724d221fa44fc493072521fec38812b09ea125c07c95fb0d2603e400f8019017a057416f937f11f521de267891f08a21fa491287bd24aa218c438c331013a61ccaea8133094e03a43758667085646c44904857814e02740af8ea48f5b02cc44444f9817a56fa228c3f306625f547bf8931172e2482222c13111c10f160959508827f134408f83f30166556cbba813e875b03a4c344131826223d442e8445078a23ac1d687ad07e213dc098841709a2120427d87e9244a21dc09184512b6657544ae971b12a9114627b84e5091613440918331026e03a422088570cce1a645ba84f9129d111647583c50f5a0fc422283ad09ee114404b84171fc911464758445075a0f143d684d109020fc427d87e724d221c427b813108a22354169887f2cd610644a8857b21c521fe1d683c509ee04c420b8877892a0cc4199838d071e01ccb3744a989e612a2438c6d327751eb61d688f2878b23c41d68445026214b428e83c51dd263343d68876878b111409888eb10fe3ba4c66887112d2048c26e8ee912d205946cd83c512a921fe222887f1dd2226e294852d0a4a147447b487f884e14b4098851d088a3ba434388198cde206243bc687103305947ff4739aa960caa254d80f31950eb640c88f1075a23ac39c84a9112a0bb448444a987e6120425484d109f61f9c9b98894895312a42408cf110a91ce639c954b08891ce649d8444875b206447583ad024a1ce4240976e8e733eec43b43ad8e720eb424a8011003e029c40c8445026214b428e887f10ee226c04e84f5116e12cc45095b30d0e25c44b1866f1d4521fe1d684950022007c475839b088a04c4274802300321204b1d87e9244a49d442a84f510fe22dc259811d2bce21bc44f95b2916f4104440c2fb116121fe36986cd1106603c440473991d62064222815f0952215444d8481312e58ea1d6c819088a23ac00f8019082621fc0af84a901760eb442a8893113602741f484832fba1ce4451889f11310eb6008801f014e0e6c19883e901665da473b8f370fce0eb404e8869104e21da43fc819082623ac00f8019116e21fc2138819082622ec42a8893013a61aa45dc445003e006407c80bd2a96056a43fc819082621fc475801f003222de09e80bb07d23c6a43fc8eb1032104c45b84450262227c43f48b78022007c053896310e20f949a7489f903223ac198848b09c610f407488a107d2227a450c445026213d407c980f2cd9227e254885511360274a46487f90fe56cc245889f1126228c44d83e909065f7442a489f89564f4c820487f99fe258c438896907ca5f7240cc44511d6004400f81651dd25714a7180a7103221fc438896902461b346ad487f888a0594c0f83e12b8a3ba424884ef026223ac44f887f29da410244fc8eb0262007c00c813d0176113c9b3886890ff2154449949f1145206622295c512aa21ac3c189088fbb004400f851d01520624a6496b48fb717b432847ad92ca19bc4bb4445888a1f6c472813111d61eb424a87dd1032048c40b84d10fd21fcc91287a5026e4b0c074885710fe242a42bc331087a1104271866716ea244a40cc4810022008c00f801910be0b84897885707e649b4b6a47dd892a0cc400880230666007c00c87dd10ee217c2088a79319a1a641c6888110de15dc26a88b68fbb048c44f881909ae125414f83310022008c199801f0032104453c838d0aee1f7496b84b130865b0c34988b712ba508445048b788fa1b3433788cc903322dc53c8411319a242cc218818916f048c44fc90d05c244bc45b825106161e74912896e9033487444c47dd82464bcc897881909d225cc53c98cd12fe30043ee896a90332064268874d264222ea40cd88511051eb622287db11ca04c4475889f12ce1eb409194fa8f5b21dc43e85290a3a21ac4ad87ad110217c433792ae8f5b0fd412b829f21f6220c172953f0bfe20643d6863710ae15dcad5495b88fa109c14f80110a5a008c00f851d0032199c34390fb11060b94a9f882312b5259e44f88e5026223ac4b3887110ee0cc4ada887d0a5a14743448257053e43ec250888292cf2394091896712ca095c4aa84db013a5c5c170890a92cf227c09888eb0022007c4b398cd12da0fd420b8957014e0274781496fabaa255a4b3c7db11ca)) (q (ReplayFast.packedGroup 6 0x2372011c0650d520f04b3a802310ba04c409e88eb003e006405d810512e202cc3388f40820b047c40b87e709025dbc9f6930712b9008e29683c10a3a01943548023319a1a1a011c85d078204c44758023088a04144bb891312ba03d49f1444580ca23ac098885d004611143378019027a007c05d816501663c72222c3312b6a242c082896501ea4f8c4aa4023866256d4098885d023e0f042228065002214b4011816508a625a4485914f12d61b8417c96270966113c07882771e9e4bd47ec82cb052a5f1c7d5445390ba23ac0328131078213a420e847d08a60d4422b89130d3203d43ec87cd2655115e40c806488a711f408f8b89129d0f0622280650782114c22b88e5117e0b3c36d86a90a5a14742f68b2f3115115e22b8131027a0194475801f003202ec30186191f76255a30cc09b023e120426883f32acd180e43581f90022007c05480b3013e39ea22bc131027a11141e0845311d6007c00c80bb08ae3ba443344578a02248c539809b016639ea229c3c1088a04c4475845308ae13e41f085012e2629ca280c4e130b113e624898be88af29e4435886907c60d441de811d0022008c00f80192c2203d442f445391e204c4229806488ab118c92443c1826223ac1e08455121e21841fa845712111156222813108aa0f0447883bd023a0b9c89591930f3613e4b82887c89f304c490e83c1878204c44758867127e240c07a93e3127111561e0813100ca2394229d6d111b90f06098806511d6114c240845507e614043f391930f860f0222ac445309223ea06cc09b01b1114e77488f087830fcc9f388f2828f2374a4b88fa8263222427a80650d5203e40988147092259b20a3c3c111e104c64448147111203e41e084f500ca1aa409885290a5a1474492849102c257ec3498453244626e44318931319a137449086870faa1c3423e866f01d24c2ca0093310966055448f8c5f075e3c3a229c06501f213d424895fb0d5214b429286a688a3230c584444f8a5a008c13b95b90db60b3c16243c1911211141e0814709ea019435480f9091659b21e2c4e328c50f060a38065090223ac1e0896b12c258ec3f485892656220a1e0c0650d2a0044011801f00320f04910886e8783162c4774163b112546a0a3c2fd02564f1c239815d003e006405e410582ca538a032c065111223d40a388eb020a0f041e2844f128e1a7cb8597c102c6632416f85fd08a603cc4338fbf1269113e1e283c1028e23d4475923d1106047c228844f08a6258422a895106a25842227c3c5078223d491e844f08a303d448b444f878223d491e83c5110623ac4bc93e312c10f161e083c508a2113c2968023063e0c9413b92f4889f004400f80a70032019405d88eb11d2113c42e445587c205949ca4451828e0f1426f8454878b0f140a388f5091e141c1f0845108ab23ac08280b30032019400f80bb028e23d4198845508a624d4ac98f3888a3041447a814711d6114443344558e0e23ac2948525127e18642ff8f3e88a30cc4ac680e9172e250c08f84dd026e1d04bc58902878b60340a343c191ea04c4082829912350ef62778335084213849fe4105820a23721b5c3f50781058e47a85290a4a1a7c30e97c08287047c0a1410591ea149400c819f020a23ec0b1885c8577135474d4163866214a429685250a3a44ec3ab884f2ba623dc5cb8f4711dd041609888e111d6041447c885d09ba508447441058db60cd40a384ef0842138426388f52b9e48e434f970b27ee2534c6482bb055a190432294fd020a0a6c3ee406580ca23c40b0816311ea0dac09884f931b224ca1b5d239026223ac27c893111fe218cae984dd108e48943de925510e2247a0b1c36b078a004400f8163014e04c41de891f259e218a1e2c1311236058427c43bd803e006405e83c486d701940988925256e24f2196c4d927bd051e03288f081b74ec446e40d788fe4fec3e1814680cb23d409888eb065a01943d680db0bfa035c388888e81af17f447583f301ae1a7c9e282df283e2254451950327de5f5206bc5fd11d60fcc38888951146229c36380d681b714a429685250a3a23dc06d836b111e0ec4453436b86d623ec1d8c69f2f810dae1f989330d3e4f943f3845081b71eb4363888924ca237206bc4cd07360ef422a87090fce112427d406586d6006400f80bb09ee23ac19883330762104c24985a3072601943d686e707e6036c44a872b099a11e442a84fb013a1fcc39f80d681b70cc45cb86e707e61c8c7bf86030fce1fcc43597750e7e17f406b80db013609143ed88ca8e47633c99489548c074ca41f98f7f0fce1fccbba873f0bfa2e1c06d809f048a1f6c42c43b186620fcca3d83b101663cdc1988b9711de23a4300c33911cd0ec637383310022007c44a872b11260ce40538ef910a90dae47583f309ee0cc419984170c02180c37383b10166225444e88910e56253412b836b1efe229c44987ed0bfe124c1c6881b28ad0ec627b84170032007c05d83b111d5180e27b84170032007c05d88eb07e604c4294851d0be2180c3ef869f0dc21eb479d8851113a2564266872290a30fcc42893bf0e220b7cb534851912a174c45147df8a3a14a42f884f7082e006400f80bb11d60fcc43f88b722123cf4059889c8c07147429485f1123e24c444789290166174c79d460189ee105c00c801f017623ac1f981310c02) (q (ReplayFast.packedGroup 6 0xdc210842500fe5c6222fc45d08bd21762b090bd2ea6182242bd0971da2081483148499092081c10581fd2021212640c8eb103f63b2240cc1ff04123a9a38ad1b330c24a4a30dc54d2f31180628b85190c3516ae1fd90dc8a5310142048cf48643417c88981ad1cd9006600c801f01710ae6c1f85ab029e0c840b3840f04d60a6c40c8307029e0c84c1f84f1079a059c281846909220f24239852905fe103c135826908164bbcb0b86010d4a1a8c38a808705720204156801700322124120810d22725d343458f52909308a40c085cf25bd20660a785ab25de0c8418397c105fd1db623d92e28e3310042048cf28b571db40a7983f09e20c840b385ab0922141c25784b10e321c6c1ea983c8e3311bc38c83d687a313c423383d1098d1fb604480b88f6f0fec730476d829e0c84183475199760ce466d4709a9b2331a355c015003602e2300d1630792141a2d5c4bd08d212b4190814f02ce124438d92ef0a0d14b65d385aa8a530af417f452580d210141fd84071a2914762708ba883cf16ec828876d03cd0af615e95a0868f57d476a414d9d2640aa0a3c12b2875036e1a3941930cd019630a93f68023147400888f901b623d40a688f109020f8426784fb0fd61fd4b9188dc8023051c032802311d2004419a8333003e2174053809d0a4a23ec309935f07be053c75245258046019428e88e9081a239c0a688f101b623d429288e5028e0f84be788e1078a4e3c4774525828e23a4008801f10ae21720a3c0db11ea0534478802300ca0cd4199801f0032222405c83df0c26051a06dc0db0532239206dc02300ca036cbe588fb0a3a103447388e906622e5c4778339029a23c45bb8fef0fce49a4292888911ba008c198833506661a6c17490f10e1e053c5c540db80ca008c19a8333003e006406d88fb0c260f7cc6c80b881b723e40a688f10046019428e88e9081a239c23f83e12ab21f9c29488e50a5a036c444452d80ca053447880230a3a1034473847f07c223a4aac87e724d21fb2294c14d11e20194011851d081a239c23f83e111d22124aac452580460cd4199801f003204f48a880b91715147628e814d0f6e23c228ec06510d623ec0a688f10d5623940118333066a0f5c2fe83d9016214a429685250a3a1d4447b88e9099a180447a84810d2a13ec3f392692f2e5734384888911c2129c1e2885d11de03aca3f460180ca14b428e85290a4a1d4447b88e906622e5ca3d88ef0c0243fa3a8c06510d623ec0a688f10d5623940118333066a0f5c2fe881911ea51ec473875110931f9c93495d311b920662678481297a4ea2355c14d11e21aac3dbc3ff11d11aae7fa815f10310536032814d11d2008c207939109be23bca3d88e706720cc4275c3fb21fd05360118065081e13e40a644a98922141a0a6c02300ca5bec47d88f50d2a0ccc19a840f07ae17f428e88f92752211c42485890fea0534477866f08fa1aac474857702025194473414d80465adc03241018cde5b3a032c8e900ca22ec45587b709d60cc434f98c9029a239c25488ef020256320a6c02306620cd400f915b2d420534b3344a991e6019447c85d30a3a14a42f883312851019645584eb09c21edc42e84a902c22394032888891571edc275958b115622ee47a88f311f2174c28e85290be213ac0118011003e149442e88bb0816029c47385ab013a15ec78248ab91e623e42e9851d0a5217c427580230662004400f9541272a23bc205885d014e239c04e83391df51ede27588e90032007c43e80b9002205843db885c8fdb4adc46e935911c1036612780d889d723ac47984eb04aa0a5445544eb91e223cc204890b11ea1fb4058885d09d6243c46247ed91e223ac479887d11d2500c3f387ed2326206c48488ff11f1242e47588f111e61024be687e70fe61fb48c9873f10362174486890911f2242c47f490f813a23a2486c87d121702c489e88e892136124c0788e111124fa446e48ff80460cd419983df0bfa4de447448eb91e623c4472885d11ab134498948cb8fe61e94b5648bfada6494245dc8f300460ccc19a83d70a3a2ea4474885d0022007c0538401013a3bfa45bc367067922d603f83cf311922ce322950689cf0bac27348a7950a2daa451c02d2fb1218603f97f68fab13544304035806a1f52450c2192ac912a6c2484a8913b0bec8ec489b806a623a44ac4853051224e29e982090a30814428433f8a860cfa448c1ff2499223ebde95fc91071a7cc5d46b78cb61ada286c4e10a19206619a881890ff1b9c9a5487dab62008a43bc03b317121c6113959c90df023cb57486ba092008a434d1c70a4247aa433c0232631001e197800690c70774afb486188fa4c2a42fc48b2865216620095f890ab03d496d48518b7245aa427c47d2eed2066bc180228fbf1384a7e47dd89be5a6219fc035067d1d4e08a81de8ddb13443a944a389b61bb425284a32e3e5752376c4db013a0edc9e687bf094e20f437647db823e5c0a3ecc0f531351f562a1950d02f91eb6aa583008e57010cac0952d28611c8e29f911c8d0f0ac407282788c5308241058e8e8c3309f414090428c073e547ac4445aba21112274c6711a25115e7f983af1fd5114e29f8e2a889f1254038811a888b056409481ee87833ff47fa86291ff504c628d9136820b0ebc87040bba60e3182011c13110ba008c4728065a43a) (ReplayFast.packedGroup 6 0x9d436a82d724fd23fe36286e10daa1b7405d813f06660b5c47f827524fe30ec9838c3c91ff1b5437082d7126204fc199812309ba02ec36e84b1266223fc0ac80e9026e1d2c42092f9159a496c61e48ffa02a2492199c6e101760ccc5e643df891224e2199c3330962603449f4333827e0a6447f86e117b1006619980230032184c1ef493f8dc22f5249cc7890d061b0a498c931127124f6b8e8b7892772dcc4eb4931927a24ec09f925b126227aca6c89e692630a64498493d898a24c4440893b027e264ca6c8299132d24ee49e893092731b844e34933864a436a498c0bb139123fe33886c5246522b64f2827113f104fe36a89d9098a04fc4408938827f1b5409f80bb17da1b54258980d182d04fe36a813f15291e262a48547252504fe09f88ad11fe608c36a86e10f121d0491291930fd25eb42258481285a32b41768c6e8f13608c36e86d50dc21b14258878891ff1b7436a86e10d8a12c416f88ff05321e2608f9407267a03a40ac8d3519361e2463148ff823e1d048c99353179122b636a80bb0d8a1b8463e8c3f0e270bb447f92c0827f1c4c14c87170e261314458894d0dba1b5437086c5096222b4268813f155231bc08f848125fe318ca0a8158827f1b8436a8bdb0dc22534389813f0dba09d4c5748ad99462bec69f878918d504fe36a8c170e2e131445886d5126604fc0758c0e827f1b8436a84d10bfa04fc49f88ad280e2bd2456c6d509a21b842fe813f127e24ec4a09579115a325430989309283501c579493f92761d1491287d10fd213ec204893f2c3e35143098d26927f348c3098d329277120423c8d34827f13441f9813f157a2c140918481270a04da389c94d0e261c5c2fe80bb0dba1b5437084c5097a12c42798c7d19c6048c268893f159e03e40ae80b1128233ac24092ff19b6122c0ac893b08ea03a4669834f026e0fccb7083c292831b544a189410e261b7436f84bd096213cc24b84750ada470c1ea85312f524f3c66986c319b60fcc33398a2927f02ec36a86e105ae1c5c36e893e929b1c5c05d86dd0daa1b84258893d05ae4cc4567893f98fa09d461f827105da42ea49ec4b1301924ee26284bd2c5e4e7249cc0bb0daa2fb2498c4091951242e0068074904f1344413488da37e154411c40bb8daa1b8418482d7121602ec08686e10dba09d444686d509620a6c491980291f72c9c1388b30911b125c34f86dd0dbe12f427986c3020e56f43cc40bb91f61b54370830905ae02ec2138677124902ee446890b017623ec36a86e10dba1b14258810d061e05643cd879d193229043c7922524aa048c15184dd12534cec963488d921602ec47d86d50dba1b1425896190ce20c3c3ce925525ee135426e810d022e47dc44649258d1643ba446c991148205849198a3c82b3122c8fb40bb85be23ec36a86e106120b5c36e84c50d8a12c413a892502b23ee444680bb252a261455386712466572c4888aa3154203a424891f68177223436a86e106120b5c47d86dd04ea0b7c0ac8fb90d8a24a44998931126a02ec0758910817702ec62e49358ce219dc63049338daa1b74258848b126524a63708928911b223436a86e106120b5c36e827505be05647dc8bc102b21b1447d86d50dc20c2416b86dd04ea0b7c7dc893522a62f0a498c9e722a62792446c2df098a12c4244888d252e24c407c810d02ad223636a86e106120b5c36e8275124a056416f8fb911b224e4c6c888c92731a0c244869f05be4a6c49880f9234a15b4c1149358dc212c48c0892982c22a12390c0f902c2055a0acc2df098a24c40ac846581f205720acc9290dc21b7413a86d506120b5c0ac828b218d0fbe02d952e82b324a423283ef1262056416f86d50dc20c2416b86dd09621c84499c10d23ed1c8634f893282b31b8436e827505be1b5418482d7098a055c0ac84730e4204ec7ea828b1f6524c63708a8487df249447d86e10d8a24c44c38ab507de454c55b43ef8cee137437086c509621ec455c96fb25ae2acc5578ab108f60fbca79493185be131494a88fb0dc21b140b0893122a62f523d8c7b12d5924c63708bd288cb0b7c26284651262045c0ab49338e4204ec82b49318dc223ec492848b08ee1b144c38b91156924a63708bb6924b1b84b9b49238ece1554acd47998d7a52e47a981710f31248602297e0921b3eec62c48fb8dc20c2447d82ff1219247ea37879c92373f547a482811fc10a8615090c6922f1e7418848fb92161b5447d8161182d23ee47d84d10dc21b54485890d05be246c0a786dd04ea0c2416b86c517b6048c13892c11e521e4c08a8749261e3912486c6e10dba09d436a830905ae243436a891692371b545e449179f722f22489c7670879243e244869f098a12c4279856d22ed243636a86e117b5242e37086d52db524263c7879a91ff47fc3c948fb8daa276247cd0552122068c0d581a9204e4364bf18e4c91ef1094aff48f58442202a479c37f273123c647881b1035e3552478cd4d036a3692477c1ab209d23ae00581f68f33152c298442188461084a1f4773837651ca0c8c5610321181e2dd91e50c5a15743b987990c0d23a63ac876b03c5239e20f84252d11239601e957a91c314e40d3855f0b0d237632095069157158c45548a386ce228a45dc423083e151c35e868c9157108c21085452879222631f85bd0c39186e37b861a90d7)))) (q (q (ReplayFast.packedGroup 6 0x424608f8c11229e2f02199c3332b8541d6be193f4a0d711644144fa989023ea2834d44d2ef9418e06984fea0ab1344a474f9781360934b8b4eb99f2e523a698cfe116da3032630d35719b9227607c815f05f6220444e929d01fa1314351827b0e3e4034ab9483389a231844198bc098c3318469884091d71413e1698fe2a093318c9f48af4a083048cb81502b827e4fd2813c24f1189406690f8b78a02f4c4c5e25011a8da4f1a805caf715424aa457a500785d22f027f9d4050f453fae5e08c0d292e30427f4d21d17813f960b38fe29fab2d3ca4c8eac9f876124607972718193efe95b8a8c9f7b134408f94a924e61b1c6074fb98fd25eb27d9c09b02653ea67cb977c92e71b8409584f505fa4f1c4b9915891930b8446492c30896112489a879a9f2f095c96e4f95848608e4b9296489f1721bc15e4f53856a3d26159871590de131a30bd5490e2a58d4bae43d18922058407c811a8117017423384c707a2022a19fc617067d3cfe27a827704e65e34331987a9e7709dc7a94f3980825f8279bc17702e23d4a794c7fb201e2c2278ece55205e06cc8744f1b834e415a781c0a52ac13c0636d92a509660b2277fd0b9208606bc7364ef989163bb620f952b23d11a9e32d86a69da33ffc1418f509d9717a45cb92ad008e48a4a184ec39e120a047724ebf9ff63a947e388511fdd3ac636d82c89d07426474190769d5b41dcb4590989d4f1b6cbe14ea19d360f5a74ec4611f793a6e8ce944b07b12b4ea50818881af17f456980d715cd1db6269876c8f5b1eb41954e958c42517400596349d27138c36b867d0dfd3a3e4619553201d3a2e1f28a369d0707f4778485790ae3a0c74581fd1dd93a2e83a8e83841607fc7614e77883e5722078d75b1fa50086007802101e139be00a800901e1398607584d722de4caa4bfc48b1c890ed61fc8339076918a64bf86291f52081c750497f9f365d5c74a4849909225fa726c08d02a9391627192b9314a630a221c4e3088536a67b0820b1d0136968358ecb041642126cdcd9b03fa08147b64d9b9d0607fc7454d77902e30b26bad8a52525356e0fd82071d9935366a6901a9aaf16f431d91f092ff25fc6aacd55041a402a6aacea904063afa052c01b001a02926a6d06d04023b7a6a2d0b51a7f083476f4d35ab4e1d02691c00b2ad9344e759901b03fa404a67fc58d245533d62aa9446895712ac25b86fa99e7026ca284cf1848a03540648f2499b709148018209040e3c2a64dcffb064e42d264cd23d05f216b48e686a5281d325690f97cc88ab11549a648b180a602fc05e8129116131f636d822f042a1bf4ad682c923c622be00d88ae97eb148c8e84ba989022de25a3c40907fe2d1a5d0c51b03152e6607e82732ae52e46a9992f522fa09dc88f840b002a003403a94009717138c8ab4b87916212cc9984b858d3e04fc38e4b7786463f8a5bad24526b12dae14c8b3292130b849608909061d2cc609f8794965f1b84ae14afbaffa3ab2481c4010ba6240a542d27912d929de1ff8f7f01d61fa49128a7694fb1fa4a0149b98dc20b2a4bfc849203241a41008eda92fb135436386950cde29f4a3e47c1813a1d243e093b92ba91c1629e89590e0a17824bdc4d1170a44a218cc319012d25e60f9944b03e204bc26349779f86477a145cf971f420a2c7ce45a18b4244c24bad123240d25ce23493a092e30b84988496f89c65a024b6c4930d3e47e24b5c4dd26f525a6ada922f23d9259e207939492cb03ac99e8963a2da52aa4b0c3251fa5051e17e814692bb014c1e7895492b7189ca6d49598a7a00c419d49578c4e4eaa4aac0890179254632186450729253e5fa82eb1511253629c81b32239250e28b8d56928301ec0d2820103cd24fe6d98d77040a08046d449338cf21992498d7990d8524a65f38925951e30245e18f4713a5248e0ba97b72add246e244847482a711d402c81528a530ffc294445788ae3a72487c4d12fe604ca481c4a5094e2e641db490198be395247fc123281120de4998fe88e27048c26e967f258d1b161948fe285430a8486d43338dba1b7c93b952682831d04225986c827f20dc26280bb110224c409f83330d8a05045b982991525050636284c511020a640a046c58d8a1c4c9838299178d20de05d8837053212c4c0684c511022be455184b1301a131444086d50dc25fb241bc13f0666496c05d84b1301a2f0a2b3c837258d0506a6c8aa68177050447f84970d3e1b5437082d7126204fc199812301761b7436f84bd096213cc492890104ea30ec481893f18720f7c2988567234a0a6cc1e810312361e44a8945678d3e159c1aa86c31866199c23f91668f236184491414191fe1b5437082d7126204fc19980bb0f2205023ccd25b17891e4605d813f066623fc24b84b10a0e0f848c093310d3e1b5437082d71262048c36e86df097a13cc16f982304ea1e444808a9b120660f408681070f320f2c4878c3718724f943c9c74126791e46258933124b62a1a0a0c6dd0dc21e443a781410f261e3c3a488351742250413a90c68283125c258850707c24cc409186c52582240449487410d3e12f425884f312062a6c0a0937301e6112c61b847517120d6461c83df2535250614092c692531b1496081232baa30d23c8c12309ba1b14912879124aa24a48a6493f88f22e2249cc5d319bd249619986e10dba) (ReplayFast.packedGroup 6 0x184c5c282df0536125c27984d709ca1a3c5a2863f1c9a0ab437c82d1048a0c241b7830b0f3a489449f8091010924fe0ba8171003a0e8c49f84c69c9b56b4ab84b4582ea05c4007801d168a321e2f686f7015a53241b74b4582ea20e41688c8e907305d40b8883889cb05d40b8830901764fd434f86c30c76190c27286fd05a220e65a2884906dd139618480bb27ea1a7c36186430c7614bc0ba81710a3e183c643811f03e208f404881390e82464c89d88d883e30b7479b4081917e0c2405d93f5170a0a6c30980230c1e0b7c24b869f09e6109c41c96c316d23ec4361866724f20204122863f0c8a098c1858e95066e07c4b1a855510ee0024bcc8391285507c616f81f101220c2416b84e50482372e310900d1c99139618482d705be109c0a5814f03e20244120965709ca131c6e580c71af53a563ce858909ae03ac21941f186161e74912808581d604ca040c30905ae2da4a8886130c1e182c05d84f303e21084b32847523fa139404096350ece21dc004839106b9020604284c70252052c0fb823901024a3401b931c810b595c1d18085047107c60f88e95191d07c60f88c851e513ec601184970d3e13cc2d186bd24624c8c2118d2904e520e641c88bf092e1a7c14d8d390d86199c5c282df192d114616e8450907322fc24b869f053634e49e38b851072091424b86c30cce0b7c185879d0b125bcc5474839917e0a6c34f93c7061202ec9fa86130046125c69c86c324f220e4a888fc31f623ef411981671f7d3ef645f8309092e1a7c14d8d390d863ec42aa88772cc61d9c9e38fbd2a32059c08d4fb1917e0a6c34f93c7061202ec9fa86130046125c69c86c324f220e4a8887fb022a09447e78f9b034e3ec27e1c83906120b7464287fb022a3efe1288fc89f7b22fc24b829b1a722472794cf291e2f04547f14d39861202ec9fa8b852a22184c01185990d7a18ec321932305520adc69a8187201e2c2481790990346415a69ac23b1e7208fa694c01501ee50aa647c23b2cee08fa643c69f07624f1c30580191903221c2984c638c8e18ec78b9390866b3204647987d190d006619a8018917f22fc6318bc51e8e109c1bc8a90992f047c64b4c0b96f6302a631c25718c5325e99e814122c1302e270867f0df52e1e2918b8686f3125c34f84f301f261140b098432662102c25684b308ea05541bc8afb07a122fe64b8d29117e302c5e24d33a5364fd245fcd331a6a49445e282df117e1e6c3ce87a30f1e48949488f7f07fe4cb464448bf9a6634d445f8d3784a20a6c58b4d3588f2135c27e87e9244a03ac3f7928b195134ce23c84d730ae13f43f987a5062a5704b4a4d2d85c22f5a694cd29192d34ae3f78bc89a53135c9894c97ad9a318e184829b04d63f4c075931498bb0a6c13543ed82460b841f64c0b9e8e2a423bec271225a52043be844b089244d2601c4b302a924a6184842712512eae0758677062a25ac3ce4b9195461fbc554483994d229bc3f7c0eb10710fb63f7933c87d70fac64f83eb19020fac1f68c8e970f149c30e4b75a66212cc39040b7a85e02dc0124b518a0229ca4b8cc0b0e7f303431c88110e7e25c45a88a8d2eda02c460890072e0a1e8439d913f17ed2d46408873f12e2124454681611702488c5e98b51181d25c612b946117810b8e08f82e32e2d1cfe4088c090c7225c440b87f30e7e1e943f3919317ee2f0489d8a8d2e0a44fc16f80b102c525c65e0897117a52dc6091813896a35ab43ce925509ba4be247fc2fd02c521669a38132903f216440f9692913b022c23a48118c722f921cfc39f0b9d18e64e8863910223efa41ecc1130962f02408c8110c7220f4c2482991fd520f631c92b7151a18e4408883d1f7a304241ed23d1f862f02408c89d18120594c0f840f17ee18e495b883c807300e44088074913b23fc14c889d0c724adc8484b4baaa208ea577c5d716e122765fb889d052a2d2c31c9627052a1b8417c871d2c5a1a8c352981f17222fdc31c82cd31822bba5a5cd291a5a34acb588b4a95df29cc5d592cc913b059460446ed909a4a44a01463997a61bb431c8bf7013a057c752904f01551bb614c86ed0c72227457794f117812bbe69c8c6516e634da376c63915e2302231ccbd30c723ba485e8bf709b61bb457783ff312e13fa376cbf709b61bb41ff84ff0fce464c9f48bc08ddb23fc31ccbd30c722fdc3768165303e103c41eca8d10673eec60146ed98122fdc04e94030fce1fa48c99225292a412231ccc0b17a61bb45fb8639053220f47748833181120f6c078ee9013a048c26d8d2f2a02415231ccbf70dda18e441e8af1aa962e1a41ec29917ee20cc6968b7518b918e631c94ed1a720a6469b82952d622d4231cc1230c72625c82a4639880234bc69697e70ba65394695883d10360a5431c8b4a91ff3ba460446ed97ee1bb447f8c9715e2318c774912e98c7325c04e8d331a6a525247fcbd3151a1bb447f8ee9225523fe5fb86ed11fe4f24631512fa6ae34a2895d35718111bb66058a8d182244ac5fb809705be3ba46048bc107fa03d4376848105323032895cbd318162fdc47f8c0ea123303c8488a8ca2130024c3a50fb8816143a5d5cbab0bae34ca86cd5a7316916fe34f8b7b0b7d42f608f8123156942ee0558ef08947174c20084a2a12f495491294d096bf12bc26086fe8fb713743ed867116bd)) (q (ReplayFast.packedGroup 6 0x1f443ba87e9117e10bc27d8c5317060e9c1d4817b048e083a219ce4d1892135c5838ae501d619dc04e813312c61d1456d87d1174610442d18433022a5b7a624cded18921fbc5834c4998921fbc6f64c499e8e31ca53fc11f1652314c6248a7f2ba931f617482eb15450b8e00382e305363a1474a91290fe61e9463e92709d2b3a1453b8c009d0b0a6c9998e852d920efc075830b0f3a4894099809d17f13a169998c189a7302744b14c5798ae2f2a1f6c25107d931f6174931f16190efe1748bc285c7024c21382e301f2058499884b302aa610c20794e315f60f4414d83be94ff094453f8c7c90cf0044012401780464c6c36185990c8e1bec25e87b9002e219a63ec3fb00ce0372631c677013a2074099496392c604ca172c5a3092647ea129c6bd0df9024e63182e504a6001c69c8e850dce31f40494e85952e39367a38bca9a730b94999825384a6318e0038c1f127e2f1258ed4f11785094e0038b1d18c644a43f987a5127e094c14d8b0c98c724fc5e14b1d983244a43f987a504a60a6c58e4c5b86120ba4a5a8a82866b29cc631824d244a1e74174830a851329cc99995cf09ae316c19a80eb18c61d143c08e4d0cce34e41444e4da666138437d85d114e6026c63187470eea3a141074c5b87c22aac08f971318b6102c7264e85a42634e60bd829b14e1024e12b8309060650e474290a321b607e41158225045a084c77b903721f2024c83e4c7da666095c74282d1213231f4778809d127e34e454f4e8584ae03acb718c629c9b314c4b28c488127027404991992961382619c90e09bdb2bf47a38c6c9a570bac9384bab927e2a8a426c2eb31010b961728c1d000e21341728c1f1a562f5a172c84d000e135c5d5969517b6048c61282e52e2e02745ff4d2b85ca298a426c84d000e34aa69cc2eb01d66202695cc25127e2f22426c84d000e2eac60f8d2b16ca2a42695ca7505be298a2b8c4750ae260c2643c2e914e60c447cb879b094e4a0a631cfb314e51a3e075868e98af0b845ee484d800e213460e8c57000e213460b8c6309ae3ae2631c2e91791315e003884d000e3092426cc5718c62f14ae99467109a4a4489496cc98c7095ca3387ef1785315e60f8bab84ae2eaa5a2d2172681299eac4912894c7135c33b924728e124fe0759758923f48745e542e3800e03ac17197591a5603acbac8c6b05762f0a171cc190fde30920f8c2e91ddd001e0f88a63092262fc1f08007123e24fc08f933d0e823d1cbbd8c2f26e6315c1718c4e94c724fc48f800718425cc45ec493f800e07c449f9333152524fe0758007123e109c49f891f084e001c345830905ae07c40b094f51fc124fe5798b0512222aea48fc007123e3d1c5e3491f800e07c42188a92917f0b44a73477f86a20f8c3e1937483e303ac00381f130d22ff2347c67712d516d648f83108a5f3fc4870451f8c264572171c2e32df62f12171c09d09ae095c1714451a43a2a4a218c16117010cd6173811f1f2d07c60038c148243014c4aa40bb85a2512a042d2490bce4b7a040c2fd22b101369e382fd08e64e4a010c2fd02560b2a003c309084e1a7c45f829b01020de405d93f5000e147c29780212d860134441868f2b9e19145a2404d801e0074053817502e202ec9fa8c630c86190411e95cf0d7a07c2003c8bf06120204213837901764fd4307860b0bfa2e1416f85b500460a6c34f84f309ae4ecc04288832d86544433380070ba2153444484212cca17e4418939527220454086983d09660d3c02682330ff611441c88c97066e299c53283e923810136164949901d63dec74280d31ecd001e45f829b06120204213837901764fd404295110d3e5b0c44185b500464ecc30784f3066a091496a864504c604540869391095a12ccc1e80072f4a089410882c8800f199c5c282df09ae24fc155830b20021e74912877f0b1203ac99e8289026610c421981210a8611ecb6f835d009a001a49fc0bf01d63dec78880cb1c110cd6213808106f20c2445f80bb0d3e0214b61829f1106199c14d93f52a2216d401193b30bfa2e1416f84970c4a195c20880db066a0aac16e8451127e59dc2aa966310ee03ac6f682511ec23db44288f6a927f08f43fd84e5806e3dc4053445181d6325c5338a6530fa298a19ac081117e021432b841105360c2405d93f50d3e220c2da80232766183c27983352c6a1554b3180092f320d74c1e9596866b020445f80850cae1044441829b0612109c1bc80bb27ea544434f96c30b6a008c9d9860f0c16125c27983351cfa12b42598d2923c60b2422882432ac2544a228c0ab03e611447b887fa866b125c34f8427117e020406d829b06120de405d93f52a2216d405f8625022a04343fd80eb1ef23df47ad8f110a6e0142042c30901764fd430785b51f62125c14d8d38810322fc14d84970d3e13cc184842701762e149fa82df0bfa184c30580810a3e0074007817102ea14bc010808516d2139433386bd0d1e24fc122863f0c8a321c72686f906161e7474a92250b120cdc1d18335071a119c263811d26790cd626b80eb251652dc19a4e4d814e0902643c30904c524fe29784270a3e1a3c0ba8171001e00741848c870a5e109c28f868f02ea05c4007801d061220e4053823c89cb05d400b86c310ce18ec32184ad0df60b5c69a81f0810b109c010852f0a3e0c2405d93f50c16) (q (ReplayFast.packedGroup 6 0x20f4546437997ee2a34a428fbb18ca5bec62a430d96ca303a079c0d7061a0d041bc80f3178a44ec8c9879b05ce34dc18540f3a43a03cc1e582570e860bac08f884d062203a43ce92b5244a57546284743b0de31ca1e5c373179103ce90e80f316ca2f2a079c11f0d3e2e1409f871b238a0b7c12b95c7269203cc8c183cb177d0de6548837930de2a521bcc37909ba12262da8ae486f30dcc54a98510cce471434f84df027e1c6c5c282df07be123c18484dd31a6489492a896b0dd603a4253958d02720244977965b04ae3174793430d800e3fa418643318d3e123c5bd851c861b0d040038a8c81af0d041bc8c8101ae4ad4074830d09120dcc3a79841122a0cc2244d2b501d20dcc19888a52eb2222a198cb970d020a6c3b3833109124c6c27192bb256a0c24765810d260212ac26084c50db6613c181943911310c3695a80e906e60c34b428743112d22667f38fa104fe3f5a44bd2b501d231b468d9212861b0dcc340829b256a03a42448309154629a457e8c7d021a043c18697fb0606530455b40d786f232041a08007124a134406b88972f2a312449280d714e2225e24b83090d3e49449fb97cb05365b14305860f004623b4915932f150a1b0c15491730df9035e5fb8aa101ae2bdc174885881af225c44c93f72f962a1406b474f85d62b9a3a1c11f0e850dce5cb92b50d02122420f84f30d3e4fdcbcf86c30536040c1b9917286f30d04003837919010f9634f902b18b225b21bccb0706f20f943a7970d25f62f2a583d70906f32a3c1bc84d1092e2f745838aa91556298c54f4b0789a22f746438b0705d221645714c8789a22f749548a9697bb40ac5c2860b0c1e0b7c00c8bdc99030d046408c8709a21d3c80b4c87868232045e196cd28c132065478c6389a24c4c5484c598b323d123a7c4d1023e44ec3a792250272464c3f3906328c11bb637695d298a761dc5fb459989121a0c2cc86c29893139c1874c4787c64e6a622ca8305d22a5a5eec30f0f464a4427e847f151225b433d868319012eae54a8ae595ca4aa454f4b9184e6490a5c1d709151d2b9ea03989b244a112c7dc4a71a43a31921f2c11f09a22e1416f973886f32fdc268900b20562e1430982df07ca2b9a1a0c34126660d04003816124c6303c1bc8a7118212b76b568bc495b75ff48a24abf981e29c69548bc092cb0584931493f82c25502494d22524aa48b4aea4907866e5aaa219d4f1194510be26e925886830d040038433085e241c5cb8337178624fc5de4907978210be21782e9125110ce1a080070866241c4b28bc90912298c4b28bbc94c7500c49f98690fd20cdc0749255306a11024b2d2a905d221645ff4963927e2ffa483c9071785257e12b96ca920f4aa460b443398122f045fb94030fce49a4ae98c0e8683001c219890712be0d044b18965172e0cdc49f8c5292cb2e5c19b893f119232324b1c96312bd2426170973d1211258e1a08c1892bf257c5fb8d2f193a048cc3b495fa4a20b7c494cc0910b22fda483c433120e24a44af8963024661dc62949638866241c5ee495f8866241c49488c917b9254ea01986930ee24fc3f480e9094e0cdc92a93d90dd524fe04e92d3280524a62198c19120f241c5c282df06120b5cb6d814f1e62134418787a3022a4a4472a80cb09fd241e5e1829b2d922e1416f830b0f361e3c60b8bd50d9a4b02482c61327e9216693794028867001c2198859120a4ad427a841f0db604ac27184c707322e5c19b80e9120e027489293cb0265241e1e2985712be0b8a482d8571831240e02e83d512a921660038433120621641ff809d09b661c4244940330d21fa407492250f7a4954aea84a5094e0ecc19b84410cce1bac6124903b0e2300242cd87118311dd62b6847486870d0c22045b5813a240ca044433b0e23042217d2b501d25d621f2c3e5061d0fb620f9725237d0b8e95a868109c6107c27a812b0db60b8c37f86fb05a246f4765843a87cb0f947f9436f81da57ca1b6c04907210d0636a869f09ea107c2448681256a2e5c06086c3245e03e41b9433586821102171c6db30fd0a266018508802f11ec1f1836c800f001c49f8017178d091e539824d190d083e25992b283e30bac5494093823e048c55d4007802e001c611401781260b8c24b820f03e213bc123811f05d603ac7a38c97267a298c33387412636464c3e1942d028603cc058828914f2573c270840f0046005c34e833506de2594bb58c4486df30a44a98c4a866b138453c86db0a021bec5398a812b0624144b189068513047c99e87410f86464c7a38c512ed6259462c915f188d091e1238a7901d60a24280833502463f7454f896515390cd65588d39155d0a26075833527e22a7c4b18a9c848f091c07582e905762b8c04e8133244a1e7414d830b04a229ba123c0eb1552318c54f41f1841e001c04982e303e224a4695820e83e307c4a1c9271156e3f7455141f1851207c412383ed12510c360d08309117e0dbc56e830d014221621f6c1a1061244a43f987a52d0e0dbc45f866724950a2614d893f14b9091e49f8aa883e31b9c5c881f11755083e1718093000e083c26b943905360a241238f47165203ac12885b485132afc55583ed14e1091e7a38c30841f10cc36d829b041e37b428096130511083e14d8433152e047c23c84d701d63d1c99e916116521d143a392250cce) (ReplayFast.packedGroup 6 0x3f82244c309051a0b5c096800717ee02742448ab5267e1c4c57a4489825a035c34581611a610a36003828d09ae4caca7d94510fa2129c04e883b18024bdc2188ae2851b04b4546812d086230420bcc4e10a0225cc56f412d82f212240038179177e04b424284df25e60a34341874f17a11a0e53c84df26622ae2146c00702f24bcc5df828d0d6a2f3a146c00702f24bcc5df812d090a137c14696b70a0e4ccc55983e115622abc26d809d09065be43339445104a1a0c416428d800e05e49798bbf17ad05e63a284df2d3a12141468179177e095c3a7921d027a1d0cb028c4a8e8b05e426f8485051a48743a786b518850a360bc828d177e001c3a28bc529ba52146444745825a2efc09e830909be1214911850709de1b548bc82ff0daa5d8438f8173003a05c40ba863d0c8219143a996fd047a20e2146cc0109b605e45df828d110a32aa146c1791f765adc6034285a5861e6c3cf87870fea0a120bcc48509be05e43a7893f15150a1600382e1121244cc07493af277905e626f81792d3a2a420bcc007177e04b424284df01ae2a44b5b893f15be2b5455c8b0309b6027436a922322822dc442f87410e8a48945e28aa50cce1e1c3c087f50f3a0b84146828511a60c2c0c7817914d609143a94a91927e008c5df812d09be0c2454882ff110f221c54b4a91a6622a425dfcc0d177e095ca30848509be1d3c5de4c0d890a137c49f8bbf0e9e2a2a5eecc912b19221e4439760977f04b45df8a79178a48740968bbf14f22f725dfcbbf178a48745df8bdd927e2a425dfc12d0db6121426f841f09de5adc280885f14e6391477c809b17771b6c7788eb30dee3c2c1018f491d992eae9eb82c68d6b101c35a4b6587d24c1253fc2ed14fd15862b0860892b714d44ad49618646258240ccd550416206245bc537116d2d260d697da968b0fa4c0540218dc200824a6c02b129925661d7895892671a744994b0784526282449c02d11252be6b6c800695ef4c440034a0b8c72282a572c04325912a8e40b800681af1aa406b4a9d8c1e182c30980230a612a669fb860b0c1e5f2c011922a8e4f009c3934a899bb2375a386c4d50e192a16089927a94ff1b347d74a718d7a6072537c1a12fc926e60b9919692df1534c4f49578aba255a4b5d477000d2456a4992e9019237ba476c4df090a090c11d80832df904b6aa0812d091223b40b08a9491db04b40b080070d2a1b1c62d9260912f197c0ac484da2465bf2096c12d02c221345e5424785d2001c34a824709364982426d21d152d1f06aa482388f6303147024743953230ac7dd8c28825b04b47cc80072df61aa408684df090a13bc20f91ed02b25d34a0e86a300120d74c1e448985d6001cb9f830f112e5352096c12d178a48740b08a90825b058409684890e86137c24287b12d3a1f04a1b874f1a211ec60b0812d09121d0c8e283e1023e095c00387b105d6213418892f1112f03a43cf844b23da1fd4baf47b18d6a34223a1c4df090a1d3c571448989ba04b42da84890e863002244c4dd02c204b424446b5800e137c24286b4825b05840968257152a51845e4412d825a5cd43ce96ac825b04b426e85b517a104b626e80070b6a095c35486e102c2633426f84ef083e19c418a87b10f3a1e7c253896b0fea03a49de91ed02b259e4351865f112e012c8eb812d2be6131c012808f13720b7c9788a8a912f001c3388257000e0c543cf87f50d5a15ec5dd921d1511222e3c49668910b001cb6b96b90f3a199c912975123d91f0626f848508a31d3c60041f1a572442a003c00703e211423a7c09d0802136cb56879d0f461a0e91286828e87137408f82eb24821b1c33391ed01d2483a341c7c127a204ca0f8c93f03e11836a788c6883e31a0c0f88742873f18340f6839e8e1f54acaa4823c83e3035c3a7870f112e2f1c06b81f1243a2164570470f81ae2f1c3a78707000e122c27a80d701f259b4095841f11160c2434d82e90d06134444284e30db65d64187925f01d21e6c3d184a712de4a5c3c39269252219f438784ff09fa17f41f0844b052209bc7cb88ed0bda0b44ab882c903da14c4a5c865304ba0a72442c2e901ae4aa442c8d208e9f1d3c48a80d71109245644b874f8e9e001c245888b0d06245449280d709a2254c610492582561b8417e964b078a5d8248ac0d717f924361cd8c4691db500c5cf400781ae001c60648a584ae4a823a1c0d70e8623245e3445181ae2f1c06b8450910b1344442489781ae2be490e8c689117035c4458c1a81771b8401080bb028d222e46a8682910b221408f979d2e71221606b8a92907b1a148ab474f81ae308a3a1c0d717b11a0e06b8c14885f1a0495a84e325761b6c76586fa87971a7c2cc867b0e850d06b46960881e7062c12040dd85d22d1206bc0070682035c07983cb30a21a0433391c5081e1a0c06e924105360bac08f842f224e2432217cc5116920944b8740dd8d061c1cc2886810cce47141f084df25ae2eac14d80dd05d210bc56c8a6f00ce094497240dd89b62a745548a5d00ce4854128941101b91a0e277829b083e614434191c5081e137c96b95410d720434c1e965d00120d742b6902b14fe52146004683a38a103c01184df25ae550420f848f09de0a6c30b98512cbe19ec3418a970d3e04fc9fa96910c8a190408a87fb11091d0e34f813f2d210f2e5fb83790e0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab23cbc2810521140609687971dd214023c9c7c12c991d3617997888a0314045394745883e2132280c68f0a0248e4270811f000e1d34c378745184e30e4ad387928e9b001c36d82d10dfe1a044438741276230e4075874c8a0314043a1c491269914063478743107225c4280881c9073047c00394fb267a235461e4743823e001c3a18745186a43646134745823e001c3a2481d823e001c34188850e8b53c48938c748e87107c24884e109de001c28086db05a2207441c874311a630d46198885013a1004205874491a7047c003912717c120e608f8007187a449c662474389c21d0a40ec11f000e2f148938cc28f2f04b441c88d3053204b4ae28a7302ca18e408f881d1fc60b34a7d879691ab4ec43a0481d823e2072469c12d10720a64096883902ca04b408f95c50c721a2c075872129f63f846a58bb5059a24446574887823e221a464ccc511173eec6684887abaa4cf45fb4885800e30d47dd8c3690731a3c419c00710662fb240ec677103a4cf2419c11f000e453c5dc482f97d217fc5f147f38dc62eaa3cbcc6f29e232b23a7c00717c91cfe0038bec825b04b439f874f0f022a3a306cd410c1a32823c0cc19163a4adc5ea474f825a1cfc356474d85a24a023a2c84d1dd51d0e20f849109de0d7c2bd90e9020e222a39fcee9000e4ccc543473b800e2fa2096c12d16c51c8633b86751a950a160038bea825b04b43908bc3050a3062390c721025a4adc5474721825a1ab60038be6825b04b43568af1152e1cec3908299154d1c865788a970e76530c0b294f10e422af239dd4c30b6a2aa4a7885b515791c86a7884dd0e424fcc31c88470cee56da390d26317b11b2eae286388b6b19c42da46ad800e1ab435aca9b155a53c456846ad8602001c390811d17de2ee4af48bcc8d2f5f8c72a45b589ba4b9a096c4a7025a001c2da8a868d1f001c5f745b594ea0b7c0b0800717722fb45f78beb27e6211c347926317c904b609684a7859a10ce0b28fe2825b04b41dfc007150d04b60038a7505be04b461a8c3f1882136c33886c7077e4e8a096ca7505be001c5f08bed17de136c338812c877f24a4423412d9252211c9f940bb9b9655ca003c12d15461fcc3d283bf2e9e04b455183bf0fce464c89d8007178a23540964007800e0efc096896b01d22a8c3f39193227602ec57b8af9123e0b7c5e0935f003223645d7843e800f04b455183bf0fd61fd4003848115ee247c16f9327027e4b2c349871c877f04b455187f30f4a02ec1878c5b077e04b455187f30f4a001c05d830f0fd2162499584330176318c0964433952e0b7c00c888715190efe00380bb025a2a54b938a8285d3423c13e901a825b02ec0968b8281af122cb2f40bb8176035c1748aa30fe61e9400384d10e9a4c945db42e995461fcc3d2960f000e2a8c3f587f50902511433384d10d2a2bdc1748b5d276e2344989900717921ad45e2437985a217b48ab42f5886631aa142d4f117a9035e05d812d077e001c34a9261094e0c3c3ce92252baa04b45fc40bb850a02ec06b82f5024661dc4648bbc85eb2a8c3f4858909a2001c17a8011176e237c57b932b05be2f4cbb093131a590bd60038bb72e4e2f6a06bc0bb050a315c57b40bb850a0de417a85b5061204b447f8aa30fd61fd43f48589000e120406b80bb265625c205dc6e1025603e427a841f0916138c04584c708ea02ec34986a30d5e447c9d745b597022a8c3f987a50b6a2b7217ac2fd05ea40449af82d10c264f1c0a38adb2bb50bd65c0829f15461fac3fa87e924aa001c2688481027a16d446d8bc911ae4bdc57b92cb0ce21b2c36482f50d2e1ab437487970a6a1fe22dacaa30fd61fd4003848116f2199c5b6848b021a110419b972712c50de614285b515461fcc3d28379062916d60038aa30fe61e9418a85b50fd61fd4240969f05a217b45e5869916f248843338b8b182116d655187eb0fea001c2408bcb2e4630922d6cfad04fe3f6a228c7890b590a16228812d178616d40038699025a4edc5ea8c090916138c14245b5825a305c5ea874f258511460968bc3025a1d0cb6683150f421cec3cf87f5000e0c2434c845111fe02c4609913f17f1114609680071a7a4afc6818495025a34f406b8007276e1cfc2da8d4309c611422dac4dd0b6a30023a1c781025a2f0c07c830f05be4e4c0588007025a20bc34c8c19025a001c9db8c09124a305c26e86710e8a1d0c4124745800e19c409693b71812122c965844709062fc403994910e8a30143e296a517f120beb6483148f0304b45e1812d000e1a6460c874f182e24949db8c088e9f1e7409680070ce21d1626e874392522fe235ac2d10bda2e2a26bc4d709b62fda341c40f09f10f469cc935107a11226168982f2e5e44e21bcc257183d0c360988564851b382c7c280d11d0d05e641786ae825b04b406b817915f225c4248828d09c2141c5fb840f10650a36096817915f20c3409680d702f22be44b8813d06f1091e601933082f3001c09680d702f21cfcb5696a3265505e6003812d01ae05e434a92f3276e25c41469333156a14041238aa0851b05e409680070d2a4edc55f4179800e0a340bc848908fa19d4a289579013a4ccc558448989120a320bcc28d000e1224a28809b013a29cc0bc8c00891304b49998a8c851b001c09680d706121a2c14682d7091203ac33a8f81021a) (ReplayFast.packedGroup 6 0x1ec862876f235625648708ff11a0a471203ed07721d607e4048807b048243148d9877121c21ccc1d798b2805f00bc219826a80ef269c0338a16805f07e4464829f034201dc10b822f045241dc778902f00f600bc30f84e109be591c0398e5500fa55ec2a780090a3a43b44a0819f20ad01f687096a102fa22243ac90ed0ed616ec0f4402fa0ee0684464829f1ba2374c41f807d1caa00bc87094312d8e0024aa080c309be3cc415c8087058e1b6c2e0402f805e01ec0be87590ebe1dac39981e90186028c2dd8f31075243b41e790e680fb41dc03d81a103b643a429c88e91a2d01de464829f037e144c0e5872f1caa41dc87581a103f240bc12084530eb21dac862807700fa029c798800900865a84a92461f91925a7449c89730c3e2752289c1bf06be43ac0d081f9042208548178ef130721d7c3b087af0fca256487085131caa234c1af88c92d3a24e44b9861f12c9144e1af81db03820dfc874905721ce18bc47041bfa1d6232414f883f037e144c26f8897048221749ff8a2b143a382451f489789be06fc81781a103f20854778802f30721d7c3b087330f5e1cb444b8e5511a7034487385031fc5225e0ed939921d243841d7895906c6028c4ad90e700f243b44ae8f308a2743ac0df883f11920a7c289885d13a906fe11391b31de243840df83af142d21763978e5520ee43ac12d81a103f240bc120845311a61d643af90ed0ed61ebc862807700fa029c7988043079e438444990e68e5f43ac83b85b9034207e40ed81cd038243a4120905718be157c8e98f308a2706840fc88c9042207ac10a902f1de200bcc1c87590ebe1d8c3999331092239f428385131caa030c79892ef2dfe43b482890568a27042cb3391ef1e624e6403c872f21c1078e87383a721c100163b1876b293a078c0f28f31000a144c2dd819321da3a2482b472f875e028a292d0570b6e21720dfc1cd039e29aa034cc5b284900ae0d081d7039607640df8e55205e43a482b804f005625343af872f00d214941af8896956723bc82b481da1ce3bc41d583a910392abe7148f3095531a6cb064571879e45f2238c47108de15c482b4aa7819a0324553495f92be337c12a8b3a954f439c72a807308352a964e68aa3939e0f8c4e54aa188222a3e3e090e69193232454789d295375d8c50a4a919392271c17089c4951f05847f14a8d939229d6aec89c694d7600487449bf84ae27224dec48d21f5187e30f90ed12d736bc4ed424781f2091a469c1f904d6089c11781a1205e43ac22986270eb243a43b1876b2f36234a1fccc4d19f20fe46854965834207640eb81cb037e43a472a902f20ae14e4715951f11c1221e20b90e7110e34541f48d24910f105c8738401110d258e9508a3a927f0fa49b9925c8f83034c06680d50f8124e649c89828d2f06ac0d181a921d21a5c8174939817e3cc4494c0b3139d247e4c6898b06722642488c2ed10712426518833914452406b19809691b7170cb2b80af815e07da46bc0b3141123564de8a290156027c77848c9919210cc4e947438e86338a469d81320ad232617f88a721b5225e20d90e6910f105c68583f521cd22162fb85d521d5213656c833915e920fe8c7841521cd20ce5038a13141e282c50285d30672207687596c721c11f6e26c978e8f833cc44808ef08bab17544df8a2b0bb229422eac5d514e6175c51745d58baa50d224cc4991a762bbc68c478194965b74514474392723302375c6310a6a386a24cc499175a174c5ce46ad800e02745614207840e3e7a306c1f904d112662ea85d91a290ee60d4900883e3137c2429538825b126414c87430d5a12640f883b9025a026c3a4860d2ca21a543758c2d2b4e4d74ad488230e82112c09982810d5d1d2604d873783f20b3c85d46ad8e6e07c460b812d03e20ee4356874383e22a3c24c81f10f011cde14c84988e43122c389d2b91ae91ab63ed8c1489331ab40f8c12d093207c226ec5d71e1512660b2849883e30ee409684dd023e20cc0f8986f09ae026c09c874127621cdc390809b03f202ac3894737ab9e103c44247218dd62f120f8c83303e207e404d80ab0e761c4e12798a883e307c43418713023e001ca7d88c88e27001c5fb85019f76332a0f8c1f903e202ac04d8ef10a020b52375c11f27621d343a0849b2e0513761dc812d03f2001c26e86eb0e2648e40b08ac7013603ac09987470f7e206c3908acb049e02ac5618edf0bae0ed4aeb826d15825c845624721800e29e45608d3915851c4e0fc82dd03f202ac04d8ef08dd7001c4b28a8689bb04b41dc86eb09ba1d0c0038161159a33cc56346eb89ba07e400382dd202a1a2c7f0800702c22b3456795cb158d1376aa081f902c2026c26e90bb000e2b0c0fc84911c8a026c16a80ab0a022b2c2dac5d71e161bdcc2844dd800e2b3426f82dd159e137436385b50ce21c4c37582df155a20fc3a48133027203a408e881d02b247b432e82c48a03121436d80c1083e13842778a792d6e2eec4b443b9825a30643478299077112660fc809b2aad0ee677495c50d1618e40b280eb0e4207e404d8f4f1e063a8a06cc11f0166036439a87372ed2489424c970285eb1b1484c412d8f820a645b187c10a0204b41dc9651109a1834b2896530b6a0bd2426c2d310710ee63e0812d0a02306416683b9107358cc86d481d8916225c94b47c18a02)) (q (ReplayFast.packedGroup 6 0x4f721c4c539035e1d843f280c921863cc41d590ec810f40bc29c8e55213206bc20d863d21da04848709801218620043ad817d019207e475692fd1e6100d681790990a8a191c01a81f9010d00d657290e10a8613dc323841b06be0f840d785d1012238ac44d80350eb2132c7bf876b0fd203243de8f31076e0eac1ce90ed23ca526483b433d834200dc6e88dd3240a41dc19e90e90356415c02a810900ea0e24b38433d8b720e2c2ed841b082657b402a86250c820eec798905721da2244c5e8560821743ac84c84f70152439c3198037240a41dc9a185b902160d7c19e90e90cae14d42c18b470376415a19ed0e721d622f40ea90e1074e2c4a085c4f70152439c2948657021607542028b428153426401b90eb1a0a438429e920520ee4d0c19e835f071602a48748f310c62224474f876f20ae200c2c3855b0ee50cf601b920520ee4264875841b08260eec19e8f310a4a224487486510ede184439487731565149631281d50bb6190402a852521d9176e01b8da08b830e9c01a40a9a1d643a429a90990c62010403f80a9043641dc2dc858320ae22d487686512186157420b87ff077638422c1c55f0b0e1f94c0a4579aa9e106a297d02f1caa37446e981a11e3a06943269057302e597a28ec62721810e06312864d0c8a43a487683672181078e8178e551ba2374c28e90e103c6068478e81a51bfa0e04b2f905683c7010c29f8e5508a61d8439683ff081245fc0f185de8a3b40bc72a8365074e00d40d08f1d034a36dc82b4513a05e395410090771c5214160618f30879339541e48471819e42621e4d02f041a39541af802b09ee0f24873837d21d23c740618f31116643b43138e1e8793034472a43a986be01f429e895904161ebc069833b018a203c873807b1e620ea483b43ab8c7a541a19dc0310e620cea1d4c38b12ba43a44ad90ec83b701e401584f703b643a44a687590ed6030c79888b31c5243b48f2907683b7192c01584f70a8a566483b80c3082e3cc41e791f503b50b1e8178e55075e0834163803486ff426401584f708260cf41a5c0c51e610cf601d80532a9a075403a42c98ac607545c941e38b7241da013c6251caa00ac27b80d121ce193432290ed004e0eec20940278b6e43a42ae8e550056009c87091b3205e3c7410684531c221d62013c5b70aba14d401383af06ce5eec4a487a90f5e1f843f1880f100a18142ed85830d2a133c33494a680f301ec03c8aaf20ed064627b841b037d042e87390eb0cae0e9c08541218a9e4f52085cdfd21c1021e2fa85c31d5900ae4e9808701563bc401590990f82439c7f185030216103c9988938821729cc127809f1455021e090802b213223243e090e7010e104420781911de2317c01b8f31014e60dc0f58fe30696042c87087dd123e02cc5128a33067228620c8c02b21321f048738087081e10440fc8121012203147f18f310a06014c4aa9077047e08e40b6807b0c8e18f401d8d0521d243b403a90e10a6e16ec8f2855d0c0e4cc408581a103760cbc3b787f9112a415c39486cf123e49940c84087805642643e090e7059200ac84c87c121ce04844648dd11ba6021c7788037014e07ac7f1834b0a06042c0b290e122461f7436d883304ae28ac50e8339147d021e01590990f82439c41f80c51e620f2409080531fc6140c04888c91ba2374c04384c70db60584b3381eb111a08fa090ce55005642640908ef103c62a8472a81211de2078c01590990f82439c164cfe30a06187a0f1c02b21322a3c0648fe31e621414281807f2aaa5bf4aaf90e0824300ac84c802f819e3952015cf171caa00bc0558ef100560484875864b037f034487341219caa00bc0558ef111aa00ac46480d121ce103c49c812b024241dc1028b628243512c6e88dd301863f8c798850323d61b94263402f805e274a03ec3ab075e439c1bf90e0805f00ac12e81f90c4a37446e9802f00fa0d7c24692d70822137c090863f0c9208bc11488e521da43a41c68ef1205e387c0d38470824300ac03e841121ce00bc87581bf042a3bc4082c3ab139901f6017802b04ba232414f84e51de2041403e864b00ed0416017802b119201dc2078939024260da03bc115303d00be01588c91caa00bc96b94e30822439c03b809981a23bc203bce55042a54cc15c80cb1e6100be72a802b04ba01dc017864b045e471440e402f8056097472a807721d600bc7788227012a3c743268dfd03c5025612e899c805f3954015825d11920a7c03e80d10422439c3268f1d133900ae464829f1ba200bc5238873145221d446a8887080207e4873841b06be00ac4d5810506fe0e2c1c490e121d214dc2bc857d14920b2410b822f045241dc778902f012a02640d39057250a43b42dd81e90ede46ac3fc833d0cda43bc35c8109174d0b2652389ab145243ac3c083af0c4e1bf477890ed2cee4a1478d902e820b26ac5148a470802439c72a8105045e08a4778902f058f3c7406181a51e6247d482b4105935628a44648dd11ba643ac3c086db0dfa56b4c1784e3020a0b241638ef1044e29c478e42c7a1d602441d7852f0481041610882151e3a3bc41be8104805700bc46a81f9005500be464802f110a02ac27086db0dfe3bc453987010a9a566483b8201160e40ba0edd0ed1282415a0dfc35f11920a7c0df8c5f22be60dc49c41bfa0ee43ac0fc8ef10482) (q (ReplayFast.packedGroup 6 0x43ac3188027000e40bc1048b090486000412c835f0ef657b439488ef1e6100d684c81ab0abe39541a5838b006a06ac584804f21d618c445c85350abe05ac020821b2c6a41dc37e90ef0b7260545ac97711c350e2e84c90eb03f24d0c10583859de2510ca90434ba1d6426431887a8812b06fc82b8051213243ac34b834b1caa0e1458b86330c56439c04a90ec870b0d2c72a90eb21321f0434b8b09205e090c1c290e7071613921c2c7c10b620d7c1c285c121c10d2e028909906963ce401a434ba1d642643e0869706962c222bcc62b070d0d2e84c90eb205e08ec22987590ec65ccc06490ed01aa3cc42b1857121cd014684c90eb0c4a0d2c354857921d2195c328855f0a6a06ac02885851e621ffc3b1876b0fc2185c4ae80a920ee33ec77847e18fe239522bcd09921d6009c00385a30f821a5c58485791caa201432087e12fc6090a3f0d0e7213216c6af680cd1e6115e634b87e08697189484c90eb0b6243a432b8651035615e430b80a91de2082c584823f12ba0d2a30bd099035643ac0138007205e0824584823b12ba3cc48dd88ee8af318942d890e90abe42640d587a91caa00d484c90e9035643ac29a855f0cae18942bc835f0b0e15fc3f290772686185a2bcd099019215e479847a99caa43ac29a9099205e08244a68b090ec2090c06487e51e62161caaa98008b6342648758027000e1ea43f08e55100a190487380cd1e6243ac84c87c10c82439c2b185b121c25f8c58490eb205e090c2e0835f2bd9201687590990f822c243128027000e1954876838b304a3cc404c95ed0076090a3f0c7c10c4a0e1c87686410fbb035487347c183f2082c1048ef12a8640ba3d4c69721311dce01d96348ee346ec3f847318d761b040848ba500ad09b60338cba837f08a413681bf1de2009c398825f01362c22398c027000e2c420dfc1bf0e611cce194826a837f09b482b810b1de206b4874864d037d1cc6362826a8a33061c0c2851929411b3e209864e84db1b3c136821504cd1c8e59e8007135909b636790eb20ee078c82b80270122091413681f9044e40bc39181a502151c8e0038b3d1676134420488c5121e201c01987590e451c6610a80aa8dff0c74a7f46cf8d9e089cabf46cf8d8a009c82b902f000e2c445f381a721d2193487383ff17c119b65f38669800e274a311c54b239d187e29291f2880f101c38c46178b7260521b4c61721be0da4727461786c60d9472946098abe14e42c2951f1a2d181e0cb8199002655aa1d8c3b120e9181620f891a8beb121430b45df81963c8a2edd51511d515864df89d4815f21bc7c580ae8aaf09445094543ad522722297c1eb2705144e291856b30c90926b0982491621012624985130092124cbff803b0a25149627a98868a2758d498d4505a01a1724b2b862285930b2472880cd1c010e061c08f18857f0afc331827a88e324a44c143c988d212f438d424782c2091a1ddcff106fa47121d4ceeb21ca0ebc86e405780ea125c02b43898ed6604a1c3d1bb2e650e060648e1486ff14fc7108452859303540648f2e8147177c8d680a2858f1914977857130c615ac9e3422f91464382051c07b040a028a114c26b03c70ca45bb41db8b920412085cf171ca9041610a94688133014c03a409587160b22015c0550392176a013cf17012a009c01580871de2027c4e640958056025401382291369025672a809521ce02640158087004d025672a902f0056009c0438ef10a26076a043c22f015500ae72a9099006a00aca5680268057395484c802b006b033c778402ba1323954013802b015607e4043835f151e40bc84c84f7006a43a41c4894c810f4264013802b151e395427b8035010e43a2013c10b21d63bc40828f1702163bc472a85051caa0dfc8748027034206b46cf9056804f078c01584f7116643b41bf90e921d614d4013835f058e042c778851d10021eac4ac90e10aae012404a81f90396062204ac02706be43ac1bf90e90a6a078c01584f7116643b428e87ff0fc6157431385b7012a105c1dd8608812b26d404a81e2804f078c0858ef121d600ac27b802708350dfe1638e5503c6042c778802b1ba2374c0e7864d03220ddc1c38fe3307a041c35d9766858f042c7788e5503c643ac01582c7004e0642163c1e302163bc4875835f07920b1c8704105820a439a164c6410591078e84c8a8f03c6395484c810b1de243ac01584f70702090c68290e107520dfc20d438183c639540858ef121d64264105802b09ee26ec06283af00fa3cc4870841b082622f4aa641e3821611c4778410b821643ac0158f17032702ac113902f042a41dc0fc84f71caa078c873852f08a61d643b58193249a3cc20c9c0ab03f2089c81784530ec21f943ac876b0ec614fc10a90772aaa22cc87090ed0702604c20d905706be47d428e90e88217064c01b909921d600ac27b80ab014e020c11d810b067a2a3a0c9d0991caa064c02080a700fe0eda0c9ce5521d642648178209035e114c3b087e50ebe1ebc01584f7015608ec04180a70086438444990e7032643b429290e90c62600447080c920ae22d4798452591ba0ede0648f308327395410481af08a61d843f287590ec614fcb9980c920ae3cc40c990e9300214720c9c1c71aa5000629c855f11c21ffc40087630eb6064c000911c80074794001911c8757032472a439d8c7a) (ReplayFast.packedGroup 6 0x1f740e490991caa01e40678ef12aaa106c24a93e080f300ac72a856903123cc40e391c68057395400090570056076c31f864b04c2192487690e721d2032c7988e2920ee01e40df8ef083b700ac31290571caa009c00390990352076c876838703f2033c85d41db9caa00ac84c80010c7a1f7203cc1ad004e000403c894103ce40bc0fc80a1234e08ba015c6c5005506fe043800080570a5482b8e55004e001c00090990352076c876973301aa1d943b490e70eb61f940df90e90c5a0e1c01585330a9e600486141bfa13206a40df402b83f202ac015800083b7072472a90992a0e1f720e4ce55076e42620e1c1f9128500ae741802b169d07060fc93dc837f000420d837d21c2033c7789499015641dc11a94b3205d06f6006803f1e7502161b48084837744e4055402d805a22da0c9c4230dba042c38e419199ce001c527416d9766340468a83e31a49042e279871702d5038e0ba9529203a14bc18040a981c609ca042d0e31ca20d9c86e407d97f60fe202ac00d04e500ae10e85c315a500162f780848003000401581b900025444000802b000a46bc84c90eb21da18ac02a8b170002001401591af213201f47988d53238e43a428b81b51caa00ec0c5407d8002001401591af213201f410d80c51de101f68d7909910d23cc4062838480ab46bc84c86511aa6369c085402b80560a5403e9099000202a49b5813b00aa042a054c07d004e001c875909921da18ac5f490eb00fa4264876862b005606848178209004e001c0008651039239548d48452805740bc875807d2132082400080a91612090c01590992a2243b43158b1680574264a88802a815302a4817402b8ca219546a9802b02170eac79840a9a13206bc0d880a880fb40bc03e80050216076c7788001038205b472a410b8002070c87490eb21da16dc31381910216096c0c941918002070c87490eb21da189c0e08e550342001401380070376337c38c8ef1041a387c1af81908377009c003825d015602545b0407d8d8a01f20c9c0ab012b0834778407d804e001c58880011b6e517c78e4005a1d60004002807d012a426431890e9037a36da04ac07d000a189400086c5036e09aa03ec00520ee43ac000902f040601f484c823b0c6243a40e38b09035e369c72a407d800a43ac000807d038607048748e550c4e43b404a825b01563bc40b6c0c302d90256817800100fa070483b90eb0406009c0038b610482064c5f3407d8d8a0252002c001000a06e400281a100fa43ac83b85b9004e001c000902f040614fc0859099000606ec876400384b21dec3bb875d0ed6000a0ddc1c51caa06240b6c13b1e61042e0d080270382096c72a928706fd001683b8027000e43ac00081bb21324d0c0028e891e6222440f9876b21d21ddc12c81b5021500160dd90eb20ee42649a181bf0b7205b401380071b9e43b40f990e90a6a157415e8b531172472c12c877b0eee1de440187f90fc600143fb85870d92451c091981908fe609a15ed0991ba6374400081b51caa015408481192ce107ce6db8000837f06ec9a1909903e641dc013800721d60004163823f057a06fa163d0eb234e438439290ba83e743ac83b8001205e080c0dd909904762c240d781b11caa369c87441bb8d8a01f60138007000201f40f981b7037a06ec84c93431caa2d840c4823f1e620b1c45a87dc858f194401a41f380fa43ac83b8027000e0004817820316c2090411d81c104ba064c66f407da0ee009c00390eb000201f404a909926862d8411f81f3057b3a2479888910ed61ddc12c80c9019a395419e90e683e7009c003809526862d840df8b3d21323f8c08a8e55036a34d487441bf9a6a1942054d0e92882395204ac07d0002367c79880951de2030c0854095844e098a03ec001004e001c83b90eb205e080c5b082412212065a028c5692b0d00de16480a91c7500be0fc81f2800300bc14a8000805f009c00390eb000200dc84c80511de2082c5b0824303a200ba028cf1700fa43a401b90570002068472a81df0afe43ac84c8631004e001c9a18770806f00040eb80011caa072c01b8ef100fa43a4013800720ae43ac00081a1205e0834c1c8b610ec2090439687e501862d2479890e7012a43b404e895a806f01f4013800721d6000402881cd006e45fc817907704061cbc5b0405180a2089c05540519caa43a482b81a1205e06fc313862f21da439c0ed88b320ee014479841bf806a097405541898192426203ec189213243ac000807d0c4a18ac31990ed21ce074c2b19099004e001c8758001205e08245b0823b0ae22a9c798407d83a643ac82b9099037e3cc40138007034240bc1048b61047601f40ee8e5480fb082401380070af243b406a90e70c8201f20dfc1a1037e40bc0ea83aa837f009c00382090a7e09643bd875d1c5605f472a88bd21c106260ec800080a3080c028416b898e0af404686208153177c84a409987023f2204ac2c7201901f62b1857080a3201c3ac8452806b1cec4ea4001837e43ac82b909900a2025487481ab006a000401d816b161202a4778823f03120314798895d013243b41af807d12ad062684c8ef101a6439a054d09921d206ac584805121d618c401a80010a6a02a410d90e720ee16c42dc835f0b0505ae0df905700a202548748035213243ac000803b03f24d0c105818928863bc2000d0990356)))) (q (q (ReplayFast.packedGroup 6 0x104424782d716ea091c07c933102c20aa426f8afb2552601c1e8811b13ca3eb443b866a885b1ec46fd421b800e2f820f8c33908f619dc5ca842c810f021c0f884f7025a086a335cf511fda3ffa10dc21b13ad18be04e8fbb023e2c2c693840b1a0d16d67748a548907048c730444b813a5142130caf3109a508c576421b810e059431c8ee92a2d021e0438beb010e06220f3c351284e5acc3e4845910964dfa043c08703ce13dc38b41e7810e086c0f38260844702743a087bb026659f4c3941e789224d34270869509ee04b438581e713e24c34414844b11ae4d84b4e8683140a15ec50741e789ee04b45038491317e138427786db05a23bb40608b61013e079c50785d71e161bdc9ee885f04463c320f3ca0705a22d8404f84911c8a13bc27086db1dda4d3438598bf07c229e4b5b8a0510be282446b86f7284e336c0f342618436021c130437da8a217ba1b5cbf72db22b0a130c491269a138434a84f7025a281c505870b0cea098416889f11052569c46b87cd2d3a1db450242619416281c5b080ab013e3c3c37b8f0b0bae283c53c941b1409086e043821b238a550434a84f7025a281c509870b0d8e13643389215106a1f0c93493a9044628142419427119a28242bd840f141d088e208840b0e29086e04384f7025a284c4be8a0a83cf620c3e5408783b6086caa091c507c2137c003849103ce088c043866b05d60dac341826104ae229418896e913e50dae175800725e60c3cbc989f6810f55040b084df083e124427786db05a2217c7768e4514e6199c37b824d06d6027c7598f0b0406175c766808705665adc1be436b800e210c4c64223aa82058426f91c5092213bc208840b0f820dac36d82d11dda29cc04f85b5010d079e10d81e72a82058409d862f09b2088c17595e48447001c111898a8c5f001c50b898d09065bd20f3d54102c24714208840b0942001c31782eb03ce095cc29462f800e0e1c4ca44a1800e1ddc39743858c5e265210dc007070a086c6008a451446242425086d11406001c999899b2dda2912368c3fb08fa0b444e1809f0cea2df4a1185d714761a0c52944a19802001c5118a4508fa296433781010b1220945bc89ee8437001c10d933309421ea4248934d0ee219aa250c00705a202ac53989d1049a1a54250809f0da219d478746d188fa199c0bc44a1800e1dc44c6421b8ef60e1410d84a1000e290c50d84d90447120c11144a18276316cc2a421b96ea0b7c003821b13b10e16003838513b50e2e05997a2870b001c1c284e1266629e4b4e836b0da21de42f7436ba666098412b84a105d60dac1c546d18f82134c00382d114e6021c3688771131d021e003808713291f06003898d145650dc5124385800e27443e083848f4b17543d24385800e0e144ec47c18ef61044c21868b0fb61f041f4867522191f6e208984329c612448af83532c2e0454af747c1800e1d6caee898e8ef7001c3bd8a2e8f6b283c3688a088f534bcc4fc47a58bee5a5a3bdc97d17ed13b609289f088b70d4424184ed01ea1a6422d917083cf294c0f38a508ef328cca1b8a3e8eef28e4a1b873a8ee30bac8c28b668ecb29540038cea8eb728e40038cd28e7733a40038a508e5f2b3c00389988e5350e49624719b0e20b5a38bc12d14291c5654d8a0e89ab13dc09641f389aa07ca36eccc926b230d2368c39b0bfe207a364c007138d1a5e1688a728717095c1c5467384d25962335c00702c2261c979899a8717001c4b189f6870f001c4ed838707160d04423462f800e2634196898e868310041a0437f84ae0dfc188462d84ae001c5128a3b08020d0417589168943001c4cd89870942263a30bc9892792277a2f7cac7000e26422efcac1000e262a1fcc9c101560fe4c4e8eda8b83047c55645b79f563f641418f9c8b6320bc5f74583819e035477945799c263f3c0d98f9a8ae33f2c74c80cf1c2d0a9636982a48a5f2b3c1798c3e87f3093c4e043e385ce58621dbc007145a265c95589ea87575ab4b94879c870b001c1848561000e519c4e24341a4aa0d041c24369800e20d442092690f4a574c1b489848717001cae989c4870f001c518825728ce27821c2c0070696582433b8a4486ff001cba343418ba649541a0837e87030cdc1bfc7bd24aa5a6a1bec2b50e290da617583108697174c3ed433d800e29d2043c2eb000e21ec43c8a4f0d2a0934b07884323124984c16879b0cd619cc368855d010e1fe40598814859303d45544261800e294c1308a4e858f001c4e642bd98024bcc4fa4261a5e627f212dc00713a909661799194846b134c3da422fa13a3b4c0688e3c84471b1c34a88ce843761544e841f389b22fda0f3c2eb2c31076e00389da839303340698dea837f034473a4189800e275a09dc00713b1021e175960680f3001c4e2402b800e2672013c0071395000601580010006009c00380871de202745f0402b805642640018e55004e001c03c90e9036a2c4203cc02b1b6e395484c90570352000c0138007162200ae84c8e55004e00040d081c9019e035477890e700fe555420d80ab014e43841af81f9046a00fc8178f8301d6226a001c6c500060624015400380f2189484c8e55004e001c00081a1039204ec87680cf01aa3bc487395550156191c87081f9044608d4874853720ee000c817413b839204ec01541899b3e072203cd0991caa) (ReplayFast.packedGroup 6 0x4fdc9d9829b2cca0aac055864502e2092440c8eda86a308d40038beb046a021c0fc82d505ba13844b9821b01420e1408f8a79027e5bec00384ef1cc21244055835129ee02fc20f885f1c8a1bdc7388e7904063d4c739438589c225cc10d8a792df6001c5628acd158253dc486837d0f86088a1bfcfbb1a4d0da6003888a86c317bc1a8c0070a010cb6a768a8a8617086c11a425ba7ee29cc9d9864502e20d42127cf131e5609f47904235810e08d4127825b06160aeca76831114aa265c4ff925b13d50c4618b8b8486170b3491e89c084b7021c127825b046a1a5c9998b3113ad096e043824f05ae10c409f825b139a0c445c293f505be17f42b089c906161e8440d89d926f22752188ca1114aa0edc527425b849e2714043813f2df62734188892901ea275c4e7869f04b50c4604382d70862260a12dc39b2781093e11a824f04b60aee1698a7284b7021c12794ed04b60aec18889c50d320cb41b08a7f13b10d864cc972b0d950cb64fe8a010ba61c343654311810e093cb7d8311065a0d84494878c86c353b44c1432d84b6271a188d4ed2df602fc35489ed130a19c449495c50d163d0215dca2f13ea2634a8589e084b7093c11a82cd14e5093e127825b05ad0ab699982d684b74ccc4c189c729ba2712127c2350d2e093c4e689c904b60eac4ec424f810e5bec4e6824f13062724b80893f2c321d6a127c431010d08d60fc824f046a0dfc0438235049e0aec0fc9849318248f42ea8a4f07f20c9c7fd423583f20b7404382d509c213e412782bb139a02ac09f84ef013e0c442b08269065a283c508848f0d3e2e141568234865b027c6b2808703f20b541f082dd09c204fc2779701065a3b4c15682a9077a131c76783612cb21bdc4a194df2cc246f476e85310aa209fc7544361832228d41e393f4862313844b981f9015626244cb8995049a123c34f93f50bae302c13493dd1db5093e0fc824f06c2093c15d89cd03f202ac04381f930921e92127c1f905ba0aec4e680ab013e0c44507824f04d2596437b98511dba19d45054311939a027c0fc82bb01560c4215dc1f905760da416a837f85b61b9c2708325230216d21b4c2bb010e0da491e89d686d3021c15d96fb004627340fc82dd09c225cc27c83e106d20dfc1968a1110ca4eca196d70106590dfeb7d8023146e21b49d94369adf6008c42993b3132d0aee0fc82bb05aa0d8677482da8577021c15d923b08c65beca7680bf2c5a612417c86a9004607e4055813f064a5504285850f0d1612cc32086450c7a592c48a8b2f11e60a54c0d85588577272404396fb139a07e418482dd05aa13844b984f907c2260c126970112520aea1a8c63d253e212215dc30b0e7a0aea1a5c6cd26c904f63bf87ba810f04f414c8086827b135409e42c9a4125b1c32b4235849e189404f96591aca46f4c1941f188f608d209ec087027a27340f882c9142a294c12b933330de266c52284d313de5d1c1a5875514050d2e12b82d114e65c4418584a527b61e72164c2c903e2021c09e95cf139a4cccc37834b05a2185c4f8434b9416134c50780ab14e6027c2eb87b51e16102cb63948714090b260f8813d139a0d2c99982c90da6497c4c288a517890b264c382c913b90d2e16880ab14e6027c188c24d315107c6043813d2b9e27342078311142a28ec99981f113350c46043813d2b9e103c53c9239139a0c443858a05141261bca138a0b0f8a1f1c2c4878b13be1db4a55869b05e603d43cb432d81664dcc39a82ba8623021c09e89cd30de4ccc19695cf081e29e418889cf06a20d2c4c889f905d602cc83596b286970ce462d830321e24d44a0c8ff106833e2487e8283206d0c4699995cf081e29e41f084e10db60b440558a73013e093476f864b0c9a1bec7858f070d02506462d8efd0622247c19c83a506c21e6c51987c32c850cb653c89ca8577027cbbf41f181661b442478ba30822168c08a89ef2e8e0e5407a834f2d6504f60f889cd027a0aec50a8a5914a6095c196899b06821e741bf432d94b2294c2e998432662102c26f8a23148a0f4419c9101214e08b42fb42bb827a07c44e689d9057627244ea825706d20d2a15dc4d9010e123c277984316ea091c07c933105be0f3425684df08ea1a4c9bf884724aa0d2c90a8677147d04f64ed81f1139a116409e82bb141e1c5450489890696611c41a42bb827a27340f884590d8e0e1415d832d016649945e242bb8c5a28d209ec9cd03e2116409e82bb141e282438580f908024bb41a542bb939a07c422c933109be0e1c51f82bb178911665098a51147212845ba824705be02c4af1869b13d907c64e489cd010e07c420791c50e2e291422c8a2312120fec87f8ff124124e6414d903d220e39940d989b28e2f021c0f8840f238a27344ec838b08b21c5c17589cb07f60c1c87a4459881e259c24785a3022a495a1c5c40f308507c64e689d909b207c451d83e9073611644cd80b307161044368ca23284e1f2c3ab974513dd0e2e51d838b13351166c2182472662104405884df14464e6c52287c5121211ec33b93a683e327344ec84d9010e1b1c36884591546260c17581f130a2199c90a883526e6273a0f8c2eb1396079c51984d903e11c5e4c585ef123e0fec33b90ff2832443222cc48f174610442d1811524be316c1ca898513c649841a784592d651b4604389d93086)) (q (ReplayFast.packedGroup 6 0x960af80f9110212ccb0e97e7301e56cc24582fb02b604a409384bf256e13d427b80b7004a0a54458805d08ea1a4c3528451072a5bbca528ca90afa2cd21cac3e1072a0faa280c0eb01424e242048bc4823b02ec0af80f9088a0bec4408127023a12ccbf3980f256e1344656892b125a329c82a87e9244a1fbc09b863901d2122cb0e8501023502ee0af80f9088a0bec4408127098a130c25992b71e7e02ec38f450b92c20bd2222d2b702be0a54222850b0a3a120440b87e90fd616243fa932b0c7214d45bc9445186114d6271848b0cce10fc94780ed09ba16b228ec299256e2f62285c445256e142c28e848111a22f6a285d2b7088a0a645ec44458a164adc0af8fe3062e0b4c2228b988a17048c28594d930ee2ffa285c2990a16308a28ecc312e4e32c2287cc252e4e2f2a285d4f1178d14060ad80b7116113e67a5827d1f4113a60af89b889cf52b4b3b86fc89b303e426c44ddb0c21d9c022956889b305540319174894b004405b44a188c61a8c8fb448780221fca1e2c3c509c644e441e85308907060429841e98b72466c0f4447b8902205c333901888b703ac4bd445989022342201c4030af6529222ac25505e9113e31285b082db069c304407d80fa05b2225c4df0be9107629a851c87770eec8d9439f8dca0e7a1fcc6390bdd0efe04387de877b1b5c49943b7810e5f121dac58d1f610ec62e489228757109469443a58dca5ee2171c3c505c5022e235808a873b0b3c7804387875e1c121c2c08721310dfe6578c312aea2cda1bec47316d21c721b5ca571482299c4f54319862a1e8c948974285d70bac18c43699876001c4f343619336001c5684351b0ee33121a5d00319b634fc64d434399b6351480143359a9a356c68942d983f20b62106cecd041a404a196cac9000e264a18dc0870cd90c663cd84e7232649a424e849b2b490c467b690a5085642ca185c17702ea008448c42bba53e0ec2156c0110ddd09a6008929a84c3021c334424981f24db422780b6846b10141ff8cb28447425c53e4143890e0d0a099c0291ff503660fe90868127121c19a40878266021c1888092816711ec7fc40a18d324eda049c087026613bc04984e10daa0b3c169832506320aec285845508ba468cc4a4093810e04cc05982352b8a12440b284d70a1e036411180a1059a18e4a76814301262bfc3cc8ca6812753b431c81430ba6024a0a1c62f1609024e04e94ed01260f8431c841d04922bcc0a18b7d08162b5a124c09d29da024c7dd813919261d1c20587bf076a2fca111c0d9026657143458639014204cc166847d010e53b40598235013a09241118bc51ff21e0c55c42498492120c55e4249823e3982111c66f0ba63c3c11b91168143036409982352b8a059405985f70156092453980a10d1659645b78ea281b304cc0b284910a1e0f8404382352b8a18e4a7680b304c234845708c4f0446496c2058c8b059a0362130c0870266059411a95c50c7253b434582612db22b8a130c4e91ffd0926191813282872c14575834b157503665708d1d1a1e03645cf4133810e050c1308b31010e02cc0998143091e04fc34f8c0b2b9e4fd45c284e10d2e0b4415580ab04d20e74424829b2be1050e09984e1046a021c09f80b309de124413082490e8a0c2c18d8285055a45041968007013a050ca6e8bcc8287050c783432d826608d4043813f01660984270849104920ab442f86f7061613bc3a28697006a026c26e42ad82661384b4e823506360ab4185431b892208d4277813309c2021c09f80b304c262fc1248745000e2b3456586ad06362b1420591410bbe15ec783431b846a001c1308087016604cc24898bf2b160924356830b09b60f84b7c86f706362ab409195d50e8e04343df89072b190c6e1308235000e04cc27080b315960c2c24884ef010e04fc12487450d2e0b44339424992e2092408f94fb050909260038acd0d5a0df20a1cbc5186615ec61e4133846a02cc10d873f094600d2059c235010e5bec12480b329da0aec09995c502ca18e4a7181431526088c08f809d1f762c2c67e4223823e3484c638cf6828702cc11a95c50c725b6405982352b8a18e422580b3046a571431c808729da092453d8a9f059a1e0c558413381660c4404340b3846a021c09f82492df6001c2778b6109220984059830b02660d8420f91c509be3e643a2822306d21a7c5c2902b0536599430586450bea02bc11e4133adf6001c1df8369170a0b7ca7b811f267a48440a140b384c2021c11a96fb026602cc1b082232df60ab60038fbb17c5088e7cc96fb000e2b142ef82230f8653dc48640b3adf6001c65f8ac3055a02cc8e28f9907c232cc22d8c348267098411a80eb26561f5c3a596d90d5a04ca156c00706d5098604384310559092604381f9049209842478b85247a0c6c9a682da84c309240fc80872df608d4196835105b658b4130838502ca607c1bf863d0bb24b321c2c11f01425714730863884c3092404381f9046a0cb41a882db2c5a17f4a7696fb04c22bacae281650c72538c075987d15ad0d46774824884c308d419680a1010e0924a7681f92df60b6cb1695c502ca18e43458af329c6607c055847d07c218f413085d91e110cb61968bfd046a0924ae28639023e026c730432d810e0cb4124c235010e04fc0fc96fb00460b5416e821b01420d4434f8b852b9e) (q (ReplayFast.packedGroup 6 0xd3c1c085810dea060cbf88bf087032e3c4e9435185f24f1491e868b0c7211f41a896bb0702444c2be8c1287030be49e286930dc21c7c2fe9683247a15dc64c854b0a9226dc358882b1036417c8219105222e304c0d18637074e2fe21a8c693069f488431c4093a56e0b3417c972f247a0a54049825f00320ccc19593c50bd604c608684a125ea576c0068351016d024e16682950916024c1a78bc5161a15f412a8ff7065242c2049d23d05f204c40498c99223e4bd43c4434f852a0b341a78455183a5c9c6094351ac6a0bea1a7cb152e4e2c6a1a2d6fd1f2904d697a953323c607ac00680a7016e153409a43378ece6184b1a843d001a478c97a430b89164bd4185844101de447cb1e80b686170c2c1a2804302690c2e05380b70a9e04d217dc48b0ece3a4422092f501de2e8488f40938b66326428b8092850b5cbcb1b407d87ba01f488381b52155024e64c9201012504d611c824303da17c205dc0bb026a0a1405d82fb29ba2f2217dc285024602ec14c8d2118de502c9f4428597b602ee14294d901760a1414c94d924b62f1a142c13909160a645ec82a72e4e30a211ac3fd0ba651d43f4922524aa501c374866701d20e0422040bb853202ea10dc015121504e609c94790c71050e14c8afe82730a6431c808b15060284549413581162a5205dca930117022c0118007026a04a40ad892501762fb208ed62b073e120a05dc1350916008c00380bb054e5c9c61a40bb81760472045c1390916008c0ad84f7025223fc05880f9004a001c18580bb09a2050c0458b610136086c6738481102e1fa43f592250fea3ecc074843f0cce2de45e2421b8812409a045c6e1025613d473b84e3083e0b44045985f08ea173435286a3078904e605d8023000e25c409c858b19cd04e60038023081202ec4b8847909a213ec3f4858906a102ee05d8023000e04a409c9871128e2514142842f19ba29dc66441398252125c07c802309ea13dc00381390436615c34f88ff2532181405885fd069e0f5411a8ce9054e330a11ac007081241543f387c30786334c2518cbe843704e420f81290256125c05d802309ea001c0a184e30db6131c1cc8235199104e60ad81290046615c09c415b82b602ee09a80bb092a04a409584f505f61b6c73b8399043608d627184d128060ffc04e87e90f7a0ecc19b83ad0879086e011821a826b008c0038be50046001c53b8be081771c1c05d8007004608d41ca847f09a213fc3f587f50fd2008c0038be1050a027409a86670d02320c5f5439589a2001c011823509fe1fac3fa87e919660a1404e81350cce1a0465c848116f230ca05dc0bb0046001c5f28be101d64e1a1a8d32b17d50bee3838284826b122c21f98c301d20cdc09a428580461a3c011800717da0a14984811c850b008c003828517dd0a9e2688952850b008c0038285054e2fb40118497000e298c5f042a780461d3a142c023084e04e20adc0230d1d050e01180350046001c5f684a317c104e60038be50fde2fb2094c007004600945e64127892e2a6434f97cb076a1b0a060d4b90ff5009609480c109020094091802309a2001c40b87e70fd21fac93492250fea41045b082850bda050cbcf866730ee5332060c1230046001c093812901820094091802301f2001cc3b8cc5027256f41f24139800e30d4a788cc88183048c01180070182049ec3b89368183009401184d1000e049c24088170fd21fac91287f520822d840ad848b027204fc14284e30bda030437d86670cfa2a7492486930d5d0a16091800730ee1c2209cc15b000e008c2688127102e1fa491287eb0fea1204b0094d9251604e407492d9087d056e09388170fd21624091932b18a5049e0918023000e0d4427a80f900460094094848b053e049c815869f2b7a16643078613153a0f2c1d58b90824f049c41387e724d2050e003812330ee1b72093c007024e30ca09cc007187e5ebc6774127a9e232f208ec0230509009601280230069009601284810246008c2688007023a102427d87e90fd6489492a87f525f261dc9458c35198e03a499c8b78823b0094354845b12e103ce1fe83f1197d02ee003802317bd0096011800717d6048c01180f909a2001c05d869f023a049c07980e9004a04dcb1792250fd213fc82a83f3199d049e091837302b503ce08e869f02460a7c01180f909a213dc00382d730ee116c629962f082e331c61a8cc30d9a09c4c5b905508122d843f387e9217e1e3c91282752fbe0a9c09c851b2c7a0a6c0a181e1012203ca08ec123004613440038cb709fe1fa4912811d266a049a08ec02306e6001c2688cb70239049e0118497024661dc2688007196e13fc3f49225026e0a7c16b925509ee049c17d92c7198d0bee3338441083646cc1419028824f134408ec4ff0fd248940918127026d02ee091802309a2001c08e8129256a03a405d813682b7116c629412982460094093c0eb18a5047614f802309ee0b5c78b800081771d0491292690fd2500c36e40b79696090a012c4d1026e493c6294023888a009444084c505f61c7c309802329d21a4c0af94eb01f2056c59680bb0252049c259980f256e02dcb3980bd052a0ccc029811b09ba39bcb928789023a5d2459a411d89ee5bbc00183e10646195a05bd2b72fce2f62012c0bb088a603c95b84d1023a140431c8025124e23f449784092fdd) (ReplayFast.packedGroup 6 0xa644d784810d321abc411878724d2535c9ac8981301e26ca04bc295012d0306480812c812f0024012807d01820b4c04b8b27163e04a452e9357107258a459440978012009403e80c1012e2dac0da829916a906d6169800902520a640a0c91114d9025e03e8025001206d447d82870c7204b404b831d028106d6587812902bf048ca6e987714c9030614a89a1135626b44cf8299081226bc240869920d22604c0789b305de1b4ca5784cd134d01f6004802500a202ec14a8b1480a30a6414a89af134226c44d58b73133d009614c8025048a014416982f4804b014477480c100a201f40af82d3001206d40f185ed0dfa5f7c107812d218e4d5c0129022841f49fc63841e3801232bc6508023157630bcc258c8a836b06d417a8255178a53c46a341b5995e30bc6538ca1081204a426897911575068e045812c82bf0144169800900fa0304774815f05a617b437e866703460fac09641a3825a0b4c2f686fd0cce134424084fd0fd61fd45bc8bca832f3294618848107ca2de20afc19702be1ce20cbc1a3036a1a5409697af032e2f120dac1b515562bf45818699032d06d6a6e84551789068e0d081a30d2a06d455b8197157106d60da857d0766327a0dac1b50d2a1acc240812c836b208c41693b1252235da0d1ccab194a13441bf4197890215f49ad977c818301f402882d300123ba40608117021a057c0d0819709c63a4c21e82750ece600a0cbc1970c72068c4c989e7279229320d1c19706d653bc9104197940627fc4fd89dd292e261a060c05100fa0b4c00487ac80fb0a640288097063a3f1416981a10012562c0a080c1027201f40da41418daa13cc169841f09c6122c3a2963111b61e4a060c00900a23f1404b831d03420b4c0d1807d8bda5fd464785db00f9014602880c10652021c7f1401d9712050499e400f803a003c05396548183014404381650e7101460f1800900a2030418b89d3032e2e140964197862e274c0d08961025a04fca9a9683182e2f545e18c150ce209c42b381ab20a50306b19832b022a000a028c0090176014418b89c5032e2e140608836832f02ec4e289c712762762028c2992a96002402880bb138a03040d0825909d223e2028c0090176014419581a1027e045c08a810d02be5a0c38f871d003217f430986930d461d9cb11830b08820d3a060c9c705de276a028c009032e0144060896080a302ec0288960836b030484c41a380a23f4a0cbc009032d0676b5d8c14832f065c06082f4832f02ec02882f4830741740d69106821315e40c18e0f036a3e9a06bc3fd1461030612a8c1280a309544ea401983460e64c0483b88013078c00c86db052a0b3400485ed311622fc03e800d23c64bd417b8299059a0a5400c80090bda22fc03e961700a101f6b1a80b680a3006436d800931160b342f688bf09c6014497a831f052a323c0f5807d122a139c88d951280fb54143b994ce80a3478c8c8800d016d002614c829500120064c2492b700a101661aa8359082901467748a5a80134adc16682950012218400c83810532585c6cf966700ba016405f84f130923ba4028831f01ae16cc03e80c081af1254aef91d72fe23a4c2b287fa8183599cb0b85b308361fec770963516bd0146774984900a20a1203ec6011c5d014620f848b05f611d418687fa80130a6400c80c1063e612443e86db052a0b3400492032a222fd43009781239a0144346841f0916138c3a2982f2caa44e42b684750212040c48987fa80a30a5400c98490c0247345fa97812a22480c36d82cd041e1bf4ab891390ada0b141e2839c8013006414a80c1063e0b3400483c301e2139cb26803b1229002677480510332517c0cb819d0a2e148c004818b1a9e01f420f80d680fb002431c95df1cde1a341a6841b00fa0e7a1e2c21d01e10f0e00c829501820c7c16683c309ce087437e877312290f0e060831f01e1030614c80c0858b5e3413b800d01ee062c23a81190ff5030614a8019309221f436d82cd078a4bd416284bf09720f0c24582fb2cbe0cac7498107022a030424443eb890251141f2d82b10590f1600c82951dd26124166978d05f20cac08a810d050a0bec21f8d5114e21fea1e1c0191dd26124142c639050a0f0ca77922113a50f0e09c94a3276d0ecea4b8bc4875b1234af74019894e00621d5c1991b6e597c28b86a112610e9e8518e5f019e3bda1cfce6d1cc610ac70641a38732389c0d18e308733390cc04901a872b4b7c9e2438190c202e21a8c51b04ed0d16330911e85f306640cb8523002a09da00cd2b7003104d607a82f325624af200cc0190126006414c8259026a2a5c54a813508b22a4a09ac13505f2047c363914f260e2f1a12cc98313b627644eb89c50902096217ccbc9292e308209ac50f184504c6a2f9584812704b44e94019a56e024c17c93c50d461a94166972f247a0a5409a825f00320cacb158130826b0b3414a82f9278a024c23186c505f61b8400f8134866f293c1fe8a2c8127024c91e82848617265c3888a36850b0d4460a401f803e0a1217dc48b066e0bea142c0130016006c1424135868a04d418543518272275a049d2b70125060e2bc81b1035e3862049c0930c7211f414a818306a229a44d58ff916ad0d4609c899f2e4e26c20c1c2f90dc20b349e2869308de118c14a9683012618e4b97835104be0064199832b022a))))) (q (q (q (ReplayFast.packedGroup 6 0x23b417846618e1e0bc2002c00505e118de0fc91b48c5f07e4569462d9a6a0bc2314cc8f05e1187e0fc8f028c3307e474d461783f23a8230ac1f912e918260fc8cf48c0b07e44bc40a583f20292301c1f92aa518060fc93c28a3b147417845f983f25d2a2fbc1f9118d17d60fc90108be707e47ef45f183f247822f7c1f912dd17b60fc8c848bd707e4a2345e7b05e0bc22f2c1f92fd507d60fc81f48bb707e4a2545d983f253121dfc3bf05e1175e0fc96388bab07e440545cd83f2537a2e5c1f92cc116d658c82f08b6707e44bf45b183f255f22d6c1f9272d16660fc950e8b2f07e4ab1458b83f2531a2bcd4cf05e115ce0fc85728acf07e4404456583f246e222dc45b05e115660fc9120846708cc178417f82fe0bc20c6c1f9031908b611682f0844b08941784237846e0bc2118c23105e10b4616882f0843f087c1784227844e0bc2115c22b05e10b0e0fc82c284430884178421d843a0bc210cc21905e1084610882f0842f085c1784215842a0bc20f6c1ed05e1084e10982f0830f07e40c3418583f20612131c1f904c509960fc826484cf07e413341ef83f207ba2a7c5e505e1097612e82f0887707e42fb43c383f217e2056c1f90159090e12182f0847b08f4178418183020bc216ec5eb05e108e611c82f085b707e416d42d583f20b720f5c1f905a9011e0f582f08047137c2428087256a1a045cb8e9308860f0c37e80470db250c4011843a802300441784443810e211434295b4871328fc0038cd6868f04b44ea422381ea626c1798d490446347a138c9fb04e2279a188c0091f8205361f28323059e0024178814d234e558c0c381852e963214ab284430a36003431c827b068e0c441f883eb1d860a040fe8da4829b0b3c192814d00120bc447a8628829b0c940a642a58ec60e22092c125054903062e4820c80230044060428780220a1a011c01100450476008811c816b004405a439580220e5226cc01109b10926008824884b7004412d41bb802206ea29ac0110c3d038e00880e28a4b00442924531802234ca217c011085d0f2e00883ca800b0044002452b802233fa294c01125590ec600883b08667004419940658022019228ec0112c55143e0088a808a030044a2944fb80223e8a274c0112645139e008938a89bb00449d944cd8022476a262c011289d12fe00897a8894f0044bb244a3802254a2250c0110b2d126e0088614893300443dc4495802248aa244c01125bd120e00886e288f30044712445b802244e2106c0110a61080e4a597790406083222aca1f30aa28820a6c0090299114649a977318dd11160048b4f05e110f60048e8f05e110b6293851b00123a4c2fc44179586001c4c6440789321e0400480070e85100e8a291e2833b021c0ce434ba08640e42158f58864f0c9c004820105e105360a682f082bf253c5ef40fd81fa0aa49b640ab802231fc2f9852b0b7a34ca014c34b064a002405582f1005215fc0af4347868e36941d9842b1b510d1e0ff8205068d057e00482f10646057c7e943f39bf6082c72143f1a11a3b940fe907087d7366c7b1434b87d60c947fd40ab801202ac191834b07d70024c60880b00120bc419182952ac60cd41f2c00901550f161f283c507d20fcc68a43e587ea10042048d0a878b34941ff8d0c8787021c94443b9a08a082c75a43b3a0ca3b121cfd04b214a228c856439d8d3e0c021ccc5ed05e10e0e0b69052862f008416b42019f8e3eb41008ea485833eb47ed827f1ffd0a86465977c851705cc003885a82e705cc471423b8c32180a0bbc23b201e0bc20b9c29511b20a8400482f102e205cc0bb82c1115205ec192828a85830c5c150c2a100120bc40ba8171063a3ab2150c2a102ea05dc16088de854305d40bb82a0828b1e6c3d1919325225bc40a24381aac60614020823e86ff002474182f086eb1f3c080434b80120d2c178436b827e241211fc857047e0bc2120c241164a0bc21a7c2e72b450c3624082a385c24b0c138879b0f461e3c94882a309f90c2e240893c85f71b54c5542eb85d65d3a17ad8071f590bc64da800716c20a644da82f5136a29cc00385cb16c10a9617882a527490a8e24e849b05450bde363915285eb022c5b142d38f361e8c3e192911f490b361ba838308e903ce1f880f307fa001c51242c598f6001c4ff428782ea4f5a142ca61000e260212fc21f28d109660158b10841f022c3364179890205e20f1c6f7021a10fa0dacdad1b7235e20cbd2692702275a0c1c089289645ec263415f84163a920a0c20520d904a60048266812b43ac04a902e81831ee4a9b40bb88fa19d40758b7e812f126c3a6407d8306399202ac529080e34041fd8d1480a33c9c21680c9019e39ea012c3a12a09008e2f39139255a5e9a00ec6990805003e02a952280130a540128b0d052a003c7748023001e135414c800f29da008c0048123010e00940b295c516ee0cac31c82df0f062d6c00e91548013008c00784f7004a002459a812d004a0024011800f29da297c08f8b6b2b8a505c31c4023852a00944ce400f804a0024007802300a20b4c78b800280a302ec0284023852a2c9a007c07d05a604a40608295012e0b4c12f800f004a0b4c09c84e32cf617b437e92370046199c004819702be05020cbcb3307d6065a094c09700fa00940948295135504a616985ed0dfa199c00482951342) (ReplayFast.packedGroup 6 0x10d4b2f41118342044413f8dc31b82044a088c1a11bbe42bc6f081af2cbe0444733405f854a012c02f819504fe444a0cac2a50096434202fc61b054a012c03581570732088414580090d0a129425b806100be065428e865b08ea10d635f84350d1512de152868502ae0e640cf829b2839129627a84f3096e12e418382cb266e3752158d0a91db2034471f404b82ae0a2c2b4851d084601ac119804b0562071c089c1132cbd012e0ab83990ad2191c035828b10421af40e3868b2f7e0434a39819b086e012c91f801309990a960358157044208dc252863b054a133c0ab83990d6e186c004806b05ba08dc35e94130d1610dc21a860503ba021c081810d0d2e0b5c27a95bf02562272302c6bd0b6f002414e44cf821e1b1a152c06b046608b435681570c7601ac1108233045a41b482690b70d960a94410875902fa429a252c06b021a3fda035c15700d612941cc80090e32133a1c1c3831d1a3e440b68f5e870709f4773838321a1129603584cf046608b400481a305d20a6c2a143e38012055c1cc82d680d7133c1f1861b02ae0b741cc8221046e08b4004941d2a76504c345865b00d6112416b82cb029e0454028406ba6da13d416b829d01f2122c035811b08ea03e414595bf053a57ac03784a506b9031e06680c71be506fe065860481ab3c9406a81be899f08cc0438009099d147e3fd8258899f059c17a44b585fe229c19b441b82ce16da1f1c23304750cde28f84ce841f106c02a83e282af1b8c19b86d1046608b4043800902ae045408b84b50dca1b7410785608dcb1bdc2a691b730e25f7a25ac1a30ac21b7437b854d236e0a6c25a899c8dc70cdc3688221046608b400486e305ae00840d1856105d11b8e37b823a8db340fc7c8828322251a1e80986871ec9055e19b86d10466055c23b4687850642220abd3450cbe1a1c78a8156866f08cc116808700121b6408a86e304b201cc19b841b1fe91b8e0d0811528be03c236cc6d1046608b436c81a100320be411d8d870dee186cb2f86bf09161a2a36cc6d904661b4411d86f70012096414d96408db3002436c86f70a9a46dc14d82588db3002404381670db11b7680d8f6f050642e236cc6d1046611da19bc0872f6201e419b832c8b6f16dc7a18f4e8daf006412c410982120962369c98100f2268a368c10d021e08dc1168ea51fa6033c70e46cd84660b02358c6b12fa11b2e80d90b904fe423a363c6c70d9609fc8398ee71c96250482946cba1123c3c82f89411cd91b1e86a827f223112d600c83ab096a04c2358cdab04fe379a215c42b17ed1ab60878018867f36b419f8ddc8d4b13c4b7542b19b9236b413f8de881cb0ac407282728d2f059c34b42e985d23dba34dc7292d7d1a5e70e80cf1d491a5611d83f5821a0b0211dc23b204a0fd486b468f8e520c0c87e903704fe432a28fc51f206a0a0480f451f850609f486444cf9ee63d5413f8f8688ef3b447d643e387c640ec81082811ead0f8e1f190cd04fa3e32224c12b05ad10be81e8f8f04fa433a204d03d221a0a0c7c743f585063dda1f1c27f05063dd21a7c4bd2f1a0b2a19bc409080a2b52175c40905d50c3e0438a6900f22cea175c3f5010e2ba403c8ccc85cf23dc6c48d7f04fa363a148c0791889035e0678e8680f3035c03c426185a2292a06bc26101ae0bac0ed426181ae03d40038087155229320a2c0ed10cd035e06b8007010e09840a28a4907c6537452582d113f5051613080d701ea0b9c00396d1028a0b4490c89fe828b5b4413082e7000e0c243b284cf061e522c3d1814508fe4a440588a1f09fe0cdc516851f1d15098613082e701ea0c3c3d192910f361e1c90d849d09fe0d3c145948b08ee0b9c07a8449052209bc347800713aa0ff4163434f85ce03d4187879b0f0e522c224829104de11dc3d192912436127427f927101ae486421780070516290c1a7866709d227541fe8bf6885f001c04382d106e627ec93889f881af0b9c003830904c21a5c06b82d506e649c44e840d784c20bac34a869701ea0b9c003830905160b5490d830f24e212743d18a45252210bc27f80d702711a5e13096d103111a5618481ea8d1f0f2c27446858012096233ec4890e3918166788f2501863b5a2f2cc79000e27ea23dc5e530bd0e961d2860488b3369485982051db90fc683083f1040a3b3a1a3c1d50cad0bce5258a4d2552279a176c0070116338a153c08b17cd088e7738e8d05023c3a0adcf6f211e0a0485c4143884a5ff41e685248273275401a834702b62f140a18b0329e22ae409c80090916026c11187371601088e1538ade828700d41a38139178a050c1118d4909160a9c68f4223823e13441768008828700d41a38bc5023e050c268800904460bb69d887412e05088e01a834702724ad45e28d4708f610fa0a1c035068e04e45e280e90286088c573940705da0bcc9128cab0fd25bdc40b8d468447050c01a8347178a056c0048b0329e21d2455c4143806a0d1c074815b04462c0c58084590285088e01a8347178a088c0044381a56a03a43ec41f983f23a9a055c1f901550bc60fc8380830707e40c14287850e0bc233ac1f90e25047608e82f0816f02dc178401f803e0bc2004c00905e10aee0fc82ba84b707e412d451983f21462303c1f90c0d038e07182f08ce707e4390466f83f255fa243c48705e10de61bc82f08cd3)) (q (ReplayFast.packedGroup 6 0x137cb0a8683000e103cb7d811d032e28b40b58a1e832f001c184819706c2266420b89910bbe0dd49c04197800e21fc5108a2f02d70fec22b411d881e553415c82dc80570404044813b2cce585410b840f017201749d697d7005e1a0cb0b81832df601a404384ef02ea4e440cb80b70ca618441e9802b03020474241842302d606fe003822f0b06272caa289cc805701a400383090896150c158802b037e1604be98a2c832f103c9c88101011204ecb339615017201749d6802f0d065bec12e8196837f001c0df8a1a832f09140348196842f0404044840f027602e402e93ad005e5e84b338217043a092413fc27f1dc109260038309081e5bec6ab961503be1fec8e282c90a86269c4d298a71351060e080813b1645040600396fb0202276a063c0c71bfd04060c196fb027601a4124836306a6001c20789cb13ae27649c088470b1247144e8810113990926207836306a611bc23091c50491076e207822c832f076c184832f000e0c4c0cb879a86c7103c144c3d904ff12bc2544183881e5becc5f822d08c21844282861916a104ee207813b317e143422e8461275a060c1ec84c10bb60efa0c1c4e109de05240c18b512fad04ee09d816112cd092606d8007139a272caaf84ea8277001c20796fb010e04ec248816101f20a2428485fb285e12bc259929505be06241248dcb2316459413f83d106c661546008a23121216aa1b1c00717ee286c1fd83a884930b7c0b0800702ea0adc4e8800729de61544f794d30faa03a41248908865f001c397876514b226c42ab9187144106fe22a8a2281ab06fc06a42079f92081c74b430f810e3f4446142f38b8615141e142dda1ea397c0688ef684ff103c248850918be446c25796c0845b0f741ed846128d5088604589a2839307246788e6483df28440458ce081b309fc06c82d482df1fc43b487e50abe14dc1b388a32cb2161a06fc09f073d036611686090bb2002c01d85ed044206e40e986f30df2037c06c90b50c1208b42ec800b007617b411081b903a61bcc37c80df01b23b7c102906d0c121764005803b0bda088411681b903a61bcc37c80df01b236f46dd85db098d036606c888f02de0fcc734416fa5460364155816f019e3c2a0b7c16f03de0e92161c53b1d7907be1058d6f1ad614ec6b0416f8416358c6b6853b1ae1037e2ec800b0ace07bc116860901b23b7c1f88141045a4a8c3048edf20ca05bc2f681d30372176401d858b07d6390482590ad01be0d9c02785370e4e1fc206cc2a504160362152cecd03fe3c2a13fc3250c1208b411bcea51ff6082c7e941c999e20722116c5ed0bde0a5c2f842218966088437b85ed0ce60a6c3454221845a176400582210c120c944bb423383fe0ee41d98ec70a7637c2116c233096619cc3049515058608b4043816712ed08ce14d85ec845b04ac0f54221856607ba060c5630181058e0b1861483eb30ec04589de83630f1c2e341af85660e920b4c2b503e9058e271861e81e300245f597271771034e24b829b0cce002416b86810d7a0bfc928872901e2055c0698e7f044a29ba0abc18f151103c600482d705fe49443948115021e0a6c3b997df09f23f5a069c6d3061e001c5959899167101ae5f78bb9150e2e6c5f6402d82ae0e64016806b2a7a0a6c078406b8516055c16e80d307320024199816301e201ac0168233046e08b414d8169223e148c086805f021e067c02d891482d30d041488bef150e2fb45dc8b9b1391058e07880d300d600b40ab8399046608b40048169010e0b5c27a978d0ea603e40b1811707dd065604382f282d300240ab839905ae034c906415f93664aa44cf40f1805a0be40358233045a002412c87fb022a08b4119802d05f200240788258826340dc09890f68223125c36140d3805a0aa41f1406b805a002403580d305520c02069c22d02ae002411b8233073200b4035828b02d21474323811101a6039432f82590536169c0ca815f05222724096847f17da2fbc4688bea832b021c94a81a3021a10244e6866d02fb0fdc4e540d3a14643d40698ef68223068432f81990032043c08841698012055c2c8858d0539044608a847680d7055c31d802d05ba153c145848906661c6c3318f14805b00b4086806a805b08cc0168fac80bf27a414e404b817e2452016c06b021a1b340ca805f02ae01ac410804b0a7205a41cc8221046e08b401681110eb21d843f2817d2a7619640d7906d214e42dc2dd832f0a2906be0ab83990a7208b411b882102221d843f2817d0d16109c31e81af1136429a0d7d0a706c642aa0bec1570c4a1aa42c2855b035d00b60ab802d00be01ac410804b0a72088411b817d220618f477e80d321fd05f68408efd00f6345c8f391e4805b065402f8157009614e40b4839904420cbc0be87610fca00b42ae880d21861aa41b3941d2a7619643fe85bb2c4238e2016c05f02fa1d7c3d7819502ae012c1cc82a50d52507434584270332226c01681b106c609fa152c05f02fa1d843f2819502ae012c29c86250b0a14442ad836706c606640d8827f8c7a071473241b1838a39aa0d7c29b033106560358233009615dc11689e900be1a12098d05b02da3bda089c00905ad04460be8d171da9017e0ab806b0c36012c119822d0362069c82681a1073210d4098404b80d6055c1cc8221045a0024152804b00be0684088861b094a) (q (ReplayFast.packedGroup 6 0x21c06d809903a616542cf850104d214c40b282ad026a490c139801b076204020b2c5c90b7a05da09ac28b110602642cf850103a6036c1db8017091e021c1569243056e04062df81768133036c04c8883002e021c09f93f5239e45cc311851b017205dc2b981bd016d036e441801703b2036c25887332301036e8ee93168133220c14580170b3a16a428091dd0d3e005c441859d0b260a2c25f85010a6204d424783b70b7e021c2798177047e010409480db020226f4a988098826b45f41d880890741036e00b8883051612fc2d4859d0a020c7c13585930a62123c1db85bf0d3e021c06d827b02ed036e04183b0802f059400383090d3e09bc247825b01b65bec04381f304a204d4510875b145e290cb8a945509a6005c13641358daa0efc7e8813484a307cc0b280070d3e09bc247825b01b65bec043987108e202fc7969715051613720f9c165000e1a7c137848f04b6036cb7d808703e661c423880bf2abe3cb20f9c26f04b607cc0b28251000e1a7c24780db2df6021c4fb89f913e627d400b9455067209b6136909282cb09bcc2296fb02ca53dc05f80871e6109eeb3b8f39110505960438009247a00a415d8fd1047e059496a426f92da4b5c25893f50c1e182c5d185a30822021c14d810d022a0e443b385531062600a128c29f0612094420892d709624c5cc2182fe84a35bec34f848f010e096c128869f091e096c06d80072df6021c136826f154a4372137c25b2abd09b6322902a84b71a7c26f83df12d20a2c1e54251800e07cc06d955f139a273c4e589d1002e424a103c05310cd076e2e48650830712f4256855504b5013e02781da825304a420f8ff082e305c4128825519ad05c659c8257169904a60b8985b025205c4103887711ce04540168182840f05c408a8d9082e3374422e84670726152c1c788e702520d7c0b8841f010e0a2401682191b66081c45d827b05a25e34136826f04fe14f41d785b9080e01ec5fb83870fde0cea13dc02d0012108c21282d704f61b9c136826f04fe16e41c342898a96063443185f684ff35646b982811acd09be6c18de305023712136cddb1b020a046df42078c82163c25d41839aba365c6c983af030504a6233845d025221c41138599072504a61f2846708ba081c1c9854b0bd604a2103c1d1040d096e3809798840f5f8c0208fd1046215fc6d9817110d60d7c0c585171b6a51cca5682312cee3734020818b0a6612f4256870304da096c31282071af5096e020841f08d21174c58825a84db378c31882071af9096e80a825716dd081e6d88dcd03563a7a0c1c41f1b2636642158d7e82eb257c0458560825308c46e8402980520c9409483e506fe00a419281750b8600242a8826d078505d6014832907ca1112094c3290053096c2e1800900520f0c2a6855102520b6c09ec2af058104a612d85c3001200a41e1855107ca1b141034029852a096c09e80290f0a0f940ba8129065505d618e8444827b096c2e18183011e023413f8295001617a4137801b027a0a240ba82bf29350a2609e825b0b86060c00586392af6348c335413d84b6170c0c1808d04fe002c2f4826f00360f940048b4f0de2002418e85d529f2197c09e417582ea0f94004842d1cee143c236846b1ad218fc32486070ae909fe14a814c82fb05f42028a1684df0634004425b80120f9412d426d852a0c4212dca271d4902a636080a908e9092636095948127021c049424380120a542f6422f8b86060a10ec185030e00341a841f183e23ab210bc63700165ed2106c2e50b4610342499257007a48dcb9641f1a68652b474141db83561baa0e4c069139106f602081bc8093164c02441bf918205da060c1750181065e27182fa8327212411e4183805e00220b5c6d50516129caae865f1539049e36a9317153213a49fa869f0d8618ec37e82a9024d04f619186fe81c70024071413b85160ed209ac25b2b9d047635181928203077439840d5ae5e121a064c96b0271005e1f48339002e033c064813d1f9903167418238802f005c06281f08173230c12140b3834e38b201fc38b005700ac01f89c92df6135201fc03f081e021c00485db0c2e11841ad849f317e1fb41ed85c906523f4432b83c30aa22d3a01fc40f007e00242ed861708c20d6cc5f87ed07b6172432180d50a960a54317403f881e00fc321822d095202242578ee0807f1a0c20796fb010e02e406a803f0112585c05b8d5704fd00fe20782890d0602e406a8087020202dc121803f0cd200ac20796fb02ea1184237835903b6172428384b10166166c2d2811c816700ac05c80870d0603540808669150e2f94015835317be00ac05c80870d060354080866906a6103c05b800b0486541402181350166272209accbb198e1d4459f826d0f6d04762bb820d0d160c1c332826f026a04ec08e8855187d04ee4c48acd25d60fe209acced142a4bac66e411d826a52d44ef828f1871040620796fb1aae08b206ac2f3061d02e605c97e30afe103c063c0d51cca072406340b983a6585cbf0402b881e12a401582170202103c09d8089017201749d6802f2c2e599c0c196fb00d20c2404384af2f92190c05b83bb2d420c1c0df402b842e0404207813b011202e402e93ad2fae585c355966703065bec0348309010e13bc0ba9615005612b425884b309be0d2408e848f0a6a1a7413b8da2823b) (ReplayFast.packedGroup 6 0x145c29094b9011102a634a802d09561ac402c829b029a125c0438275251e146c29185270d3a0224054902d0b5e0d4c1bd8377003210240d880f30e45016614d814d092e0a2c093805901560a2c24b931b05a206642f185e90a1e02241de85f3055e3f4419a419985a23f4416880ab092e4c6c14d814d04060abc11d8199057f096408697e881570a6c8e482bf05a2165c10e85f90156146404c42bf85360a2c24b8127029a01660f5830100b10a3618187290d1e4a3c1a04207810e001c04581f519ca17947ee8cd480b3021c14d814d0516125c09382d1057e081401680d7252a043402c4205951a001c04581f519ca0bbc2f240d78966113202cc29b05a2125c15f80d701f200b4255931b066e09d407288f704e6016428d85270d3a057400d800d022a022423a80a700ba0a34102820705063bd406890f2840f3abc0689030840b388c1418e5c81af03e414591c9001e0894161936d01ae045401d920b040e128a06bc0d705920b6c067820485b739741408e4685933bd41408ee281af382c06b8f68858704340878570857f0a2c24b812705360534168808702ce1ca418180591fce22647eb91c9044a0a042b8810f1e950af60a78050857726c40458b56857302340fb416d9b1a36546c5816d1abd06ae0d582588563021c47f8112855b150c18c42a7936226a417b89b2854b01e4003898713364bcc4cb4297800e0af451640dd800e01e44c3899b130a037414d86d284cf04b40d1872915ce1ad2128c087141631dc66a81a304cd08168508281211506a600380870372279451e830d13f105be043829681bf4a8c0d4816f30b6094406f82051db23b546f9853b1d6d08161029065208a419c71983af1145037e76d80df1c810a5e5058a0d1f6a277a134c269142106a60b7845907e20a040d44289851200ba147c1d704c50a262d98d22825f05340894097af22127404b408f825e448c263808f040509fe5f3808b1391048e13f81230b8109fe2768988828b1bcc37c854705160474234914b0911047692480c12cae0472077c0ef0289038607082a92bb61c7213dc54923a9017602e94bb079a0d72092ca15142227c4092898884df0d14a004269810e282c1348a14811b448c046823c84db001c04382a684d3563c50642678246099c563912922d24cf2133d47918c1096e566935719d908ce043800700f2265c196872f06162612110c08719c203c43b241b99482001c66c401d93be284400e8a04831b45140b34185848a336c10582a51e163bc406c92a3030a088477e818d0a963c1cc2d81b9058637ea105c20b30b6033c7344221808a08820c2c1850bf20886bde822283ff002412e829c82cb0fa40b241a99b363d820b7d2a301b208841198d9b03fe3b0c77d985b1bf2094475d81a902de3c140e985f684a306e410e423381b208849518ec91b4a3a041408ec130b608740e981b9046508860fe820b0441090e19282d4847302ac04c4221a10a08e47b185f9254641fcc2d82211c6d08e6951907f050241c4c2d8e37043a08860d081d30372072c841816f208d07e62fa860c811b02348c641f38dee0d0a050c087000e25c40f780a103e9070604381b1133e268c4d089a909961df20dfcde51b7a08246d6404f9fa63fec7fb8fb7009e38720dec16d1f6d06c659d8007135506be30181f905560abc0d741a58b920a1c2948774832f0e6c2ff83e7233e48d2083d0791c6a0d9c83d40b38166041a0c1c5bd0911059626d809d16ca2d1407487bb17b9044e16d811282a700ec1b6410b8216031a09ac52f19dd042e00389b1133e519c4d940b3816641640d28e58816706cc0594107a06640140d68e228203001c51c8a3b2552278a06dc167018f088459d40b9a07e40240d68e268157088c102911721a60a047c94099a0e63d94140908881130a2c294811080b3125cbfd827304ea5f7c10d869d2451005e40087ab013e55da008c01700220164004829704cd016600b8c5d0023016425893f5262e137c25680110046026400b869f091e021c2798513015621dc14d85ed2cee18a48be8089018e140c48a408987aa02240a940ab8022016425893f5262e021c05c81770106446cbdb980280b3004424780870a0e016405580b902ee020c06d81b102165c2c08040db8022021c05581770172020c34f97c127ea1b7c0fb40aba056123c34f80590a0e460405581070d4902be279813f0e8902ae04c80110046005c5c381be80b30044011809900b2151cbcc40598022026404381831b760f2402c829b2a21016609a819703be23c412c4023810e036a008c165015e123c00b81bd0a0e10542df86d5010e02ac14580990cf21a7c5bd801117620164011963f0726065e08a918082cb123c34f8b7b01320a2c00b85bf0cf20192057c165091e06f40558017010e065c11c85c309e616fc36a80af24a1065e0cb81bd802e12c419893f4832f026404381bd032e19ec0dfc29b0f2106f62478507013202ac14580170b7e21dc35e93f70cf2116c7f884150ada0e4a0b2c48f0d3e2dec1458017095a108c1e4850709360594094841482cb0f2404c828b084215bc455829b095a460409a81150a3d02ae247869f16f6005c05581c127ed04d600b869f091e0024a2d813516f602aa09ad23d0132021c121843c820305940df40db89c258c204cc883076e0a2c00b869f091e)))) (q (q (ReplayFast.packedGroup 6 0x12c11580888097021c00c816705aa003c14d804523c60034b1a86a902da003c0228019010e059c35c91e301ee5e3424b829b2b5e046c10d82d5005a5f7c157829f059a013a00cc00f008a0a6c24b828b09ea03e402580792fbe56bc8f1978d0552100c95b9871002a006c00680fd2ce20b5401686b90d7a045429280192ffa050c1ea864e8113029c11e4019810e04e4135801901b6095c08540798536003c022804b00cb053437b97df23c60b441578263014a064a025d635001a478a022c00f0096155414d8187005a08643b99861318a1d9c8e486bd0532125c022829f05a2019403c808901f20af408d4089810e059c0278ffb00fb3fdc3188fd280f30a7cb8582cb02560e9c03c804e80cb12c432e8790808b003c14d804b0ee6618414c8667092e021c08980450d0203e408d809900ca036c0d887230112001c98982a1085226a2032c099001e0a6c0259861092e1dcc14c86b90d7a011407c811b09ea044c33c86f90aaa58d4c6291c90516021c0548b8527ee489c032814b0b8a01f409484188153021c09c820504aa01440a790a28133003c14d82990096044c02298c50516021c54c81a3060208142a190a280fb021c0a9805500f9012e06382f50156012c31280a9018e1aa400786bd053202e416884970536361c1d583831d66021c08a81670132389cc3880cf0215031e05480b905a202ac0258625021a3eb40638ea481a761c40d140c7801e1af414d84970d5236747fb83ab037902e60078299015202ac0258625051602e41808a99022502e600786bd05320a6c24b80870d5202e44538b85040902e60ab81308097012c08682990536021c0b3826b01a5026605c8b8d013209f40d38f9080970a6c14c826b05ea02ac054802d047a003c35e82990536043c025851f0536125c1d582d1102502ae054800f0d7a0a6414d822b0156031c0878108818f0bd4055c0a90456003c14c829b0516021c0868167018e044c34080ab1532034e0ba82e88157021c0b382070155031e14c808702ce0434054822b053661c40d180ab8a860ba2054cfd1001e0a6c14c826303e602a2025c4f509e2012a054c29905a9015e981805681332e3413e8f5d0366381a044c0870362022c0e04045801e07ac069400f85320224007804507e90226007804504750166043841a801f011400781130536125c154970b00b204447a686a1002a066c04c8345010e086c13781670346022406d815f0575022604486d881330a6c02c81110d42125c7a6801503360d142398e9d001e044c154970b055e011416a802d0226021c36c8099241a4e4c08a83932aaa08f4122810b011302e419082830366383202cc00f02260aa4b85978d05aa00b414d849700b204e4044911f0a36148c293869d0b5e04340818ba70c3a0f046ce94ba8113011400781130552016435d970b2f1a0a6c24b809909ea03e4a5c827b0882022202cc5a3001e0164054811305525c2c3268045013210240d189c902fa0652054c29b05f2011415f4099810e059c23b4059801e044c15780450b460a6c17c82d5005a08f427286d6808b003c089804505525c2cbc682d50432089414d876723920a7c016849700b25f8c49097e100a20e9c220800d04ee148c34e80990c4a168c02784f501f2092402e91c30ca9026609c808900f3021c0b38079168209547e94059801e044c02282a92e160b54112829b0ece125c0438111068a110402c808902ce3f4c33581708113068c18d82ad1391016614d8767092e01140888345088211cc007811305525c2c16a8219044a472414f802d0c4a195c1f0804f03464e4c4e480b12a9a065408082a705a64c7a027c08702ce3afa022c00f05aa089414d91c9005a1aa402289210222043408786a1122a471c0274045808a003c16a8219044a0a6c3b391c9092e021c22080990446056c02c817104aa095c06d866a80b3044c14f82d5005a1cec1c48677222e21448824045801e0b5410c822505361d9c8e48113053e00b4312804512420264111815b019e022408a8e4b1cda0a047064045801e0b540168e9d0536125c31282190ece4724089829f008a02641118059022a02267f788511ff5016600782d5044a0a6c74e8767005a195c8e48087113e104caa68050808b0b54112802d23920114086810f2fe2195c04384132a9a2452007c29b0112003c168821d0a3202aa007c0590152494409c829b01121d9c5cb814d010e228400780ab005a089425580d7018e0374102872881bb43f486582811f11031e14d849701d2043408188e71cde4a54b38872901ba29bc13389a281530a6c044814d018e02a4490839d022102a614d8089018e228400780ab044a056c14d8059029a021c05440aba39202aa063d1c905a20aa415580ab8b2e17e411c408980b20a6c0a680890db60b4435880ab02f636b406382a9055608ec13281630669031e04482d1015605ec02c829b029a2e1409c824b04c6406a03cc07918b60d82055c08900b20a6c0a68087036202ac5c280c70da60a14003947916822c841c08b38818f2e1414d814d010e06c4168828b05c6068c06389a90c025472055c2a90d2902a60ba82fe81130a6c0a681eb0d62016424b8087005a12ac05480f3033203e411d80ab04ea146c293869d011261745d394bb078a10220ccc10d251e0b02079c29b029a5eac14640ab892e) (q (ReplayFast.packedGroup 6 0x3bfc2dc84530eb21dac4488f4100b701fc053800d03ca0a7c13940598052389c70682831cd9013e1928009002604cca568323009d00ce0148e1d005a114c7fd402980525b94019800906460c94027c0131f8e3eb40fd8fd28067003c14e8029022a013cb72810f002606840eb81dd1f8e3f4c7fb8f511f5a0bd401981fb26e25f7c0168759053e1e9c7fd404f822a043c01496e508ed00a601481151d4900be0098335005d00a60098091009e00b4014823d03ae01e2027c0290122004c19a8327012200a4009828f066900c6007829c805f00b411e4029822a00bcc1d97e3012200ec014802d03a21d9c0c58533009e3f4c7fd8ff71fde16e43188031075e028a027c02f00f600ec0e8818b0a661d9cb1a8091307600a401697e3013a04547fd805900fa013a02cc02f3076024401d8029005a07440c58533022a3fec2dc809d00f61b9ca4485e0809f001c01680090026021c16b829f03d2013c88b82ed0116034c3388ce0805f004c08a8fc68053175c0098185216a050476f4013811e004c014805b05a2087c1098009010e00bc102805903ba0c041d34059802600a402d802f01f20b4410c821f042601748068dcb0ea615bcb108050805f00bc02c8013001e00a402d82d1001204b402f825b0589017e0178059002604b4268802900b60b440048123043253ec40b82510fd2489409b80e9087e5f7c34d40598026003c014805b05a200240f08124805f004c007802900b60b441524013801e00a402d82d10432084c004802f00be004c02c80f900c10166014800f00120a7400980930a36017c014805b05a200bc2e486d509e60864016821300121d4c0ef8275021e016437c82e70571004e04985170052016c168802f0c42004c0cf40938052016c168802f0c42004c9b5805b0daa00a400482d1005e0df42e480db00be003c10c821305fe01866e587530539017e01785c90052016c168800900c2023c02f82ff01b5023e0148079801e16da02fc51b0052016c168802f201a087c10981dd04ea2454014821900c2016c02f82d10012043425a40618052016c02f802d01ae003c10c82d1005e40342e480090516021c07c829d02aa0434310801b04e6490c06084a10b36083a02fc02f0b92016c01482d105161be42a38489023900be02d86d5001e00a4004829d005e0774168871b0d4609d438f84f304320bfc02f823b2802052c0a2405f8052016c16880090daa1c7c17f9657001e0a7401781c703ba1c6c351846f08e613cc145810d00be138c73b961d01da054426c405f8052016c1688275001e086469181f72a2a0b02017c05b0daa003c014800905a21c7c0168213010e1944017819118262f1424082ff011627f41518a0e80bb00a401682130ca200bc09c405b82260aac014800f055e0864047805b2d7a017407c806080b7044c0148009001e01e4345941d011e1a9c14e805b00be07740d082b3055e0dbc20f8427008e0864016821f04260a2c086843901de2454bd98de51af20cfc1d78ddc80bb044c15580290012003c03c868b0916507404786a700b6017c20f82af043200b410996bd05d2361c23a80612726068c481805d0caa1582030c0090522024c078813480b7044c0148009001e01e4345848b283a023c353829d083e0abc10c821f042607140cf80fb00b6018448a8475021a361a02fc0290012003c14e82190426017c3a980aa811f00a4004811300f20aac9e286b708e6003c345848b083e199c15a82b30432087c109829d017202ac3a9808f01fe08ca055c02902260abc10c82f4811f00a408981ed055645640048079001e5074047861d0d164f143518219043e107c23986b70916084c05c8159099212bc14e869308de13cc33380870ea608841f783d907c2529c336408f8052002408980790556003c9e286b7042607b414583950aa60a742d0802d010e2472017c0ab2222443c31590b0805300a406381eb0be201e2014c02901b200bc1918078805f036415a82b30bb6023c2ec8555001600bc293800f0d121a3437c845f0ce9023e2ed80d9056a0acc01480f30df2003c22f808f01060414a8a952b0159023e06c80f3001e1be42ed82b505660abc0da8e772a2a00bc6918d870152023a079c0c705a903660f580c7864600a607980290be203cc06c80c7068503ce01480f2818f00a406380f380f207aa063c0c7001e545412f40c7818e00a407982d9055e090c06c82f481e7107c06c86f70df206fc0d740c7883e0364041816900520b548d084370dee07ac15582b3037e0e92014c029018d036e145813f0cf9031e00780c7052a04ba063c0c701b20d0c06382cf2c8a097a063c325027a01e41928323001215fc11b4079818e086403c855905120b5203cc0c70432085c06d82af041601e40ad40db818e0abc2bf8222818f0abc34a40b989e60434087805f07de2452055d115216a189c31890b68153371c6d5827d1b09029613085e4813313dc008812c8113118ca06407983961462032c29b04c5015e0ed823e8097072c1314045810e10ca00eca0d003a283a00cc1852131003e022800f0536478c006963500ca003c35e8299001e0114bef82a92e16478c07b800d2f1a56bc00c829b092e021c0b3811b0d72086c5d3804b0272367417580571fe9012e022829b05f2189416a802d001e0a6c02297df23c60034b1a801b055e) (ReplayFast.packedGroup 6 0xbc08a91e305e903ce067804e81e3000c1318210812b12bc260809480d7000c03540ed8312000c5f540e980ce035a073c0030d922f32013c02700062f7a06dc0030c19035e0018258819f000c13f409380ce008202cc059019e021a042c0a100420d940194065970a40ac1b58065092e1a7c14580850d8613a42d2863b02760adc04780db01ad021614d80030d7a01f403280590516125c09384f3075606ac03d406580220194c38804f8006013a032c0030516125c34f84e70d860f2c09f824500225f7c042806504fe001c138951d11590216001879480c3000c5dc404b800619b2022d09f1c7a0d9c84d403580062722005c0030069002602e800a800700b4194800300120f94025400b80b201840494003852a0024022866f0012002c2cc8002801f003c0424057801e015a072c00f041900de007803681c3003c53540df801e15e206ec00f08f5036e00782f0816f003c05b401f801e007a06ac00f01a903660078e8281af003c31640d3801e18a2066c00f1d61031e0078e92818b003cb1840c3801e08fa060c00f028d02e600795ac816b003c27d40af801e617a056c00f300502ae00785b4814b003c06240a3801e4bd2050c00f21c1025600787008127003c8174091801e0902047c00f02ed02360078df48113003c71d4087801e3bc203ec00f21d101ee007905680f3003c8774065801e431a00cc00f1e61002e00780090032175c005822f03e1018610480508033003c00c80088003003c000405f801e094a02ec00f1fa9000e007800280b7003c8764059801e426202ac0430b59014600790ea809f003c7f2404b801e2d3a019c00f21cd00c67e8801c805f003c37e402d801e3f8a014c29900c900860078e54803b003c04a401b801e0062009c35f245d003e0258325009600cc009808702ce003c00d81a3003a0b54014802104d100a618d804b00360074b0787a32522500c043816703462732010c5b303c6080a00ec04b010e059c00d81a3001e00741688021141a2924ba089fa80430074168804b010e059c00d800f040a00840438205034607bc4f881f5142a49ac24e95e88043216414b401d8096021c0b3801b0346003c00e89db13ae4c244ec401d810e0654506401b8096021c0b3803300260a2c00e802d00520b5c1588021278e0204aed8015003600c48a18181091100a600e80330096021c0b3802d044a00a402880330096021c0b3801d005a0b4409f936f0516053c38e871f2a6a11a42b58031005e0604199402f829e052416880f9001e0a2c086803101ce05fc05a93690df2138c06e80a1152100b609f801303d60b5401093c7010217d42b280e1043a16c430681d301bd0076025808702ce00cc017801d03d607e416a401d806600bc122804b010e059c09f800f26de00a4009802d05ae112415882fd00424f1c040834f2bb62b6c01881ff079e0f4c0ec8089098e1324027801d062a1e8c948831b09fa4c4c633404f8096021c0078167000e022c0f797b11826593c65a402d8096021c0b3826d05a200b4019802f048a021c0078055141a29244fd8369062a0b843cd879f0f0e1fd4899884f277a013c51e40558096021c0b3800f05a200cc0178245005a04fc02a979f0cce2a444e4831510b21e7c3fa805902f23ea45d48693178a05ac38d4059801e28b202ac08700aa05bc0f74055aa3a06a2027c6672f3d012e019802900263a947e38e1d009e0a7c06180cf1e3e3f4c02582011f5a00b47fd937d0ede1d74c1c894d2e9247d47fb404b80663a940148e1d019e3f4c112803300aa004c025989280ab004c00483233125013e0098fc700663a94027800903fa142a027c11300663a940148e1d03d6013c0618f1e809f1b9c0148e1d00663a940278225019e3f4a027c02d1ff600a470e80131f8e00cc752802f1f5a013c7fe80291c3a00cc7528087116603447fa404f92823edc8fa8ff70366189c2ee40338052004c043804f00b2015401981eb022608ac01686e71f8e38747d68fd32dce3fec229853f0eb21d843b5872d1122452478f86310c5618cc7fb8ffd11ba3fd2019c29f00b2015401480131fa208ac0168fc71f5a5b9c7fd906f006501667e8823080ab01647e8822b009e021c0b3800f115e043402e868b05a209e402a81a304d20a5c02d82052d79016e0d1800f010e0b7c0a7805b00bd01567e8802d00b2003c02e868b0df208ac027936f0de6043445782d104f202a404680a7022e58fca8a9109010e059c07c828b006201540a584c72a5e0e8c3a994b90a8e4fe4262852c80ab00a4043871d01b616842a3891d300a0154217405d915e0164027808702ce004c245805d015e478c37c831680bb013c0438167021a122c457910900b23f44115801300ba01fc0a4814f2dfa12c437c82d723c60b2a02ec1a3001e021c02e82df00b628b4508805f90b2292202ec48b005a03e4009828b08f21194259866080b7068c04382df00b628345148a4d2bca4bcc052405b8346120433391e329de0ba412786af019a325202cc10d00b2017408b823b115e3f44027808702ce03e4007827301ca09dc16882a90a36149c0ae80db2aaa068c220834b033a11440dc97271485016602e80591fa208ac36e80130d0e08ec01682830a823e4c72485b90eb21dac448805b1e25017602c8fd104561b740098687047600b40149043222e))) (q (ReplayFast.packedGroup 6 0x6201dc2fd01cd00de06080e6806b00dc0054005800a5d52019c00508e100c600280d08037001405c4013800a2712007c00513b5003600289d0801300144c14007806a001600380a3001e002400d800d09ee110c063812d05160024011849b00090036012800d001f006c00484df000e00840b29331010900360068009001e002c00b801b09be121400380a30ba6014404c96412e4a47b400995b4801b0024007800b002e006c26f8485051613bc27b8007001a00fc05185d3025a0144b1e972507da130c022401b8066006c0058009000e0264076897126561f4441d960b0145006e00380a3001213dc019812d0022005c1db8667004617444b8809d01d600cc00584d70012001c0518401003600c4c5f800d00760084076839b00221f4c0368447032d00ee075847d30f202ea019c00909ee001c04c812d027e00cc059803a80af003c00540558862039a029c6250451002600380a3000e02541ff800880930a6c0764009800e025426884ff000e025406780850fce464c02488110012039c9f4806080931fa4912811f2679011624d83d680870194005401b87f662b2002c01b0009002604580088083006c1bc403d80362d4201cc01b0731009e1af8348803f02a400389e0803b006c00280c480131344003817300c2021407a811f091600e40768481102e1a64a4b938d2e4e1f9c3f487eb00da02c400b91930f0e48943fa86e10036138c05a935316f21acc00582df0cce4cec2bd801f1d224a5c1498027003a03bc0c780088073001c0428061007201ac0368003012e002c1fe80248073001c245837300ca005c0058235014500be2be802e806f1044013403380360efa017c03701ad00a602c8138803b00f400e88210aa61a441a68073256a037a00ec02f11ca043c21f401b9fa2009404f8086802f03544ec400d8816009a004c35700c5000e00b800300be19440208009001a0a2c14d80d3010600cc3104017801200340208681044e22bcab091e301590026001804100123f4400e8599002d002600486090035000e1cc8003007200a41cc400380820a2c2f1852b073252b402e864b0156000c0244041805e0e647e8802f07320104055864b0c92075c0244041805e0e6401cc009042e0362019c399005e19e433f800d03da011c2bf8215050e14aca8280570ade1942010c9cf000e00e200bc03300aa005c022864b0c92010200bc05501b600cc037804100aa191402880670042014c02180a100fa021c02d8017083901be02a81cf0155019e02a81b7015500ce7e88055015600cc0e5801c80b3032400380cc806700cc022c0db00a900ce01980550c960112019c0550066016432586490e55016621d81c30b9a172c0dd403382420d5c1a983712a4a00ca02acfd100b20224046824d0136027c052405380fa00840d6807a8093010412e803300aa0112019c0210066032c00c404386be46cc07040418722038a01fc353004d00ee3458078806f15dc2bd93b5004d00c624680268057008c1db854d25a2060c9af4025858e028a007c031004e00dc0078049081e00ac246835330220092018c35f006e003c024840f006200ec272802b8122610c015403b80de097405b4037807e103c8e2800f00920244207803727fe010c1a983ac806f5a84013800f0092023c010803104ba03a2018c00f009200c2007c037081e019c26f8ff10082009c01d800f04ba024c06b400f8156073c0074037806e012401f80c28077019c257840f00a60f641ad803a80a7014c01dc03b00820124207807503aa073432b404180ce137c7f8840f06a61234b5097e3071900de03384df1fe212bc01b939f18be5a8201bc40f006e01247e884e5044e0d1a01bc041081e3f44053822700fe00da071c00f004d000e001828e81bf000c14e40d580061cfa068c00303910336001844e8173000c54840b380064052055c00304c502a60018c34814b000c50340a380062f8204ac00317cd02160018a8680ef000c183407180060c0a036c00317dd019e20784a8809301b402480710c76103c03340718092077420780490c7608b462f84af07ae0d6cc48864900ea00ecc21802b014901b620785070232103c024863b00cf624401391c52d8e0212024c40f0092585401391c52d8e003a02bc7fb03be035a024c40f00ed0116010808701a200ca01cc00317c500361cc828b01e60a6c24b802f0cfe19e403280950072003435c805f008a1d9c02497870932125402b80f10c8a173a022ca7901ae0e6401780b90156037c04880d5008a0e5cb2f8a8501510116059828706aa25442ba403987320a2c14d802f00ca1dcc048803914f20394036807112aa0454071804e80730e64017877300710036013829b073200bc33f806501721ae402f80f301ee1d9c0c5800d23c6011405180cc808b000c003854301ae189419e8301008a03c408380671cb637dc3928e5681ef0e6402f802f0d720a6c04880a310260e64048805f005e1ae414d806501ae03cc05980a396a2000c1cc85e7095a00bc33f8679050e125c032828b017202ac06a80a3060e03e423a81a506b21b3a06ad11f01a902ce001833d060202ca079c0030536035c03280f3247229e4999868316a2009c18294f7017e1ca403381151c05035600197df056e4b8413b978d01aa046c23a83592ffa063201cc399005e1a0410d80390732) (q (ReplayFast.packedGroup 4 0x4006801709c20094004800f004600ac00e85d105be17f4002961b0025000e14d80ed000601dc00c8014801b0094006800b00a2012437386a90ce2004403c4015a1ee0764851400b8002003c00a8384800300b408a80008007002c0014019805e000a00ac05300050006000800280275c14001401180b6000a007c257000500362e980028013100400140058c6a000e0038003009600b40b080250006012c02b802107d200140078069001200cc05f8f351e7a011c01a803d03ce005a001c013001a03b40018017000a0094376800e801b0034416929128060092006c015002200941ff97cf0cce2d9c338800d0052005a00ac481000a51140074011801e001602180ed000e001424080110546006c42c801e80230064022803700be00ec030805d00b200fc02680bd002a576a002c04b0032001401a9842800b004407680310032005c02b816100aa091caa087b3004e028400286992e56003200cc04f00ae0062018c039004500a62718040801702fc019803100ee002c7558f328017189401440038006002a020c0e70082002a01cc039001500f6073803d00150006312800080370a7c00d40618102039a02fc0af01cd017606e80e680b71894b204059a78a039a026c6130015011e14f8070808b0134073403f808e039a00cc033017e) (ReplayFast.packedGroup 0 0x1c00580050002003400b800f266601a400140058516)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35438 : (runProg 6 (evenMask 217) (s35438,get4 s35438 0) p35438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2168 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h30 h64 h72 h76 h78 h87 h90 h91 h92 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z7398,(R u1 Z3 1)⟩,⟨Z1101,(R Z5146 u78 78),Z1101,Z1101⟩,⟨(R u8 Z2065 8),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2801,(R Z6739 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z225 65),(R Z4184 u78 78),(R (R Z7617 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u26 Z1317 26),Z5221,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2248 43),Z5720,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2984,Z6904,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z592 76),(R Z4474 u91 91),(R (R Z7829 u64 64) u128 128),(R u76 Z592 76)⟩,⟨(R (R Z1620 u87 87) u91 91),Z5308,(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5807,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),Z7024,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z922,(R Z5057 u78 78),Z922,Z922⟩,⟨Z1877,(R Z5451 u91 91),Z1877,Z1877⟩,⟨Z2648,Z6206,Z2648,Z2648⟩,⟨Z3566,(R Z7263 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7438,(R u65 Z31 65)⟩,⟨Z1130,(R Z5163 u78 78),Z1130,Z1130⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5584 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2838 u87 87),Z6781,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z267,Z4246,Z7665,Z267⟩,⟨Z1477,(R Z5252 u91 91),Z1477,Z1477⟩,⟨(R u45 Z2308 45),Z5744,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),(R Z6928 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z625 45),Z4532,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1659,(R Z5353 u91 91),Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R Z5835 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3262 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z989,(R Z5077 u78 78),Z989,Z989⟩,⟨(R u109 Z1931 109),(R Z5487 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,Z6304,Z2670,Z2670⟩,⟨Z3617,(R Z7299 u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R (R Z7485 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1146,(R Z5180 u78 78),Z1146,Z1146⟩,⟨Z2205,(R Z5671 u91 91),Z2205,Z2205⟩,⟨Z2872,Z6825,Z2872,Z2872⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4322 u91 91),(R Z7700 u30 30),(R (R Z351 u72 72) u87 87)⟩,⟨Z1513,Z5268,Z1513,Z1513⟩,⟨(R u109 Z2325 109),(R Z5763 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u92 Z3098 92),Z6960,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z747 u16 16),Z4582,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,Z5381,Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z5867,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3451,(R (R Z7172 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1021,(R Z5099 u78 78),Z1021,Z1021⟩,⟨Z2020,(R (R (R Z5526 u23 23) u87 87) u91 91),Z2020,Z2020⟩,⟨(R u113 Z2713 113),Z6514,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3677,(R Z7327 u16 16),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4144 u78 78) u91 91),Z7567,(R u65 Z130 65)⟩,⟨Z1245,Z5198,Z1245,Z1245⟩,⟨(R u107 Z2228 107),(R Z5695 u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z6863,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4380 u23 23) u87 87),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1573,(R Z5289 u102 102),Z1573,Z1573⟩,⟨(R u109 Z2358 109),Z5780,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3147 109),(R Z6983 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u76 Z810 76),(R Z4648 u102 102),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1840,(R (R Z5421 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z6046,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,Z7215,Z3496,Z3496⟩⟩,⟨⟨Z1042,(R (R (R Z5130 u78 78) u91 91) u102 102),Z1042,Z1042⟩,⟨Z2049,(R (R (R Z5543 u23 23) u87 87) u102 102),Z2049,Z2049⟩,⟨Z2759,Z6684,Z2759,Z2759⟩,⟨Z3739,(R (R Z7368 u16 16) u30 30),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R (R Z7410 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1108,(R Z5150 u78 78),Z1108,Z1108⟩,⟨(R u8 Z2069 8),(R (R Z5572 u23 23) u87 87),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2810 u23 23),(R Z6755 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4200 u23 23) u87 87),(R (R Z7632 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R Z5226 u23 23) u87 87),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 Z2271 107),(R Z5728 u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2994 u90 90),Z6910,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z4484 u91 91) u102 102),(R (R Z7839 u64 64) u128 128),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1625,(R (R Z5313 u23 23) u87 87),Z1625,Z1625⟩,⟨Z2483,Z5816,Z2483,Z2483⟩,⟨(R Z3232 u64 64),Z7032,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z932,(R Z5063 u78 78),Z932,Z932⟩,⟨Z1881,Z5457,Z1881,Z1881⟩,⟨Z2653,(R Z6234 u16 16),Z2653,Z2653⟩,⟨Z3574,(R (R Z7271 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7455 u30 30),(R u1 Z37 1)⟩,⟨Z1134,(R (R Z5167 u78 78) u102 102),Z1134,Z1134⟩,⟨Z2168,(R (R Z5655 u91 91) u102 102),Z2168,Z2168⟩,⟨Z2843,Z6794,Z2843,Z2843⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4258 u23 23) u87 87),Z7673,(R (R Z296 u72 72) u102 102)⟩,⟨Z1493,(R Z5256 u91 91),Z1493,Z1493⟩,⟨(R u45 Z2312 45),Z5748,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,Z6934,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z659 109),Z4540,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1668 92),(R Z5362 u91 91),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2516 113),Z5853,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,(R Z7119 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z995,(R Z5082 u78 78),Z995,Z995⟩,⟨Z1956,Z5494,Z1956,Z1956⟩,⟨Z2674,Z6334,Z2674,Z2674⟩,⟨Z3632,(R Z7303 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z7507,(R u65 Z71 65)⟩,⟨(R u8 Z1213 8),(R Z5184 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2213 43),(R Z5679 u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,Z6834,Z2879,Z2879⟩⟩,⟨⟨(R u8 Z359 8),Z4336,Z7710,(R u8 Z359 8)⟩,⟨Z1517,Z5272,Z1517,Z1517⟩,⟨Z2329,(R Z5767 u102 102),Z2329,Z2329⟩,⟨(R u45 Z3111 45),Z6967,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z752,(R Z4589 u102 102),Z752,Z752⟩,⟨(R Z1779 u102 102),(R Z5395 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2551 113),Z5871,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,(R (R Z7179 u16 16) u30 30),Z3456,Z3456⟩⟩,⟨⟨Z1025,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1025,Z1025⟩,⟨Z2026,(R (R (R Z5530 u23 23) u87 87) u91 91),Z2026,Z2026⟩,⟨(R u113 Z2720 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3684,(R (R Z7334 u16 16) u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4156 u78 78),Z7574,(R Z165 u12 12)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5203,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2233 107),(R Z5699 u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2947,(R (R Z6880 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z459,(R (R (R Z4392 u23 23) u87 87) u102 102),(R (R (R Z7790 u30 30) u64 64) u128 128),Z459⟩,⟨Z1579,Z5293,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5784,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7001 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z5425 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z6068 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,Z7230,Z3506,Z3506⟩⟩,⟨⟨Z1067,(R (R Z5134 u78 78) u91 91),Z1067,Z1067⟩,⟨(R u8 Z2053 8),(R (R Z5547 u23 23) u87 87),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2771,(R (R Z6712 u64 64) u128 128),Z2771,Z2771⟩,⟨Z3759,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,Z7419,(R u65 Z23 65)⟩,⟨Z1122,(R Z5154 u78 78),Z1122,Z1122⟩,⟨Z2092,(R (R Z5576 u23 23) u87 87),Z2092,Z2092⟩,⟨Z2819,(R Z6766 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z247,Z4216,(R Z7652 u30 30),Z247⟩,⟨(R Z1383 u28 28),(R (R Z5231 u23 23) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5734,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z2998 u90 90),(R Z6918 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4504 u91 91),(R (R Z7847 u64 64) u128 128),(R u76 Z606 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5330 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R Z5821 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,(R Z7044 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R Z958 u23 23),(R Z5067 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1886,Z5463,Z1886,Z1886⟩,⟨Z2661,(R (R Z6258 u16 16) u30 30),Z2661,Z2661⟩,⟨Z3591,(R (R Z7286 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z7462,(R u1 Z42 1)⟩,⟨Z1138,(R (R Z5171 u78 78) u102 102),Z1138,Z1138⟩,⟨Z2178,(R Z5662 u91 91),Z2178,Z2178⟩,⟨Z2853,(R (R Z6805 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z300,Z4272,(R (R Z7681 u64 64) u128 128),Z300⟩,⟨Z1498,(R Z5260 u102 102),Z1498,Z1498⟩,⟨(R u109 Z2316 109),Z5752,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3076 u28 28),Z6942,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z665 u78 78),Z4548,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5368,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z5857,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,(R (R (R Z7144 u30 30) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z1002,(R Z5086 u78 78),Z1002,Z1002⟩,⟨Z1964,Z5502,Z1964,Z1964⟩,⟨Z2678,(R Z6366 u30 30),Z2678,Z2678⟩,⟨Z3641,(R Z7308 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3918 u23 23) u87 87),Z7517,(R u1 Z100 1)⟩,⟨(R u8 Z1218 8),(R Z5188 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2218 43),(R (R Z5685 u91 91) u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2888 u128 128),(R Z6850 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z366 8),Z4352,(R (R Z7726 u64 64) u128 128),(R u8 Z366 8)⟩,⟨Z1554,Z5276,Z1554,Z1554⟩,⟨(R u45 Z2333 45),Z5771,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3119 45),(R Z6973 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z764,Z4620,Z764,Z764⟩,⟨(R u43 Z1789 43),Z5407,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z5976,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u92 Z1029 92),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2035,(R (R (R Z5534 u23 23) u87 87) u102 102),Z2035,Z2035⟩,⟨Z2734,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2734,Z2734⟩,⟨Z3710,(R Z7339 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4168 u78 78),Z7584,(R u76 Z182 76)⟩,⟨(R u26 Z1255 26),Z5207,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2239 107),(R Z5706 u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u26 Z2959 26),Z6886,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4404 u23 23) u87 87),(R (R Z7802 u64 64) u128 128),(R (R Z510 u78 78) u90 90)⟩,⟨Z1588,Z5299,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5789 u102 102),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3189,(R (R (R Z7008 u30 30) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4704,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,(R (R Z5429 u23 23) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6084,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3524,(R Z7239 u30 30),Z3524,Z3524⟩⟩,⟨⟨(R Z1090 u87 87),(R Z5138 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2057,(R (R Z5554 u23 23) u87 87),Z2057,Z2057⟩,⟨(R Z2781 u102 102),Z6718,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3763,(R Z7383 u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,Z7430,(R u65 Z27 65)⟩,⟨Z1126,(R Z5158 u78 78),Z1126,Z1126⟩,⟨(R Z2100 u72 72),(R (R Z5580 u23 23) u87 87),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2834,(R Z6774 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z260 8),Z4232,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u8 Z260 8)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z5247 u91 91),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u45 Z2299 45),Z5740,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z6924 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4514,(R (R Z7852 u64 64) u128 128),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1653,(R (R Z5337 u23 23) u87 87),Z1653,Z1653⟩,⟨(R u113 Z2507 113),(R Z5830 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3255,(R (R Z7059 u16 16) u30 30),Z3255,Z3255⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5071 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1890,Z5478,Z1890,Z1890⟩,⟨Z2665,(R Z6286 u16 16),Z2665,Z2665⟩,⟨Z3613,(R Z7294 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R Z7473 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1142,(R Z5176 u78 78),Z1142,Z1142⟩,⟨Z2201,(R Z5666 u91 91),Z2201,Z2201⟩,⟨(R Z2866 u64 64),(R (R Z6817 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4299,(R (R Z7687 u64 64) u128 128),(R (R Z347 u72 72) u87 87)⟩,⟨Z1504,Z5264,Z1504,Z1504⟩,⟨(R u109 Z2321 109),Z5758,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u92 Z3082 92),(R Z6950 u30 30),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4560 u102 102),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1742,Z5376,Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z5862,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3394,(R (R Z7157 u64 64) u128 128),Z3394,Z3394⟩⟩,⟨⟨(R u92 Z1017 92),(R Z5091 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1969,(R (R (R Z5522 u23 23) u87 87) u91 91),Z1969,Z1969⟩,⟨(R u49 Z2688 49),Z6476,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3660,(R Z7320 u16 16),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4132 u78 78),Z7541,(R u65 Z125 65)⟩,⟨(R Z1223 u23 23),(R Z5192 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2224 43),(R Z5691 u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,Z6858,Z2893,Z2893⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z4374 u23 23) u87 87) u91 91),(R Z7771 u30 30),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1569 u78 78),Z5283,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2337 45),Z5776,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3139 109),Z6977,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z774,(R Z4636 u102 102),Z774,Z774⟩,⟨(R u107 Z1827 107),Z5413,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,Z6034,Z2574,Z2574⟩,⟨Z3488,(R (R Z7201 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u92 Z1033 92),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2044,(R (R Z5539 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2754,(R (R Z6628 u64 64) u128 128),Z2754,Z2754⟩,⟨Z3716,(R Z7351 u16 16),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4173 u78 78),Z7605,(R u1 Z195 1)⟩,⟨(R Z1305 u90 90),Z5213,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2243 43),Z5712,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2973,Z6897,Z2973,Z2973⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4416 u23 23) u87 87),(R (R Z7814 u64 64) u128 128),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1602,Z5304,Z1602,Z1602⟩,⟨(R Z2456 u64 64),Z5797,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3203,Z7016,Z3203,Z3203⟩⟩,⟨⟨Z883,Z4720,Z883,Z883⟩,⟨Z1870,(R Z5447 u91 91),Z1870,Z1870⟩,⟨Z2635,(R (R Z6100 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3546,(R Z7258 u30 30),Z3546,Z3546⟩⟩,⟨⟨Z1095,(R Z5142 u78 78),Z1095,Z1095⟩,⟨Z2061,(R (R (R Z5561 u23 23) u87 87) u102 102),Z2061,Z2061⟩,⟨(R Z2785 u102 102),Z6727,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3769,(R Z7393 u16 16),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,Z7399,(R u1 Z4 1)⟩,⟨Z1102,(R Z5147 u78 78),Z1102,Z1102⟩,⟨Z2066,(R (R Z5566 u23 23) u87 87),Z2066,Z2066⟩,⟨Z2804,Z6740,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z226 65),(R Z4188 u78 78),Z7623,(R u65 Z226 65)⟩,⟨(R u26 Z1327 26),(R (R (R Z5223 u23 23) u87 87) u91 91),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2250 43),Z5721,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,Z6905,Z2986,Z2986⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4476 u91 91),(R (R Z7831 u64 64) u128 128),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1621 u91 91),Z5309,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨Z2476,Z5810,Z2476,Z2476⟩,⟨Z3209,(R (R Z7026 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z928,(R (R (R Z5059 u23 23) u78 78) u87 87),Z928,Z928⟩,⟨Z1878,(R Z5453 u91 91),Z1878,Z1878⟩,⟨Z2649,Z6218,Z2649,Z2649⟩,⟨Z3569,(R (R (R Z7264 u30 30) u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,Z7440,(R u65 Z32 65)⟩,⟨Z1131,(R Z5164 u78 78),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5585 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2839 u87 87),Z6785,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z272,Z4248,(R (R Z7666 u64 64) u128 128),Z272⟩,⟨(R Z1489 u30 30),(R Z5253 u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),Z5745,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),(R Z6930 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z628 45),Z4534,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1662 92),(R (R Z5355 u91 91) u102 102),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2512 113),Z5841,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3263,(R Z7109 u30 30),Z3263,Z3263⟩⟩,⟨⟨Z990,(R Z5078 u78 78),Z990,Z990⟩,⟨(R Z1939 u102 102),Z5489,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2671,(R Z6316 u30 30),Z2671,Z2671⟩,⟨Z3618,(R Z7300 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R (R Z7488 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1147,(R Z5181 u78 78),Z1147,Z1147⟩,⟨Z2206,(R (R Z5672 u91 91) u102 102),Z2206,Z2206⟩,⟨Z2873,(R (R Z6828 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z354 8),(R Z4324 u91 91),(R Z7701 u30 30),(R u8 Z354 8)⟩,⟨Z1514,(R Z5269 u102 102),Z1514,Z1514⟩,⟨(R u109 Z2326 109),(R Z5764 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u128 128),(R Z6962 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4584,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,(R Z5382 u102 102),Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z5868,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,(R Z7173 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z1022,(R Z5101 u78 78),Z1022,Z1022⟩,⟨Z2021,(R (R (R Z5527 u23 23) u87 87) u91 91),Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,(R Z7328 u16 16),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,(R Z4148 u78 78),(R Z7569 u30 30),Z139⟩,⟨(R (R Z1248 u72 72) u87 87),Z5199,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2229 107),(R Z5696 u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4382 u23 23) u87 87),(R Z7782 u30 30),(R u65 Z446 65)⟩,⟨Z1575,(R Z5290 u102 102),Z1575,Z1575⟩,⟨(R u109 Z2361 109),Z5781,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3150 109),Z6984,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z813,Z4676,Z813,Z813⟩,⟨Z1849,(R (R Z5422 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6048,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,Z7223,Z3498,Z3498⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z5131 u78 78) u91 91),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2050,(R (R Z5544 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2762,Z6694,Z2762,Z2762⟩,⟨Z3741,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,Z7411,(R u65 Z20 65)⟩,⟨Z1111,(R Z5151 u78 78),Z1111,Z1111⟩,⟨Z2080,(R (R Z5573 u23 23) u87 87),Z2080,Z2080⟩,⟨Z2815,Z6756,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z233 65),(R Z4206 u91 91),Z7635,(R u65 Z233 65)⟩,⟨Z1371,(R (R (R Z5227 u23 23) u87 87) u102 102),Z1371,Z1371⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5729 u102 102),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z2995 u90 90),Z6913,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4492 u91 91),(R (R Z7841 u64 64) u128 128),(R u76 Z602 76)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5324,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R Z2484 u128 128),(R Z5818 u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3234 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5064 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1882,Z5458,Z1882,Z1882⟩,⟨Z2654,(R Z6236 u16 16),Z2654,Z2654⟩,⟨Z3575,(R (R Z7277 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R Z7457 u30 30),(R u1 Z38 1)⟩,⟨Z1135,(R (R Z5168 u78 78) u102 102),Z1135,Z1135⟩,⟨Z2175,(R Z5656 u91 91),Z2175,Z2175⟩,⟨Z2844,Z6795,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4260 u23 23) u87 87),(R (R Z7677 u64 64) u128 128),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1494,(R Z5257 u91 91),Z1494,Z1494⟩,⟨(R u109 Z2313 109),Z5749,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3073 u64 64),Z6935,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4542,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1675 u128 128),Z5363,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2517 113),Z5854,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R (R Z7127 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z996,(R Z5083 u78 78),Z996,Z996⟩,⟨Z1959,Z5495,Z1959,Z1959⟩,⟨Z2675,(R (R Z6346 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3633,(R Z7305 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z7508,Z87⟩,⟨Z1214,(R Z5185 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2214 43),(R (R Z5680 u91 91) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2882,(R (R Z6838 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u8 Z360 8),(R Z4340 u102 102),(R (R Z7711 u64 64) u128 128),(R u8 Z360 8)⟩,⟨Z1518,Z5273,Z1518,Z1518⟩,⟨(R u45 Z2330 45),Z5768,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3113 45),Z6969,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z753,(R Z4592 u102 102),Z753,Z753⟩,⟨(R Z1780 u102 102),Z5403,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2552 113),Z5872,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R Z7180 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R u92 Z1026 92),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2028,(R (R (R Z5531 u23 23) u87 87) u91 91),Z2028,Z2028⟩,⟨(R u113 Z2725 113),(R Z6578 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3688,(R Z7335 u16 16),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4160 u78 78) u102 102),Z7576,(R u76 Z175 76)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5204,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2235 107),(R Z5700 u91 91),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u26 Z2950 26),(R (R Z6882 u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4396 u23 23) u87 87),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u26 Z478 26)⟩,⟨Z1582,Z5295,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5786,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7003 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R (R Z5426 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z6074,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3517,Z7231,Z3517,Z3517⟩⟩,⟨⟨Z1076,(R (R Z5135 u78 78) u91 91),Z1076,Z1076⟩,⟨Z2054,(R (R Z5548 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2773,Z6713,Z2773,Z2773⟩,⟨Z3760,(R Z7377 u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R (R Z7422 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1123,(R Z5155 u78 78),Z1123,Z1123⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z5577 u23 23) u87 87),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2821,(R Z6767 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z249 8),Z4220,(R Z7653 u30 30),(R u8 Z249 8)⟩,⟨(R Z1384 u28 28),(R (R Z5232 u23 23) u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2276 107),Z5735,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,(R Z6919 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4508 u91 91),(R (R Z7848 u64 64) u128 128),(R u92 (R u76 Z607 76) 92)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z5332 u23 23) u87 87) u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2495 49),(R Z5825 u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3248,(R (R Z7052 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R Z959 u23 23),(R Z5068 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1887,Z5474,Z1887,Z1887⟩,⟨Z2662,(R Z6266 u16 16),Z2662,Z2662⟩,⟨Z3595,(R (R Z7289 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,Z7463,(R u1 Z43 1)⟩,⟨Z1139,(R Z5172 u78 78),Z1139,Z1139⟩,⟨Z2180,(R Z5663 u91 91),Z2180,Z2180⟩,⟨Z2856,Z6806,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z309 8),Z4280,Z7683,(R u8 Z309 8)⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨(R u109 Z2317 109),(R Z5753 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6945 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4552,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5370,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z5858,Z2522,Z2522⟩,⟨Z3378,Z7149,Z3378,Z3378⟩⟩,⟨⟨Z1005,(R Z5087 u78 78),Z1005,Z1005⟩,⟨Z1965,Z5503,Z1965,Z1965⟩,⟨Z2679,(R (R Z6446 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3652,(R (R Z7311 u16 16) u30 30),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4122 u78 78),(R (R Z7521 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1219,(R Z5189 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2221 43),(R (R Z5686 u91 91) u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2889,(R Z6851 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R u8 Z369 8),Z4360,(R (R Z7729 u64 64) u128 128),(R u8 Z369 8)⟩,⟨Z1560,Z5279,Z1560,Z1560⟩,⟨(R u45 Z2334 45),Z5772,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3121 45),Z6974,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z767,(R Z4624 u102 102),Z767,Z767⟩,⟨(R u107 Z1815 107),Z5408,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z5984,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,(R Z7193 u30 30),Z3464,Z3464⟩⟩,⟨⟨(R u92 Z1030 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2038,(R (R Z5536 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2748,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2748,Z2748⟩,⟨Z3712,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4169 u78 78),(R (R Z7587 u64 64) u128 128),(R u76 Z187 76)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z5208 u23 23) u87 87),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u107 Z2240 107),(R Z5707 u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u26 Z2961 26),Z6888,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z512,(R (R Z4408 u23 23) u87 87),Z7806,Z512⟩,⟨Z1591,Z5300,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5791 u102 102),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3191,Z7010,Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4708,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R (R Z5430 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z6094,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3525,Z7240,Z3525,Z3525⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5139 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u8 Z2058 8),(R (R Z5556 u23 23) u87 87),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2782,Z6719,Z2782,Z2782⟩,⟨Z3764,(R Z7384 u16 16),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7433 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1127,(R Z5159 u78 78),Z1127,Z1127⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z5581 u23 23) u87 87),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2835 u87 87),(R Z6775 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u8 Z261 8),Z4236,Z7660,(R u8 Z261 8)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z5248 u91 91),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u45 Z2300 45),Z5741,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),(R Z6925 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u76 Z613 76),Z4516,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1654,(R (R Z5338 u23 23) u87 87),Z1654,Z1654⟩,⟨(R u113 Z2508 113),(R Z5831 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3258 u128 128),(R Z7062 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z985 u87 87),(R Z5072 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1892 45),Z5480,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2667,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2667,Z2667⟩,⟨Z3614,(R Z7295 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7477,(R u65 Z64 65)⟩,⟨Z1143,(R Z5177 u78 78),Z1143,Z1143⟩,⟨Z2202,(R Z5667 u91 91),Z2202,Z2202⟩,⟨Z2867,(R Z6820 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R Z348 u72 72),Z4312,(R Z7697 u30 30),(R Z348 u72 72)⟩,⟨Z1506,Z5265,Z1506,Z1506⟩,⟨(R u109 Z2322 109),Z5759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u92 Z3087 92),Z6955,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4568,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1754,Z5377,Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z5864,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3395,Z7159,Z3395,Z3395⟩⟩,⟨⟨Z1018,(R (R Z5094 u78 78) u102 102),Z1018,Z1018⟩,⟨Z1996,(R (R (R Z5523 u23 23) u87 87) u91 91),Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R (R Z6490 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3671,(R Z7321 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7545 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1238,(R (R Z5194 u23 23) u87 87),Z1238,Z1238⟩,⟨(R u43 Z2225 43),(R Z5692 u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),Z6859,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4375 u23 23) u87 87) u91 91),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1570 u78 78) u90 90),Z5284,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u45 Z2338 45),Z5777,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3141 109),Z6978,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z775,(R Z4640 u102 102),Z775,Z775⟩,⟨(R u107 Z1828 107),Z5415,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z6037 u16 16),Z2575,Z2575⟩,⟨Z3489,(R Z7206 u30 30),Z3489,Z3489⟩⟩,⟨⟨Z1034,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1034,Z1034⟩,⟨Z2046,(R (R Z5540 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2755,Z6646,Z2755,Z2755⟩,⟨Z3719,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4175 u78 78),Z7607,(R u1 Z200 1)⟩,⟨(R Z1306 u91 91),(R Z5214 u102 102),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2244 43),Z5714,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2975,(R (R Z6900 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4420 u23 23) u87 87),(R (R Z7816 u64 64) u128 128),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1608,Z5305,Z1608,Z1608⟩,⟨(R Z2457 u16 16),Z5798,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3205 u128 128),Z7018,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u26 Z894 26),Z4724,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1873,(R Z5448 u91 91),Z1873,Z1873⟩,⟨Z2645,(R Z6134 u30 30),Z2645,Z2645⟩,⟨Z3547,(R Z7259 u30 30),Z3547,Z3547⟩⟩,⟨⟨Z1096,(R Z5143 u78 78),Z1096,Z1096⟩,⟨(R u8 Z2062 8),(R (R (R Z5562 u23 23) u87 87) u102 102),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2786 u102 102),(R (R Z6730 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3773,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,Z7403,(R u1 Z8 1)⟩,⟨Z1105,(R Z5148 u78 78),Z1105,Z1105⟩,⟨(R u8 Z2067 8),(R (R Z5567 u23 23) u87 87),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2808,(R (R Z6747 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z227 65),Z4190,Z7628,(R u65 Z227 65)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R Z5224 u23 23) u87 87),(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u107 Z2269 107),(R Z5726 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,(R Z6908 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z596 76),(R Z4478 u91 91),(R (R Z7832 u64 64) u128 128),(R u76 Z596 76)⟩,⟨(R Z1622 u87 87),Z5310,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2479,Z5811,Z2479,Z2479⟩,⟨(R Z3210 u128 128),Z7027,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5061 u78 78) u91 91),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1879,Z5455,Z1879,Z1879⟩,⟨Z2650,(R (R Z6230 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3570,Z7266,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R (R Z7443 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1132,(R (R Z5165 u78 78) u102 102),Z1132,Z1132⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5586 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,Z6788,Z2840,Z2840⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4250,Z7669,(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1490 u30 30),(R Z5254 u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),Z5746,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4536,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1663 92),(R Z5357 u91 91),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2513 113),Z5843,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩,⟨⟨Z992,(R Z5079 u78 78),Z992,Z992⟩,⟨Z1949,Z5491,Z1949,Z1949⟩,⟨Z2672,Z6330,Z2672,Z2672⟩,⟨Z3619,(R Z7301 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7489,(R u65 Z69 65)⟩,⟨Z1201,(R Z5182 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2210 43),(R Z5673 u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2876,(R Z6830 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z356 8),Z4326,(R Z7703 u30 30),(R u8 Z356 8)⟩,⟨Z1515,Z5270,Z1515,Z1515⟩,⟨(R u109 Z2327 109),(R Z5765 u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,Z6964,Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),Z4586,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1777,(R Z5391 u102 102),Z1777,Z1777⟩,⟨(R u113 Z2549 113),Z5869,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3454,(R Z7175 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u92 Z1023 92),(R (R (R (R Z5103 u23 23) u78 78) u87 87) u91 91),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2022,(R (R (R Z5528 u23 23) u87 87) u91 91),Z2022,Z2022⟩,⟨(R u113 Z2718 113),Z6518,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3682,(R Z7330 u16 16),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,(R Z4150 u78 78),Z7571,Z141⟩,⟨(R Z1249 u87 87),(R Z5200 u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2230 107),(R Z5697 u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,(R (R Z6873 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4384 u23 23) u87 87),(R Z7783 u30 30),(R u65 Z449 65)⟩,⟨Z1576,(R Z5291 u102 102),Z1576,Z1576⟩,⟨(R (R Z2381 u78 78) u102 102),Z5782,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 Z3151 109),Z6988,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u76 Z822 76),Z4680,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1850,(R (R (R Z5423 u23 23) u87 87) u102 102),Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6054,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,(R (R Z7226 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z5132 u78 78) u91 91),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2051,(R (R Z5545 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2764,(R (R Z6700 u64 64) u128 128),Z2764,Z2764⟩,⟨Z3756,(R Z7374 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,Z7412,(R u65 Z21 65)⟩,⟨Z1114,(R Z5152 u78 78),Z1114,Z1114⟩,⟨Z2081,(R (R Z5574 u23 23) u87 87),Z2081,Z2081⟩,⟨Z2816,(R (R Z6763 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z237 65),(R Z4208 u91 91),Z7639,(R u65 Z237 65)⟩,⟨(R Z1381 u28 28),(R (R Z5229 u23 23) u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2273 107),(R Z5731 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2996 u90 90),(R (R Z6916 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4496 u91 91),(R (R Z7842 u64 64) u128 128),(R u92 (R u76 Z603 76) 92)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z5328 u23 23) u87 87) u91 91),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),(R Z5819 u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3235 u64 64),(R (R Z7035 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5065 u78 78) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1884,Z5459,Z1884,Z1884⟩,⟨Z2659,(R Z6240 u16 16),Z2659,Z2659⟩,⟨Z3578,Z7281,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R Z7459 u30 30),(R u1 Z39 1)⟩,⟨Z1136,(R (R Z5169 u78 78) u102 102),Z1136,Z1136⟩,⟨Z2176,(R Z5658 u91 91),Z2176,Z2176⟩,⟨Z2847,Z6798,Z2847,Z2847⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4268 u91 91),Z7678,(R (R Z298 u78 78) u102 102)⟩,⟨Z1495,Z5258,Z1495,Z1495⟩,⟨(R u109 Z2314 109),Z5750,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6937 u30 30),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4544,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1678,(R Z5365 u102 102),Z1678,Z1678⟩,⟨(R u113 Z2518 113),Z5855,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,(R Z7138 u30 30),Z3328,Z3328⟩⟩,⟨⟨Z999,(R Z5084 u78 78),Z999,Z999⟩,⟨Z1961,Z5499,Z1961,Z1961⟩,⟨Z2676,(R (R Z6348 u64 64) u128 128),Z2676,Z2676⟩,⟨Z3635,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R (R Z7511 u64 64) u128 128),Z88⟩,⟨(R u8 Z1215 8),(R Z5186 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2216 43),(R (R Z5683 u91 91) u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2885,(R Z6848 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z363 8),Z4346,Z7721,(R u8 Z363 8)⟩,⟨Z1547,Z5274,Z1547,Z1547⟩,⟨(R u45 Z2331 45),Z5769,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3115 45),(R (R Z6970 u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z755,Z4596,Z755,Z755⟩,⟨(R Z1782 u102 102),Z5404,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2553 113),Z5970,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R Z7184 u16 16),Z3460,Z3460⟩⟩,⟨⟨Z1027,(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),Z1027,Z1027⟩,⟨Z2029,(R (R Z5532 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u113 Z2726 113),(R Z6582 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3707,(R Z7336 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4162 u78 78),(R (R Z7577 u64 64) u128 128),(R u76 Z176 76)⟩,⟨(R Z1253 u72 72),Z5205,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2236 107),(R Z5701 u91 91),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u26 Z2956 26),(R (R Z6883 u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4398 u23 23) u87 87),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u76 Z489 76)⟩,⟨Z1584,Z5296,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5787,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7005 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4696,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R (R Z5427 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z6076,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3519,Z7234,Z3519,Z3519⟩⟩,⟨⟨Z1077,(R (R Z5136 u78 78) u91 91),Z1077,Z1077⟩,⟨Z2055,(R (R Z5549 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2775,Z6714,Z2775,Z2775⟩,⟨Z3761,(R Z7379 u16 16),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R Z7425 u30 30),(R u65 Z25 65)⟩,⟨Z1124,(R Z5156 u78 78),Z1124,Z1124⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z5578 u23 23) u87 87),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2827,(R (R Z6770 u16 16) u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z251 8),(R Z4224 u102 102),(R Z7654 u30 30),(R u8 Z251 8)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R (R Z5233 u23 23) u87 87),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5736,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u43 Z3005 43),(R Z6920 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4510 u91 91),(R (R Z7850 u64 64) u128 128),(R u92 (R u76 Z608 76) 92)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5335 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z5828 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3250,(R Z7053 u16 16),Z3250,Z3250⟩⟩,⟨⟨Z972,(R Z5069 u78 78),Z972,Z972⟩,⟨Z1888,Z5476,Z1888,Z1888⟩,⟨Z2663,(R Z6276 u16 16),Z2663,Z2663⟩,⟨Z3596,(R (R Z7292 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7466,(R u1 Z45 1)⟩,⟨Z1140,(R Z5174 u78 78),Z1140,Z1140⟩,⟨Z2197,(R (R Z5664 u91 91) u102 102),Z2197,Z2197⟩,⟨(R Z2864 u64 64),Z6810,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z341,Z4292,(R (R Z7684 u64 64) u128 128),Z341⟩,⟨Z1501,Z5262,Z1501,Z1501⟩,⟨(R u109 Z2318 109),Z5756,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6946,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4556,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5371,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z5860,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3392,(R (R Z7151 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z1008,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1008,Z1008⟩,⟨Z1966,Z5507,Z1966,Z1966⟩,⟨Z2680,(R Z6458 u30 30),Z2680,Z2680⟩,⟨Z3653,(R Z7314 u16 16),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4124 u78 78),(R Z7531 u30 30),(R u65 Z117 65)⟩,⟨(R u8 Z1220 8),(R Z5190 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2222 43),(R Z5687 u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2890 u128 128),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z372 8),Z4368,(R (R Z7731 u64 64) u128 128),(R u8 Z372 8)⟩,⟨(R (R Z1566 u78 78) u90 90),Z5281,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u45 Z2335 45),Z5774,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3134 109),Z6975,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z772,(R Z4628 u102 102),Z772,Z772⟩,⟨(R u107 Z1818 107),Z5409,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z6010,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,Z7194,Z3465,Z3465⟩⟩,⟨⟨Z1031,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1031,Z1031⟩,⟨Z2041,(R (R Z5537 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2749,Z6612,Z2749,Z2749⟩,⟨Z3713,(R (R Z7344 u16 16) u30 30),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4171 u78 78),(R Z7601 u30 30),(R Z190 u72 72)⟩,⟨(R (R Z1302 u90 90) u91 91),Z5211,(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u107 Z2241 107),(R Z5709 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u26 Z2962 26),Z6889,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4412 u23 23) u87 87),(R (R Z7807 u64 64) u128 128),(R u43 Z531 43)⟩,⟨(R Z1598 u23 23),Z5301,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5792 u102 102),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3201,Z7014,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4712,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,(R Z5443 u91 91),Z1867,Z1867⟩,⟨Z2626,(R (R Z6097 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3531,Z7242,Z3531,Z3531⟩⟩,⟨⟨Z1093,(R (R Z5140 u78 78) u102 102),Z1093,Z1093⟩,⟨(R u8 Z2059 8),(R (R Z5558 u23 23) u87 87),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2783 u102 102),(R Z6722 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3765,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7435 u30 30),(R u65 Z29 65)⟩,⟨Z1128,(R Z5161 u78 78),Z1128,Z1128⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5582 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2836 u87 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z262 8),Z4240,Z7661,(R u8 Z262 8)⟩,⟨(R u92 (R (R Z1461 u90 90) u91 91) 92),(R Z5249 u91 91),(R u92 (R (R Z1461 u90 90) u91 91) 92),(R u92 (R (R Z1461 u90 90) u91 91) 92)⟩,⟨(R u45 Z2301 45),Z5742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R Z6926 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z618,(R Z4522 u102 102),Z618,Z618⟩,⟨(R u92 Z1656 92),(R (R Z5339 u23 23) u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2509 113),(R Z5832 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3260 u128 128),(R Z7066 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z986 u91 91),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1899 45),(R Z5483 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2668,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2668,Z2668⟩,⟨Z3615,(R Z7296 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R (R Z7478 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1144,(R Z5178 u78 78),Z1144,Z1144⟩,⟨Z2203,(R Z5669 u91 91),Z2203,Z2203⟩,⟨Z2869,Z6821,Z2869,Z2869⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4314 u23 23) u87 87),(R Z7698 u30 30),(R (R Z349 u72 72) u87 87)⟩,⟨Z1507,Z5266,Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z5760,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u92 Z3093 92),(R (R Z6958 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨Z1755,Z5378,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z5865,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3397,(R (R Z7162 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z1019,(R Z5097 u78 78),Z1019,Z1019⟩,⟨Z2017,(R (R (R (R Z5524 u23 23) u87 87) u91 91) u102 102),Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3672,(R (R Z7323 u16 16) u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7556 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1240,(R Z5196 u91 91),Z1240,Z1240⟩,⟨(R u107 Z2226 107),(R Z5693 u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z6861,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R Z4376 u23 23) u87 87) u91 91),(R Z7776 u30 30),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5287 u102 102),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 Z2339 45),Z5778,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3143 109),Z6980,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z776,(R Z4644 u102 102),Z776,Z776⟩,⟨Z1833,(R (R (R Z5419 u23 23) u87 87) u91 91),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z6038 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,Z7210,Z3491,Z3491⟩⟩,⟨⟨(R u92 Z1035 92),(R (R Z5127 u78 78) u91 91),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2047,(R (R Z5541 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2756,(R (R Z6652 u64 64) u128 128),Z2756,Z2756⟩,⟨Z3733,(R (R Z7363 u16 16) u30 30),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4176 u78 78),(R (R Z7611 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u26 Z1315 26),Z5215,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2245 43),Z5715,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,Z6902,Z2978,Z2978⟩⟩,⟨⟨(R u107 Z551 107),(R Z4470 u91 91),(R (R Z7817 u64 64) u128 128),(R u107 Z551 107)⟩,⟨Z1614,Z5306,Z1614,Z1614⟩,⟨(R (R Z2458 u16 16) u64 64),Z5799,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3206 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z906,Z4728,Z906,Z906⟩,⟨Z1875,(R Z5449 u91 91),Z1875,Z1875⟩,⟨Z2646,Z6162,Z2646,Z2646⟩,⟨Z3563,(R Z7260 u30 30),Z3563,Z3563⟩⟩,⟨⟨Z1098,(R Z5144 u78 78),Z1098,Z1098⟩,⟨Z2063,(R (R (R Z5563 u23 23) u87 87) u102 102),Z2063,Z2063⟩,⟨Z2787,(R Z6732 u16 16),Z2787,Z2787⟩,⟨Z3774,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3800,Z7406,(R u1 Z18 1)⟩,⟨Z1107,(R (R Z5149 u78 78) u102 102),Z1107,Z1107⟩,⟨(R u8 Z2068 8),(R (R Z5571 u23 23) u87 87),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2809 u23 23),Z6750,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4198 u23 23) u87 87),(R (R Z7629 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R Z5225 u23 23) u87 87),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 Z2270 107),(R Z5727 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2993,Z6909,Z2993,Z2993⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4482 u91 91) u102 102),(R (R Z7836 u64 64) u128 128),(R u92 (R u76 Z597 76) 92)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5312,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R Z2482 u128 128),Z5814,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3211,(R (R Z7030 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z931 u90 90),(R Z5062 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1880,(R Z5456 u102 102),Z1880,Z1880⟩,⟨Z2651,(R (R Z6232 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3572,Z7270,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7453 u30 30),(R u1 Z36 1)⟩,⟨Z1133,(R (R Z5166 u78 78) u102 102),Z1133,Z1133⟩,⟨Z2155,(R Z5653 u91 91),Z2155,Z2155⟩,⟨Z2841,(R (R Z6792 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4252,(R (R Z7672 u64 64) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1491 u30 30),(R Z5255 u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),Z5747,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3047 u91 91),Z6933,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u109 Z657 109),Z4538,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1665,(R Z5358 u91 91),Z1665,Z1665⟩,⟨(R u113 Z2515 113),Z5850,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,(R (R Z7117 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z993,(R (R Z5080 u78 78) u102 102),Z993,Z993⟩,⟨Z1955,Z5493,Z1955,Z1955⟩,⟨Z2673,Z6332,Z2673,Z2673⟩,⟨Z3620,(R Z7302 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7497,(R u65 Z70 65)⟩,⟨Z1212,(R Z5183 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2212 43),(R Z5678 u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,Z6831,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z357 8),Z4328,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1516,Z5271,Z1516,Z1516⟩,⟨(R u109 Z2328 109),(R Z5766 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),Z6966,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z750,Z4588,Z750,Z750⟩,⟨(R Z1778 u102 102),(R Z5393 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2550 113),Z5870,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,(R Z7177 u16 16),Z3455,Z3455⟩⟩,⟨⟨(R u92 Z1024 92),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2025,(R (R (R Z5529 u23 23) u87 87) u91 91),Z2025,Z2025⟩,⟨(R u113 Z2719 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3683,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4152 u78 78),Z7573,(R u8 Z160 8)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5201,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2232 107),(R Z5698 u91 91),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,Z6876,Z2946,Z2946⟩⟩,⟨⟨Z455,(R (R Z4388 u23 23) u87 87),(R (R (R Z7786 u30 30) u64 64) u128 128),Z455⟩,⟨Z1578,Z5292,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5783,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3158,(R (R Z6991 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4684,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1853,(R (R Z5424 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6058,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R Z7229 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R Z1065 u23 23),(R (R Z5133 u78 78) u91 91),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2052,(R (R Z5546 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2769,(R (R Z6710 u64 64) u128 128),Z2769,Z2769⟩,⟨Z3758,(R Z7375 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R Z7414 u30 30),(R u65 Z22 65)⟩,⟨(R Z1121 u30 30),(R Z5153 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2083,(R (R Z5575 u23 23) u87 87),Z2083,Z2083⟩,⟨Z2818,(R Z6764 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),Z4212,(R (R Z7642 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1382 u28 28),(R (R Z5230 u23 23) u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2274 107),Z5733,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2997 u90 90),(R Z6917 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4500 u91 91),(R (R Z7845 u64 64) u128 128),(R u92 (R u76 Z605 76) 92)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5329 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),(R Z5820 u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3236 u64 64),(R (R Z7036 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z936,(R Z5066 u78 78),Z936,Z936⟩,⟨Z1885,Z5461,Z1885,Z1885⟩,⟨Z2660,(R Z6250 u16 16),Z2660,Z2660⟩,⟨Z3589,(R (R Z7282 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1137,(R (R Z5170 u78 78) u102 102),Z1137,Z1137⟩,⟨Z2177,(R Z5660 u91 91),Z2177,Z2177⟩,⟨Z2852,Z6801,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4270,Z7680,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1497,Z5259,Z1497,Z1497⟩,⟨(R u109 Z2315 109),Z5751,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6938,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4546,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5367,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z5856,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,(R Z7139 u30 30),Z3357,Z3357⟩⟩,⟨⟨Z1001,(R Z5085 u78 78),Z1001,Z1001⟩,⟨Z1962,Z5500,Z1962,Z1962⟩,⟨Z2677,Z6356,Z2677,Z2677⟩,⟨Z3639,(R Z7307 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R Z7513 u30 30),(R u1 Z91 1)⟩,⟨(R u8 Z1217 8),(R Z5187 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2217 43),(R (R Z5684 u91 91) u102 102),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2887 u128 128),(R Z6849 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u8 Z365 8),Z4350,(R (R Z7722 u64 64) u128 128),(R u8 Z365 8)⟩,⟨Z1549,Z5275,Z1549,Z1549⟩,⟨(R u45 Z2332 45),Z5770,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3117 45),Z6971,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z758,Z4616,Z758,Z758⟩,⟨Z1784,Z5405,Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z5972,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R Z7186 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z1028,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1028,Z1028⟩,⟨Z2032,(R (R Z5533 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2731,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2731,Z2731⟩,⟨Z3708,(R Z7338 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4166 u78 78),(R Z7579 u30 30),(R u76 Z181 76)⟩,⟨Z1254,Z5206,Z1254,Z1254⟩,⟨(R u107 Z2238 107),(R Z5705 u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,(R Z6885 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4400 u23 23) u87 87),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u76 Z500 76)⟩,⟨Z1585,Z5298,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5788,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7007 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4700,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R (R Z5428 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6082,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3521,(R (R Z7237 u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z5137 u78 78) u91 91),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u8 Z2056 8),(R (R Z5550 u23 23) u87 87),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2778,(R Z6715 u16 16),Z2778,Z2778⟩,⟨Z3762,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,Z7429,(R u65 Z26 65)⟩,⟨Z1125,(R (R Z5157 u78 78) u102 102),Z1125,Z1125⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z5579 u23 23) u87 87),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2830,(R Z6771 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z258 8),Z4230,(R Z7656 u30 30),(R u8 Z258 8)⟩,⟨(R u92 Z1457 92),(R (R Z5234 u23 23) u87 87),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5739,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u43 Z3007 43),(R (R Z6923 u16 16) u30 30),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4512 u91 91),(R (R Z7851 u64 64) u128 128),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u92 Z1652 92),(R (R Z5336 u23 23) u87 87),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2506 113),(R Z5829 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3252,(R Z7056 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5070 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1889,Z5477,Z1889,Z1889⟩,⟨Z2664,(R Z6278 u16 16),Z2664,Z2664⟩,⟨Z3609,(R Z7293 u16 16),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R (R Z7467 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1141,(R Z5175 u78 78),Z1141,Z1141⟩,⟨Z2200,(R Z5665 u91 91),Z2200,Z2200⟩,⟨(R Z2865 u64 64),Z6814,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z344,Z4296,(R (R Z7686 u64 64) u128 128),Z344⟩,⟨Z1503,Z5263,Z1503,Z1503⟩,⟨(R u109 Z2320 109),Z5757,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,Z6947,Z3080,Z3080⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4558 u102 102),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1731,Z5372,Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z5861,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3393,Z7152,Z3393,Z3393⟩⟩,⟨⟨Z1016,(R (R Z5090 u78 78) u91 91),Z1016,Z1016⟩,⟨Z1967,(R (R (R Z5521 u23 23) u87 87) u91 91),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6460 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3654,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4128 u78 78),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u8 Z1221 8),(R Z5191 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2223 43),(R Z5690 u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2892 u128 128),Z6856,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R Z4373 u23 23) u87 87) u91 91),(R (R Z7732 u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5282,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u45 Z2336 45),Z5775,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3137 109),Z6976,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z773,(R Z4632 u102 102),Z773,Z773⟩,⟨(R u107 Z1819 107),Z5410,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6012,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,Z7196,Z3467,Z3467⟩⟩,⟨⟨(R u92 Z1032 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2043,(R (R Z5538 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2750,(R (R Z6626 u64 64) u128 128),Z2750,Z2750⟩,⟨Z3715,(R Z7345 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,(R Z4172 u78 78),(R (R (R Z7604 u30 30) u64 64) u128 128),Z194⟩,⟨(R (R Z1304 u90 90) u91 91),Z5212,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2242,Z5711,Z2242,Z2242⟩,⟨(R u26 Z2965 26),Z6895,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4414 u23 23) u87 87),(R (R Z7811 u64 64) u128 128),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1601,Z5302,Z1601,Z1601⟩,⟨Z2435,(R Z5793 u102 102),Z2435,Z2435⟩,⟨Z3202,(R (R Z7015 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4716,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,(R (R Z5446 u91 91) u102 102),Z1869,Z1869⟩,⟨Z2628,(R (R Z6098 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3545,(R (R Z7247 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R Z1094 u87 87),(R Z5141 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2060,(R (R (R Z5560 u23 23) u87 87) u102 102),Z2060,Z2060⟩,⟨(R Z2784 u102 102),Z6723,(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3767,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,Z7436,(R u65 Z30 65)⟩,⟨Z1129,(R Z5162 u78 78),Z1129,Z1129⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5583 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2837 u87 87),Z6779,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u8 Z263 8),Z4244,Z7662,(R u8 Z263 8)⟩,⟨Z1466,(R (R Z5250 u91 91) u102 102),Z1466,Z1466⟩,⟨(R u45 Z2306 45),Z5743,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3031 107),(R Z6927 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4524 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1657 92),(R Z5352 u91 91),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2510 113),(R Z5834 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3261 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5076 u78 78) u91 91),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),(R Z5485 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,Z6296,Z2669,Z2669⟩,⟨Z3616,(R (R Z7298 u16 16) u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R (R Z7482 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1145,(R Z5179 u78 78),Z1145,Z1145⟩,⟨Z2204,(R Z5670 u91 91),Z2204,Z2204⟩,⟨Z2870,Z6824,Z2870,Z2870⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4316 u23 23) u87 87),(R Z7699 u30 30),(R (R Z350 u72 72) u87 87)⟩,⟨Z1510,Z5267,Z1510,Z1510⟩,⟨(R u109 Z2324 109),(R Z5761 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u92 Z3094 92),Z6959,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z746 u16 16),Z4576,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,Z5380,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z5866,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3399,(R (R Z7171 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨(R u92 Z1020 92),(R Z5098 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2018,(R (R (R Z5525 u23 23) u87 87) u91 91),Z2018,Z2018⟩,⟨(R u113 Z2712 113),Z6506,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3675,(R Z7325 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4142 u78 78) u91 91),(R (R Z7566 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1242,Z5197,Z1242,Z1242⟩,⟨(R u107 Z2227 107),(R Z5694 u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4378 u23 23) u87 87),(R Z7777 u30 30),(R u1 Z414 1)⟩,⟨Z1572,(R Z5288 u102 102),Z1572,Z1572⟩,⟨(R u109 Z2356 109),Z5779,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3145 109),(R (R Z6981 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z809 76),(R Z4646 u102 102),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1837,(R (R Z5420 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z6040 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R (R Z7214 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1038,(R (R Z5128 u78 78) u91 91),Z1038,Z1038⟩,⟨Z2048,(R (R Z5542 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2757,Z6682,Z2757,Z2757⟩,⟨Z3735,(R (R Z7366 u16 16) u30 30),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4180 u78 78),Z7614,(R u65 Z221 65)⟩,⟨(R u26 Z1316 26),Z5219,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2247 43),Z5718,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2983,Z6903,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z556 107),(R Z4472 u91 91),(R (R Z7822 u64 64) u128 128),(R u107 Z556 107)⟩,⟨(R (R Z1619 u87 87) u91 91),Z5307,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5802,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),Z7023,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z921,Z4732,Z921,Z921⟩,⟨Z1876,(R Z5450 u91 91),Z1876,Z1876⟩,⟨Z2647,(R Z6170 u16 16),Z2647,Z2647⟩,⟨Z3564,(R Z7261 u30 30),Z3564,Z3564⟩⟩,⟨⟨Z1099,(R Z5145 u78 78),Z1099,Z1099⟩,⟨(R u8 Z2064 8),(R (R (R Z5564 u23 23) u87 87) u102 102),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2795,Z6736,Z2795,Z2795⟩,⟨Z3793,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35438 ok35438)
