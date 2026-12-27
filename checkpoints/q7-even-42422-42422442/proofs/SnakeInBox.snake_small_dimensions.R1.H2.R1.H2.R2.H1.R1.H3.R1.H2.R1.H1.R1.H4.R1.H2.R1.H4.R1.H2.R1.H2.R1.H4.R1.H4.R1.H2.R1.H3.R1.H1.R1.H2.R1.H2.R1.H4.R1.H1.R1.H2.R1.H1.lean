import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s31944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (node (lf 128104984289445) (lf 113260301500446) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377182341) (lf 9371954907919625748556) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 828759099465662500) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205152083657170948) (lf 3195235) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062946280693858444) (lf 116561655005256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 950373881993625642) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941733) (lf 936842186350624810) (lf 1941733) (lf 1941733))) (node (node (lf 14295408787) (lf 14228414548) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 864777994169073694) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 765686707470549000) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 140753863868476) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 123156241842222) (lf 12819095695) (lf 12819095695)) (node (lf 69823350956079) (lf 954865381221548078) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728667) (lf 936825693676208140) (lf 1728667) (lf 1728667)) (lf 14093884494345342271550))) (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 139649252048936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 950349690724188172) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 855774093315112996) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 136354475212896) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 1062972119417978928) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 101166881407024) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 89620398587928) (lf 10671546503) (lf 10671546503)) (node (lf 136902151184567) (lf 8264979101420431556638) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777863) (lf 1044909887320457224) (lf 1777863) (lf 1777863)) (lf 16577781943)) (node (node (lf 1400995) (lf 954870335869190202) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 9150422830154240180278) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 1062927584633257998) (lf 1843297) (lf 1843297)) (lf 17249067233))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 13690830894) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 950356288330924052) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 6567806593440074252326) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11610988683) (lf 3473791) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 9371720692151699734552) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 130856849883196) (lf 1712209) (lf 1712209)) (node (lf 17248919785) (lf 1044932977064640562) (lf 17248919785) (lf 17248919785))) (node (node (lf 14563877013) (lf 107212987285534) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399019) (lf 9372062969021915398174) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 666609714691473420) (lf 8120901717) (lf 8120901717)) (lf 9445854497302812360920)) (node (node (lf 88859811120682653817520134) (lf 1008922875703066708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028272) (lf 7600923351756606799930) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 8560081965106489327636) (lf 1990885) (lf 1990885)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 109963645616186) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893214411) (lf 140751649669156) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 792726996932493354) (lf 16040943787) (lf 16040943787))) (node (node (lf 86871016292486) (lf 12214362166) (lf 86871016292486) (lf 86871016292486)) (node (lf 7852236837) (lf 9150449835259330035736) (lf 7852236837) (lf 7852236837)) (node (lf 15101206729) (lf 6493920521460625080328) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 140753864425588) (lf 1990771) (lf 1990771))) (node (node (lf 12550627467) (lf 878307491728326696) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998013082) (lf 8264961094718503436332) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711884953) (lf 9002776796880513089548) (lf 16711884953) (lf 16711884953)) (lf 16846315707)) (node (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 8265042170506912530496) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 6567788577942053109796) (lf 7047258181) (lf 7047258181)) (lf 3473689)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 139648580960286) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 9372063005305799114848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1153018272636338212) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060971) (lf 113263388508236) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 1071972721200316458) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941677) (lf 1098971775351881770) (lf 1941677) (lf 1941677))) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 1116979577059917854) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070630109332) (lf 828759097586614280) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8121147447)) (node (node (lf 1581215) (lf 878304194132918326) (lf 1581215) (lf 1581215)) (node (lf 69823216705591) (lf 918839882200645678) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126021966727823514) (lf 8707800028486463782924) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 141304358887615))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 105564659515436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 1004399483322499084) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 1071946878650122276) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403045515) (lf 3424633) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585039) (lf 7084261376612771282968) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967755) (lf 1098994319501459506) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 140749837828144) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 918841536568459288) (lf 1253401) (lf 1253401)) (node (lf 106115288604825) (lf 7822284265248361283614) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023635) (lf 8560145008904202862600) (lf 2023635) (lf 2023635)) (lf 1693419988264583256)) (node (node (lf 88255274378863047984037892) (lf 1144016570873266234) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864796144299327646) (lf 8265006136212335362102) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457348688) (lf 828752501322055700) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17249018049))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 16643981358) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595131529) (lf 1004393987374891044) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 792724797909237798) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13758472325) (lf 10939990040) (lf 13758472325) (lf 13758472325)) (node (lf 133603213598867) (lf 8264961083723387158552) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 17180647484) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248919729) (lf 8560145031993947045938) (lf 17248919729) (lf 17248919729))) (node (node (lf 14564139161) (lf 878304192522305566) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 8264979106917989695528) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288921) (lf 828752500785184780) (lf 6510288921) (lf 6510288921)) (lf 9445854497302006923448)) (node (node (lf 819747502366670982) (lf 1144030866671910996) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197744825) (lf 7822320309438543102010) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 123157785346106) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 122607895887910) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1153018273038991402) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 13087752250) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1387172460260261908) (lf 9150539907251877609496) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 680003) (lf 6272631650169745866760) (lf 680003) (lf 680003)) (node (lf 16846315699) (lf 1044942872669356092) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220749) (lf 94568939110444) (lf 1220749) (lf 1220749)) (node (lf 4094124077) (lf 9371783753541599313964) (lf 4094124077) (lf 4094124077)) (node (lf 680011) (lf 792710504258076684) (lf 680011) (lf 680011)) (lf 16846332141)) (node (node (lf 97318121824421) (lf 116558433779736) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 8560036937906308562980) (lf 7315693605) (lf 7315693605)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217785703672605851654) (lf 950352988990685192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 7674647265562168016932) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637904994319) (lf 139651667968076) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027697860) (lf 122607895969840) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906480301) (lf 8707908131370195288106) (lf 15906480301) (lf 15906480301))) (node (node (lf 3691192343) (lf 17046683683) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 7379517371482252951582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 7674647250169005228040) (lf 729111) (lf 729111)) (lf 16712130803)) (node (node (lf 1843393) (lf 1008913531129298998) (lf 1843393) (lf 1843393)) (node (lf 34638307647519) (lf 1008918473160097838) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 738668408241160206) (lf 794719) (lf 794719)) (lf 9445881521099197104318))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578930204834) (lf 116559775957036) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877828) (lf 140751649472524) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757367775272) (lf 8707718976887310499876) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 35737416605737) (lf 9150296712871999160344) (lf 35737416605737) (lf 35737416605737)) (node (lf 113813078204559) (lf 134154580066420) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960209) (lf 1098975073886765104) (lf 16040960209) (lf 16040960209))) (node (node (lf 10330573011789929414664) (lf 1008913529116033048) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845495894168) (lf 8265042151815214858270) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826967) (lf 8707800026287440527368) (lf 1826967) (lf 1826967)) (lf 136905775554745)) (node (node (lf 1026915284316102818) (lf 1008913531800387648) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019871287656606) (lf 8265060179407863906358) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 17248821457) (lf 1153011674492731412) (lf 17248821457) (lf 17248821457)) (lf 17249018049))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 109963377180726) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 1004399484933111844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 801731997163995174) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 7379535382582227583000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858317001) (lf 140751649882174) (lf 114912858317001) (lf 114912858317001)) (node (lf 15638077617) (lf 1153055656971763762) (lf 15638077617) (lf 15638077617))) (node (node (lf 3959676955) (lf 1008913529518686238) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610995) (lf 8265006128515753967656) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 1153011673955860492) (lf 15101272277) (lf 15101272277)) (lf 8523833403)) (node (node (lf 1035927981061849222) (lf 1144037463741677664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953526449) (lf 9371864826031473524794) (lf 12953526449) (lf 12953526449)) (node (lf 1925315) (lf 140749837598740) (lf 1925315) (lf 1925315)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 112163071557696) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 950356289807319082) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 8560090984400371990570) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013756563) (lf 13423108168) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 9372062965723380514840) (lf 34638307581975) (lf 34638307581975)) (node (lf 1990867) (lf 7674584199774221926408) (lf 1990867) (lf 1990867)) (node (lf 66528306045013) (lf 1062963868517138492) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960965571011592206) (lf 918828892922937388) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 9150593961442522431532) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 1153018271025725452) (lf 614427) (lf 614427)) (lf 17181917420)) (node (node (lf 101716705222823) (lf 92369580261406) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115943859833552900) (lf 8265096213702441074752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 765702100633337892) (lf 15906709733) (lf 15906709733)) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 113260972589096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503843527) (lf 1004417075240370184) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1044936279626416164) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 139651802185806) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027648652) (lf 1004407182319927344) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826438094895) (lf 1153055656434892842) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893319) (lf 734173610880778264) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 9371765731446508404766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 1044936277747367944) (lf 974871) (lf 974871)) (lf 17114783987)) (node (node (lf 352291) (lf 878307492936286266) (lf 352291) (lf 352291)) (node (lf 106115691405495) (lf 7084387493895012302902) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843423) (lf 765690006005432334) (lf 1843423) (lf 1843423)) (lf 17249067233))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 12214255662) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 122605076447246) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257833) (lf 8707908128071660404772) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460909) (lf 6715389545532692463640) (lf 12953460909) (lf 12953460909)) (node (lf 8191291231262545068174) (lf 116011630624828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040927409) (lf 101167015624754) (lf 16040927409) (lf 16040927409))) (node (node (lf 12416393367) (lf 1144021517937393688) (lf 12416393367) (lf 12416393367)) (node (lf 9150449853405433495704) (lf 9150539910550412492830) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 9076798002143725928598) (lf 5460875833932270125068) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905641238713)) (node (node (lf 30239724216359) (lf 954873085252239432) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 9150593966940080570422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 765693304540315668) (lf 876647) (lf 876647)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3539279) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 123157516910646) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 1004407181514620964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1062940778772791334) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448981879698046982) (lf 13087637548) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3422855189) (lf 9150422813661565763608) (lf 3422855189) (lf 3422855189)) (node (lf 14027448521) (lf 140753327874156) (lf 14027448521) (lf 14027448521)) (node (lf 1071986469257216176) (lf 17181376572) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1532059) (lf 1144021518340046878) (lf 1532059) (lf 1532059)) (node (lf 138001260109995) (lf 837764092583591980) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 765688906493804556) (lf 15101272265) (lf 15101272265)) (lf 2056379)) (node (node (lf 57727112241189) (lf 94568200896536) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119024) (lf 9371900854828492554298) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 140747420958740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326223))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693907620) (lf 136352327729216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344237589254090412032012) (lf 116009885728810) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 1098979475557613610) (lf 15906726061) (lf 15906726061))) (node (node (lf 5704458261) (lf 13690830915) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091763) (lf 8264916051025648255006) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 6494001586253917896712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114405) (lf 1071986461069115452) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572064459407374) (lf 102265520603182) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211759) (lf 1008906378532012078) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056415) (lf 1062950676525318156) (lf 2056415) (lf 2056415)) (lf 69826975227967)) (node (node (lf 128105521160359) (lf 102265185058846) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377215173) (lf 8265060189303468556360) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 8707628904894762926116) (lf 16443613413) (lf 16443613413)) (lf 3309861))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 116558836432926) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 9150593983432754987092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 792723698397610020) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 3228003) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189349415) (lf 123158724870216) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 1044951123436044330) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 1044928579018129450) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876933) (lf 14228676692) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091735) (lf 900806791724908574) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 7674611221371986198536) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 1153035866970128452) (lf 8121147507) (lf 8121147507))) (node (node (lf 105014032031887) (lf 123158389325870) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956063) (lf 1008908577555300398) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 1062926485121630220) (lf 2056395) (lf 2056395)) (lf 141304358985967))) (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 11543101484) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729259987013) (lf 1004392886252634124) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 936838887815741476) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 139653010145376) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 1098994319367241776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 1044936280431722544) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282224791) (lf 107212584632344) (lf 12282224791) (lf 12282224791)) (node (lf 101717107875993) (lf 9150422816960100646942) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023641) (lf 1062924286098374664) (lf 2023641) (lf 2023641)) (lf 9372063017957968363702)) (node (node (lf 1466531) (lf 1008908582051905594) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 9371783759039157452854) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 140747018305550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249067201))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 13825065006) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455598217) (lf 116008409333780) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016073) (lf 765703200144965670) (lf 16712016073) (lf 16712016073))) (node (node (lf 13758472331) (lf 3506559) (lf 13758472331) (lf 13758472331)) (node (lf 7718002739) (lf 6863008534118911098904) (lf 7718002739) (lf 7718002739)) (node (lf 44535523156041) (lf 134154579509308) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906709713) (lf 1062947375842558002) (lf 15906709713) (lf 15906709713))) (node (node (lf 101715094446217) (lf 819744752982736926) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 918826688060964904) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 6272631652368769122316) (lf 5973385241) (lf 5973385241)) (lf 9445854497302812360888)) (node (node (lf 100616656707719) (lf 1008922877850550356) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223011888) (lf 7822284280641524072506) (lf 175926223011888) (lf 175926223011888)) (node (lf 1876163) (lf 8707655917696434176020) (lf 1876163) (lf 1876163)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3473749) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 112162668904506) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 140752454975524) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 7231916403891613597738) (lf 16846250155) (lf 16846250155))) (node (node (lf 113259295359110) (lf 13087719478) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852236821) (lf 9371810764144247308312) (lf 7852236821) (lf 7852236821)) (node (lf 1008921229322191048) (lf 666607515668217864) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577896691) (lf 1062953972912341052) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269909) (lf 900827139132686376) (lf 1269909) (lf 1269909)) (node (lf 1126002723126591642) (lf 7600896322462261133356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761931) (lf 1153014972490792972) (lf 761931) (lf 761931)) (lf 16846250171)) (node (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 9150485886046581620800) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 828753601907441700) (lf 7047258149) (lf 7047258149)) (lf 3490073)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 128105521225897) (lf 94569274638376) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172895966150788) (lf 116009886015530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 828760198977306660) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261243017) (lf 3228009) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637904994343) (lf 116561923440716) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 1098994318964588586) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 140748897353770) (lf 15906480301) (lf 15906480301))) (node (node (lf 954846693886673028) (lf 16644333688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 1144001175226794014) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098995421161226388) (lf 792708305234821128) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523800691)) (node (node (lf 1843359) (lf 918834390481076278) (lf 1843359) (lf 1843359)) (node (lf 34638576082975) (lf 1008911876090232878) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321749) (lf 1153051256375050252) (lf 6510321749) (lf 6510321749)) (lf 140204578889919))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 109962706092076) (lf 102815948431499) (lf 102815948431499)) (node (lf 57730333745221) (lf 116007872462860) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757368004680) (lf 1098968476816998436) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 7379409281792660979736) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 14161477692) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 882802288551755824) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261021641035644936) (lf 954852741401444376) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136902151184553) (lf 8265006123018195828766) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728663) (lf 7674728314962298044424) (lf 1728663) (lf 1728663)) (lf 13872496543863466164312)) (node (node (lf 95119098552453) (lf 918841539252813888) (lf 95119098552453) (lf 95119098552453)) (node (lf 1144019871287689398) (lf 9371810780636921724982) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1585320401457315920) (lf 738671706776043540) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2105569))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 17046683694) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013001) (lf 950352990869733412) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150634525732254580904) (lf 7010555472807673069606) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552835717) (lf 10201096216) (lf 112711552835717) (lf 112711552835717)) (node (lf 837769598262853778) (lf 9150404799263056248856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1513254010252525640) (lf 17181696060) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906513073) (lf 8707718984583891894322) (lf 15906513073) (lf 15906513073))) (node (node (lf 119309428007049) (lf 878307491057238046) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550665754) (lf 9371783751342576058408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 738667308729532428) (lf 8120901705) (lf 8120901705)) (lf 9445854496202495295672)) (node (node (lf 1035927981128999074) (lf 1117015863829921888) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953575601) (lf 9150485882748046737466) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 1153019371074240532) (lf 1892547) (lf 1892547)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 136351925076026) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 122606687060006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639370194860933196) (lf 828760199379959850) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9371900836136794882072) (lf 1499191) (lf 1499191)) (node (lf 679955) (lf 6493992579054663139336) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 1062957271447273532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10335977612) (lf 107213926809644) (lf 10335977612) (lf 10335977612)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 1007699) (lf 7231916387398939181068) (lf 1007699) (lf 1007699)) (lf 17248985325)) (node (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (node (lf 55531042086981) (lf 9371864829330008408128) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 6494019616045590200356) (lf 7852564549) (lf 7852564549)) (lf 3440927)))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 105564391079976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893181639) (lf 1004399483054063624) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 9002812838871671652388) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123601455) (lf 116562057658446) (lf 61027123601455) (lf 61027123601455)) (node (lf 936861435992506508) (lf 116010288382000) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 8781713122063677227050) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 17046986878) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 7822239229252087496734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778263) (lf 8560090965708674318344) (lf 778263) (lf 778263)) (lf 17114800375)) (node (node (lf 123158188507288) (lf 1116992774085738550) (lf 123158188507288) (lf 123158188507288)) (node (lf 69823216672815) (lf 1117015860944044078) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 8707601871202370748430) (lf 778319) (lf 778319)) (lf 9408965512754617893054))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 123156845821996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 950340894765252622) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757233557544) (lf 1153025969217847332) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681343016) (lf 9371657641756916432920) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131405532717199) (lf 17181597880) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960177) (lf 140749300006960) (lf 16040960177) (lf 16040960177))) (node (node (lf 1261056275853262856) (lf 1116982327987077144) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1116998273120780456) (lf 9371846796239801221150) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2023623) (lf 8781587002582412951560) (lf 2023623) (lf 2023623)) (lf 136905775456441)) (node (node (lf 8412490009117514285188) (lf 1144019869408149568) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196298398) (lf 8265096208204882935862) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1153045214564909264) (lf 6567788569145960087572) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 17248821441))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 112162400469046) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 122607895871524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 7010564480006927826982) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789794827) (lf 13087522846) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094058533) (lf 7527109335172172431384) (lf 4094058533) (lf 4094058533)) (node (lf 123709085573325) (lf 1062965523690389572) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248690353) (lf 104465953177660) (lf 17248690353) (lf 17248690353))) (node (node (lf 1302683) (lf 1116982328389730334) (lf 1302683) (lf 1302683)) (node (lf 105015911211163) (lf 8265060171711282511912) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 6494019602851450667020) (lf 14564368585) (lf 14564368585)) (lf 2089211)) (node (node (lf 1384489) (lf 1144050655733727352) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 9371873833230728282170) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 855765297222090772) (lf 1925283) (lf 1925283)) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 113262583201856) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 1004399485335765034) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639370194458083372) (lf 8707664936990316838954) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 7084306415907579953182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 8560027915313891016712) (lf 1728659) (lf 1728659)) (node (lf 8121131093) (lf 140751447654460) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777399830) (lf 927848737165393964) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244527) (lf 9371954890327439704108) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007643) (lf 828760197366693900) (lf 1007643) (lf 1007643)) (lf 16779215084)) (node (node (lf 97318121824393) (lf 94568603549726) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747322053) (lf 9371900858127027437632) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 7010528450110397169700) (lf 16443580645) (lf 16443580645)) (lf 3178789)))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034107016) (lf 116559507521576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893165191) (lf 1044957718224109576) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 1062950678135930916) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 123159530176596) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 950367285326413872) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182190) (lf 828760199782613040) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12282175639) (lf 878288798956634136) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 7084387480700872769566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 140749837500424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577880247)) (node (node (lf 417827) (lf 900822190994817082) (lf 417827) (lf 417827)) (node (lf 140200686117051) (lf 7527109351664846848054) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827023) (lf 8707628892800135020558) (lf 1827023) (lf 1827023)) (lf 17249067201))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 12482723886) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 1062972117136277518) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 8781713118765142343716) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1207006484530044938) (lf 3383707) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12953460905) (lf 6862963498122637312024) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092566125297806) (lf 122609505796156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248936145) (lf 1062950679075455026) (lf 17248936145) (lf 17248936145))) (node (node (lf 101715094462601) (lf 878294296917508126) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120665752) (lf 9371900839435329765406) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (lf 136905641107641)) (node (node (lf 88858040197222780681601030) (lf 1008916280780783688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702576) (lf 9371954895824997842998) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 8707628896098669903892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3211601) (lf 2617368583) (lf 2617368583)) (node (lf 33538124849165) (lf 136351656640566) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 1044957720103157796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 140748628918310) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105863866925062) (lf 1335342) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7852154917) (lf 9371783742546483036184) (lf 7852154917) (lf 7852154917)) (node (lf 15101206735) (lf 7674476113383164837896) (lf 15101206735) (lf 15101206735)) (node (lf 1153052362329948336) (lf 140750240546878) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10671579283) (lf 92369915854888) (lf 10671579283) (lf 10671579283)) (node (lf 855786745484361882) (lf 900814488306303020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 7010528436916257636364) (lf 16711950553) (lf 16711950553)) (lf 17114816755)) (node (node (lf 26940786663433) (lf 10200924184) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 9150593969139103825978) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1153025968144105492) (lf 1876069) (lf 1876069)) (lf 3375385))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707655931444491223180) (lf 139650862661696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 122606955495466) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 140749837778986) (lf 15906726093) (lf 15906726093))) (node (node (lf 5704425477) (lf 13691805772) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957927) (lf 9371720695450234617886) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 6567788562548890320904) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114389) (lf 1099008059235991612) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671579279) (lf 105564055535662) (lf 10671579279) (lf 10671579279)) (node (lf 35738356211743) (lf 1144014369366392878) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 1098979473544347660) (lf 1826971) (lf 1826971)) (lf 14093884496544902529118)) (node (node (lf 128104447402121) (lf 105563719991326) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 9150593976835685220424) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 8781415881189735350308) (lf 15906676933) (lf 15906676933)) (lf 3326245))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 90119) (lf 90119)) (node (lf 128105521160357) (lf 123155906297886) (lf 128105521160357) (lf 128105521160357)) (node (lf 7822338331541218279556) (lf 9371954912317672259668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 8560081973902582349860) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3309923) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637904994347) (lf 136352864600136) (lf 34637904994347) (lf 34637904994347)) (node (lf 112713566560397) (lf 1062965521945559082) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1062942977796046890) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295441557) (lf 15033720928) (lf 14295441557) (lf 14295441557)) (node (lf 135802505339063) (lf 954849988058660894) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070630109380) (lf 8707628889501600137224) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523817079) (lf 8707908152260916215888) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140077751713934) (lf 136350381572142) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148527) (lf 1144016568389681198) (lf 34638576148527) (lf 34638576148527)) (node (lf 1663131) (lf 1098955282677465100) (lf 1663131) (lf 1663131)) (lf 141304358985919))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 100067101294636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 950352989259120652) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1044925280483246116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3375481) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585063) (lf 139654620758136) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 140751649767472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1062950678941237296) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 819744752580083736) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 9371783745845017919518) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777815) (lf 140746615652360) (lf 1777815) (lf 1777815)) (lf 2039929)) (node (node (lf 1351717) (lf 1008913531397734458) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 7527136373262611120182) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 6493992585651732906004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2105593))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 14227767342) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 1004407180440879124) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016041) (lf 6567833615037838524454) (lf 16712016041) (lf 16712016041))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816619585683) (lf 7527091320773662916632) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 17180549180) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709681) (lf 1098976173398392882) (lf 15906709681) (lf 15906709681))) (node (node (lf 119309428007061) (lf 878301993499017246) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115755) (lf 1144006672784932904) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 6493992581253686394892) (lf 6510288969) (lf 6510288969)) (lf 9445854497302812229816)) (node (node (lf 127005875314855) (lf 1117009266760155220) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691389105) (lf 8265006138411358617658) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876131) (lf 828760197903564820) (lf 1876131) (lf 1876131)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 113262180548666) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 950352991003951142) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 8707655929791062081578) (lf 15772246187) (lf 15772246187))) (node (node (lf 113260302033034) (lf 12483584058) (lf 113260302033034) (lf 113260302033034)) (node (lf 7852040213) (lf 8265060162915189489688) (lf 7852040213) (lf 7852040213)) (node (lf 1728595) (lf 7674512142180183867400) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 140750239547452) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269901) (lf 1008913530189774888) (lf 1269901) (lf 1269901)) (node (lf 4362575931) (lf 7822257251347178405932) (lf 4362575931) (lf 4362575931)) (node (lf 1007709) (lf 6567833600744187363340) (lf 1007709) (lf 1007709)) (lf 17249034485)) (node (node (lf 57727112224777) (lf 112160387203096) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 9371846814931498893376) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 747687702123823140) (lf 7852630117) (lf 7852630117)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 11274666024) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 1004392885984198664) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 801730897652367396) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309476966532) (lf 3309929) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189316623) (lf 123158993305676) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 140751649718314) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 8707718980185845383210) (lf 15906676941) (lf 15906676941))) (node (node (lf 2080579607) (lf 16643981379) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841239) (lf 6863008537417445982238) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 7674638242969750470664) (lf 729159) (lf 729159)) (lf 7986896951)) (node (node (lf 1581209) (lf 918841538581725238) (lf 1581209) (lf 1581209)) (node (lf 69823216705583) (lf 1144019866924613678) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321741) (lf 6493920524759159963662) (lf 6510321741) (lf 6510321741)) (lf 9445881521099734106334))) (node (node (node (lf 2483101701) (lf 3195197) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 112161729380396) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259970569) (lf 122604942229516) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004648) (lf 140748494700580) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 7822131139562495524888) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967751) (lf 116011631575108) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696983758) (lf 1044931877553012784) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573011789929414664) (lf 954870333587488792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136902151184537) (lf 9371810767442782191646) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827015) (lf 1153029265873731592) (lf 1827015) (lf 1827015)) (lf 1693419988264484952)) (node (node (lf 125905692598437) (lf 927847087293972544) (lf 125905692598437) (lf 125905692598437)) (node (lf 9371810785588751548574) (lf 9371846809433940754486) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101272273) (lf 7674584206371291693076) (lf 15101272273) (lf 15101272273)) (lf 2105537))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 102266795671606) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 1004396186398179364) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 8560081975002093977638) (lf 1925227) (lf 1925227))) (node (node (lf 13758734477) (lf 13087473688) (lf 13758734477) (lf 13758734477)) (node (lf 1089973376620322978) (lf 9371765728147973521432) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1513262256791076936) (lf 1044957721847988286) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17248886993) (lf 1153025970157371442) (lf 17248886993) (lf 17248886993))) (node (node (lf 7969822186296669536392) (lf 954852741804097566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124558541550600218) (lf 7527136365566029725736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 7674584201973245181964) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 1035920284480454790) (lf 1117015865977405536) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197744817) (lf 9371846811632964010042) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892515) (lf 101165002358804) (lf 1892515) (lf 1892515)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 139650460008506) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1044957720237375526) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933164) (lf 801734196187250730) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 9150593950447406153752) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 738665109706276872) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 140750642249788) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 819749701120606252) (lf 1302559) (lf 1302559)) (node (lf 1423172670715281452) (lf 9371873825534146887724) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 679963) (lf 8707655913298387664908) (lf 679963) (lf 679963)) (lf 140754267570412)) (node (node (lf 92919941079177) (lf 136349643374616) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 8265069192104676802624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 6567806592340562624548) (lf 7852564517) (lf 7852564517)) (lf 3473695)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 109962437656616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 122607895642120) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 1153019372147982372) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294652502150) (lf 3244397) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060943) (lf 123159127523406) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062963875027697804) (lf 122607358148656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 61030076637231) (lf 9003074050948594499626) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10268893331) (lf 17046683715) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 101164197052424) (lf 974919) (lf 974919)) (lf 16712130791)) (node (node (lf 303139) (lf 1116999922186387510) (lf 303139) (lf 303139)) (node (lf 69823216672799) (lf 1144037459110920238) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 747675607495917582) (lf 1040479) (lf 1040479)) (lf 17249067257))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 136350985551916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527523827993837576) (lf 1004392886386851854) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16712016103) (lf 8560226089090658467876) (lf 16712016103) (lf 16712016103))) (node (node (lf 1206988890263601156) (lf 3219847) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369121227842879528) (lf 9371702677753190219800) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 131405532684431) (lf 17181696184) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248936169) (lf 9003074054247129382960) (lf 17248936169) (lf 17248936169))) (node (node (lf 1261056275853246472) (lf 1116999920173121560) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1116998273120780440) (lf 8265060166213724373022) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1630359) (lf 9002947931467330224136) (lf 1630359) (lf 1630359)) (lf 141303956283625)) (node (node (lf 1026913085091496068) (lf 918844288233209928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 6494019607249497178132) (lf 843877) (lf 843877)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 3440975) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 113261912113206) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 116009483075620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 8560090982201348735014) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794823) (lf 11275624488) (lf 43432789794823) (lf 43432789794823)) (node (lf 4094058517) (lf 7822257240352062128152) (lf 4094058517) (lf 4094058517)) (node (lf 14027448525) (lf 1099008065611399276) (lf 14027448525) (lf 14027448525)) (node (lf 1153052362330144976) (lf 129754720993340) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1269907) (lf 1116999920575774750) (lf 1269907) (lf 1269907)) (node (lf 138001528610987) (lf 9371873823335123632168) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885013) (lf 6567806579146423091212) (lf 16711885013) (lf 16711885013)) (lf 2056435)) (node (node (lf 26940786663461) (lf 86871619387416) (lf 26940786663461) (lf 26940786663461)) (node (lf 17248559289) (lf 8265096210403906191418) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 1062930883168141332) (lf 1990851) (lf 1990851)) (lf 3326221))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 116561118134336) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 950357389318963242) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941739) (lf 101166478753834) (lf 1941739) (lf 1941739))) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 9371702681051725103134) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 8707601867903835865096) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 1062977062656868412) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960982613777399822) (lf 1008913530458210348) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 837769590141796398) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 801717703512834060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17181868268)) (node (node (lf 128104984289447) (lf 10603577374) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907840344261) (lf 9150593972437638709312) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 7674611236765148987428) (lf 15638241477) (lf 15638241477)) (lf 3195173)))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 140752454746120) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 1098979475154960420) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3244399) (lf 2885787659) (lf 2885787659)) (node (lf 34637770743823) (lf 136353669906516) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806735) (lf 1044957720908464176) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503516619794991923246) (lf 7010564485504485965872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546515) (lf 774708756306296856) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719529) (lf 7379535385880762466334) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777875) (lf 882780298319200264) (lf 1777875) (lf 1777875)) (lf 17114783975)) (node (node (lf 1351843) (lf 918841538850160698) (lf 1351843) (lf 1351843)) (node (lf 140200686117047) (lf 7822257256844736544822) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 792711603769704462) (lf 2089183) (lf 2089183)) (lf 17249067257))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350187) (lf 12885426222) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614601) (lf 1071979316391034894) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016101) (lf 1153051257985663012) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105564995944616) (lf 7822194189957278826520) (lf 105564995944616) (lf 105564995944616)) (node (lf 8781650092566125265038) (lf 129756532932668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248936113) (lf 1098979476094484530) (lf 17248936113) (lf 17248936113))) (node (node (lf 10268876937) (lf 878296495940796446) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 9150593953745941037086) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 6493920523659648335884) (lf 6510288981) (lf 6510288981)) (lf 141303956185273)) (node (node (lf 88859811120685952419553314) (lf 927853686511222860) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028284) (lf 9372062982216054931510) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 828759098391920660) (lf 1892581) (lf 1892581)) (lf 3293443))) (node (node (node (lf 2617434119) (lf 3293521) (lf 2617434119) (lf 2617434119)) (node (lf 59927477723173) (lf 139650191573046) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 1062965521542905892) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 8560226090190170095654) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 548910) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852154901) (lf 7527136356769936703512) (lf 7852154901) (lf 7852154901)) (node (lf 14027432137) (lf 6493893499862860808200) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362061512880) (lf 140750643200068) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 12550660251) (lf 819747502097350696) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998078634) (lf 918828887084220460) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885001) (lf 7231889365801174908940) (lf 16711885001) (lf 16711885001)) (lf 17114816747)) (node (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 9371954898024021098554) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 6272640672762163413028) (lf 7315726437) (lf 7315726437)) (lf 3408153))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693907596) (lf 112163608428616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 950363986388828202) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726061) (lf 855777391849996330) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268876947) (lf 13825065027) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957911) (lf 819741997224280094) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 7674593206973476683784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 140753326932028) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546511) (lf 107215269134382) (lf 10671546511) (lf 10671546511)) (node (lf 69823350956087) (lf 864793387331960878) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 855760899175579660) (lf 1728715) (lf 1728715)) (lf 14093884496544902398014)) (node (node (lf 101716705222821) (lf 109961766567966) (lf 101716705222821) (lf 101716705222821)) (node (lf 125908377247941) (lf 9371900864724097204300) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1153014974101405732) (lf 15906676901) (lf 15906676901)) (lf 3162407))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 136350046027806) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 9372062998708729348180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 8707655926492527198244) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189349391) (lf 139651399532616) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 1062972119015325738) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941709) (lf 1071950177185005610) (lf 1941709) (lf 1941709))) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 1008893184392413214) (lf 101717107859607) (lf 101717107859607)) (node (lf 972894631594852500) (lf 6567833598545164107784) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 8781695128555888640080) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302681) (lf 837769597188259894) (lf 1302681) (lf 1302681)) (node (lf 34638576148511) (lf 900825483422728238) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 140746884087820) (lf 2056347) (lf 2056347)) (lf 141304358953151))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 102266124582956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874309) (lf 950356287794053132) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1062939679261163556) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3408249) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 6346391613663047041048) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 140752455073840) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718415) (lf 1098979475960266800) (lf 17114718415) (lf 17114718415))) (node (node (lf 6715326495144419672198) (lf 837759151089598488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614297241) (lf 7379562407478526738462) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728711) (lf 7674701293364533772296) (lf 1728711) (lf 1728711)) (lf 1693419988264583272)) (node (node (lf 3020234789) (lf 1116994973108994106) (lf 3020234789) (lf 3020234789)) (node (lf 140200551833759) (lf 7822284278442500816950) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 6567779561946705330196) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249018081))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 15033172014) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 1062965520469164052) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638012073) (lf 828759099599880230) (lf 15638012073) (lf 15638012073))) (node (node (lf 11610988677) (lf 1335363) (lf 11610988677) (lf 11610988677)) (node (lf 133603213631667) (lf 7822239225953552613400) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 17181597756) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248919761) (lf 140749434224690) (lf 17248919761) (lf 17248919761))) (node (node (lf 12416393353) (lf 837759151492251678) (lf 12416393353) (lf 12416393353)) (node (lf 94902964506261946789871642) (lf 8264961092519480180776) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120967257) (lf 6567779557548658819084) (lf 8120967257) (lf 8120967257)) (lf 9187586568371679461560)) (node (node (lf 127005875298439) (lf 1117009268907638868) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575609) (lf 9371810782835944980538) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 801722101559345172) (lf 1925351) (lf 1925351)) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 116560715481146) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772278987) (lf 1004399485067329574) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 9002803834970951778346) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113260302033030) (lf 12482797626) (lf 113260302033030) (lf 113260302033030)) (node (lf 1387172460931465236) (lf 8265096191712208519192) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 696403) (lf 6125057697579801018376) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 936856480001851452) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094669) (lf 1144021519011135528) (lf 10403094669) (lf 10403094669)) (node (lf 35738222026797) (lf 8264979109117012951084) (lf 35738222026797) (lf 35738222026797)) (node (lf 761883) (lf 828759097855049740) (lf 761883) (lf 761883)) (lf 17249034477)) (node (node (lf 57727649128457) (lf 113259898847256) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 7674593222366639472676) (lf 7315693637) (lf 7315693637)) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 100066832859176) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302198343) (lf 1004393985495842824) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 7010564478907416199204) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 3342697) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060967) (lf 136353133035596) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 140752455024682) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 8707800044979138199594) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910023) (lf 16644595832) (lf 1677910023) (lf 1677910023)) (node (lf 135802505322675) (lf 7084369466302363254814) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 8560081958509419560968) (lf 974937) (lf 974937)) (lf 8523800631)) (node (node (lf 1843353) (lf 1008906383028650038) (lf 1843353) (lf 1843353)) (node (lf 69823216705567) (lf 1117002666804314158) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 6272631653468280750094) (lf 6241820749) (lf 6241820749)) (lf 9445881521099733975230))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 837764100167843978) (lf 113261241024556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874249) (lf 1062972117002059788) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 8560145024297365651492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622121) (lf 8264852997332330070040) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967695) (lf 127558315606120) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960233) (lf 1062946276330930224) (lf 16040960233) (lf 16040960233))) (node (node (lf 1261056275853262868) (lf 1008895936929988632) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 136901614182553) (lf 7822320294045380313118) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023647) (lf 8560226073697495678984) (lf 2023647) (lf 2023647)) (lf 1693419988130267224)) (node (node (lf 774711505958748292) (lf 1008911880586788928) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1144019871287689374) (lf 7822338321638029361206) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 17248821465) (lf 9002749779680795328532) (lf 17248821465) (lf 17248821465)) (lf 17249018081))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 105565330604086) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906121) (lf 950356289404665892) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 828760199111524390) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 10940039198) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089971177395601554) (lf 7084387477402337886232) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1513262256791060552) (lf 1071972722542493758) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17248886961) (lf 8707800049377184710706) (lf 17248886961) (lf 17248886961))) (node (node (lf 1269787) (lf 954870333990141982) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 7600923341861002149928) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 8707601870102859120652) (lf 8120901657) (lf 8120901657)) (lf 8523833459)) (node (node (lf 8486322021408760414342) (lf 1144037461594194016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559295) (lf 8265060181606887161914) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 1098979474081218580) (lf 1990891) (lf 1990891)) (lf 3195149))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 140752454991910) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 7010564482205951082538) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 9371954879332323426328) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728707) (lf 7010501413119470108680) (lf 1728707) (lf 1728707)) (node (lf 66528306159701) (lf 1044949469739221052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 17044242358287) (lf 837764099630121004) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 9002803818478277361676) (lf 1007691) (lf 1007691)) (lf 17181917428)) (node (node (lf 128104447402149) (lf 139648178307096) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115941660810297348) (lf 9371873836529263165504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 828755800930730020) (lf 6778560549) (lf 6778560549)) (lf 3490079)))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 112161460944936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512007) (lf 950373879711924232) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 101166076100644) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812294652502148) (lf 3309933) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34637770743847) (lf 136353267253326) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062962225558880396) (lf 950363986791481392) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438291503) (lf 1153051258388316202) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671562903) (lf 17047249022) (lf 10671562903) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 9150404802561591132190) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 936849886690279432) (lf 581655) (lf 581655)) (lf 16712130743)) (node (node (lf 319523) (lf 864793393975787578) (lf 319523) (lf 319523)) (node (lf 69823216607263) (lf 1144050653250650158) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 828755799454334990) (lf 778271) (lf 778271)) (lf 2105599))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 139649520484396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877768) (lf 950352989393338382) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 8707800041680603316260) (lf 15638257865) (lf 15638257865))) (node (node (lf 1207006482449645572) (lf 3416479) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879686313) (lf 774702701878804504) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 122608297689148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040927441) (lf 1153051258790969392) (lf 16040927441) (lf 16040927441))) (node (node (lf 10268893333) (lf 1144003925751349272) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424628641944) (lf 8265096195010743402526) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2023575) (lf 1153035862943596552) (lf 2023575) (lf 2023575)) (lf 141303956283577)) (node (node (lf 1026915284114751620) (lf 927851487487967304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356260913) (lf 9371900852629469298742) (lf 35738356260913) (lf 35738356260913)) (node (lf 876645) (lf 828755799856988180) (lf 876645) (lf 876645)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 59927477755949) (lf 116560447045686) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 122606552842276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 1044936279760633894) (lf 16846266603) (lf 16846266603))) (node (node (lf 43433863667727) (lf 11544059948) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852236851) (lf 8264979098121896673304) (lf 7852236851) (lf 7852236851)) (node (lf 123709085573321) (lf 140753327775852) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153052362330144944) (lf 134152767569980) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1269899) (lf 1144003926154002462) (lf 1269899) (lf 1269899)) (node (lf 102816351084699) (lf 9371954888128416448552) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 828755799320117260) (lf 14564368537) (lf 14564368537)) (lf 2056427)) (node (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559281) (lf 9150539925943575281722) (lf 17248559281) (lf 17248559281)) (node (lf 1990819) (lf 1098959680723976212) (lf 1990819) (lf 1990819)) (lf 3293455))) (node (node (node (lf 40133852209159) (lf 3473761) (lf 40133852209159) (lf 40133852209159)) (node (lf 792728653582860428) (lf 123158187999296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947140) (lf 116010826154026) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 1062950678538584106) (lf 15906726093) (lf 15906726093))) (node (node (lf 5704425491) (lf 13691543628) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503480342) (lf 774706000413687838) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 64327135043605) (lf 1153011673687425032) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 140753058463804) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777367054) (lf 100066497314862) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956091) (lf 864791188308672558) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 101164465487884) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 101716168335497) (lf 100066161770526) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713432342661) (lf 9371954901322555981888) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 8560054952304818077732) (lf 15638241445) (lf 15638241445)) (lf 3227941)))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 136350717116456) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 1004380791624548364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 140749837729828) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3342703) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585067) (lf 139652204838996) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465414) (lf 1062965522348212272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 8560090987698906873904) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159251) (lf 878296495538143256) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 7822257243650597011486) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827033) (lf 936823494652952584) (lf 1827033) (lf 1827033)) (lf 17114783927)) (node (node (lf 1368227) (lf 954865386523361338) (lf 1368227) (lf 1368227)) (node (lf 140200686117023) (lf 8264979114614571089974) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 140749837549582) (lf 1826975) (lf 1826975)) (lf 141304358969537))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 13422362670) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 950352989795991572) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 1153055656032239652) (lf 15638241481) (lf 15638241481))) (node (node (lf 1207006484530044932) (lf 3441023) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1466419) (lf 8264916047727113371672) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 129757338239036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040730801) (lf 140749837844530) (lf 16040730801) (lf 16040730801))) (node (node (lf 12416393365) (lf 89620801241118) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399027) (lf 9371954882630858309662) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 828743704692031500) (lf 5973385289) (lf 5973385289)) (lf 136904835801273)) (node (node (lf 88859811084653856798556166) (lf 1008918479804039244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702576) (lf 7527136375461634375738) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 792714902304587796) (lf 1925349) (lf 1925349)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 105565599039546) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1062972118612672548) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 6567833617236861780010) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 1597486) (lf 113810124955783) (lf 113810124955783)) (node (lf 4093943829) (lf 8265006119719660945432) (lf 4093943829) (lf 4093943829)) (node (lf 15101206733) (lf 7674485120582419595272) (lf 15101206733) (lf 15101206733)) (node (lf 1153051262549885104) (lf 140753327554668) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12550627475) (lf 837761900606865448) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 954857684640055340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 8707628891700623392780) (lf 14564270233) (lf 14564270233)) (lf 17114816699)) (node (node (lf 57727112241161) (lf 102264782405656) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 9372062984415078187066) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 6494001601647080685604) (lf 7852597349) (lf 7852597349)) (lf 3424537))) (node (node (node (lf 9740205152083657170950) (lf 3162467) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062944631225090188) (lf 113263120072776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 950367284923760682) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 882798990016872490) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235091) (lf 13826023502) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 837756396002197534) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 8560036922513145774088) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1117027414004498644) (lf 140753461166140) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12819095703) (lf 109964249595950) (lf 12819095703) (lf 12819095703)) (node (lf 35738356146207) (lf 900822184887795758) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 882782497342455820) (lf 2056403) (lf 2056403)) (lf 14093884496544365527102)) (node (node (lf 97318121808009) (lf 112160789856286) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747289221) (lf 9150593979034708475980) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 6567833613938326896676) (lf 16443547845) (lf 16443547845)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p31944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x339469a8305096b0f1c69b87371f850c16300836d1a4e1b84686819d182e30641a983a306aa347c16a8d1719ca07ac102832506060c140258cfd036e0a3c146822d1a66337c25a86ff0b921ab42598588896b1404281853908aa0f8c03684b50c3a107a1b6c6e11a1a0a2c67e82ff83d6345a078c6e11a1a06740788ce5009603b417f8f0f036e17042fe8f0b1a6220243dc836d1f8208cc7a680ab1a4e0a4466f47b984ae347a1b6c1d30566204c3dc882d06da347a404c0f119ca067402582ff036e170478586e11a1a347c1db8d1705f2349a17fc0f119ca074c3708d0d033a08e417f8d031a2e07ac102880919fa3d4469782eb1f72183478588070dca1ed469a8811110e177c159862d076a1c947e1c13f0669195e32b86590b113ee611c86e11f7234327e0cd031a1a3d44142830b1a4d2026681823903a61b844048d0c85ff03c467280ed033a09ac17f8f9305a21ba43b942ff84d6347c0d6823901da012c0e986e11a1a06741a7835906ae08ac1168d27076e0bfc2ea802500a6345c0f5820519fa34bc145860d037e0acc7dbc7fd1166204217fc6e11a1a347c69383b70ee606747858d2701da012c60b8c1905fe25f47c2c3e50b1125f62ec8025038e17640128721024a0c6217fc19d1e1603b402586e11a1a305c60c81eb063a0bf417f832319fa042c145850112fa14e42ec821d883a0092078c1d30dc2343407a821d1a063e1411c82691a3e0b8c68b8d3503d633f4078834f1a4e0a2c1db82b310261ee4416836c81e306747c980f102d53e167c2819d036e002c0068fb705a2173c11a4fb7833a06dc02380f506ae05aa7c1c04719b61b8468682551a3d08767db82eb043a3e0a7dfc8071f7b1ed440882b49f073e0c111c19d0c021b940db800d059d087610e86e10472345c0f582051ea234bc7de8d310ca2177411188070f6a22447924fbd9a3e3eee1718d350ed634da7dbc21d03a61b846868fb70472345c404c1eb040a33f47a88d2f0c1a06f43ff87b910123ee6110822319b6194413a8d309f6f345c10e81d30dc234340ce81eb040a33f47a88d2f0c1a06f43ff87b91012088466d8047036e17f469886510482088a110c09d047e08827dac7ff1f6722d44044f7b83d206747d981b30b7a16fc7bd4fb38012002c0e685c704653e467c58d2b033a06c47c881ae9f63196c1194faf833a002c0db4fad82b20d7a7d5c19d036d3ea67be87cc9f4f0f840278603080d3e961f0804f0c0610227cac19d0bee06c27bec8b3100d1b86370819d1ef93dee0e6801304651b860ce827104de098c6988d1f19b6340c7ca86e11a56180c7bd81b49f47119424a4fa19e8605aa7cfc0bd1f3b225c7cdc86f0fa53e662a985089eef089c7bb88069f2f1f447bcc8a310811b861378cdb006a09c469884750bce0f6c68f82631a063e5404e8651033208e40ce86e1036a17043008d350ce2224444a87b50f76201c420822707e20cf41a184f71a223de467246e184de336c01a82711a6211d41318d03013a08e40ce81d303d2080467e8d2f0c1a1b847bbc7b51eed1b866988cdb0bce0f6c04e86510332347c3fe880710fe3dbc11282270b76337c14b833d06861b846938d1105a2005400d818101c13e5604e8651033208e40ce800d004e013c0258d2b19ca0f6c2f38475017a1f343e887b50f76201c420822707e20cf41a184f71a2234d47c9c6e505a13e460258ce5008e336c013800b07b606742df85db0bfa18046988d3508ea13dc1f888410f761f441198d031f1f027412680bc9f1b06740d74f8b833a013c30181b29f1322543fbc8a30fed3e1e33280b104693df67be8ce51a2e07f40d88f858c023e0e69a8f8185c6347a7bfc6010dca0b4400681b69efb012c0d78f7b83fa345a7bcc0ed05a13dde3e680bc91071eec44185ba92e333f44b882ab16ba3d44146828f19be34cc7bac0ab1ee719841194f71900e22cc4484f6f8332016c14c81be9edb22ec3f34f6b8bf61db2073c51b0fd622ac43440e581ca004c0734f698dca1bfa7b3c2f906693d966788d1f05be33927b1c1a302aa05641684ce385c20b946714f6180ae18340df4f5f93da1bcc4f441578a3e14740ab8f5d816216227adc51f0a3a02a405685889eb302ac32d82369eaf0f047aac8a9115620d22d6c5990b5e16b43c68583096d3d4e450884c9ea333f468682831a053d3e00c80090bfe1022679c1dd03aa33ca79cc59b1e7137760cb8195033237727a6c1a3069e0b442e782309e97198c119476186c6116e3b187610bb1115622d852108a93d261f085030bfe102a7a3c19d0c0606da32ec65f0cba16227a2c55f02993d0e0aa815700493d064398633916e2182318c6330b6a18c279fc45f08f13cf60ce819f042d3cee2ce85390f161622289c5190a261df279cc41309793cde3af87909e6b1d643b94f3388c21242798c661046d3cbe3f388bb0fb53cb638f83ae9e57165c0a8875102ea3ca63be87ef10f6230a793c22f0466056433186650b11216e21483ed099e0d7641f88b510b50d6e1ae858706b53c96328866c9e47002c1194f218c0e194c34e4f1f86ca0ef278ec67d0d1e176278dc2c105e53c6604584569e2f153c3944f1586f63c42789c5910a7a162c2d34f11822605ca2d1c5490b45028e05180a70b113c3e2e985bf1e1b012c0db4f0b81da0b3a784c1950351) (ReplayFast.packedGroup 6 0x4096797812ea04704347f740978242105c29c4095812a002404b4fe18c7a3f82810c5110b4d40763ce87130b3a1bd437c87532039407e3a9878ea03b1e3480dc69f0d4617627f2c5951fc9406645d8870a02f1f9c0b94fe58b4e21c445d87e711723f927f4c54309ce3fa2412c83b104940567899013877a404643c900f90f620da430c4e70a86043407c812f0fb61f7445d88b70fce21840b9856709f940363768ff0a01715743218748a01321c4803c8bb117140163ac90038d0e1dc2800c5950e1e0df43be4fff90e23c4a7fec5950e1e0e543be4ffb8a92169a7fcc77d1fef22e445d883107793fd608180fd00493fce20984589fe3150c7f5c4e70b163faa7f7c59706ea05440b94feb81f23faa173c2c105cd3fb6273853d1fd713f47a08f129fd313f40978fe790c222dc3ee4fe582e614643be4fe38ebe1c4c2ce879f07361e3a7f0c7130b3a18d42ec875d0d3e1e327efc6f50df217627eec87b0fdd3f6e3948fd990f221ec4574fd7877a3f563f38fd3917620c20d4c03b03513f462a985069f9f0fcc2834fcd814a3dca7e5c07d0ffb1ff445987c28c43188c31085389f931d7c7bbc71f0f1d34460cf86231a2134360cf8d0d061214e43118f769a1b067c0e583330e2a34327e3c5d30b8e01940e64fc5915e3f0e43d87e29f83196c052826d046906de0db87f499bf186c66f4fbd815e16227ddc65b04611efe0d187be9f73194c150809f04493e4630d81f506093e0e05684b101c201a429c45ad8a42148c2d64f81813e0a641124f7f8e2e157432487469eef01c40e64f65815608ca3e9c86f0fa602d27a8c1a30dca0b3a421c86f10853d3617f87f29e93121c2c44cfd83b233f2791c4850b113c3e32886709e1b105c0124d35813a02f2699c3db09ee0fba698c1a3002a0b3a695c09b0169349e0788f649a2f154c29c4d1180e2073a686c6230a711d2e0268f488e871d0c291874a9a072054445c8a3111533960b0815f0049337e03581d08f9f22d43e74cdb9176229260cc80b10023dba3dbc7b7000d305e33185889133228c44a440b87c2123c205482d87b617ac27b83f08fcb067478647c18f821f92404c583092906d60ce85f70369201e2fe87b9833a06d23dac3e108151b86038853886db06dc449430580d60732176c7cf036f22d440941b18c0206be0ce81b081e306740d780f1067a06dc18282390dc206d400687b51a6a0bb47c9826b1a220db468147b5836e067437081b500963e0467246e1860a08e40db81af01e206742fe87b51a06347c1a18d11100e345a182cf91036f06dc68b42c3833a3dfa0dbc305035e03c419e819d058618040db800d00963e4c6728cdf1a210b0e18281af01e2067469a82c31a22347c40382e31a061ee467242c3840a34bc2ef81eb19fa183418281d3035e03c4370819d05860b0416e8ce5009606dc2fe86031a6234ac1ed87b91a063d4432881bd0b761ffc45a88808f733c3c02581af01e20cf40ce8235014a20b460b4305835e03c40ce83051a061ee46888d171a3e201e19e83411a4e0be416682cb0dca03b469a82e319c91efe0768f928f730c1468181af01e20db61a18d1e860b06ac11c81d3035e03c413582691a62347c66d87b91a220b5418282d70582339468b8d3503d608141b68cfd1a5e18340de85dd100a19ce33987bb8f7e22623dcc1af01e20d940e9833d0dc234340ce87bb01da33941718d351a2e1b940f58205059a33f469782eb05f21ee23ddc1af01e20d940e9833d0dc234340ce82cb05d6345c0f5820505f233f469787b99a4e18341458c1905650bfe45987fc835f065c67e82ff0332340c0ce81af0f6a17f413581b0835f067411c8f83035d1ed617688090f7234d2078c6e11a1a067407887b5047206c40d785fd008e34c412c8cda8f6b03c40ce87b50bfa06d40258d1f1f7633923dac0f112e234ac0ce8d3105da34d43dd88090f72340c3da81b5004e011c66d809d08ea3dda3dac0f105da34d440487b91a0634c42f286e1033a170468f82d705c634446728f251e1622447e087b5100e3ee24b8c19d009e180c0da480985da34d469886e11a1a06747c581b1035e34ac2de8009008e012c66d849919ca11d416e89711a22345c17d81d08f770bb469a8d31033a19343288d030f723c8c0d747b99a621b84686819d04d2347c66d82d705c6345c6888ce5009606d42e085f70c063c2c6978d2b09320bec17c847519fa1ee469342ed9a621b84686819d0c0206d40068011004e011c027804b19b634ac24c8ce508ea0bb4326864f0ca234cc6818d1f05aa345c68886e51f260b3c2ec834f05f618546938cfd1a5e1ee60ee828b16850bb669885e708ea0f6c30086e10cde22543dd884107e213d468f82d51a2e34447b487390e6e1b7a078cd17101203c468887b91a3e0b5416b8ce505da34d269bc7fd0f6a224433642ed8dc234341028d2f03d633f430681d305da06f425acfbd0ff90bb60f58cfd05d60bb425a8d2699bf0b5468f4c19902a06f4400c7bb1001305e0ce81b70c0634ac2fe8d3119b6126423a8a2c8f7308e43708d0d033a3e0c0db85fd0f7234c2416c2390dc234340ce800b014a06dc66d85fd04b234c2404c0f11a221b8418282ff1ea10db623684751e9234aa182c6e11a1a06741b68d271a2e07ac67e828f051a34cc66f8661015608dc68f82d505ae)) (q (ReplayFast.packedGroup 6 0x228c3e34869916a21a23dbc8b50f6d20fe45a883e8feb22d43fa4881916a224a428c8a110a1146e455851a90ff22ac454484f916e213a40dc8b71035209e45d8826905f20bc44f486f905e223a422c82f10891046437841090bb21bc42e47d790de1f5a3e4c86f0f9116ee45985ba90db22cc44d45bb90fe16ea435c8850b7521a644085ba8aeb21b42ba451b90d2146a423c86b0a3510464238410a1fb1c1484ac75102a242520e0c197038143ee08981738b2e05ca2d2c5910b4943e600d82d0a063154c81847818b2a1e02862c7091e2d3c562cb8f149fa315848624fcd89da3f42416c0391059337e0cf8cde9f7306647dc4f6583423d927bfc3251efd0c160cf83049f2706847e64f5983423d627a5c1a31f253cde0d08f4a9e63167479b4cf183423cc2201c3e1080510261f084088dd713c437540f389e603ca0d9c19d0365073e0cf81ce83a3067c0e8422f834208ba2d9c5990b6507360cf81cc8397067c0e541c9833e0722285c4ed0a15141e276850688d70f94235440587c21012203c3e1080d12e62cd84b8883f0f8c20f4237834208da118c1a1046108d60d082348467068411944bb8b3612ea25bc59b096d12f62cd84bc897f166c25f47938b3a1e4a3c6c59d0f191e462ce879081e303c467842d183460b42167c1a3059d0b2e0d182ca859b068c1664f0b83463c2a3c7c59d0f1d42461d09090a06b1d4c81a500f8e32403a7e0c1a11f813e460cf8f909f0f06847c34f7b84c63dea82bc7450e8642843889056830b167c0c250f781f204ba87ac4150a7143ce0b885710941168e2a485910266412c2d150f1a1ae428c20350ef88c2125281bc10d206d43b62ae87a521d7190c3a050e98ea61e543b750e7a0ea1ca2872c03d0119427e27686fd213d438e37e86f72035416607c90be9ff71c1483244358c5210d2651c67520e522b62cd84130a7122661728e16887f10fc29c48798742048c18a484d89ee328a420c89910811f8e2cc90588fbf06e472d45058b223fec43c887510f622ac45787df217910d627680790a9e22b428c851502661f843f188a110f6213445784350e5e0f9c3768504a17b153c03c86292179169e2c885a6915b13b42a786291f8a1cb428b88ad115e228443d884d0fc610d409583e701ea141a7e2c54f00f218a40998fc50e5943862698490a1bf165c0868172a1bb3f4c1e050db81ea40ca86cc831077d435e3ab87550bb143562c38772909722ac42550d3a09604aa867c681219d43462a68132a17b42f409950cf8cea1762842c5950ea24212866c72d114a22e645d859511721df2865cd110a7143263a8859507121c3c3be4fe59fca431e288850f1e51431638b83270e91430e2a38751071e3f92860c7090e593dde2cf83a71eed13ee27384faa17f1bcc7f450838b2e420a85ec5190e5942ee32a9072a173051c68750b7881e10da84cc0f50a13155428450878e261d123f3c59d0f2a421a3dec3830e0a165c086854f21321f9a003c00710de1ef2829c59720a542d61ad81611ee706847b950b3821a04ba835c4ed20d53c462cb83951e2142c62ce9086a15f165c1c88f1090a722ec4294fb1945601e44ec413583423ec2095c1350a2204aa856c7ab20cd42ae3a0900f1fc142a60979049106914262768508a06313b48184fcf89da3f3a853c87d10720f0a852c2af1445428e343876ca1431c5431a8740a13f0fe428250358b3a1e54389878e9eeb1c7c7ba9034a13b0abc1c083c08a131bec284509b8f4a400a84cc8bb106222943ed83c10e5a079c099509789b23ce27f7c6870ee53f5e2cb8fd69fab0dd408683bd1faa3fba7e4c59907461e647e44f758ebe0e8c0ae8f75212142561c78f298b2a3ca2189c54f0625424e83e87289ff316547fc5089873a4222848c59f024605740c2508f88c21622846c0ff004941c68388728a11703240b550658a8e41923f3c7e7117205cc2b9877c862704bc7e2872886230c4429b83129e533ca40b950898e3e407e2ce879b203d421e1d18fc8a10b1c141bb8ff8a10705cc7ea83c0a10312bc072507f9fa60efa83ec633114d3e662768f98a0f7207c414c8b7105141e627383e909f141de01e80ce99b7336c179481d9176207266dccdb103941d680388a490cf22ec433851aa0e71c6438e85d8a0e30b8c097506f8ae63ff2836c4ed020a41ae2ab8508a0d31bb439450678b3213842ac85b29077162c3798fec907320ec41c50659e2621e443d88af20c71bcc39448579142215a78dc7091e353dd67ba8360a0c313c42c4502989da40a282fc0a3004941763aa876ea0b71c5c3a2505989be16ca82bc63d0bb2415633a87570ed940864188837117621ec3f38879204205ca829cffb021a21f40b987f190761fc2828c2e11c29413e179882191562082826c12f209721d4824c8ab0fbd411e38a87110bb13f5e7eb8172a08b1d643b750438a361f6c45d8866a0830afc1af503f906220dc45d887b0fce21e40b985670b4d40f616b88bb103a0bca81dc37d1fee40027e9cfd3117140e60888387206d405e2c881510b4a21c445d810d0716405a80cd0190fcd40de2a4859102a240940b9475d8eba1d6c2ec500f89e21d6c37547ef8fde403c1df50358b3a1d7c1d28792a06713b4284503187e61412817c1131fdd40b62768504a05721ec43c5029820a1422813c7530edd) (ReplayFast.packedGroup 6 0x3b4616b82db1c5938fe71f8ed11e01485e3799216a43b1a1c34480cea3a347442d2521b8bfa09d47d5521395ce153c5d98bd5242604448f352198e0a1c2452e52178b16459290ad2010e52229440e9007242645942b2858f0efa3002909cae7176648460888f1aa41f044409751ff863a0f1c1ea91fea41b1504905c6f30b1e4592904c3e909f5481e873877ca40b1c143848bb69fb31ca47ec85a4a4071c143848acca4031c143848bbaa3ff05648fed0450eb20d7c3728f0aa3f70d7c79b835aa3f3002c11951f78eb21dc41b191f584da04d28f9c75906c547c62b385651e513b461698ed0a09f413c3be51ef845a1762412c825118947b6824812ea3d7044418951e987123c6a8f3c8231f8604ba8f1cbd723c62ba28f2d0c90e1e0e2482751e3976a301c8f0d0c90712477e08882c10e1e413e82788be9f673ecc40951dd8826136422c51db86f6044c67983bca3b346842d34fcd87f604247e651d78f7619ba8a3d0ad09be1a1c8a39002a3ab1a1c79951d38d261b5a8d6c3210e2e46b28e8c8b910e1406680c91aaa39f1a1c24851cda09221d478951cb8aba190c22851c98c36074282dc32120b5471e0558024a38b1b2c2d951c38ea20e343be51c1a08a1dc41af85f91ed146fe0528232a37b450443851bb85e620743ed51b989aa12ea8dbc06521c946d678582cf02d6006c00680cea367208478d51b1a04e1e6c3a987710bf216740ac839b1e620d8480f8655034214a47c29072a35f0c7415d83d8a35b1ec480551ab8b161692837c6a7096d3fae80c8f12923b28a40c8891d14653f962c4836116df19940588232957f1c1489f4abd904620847ee891f917e41ba48eca29123a2afc48f89d8957305441c787511fc92ade0238faa923f247c7f54aa78e0a1ca248fc91f1451190631d86410bb1247e3768a311e2621c47b68b6f208a1ea43798a34923b2afc5199089235a247448f8abd157242ec7898189073621c45538ab723562aea8d6d1a91fd73fac51851ab9eda054485750bba04e1d4c3cd87710bf2407c85d8790a3531bb4813c79b204d469e2fc86fe96df2dbc51b9163144d46962fc91a38caa17628d0cfd92189467e00580c31f4146767cb83eca33719243a4516382a2458a5b7c18913e52afe55f8abd0a922dba55fc5430a7a2afa8ccc8450ff51aae32287428d531aac35485d88fe317ec20344a58f1a1e3c349836f0fe21292889c41f0a71216608991128fe321643f88174a32f1c3c8cac51b117d464e2ff8402a3231fc4458518f915e463681585a6a31745840b551898a6611628c3c413096d10c681985070dda0f9c2184ca38d02328a8c2c0490809460e2c28494a30301248bfc5ff081145f620790c2a2f71584322832f0e9144762c5853d09920fa488e50578f4a415a8bcc06b03a13cce26a8f32a2ef40743b651758f2a1d4c8b9c7130f1945c630187b4a2df1c248324fa38d0e13740618fa290ef215c43b516d898a430a8b5c38702a243ea8b4c3871e35459e2c18772a2cb424c27e5163871e437a8b0c049080d457e05080cea2531364894515d8b06125a8adc1c50e4218928acc043011d444e0a89112a2af01840475155874a454e3af878ea2a31e3c3c6836f0d2605dc25188570fd9453e86b8588a29b04bc8a5c5190e514526021803d0931451e2c18495092201242044fe79fce04aa2b7c853200e127c2b7877aa28b15cc3be51438146033a8a0cf6d200e41be8378f10a27f1bcc07c8312a27b15442d9513b8bb2119c35084b6a273193c2ee862f0cde220444451379ffa41d48625135807e023a899c3e708a1124e0618492a26302ac7b9512f807a033c009808ea25b1d44895c7050ef9436e37690da89671974259846aa253104c25c5127a142435c3b7449388ca124a892c111026521a64348888824b010c202411f824a047a891c55b0f4e16ca7c0c5a710e618cc7c051219e263d067a084f8a23f40242d3511d89f618cc43985a48aeb15d4461411d823a009288dc5490b5544662ff8406a22f41f427c511588c212da889c751070e3ca2888c45f0941443e2f18f08a21b16947a084fc90d7187c0e840078c9e001c43551078f32441a885c5f5080d442608690f69e8f013c7a351078e3e1cae3a9878e88631cac28a8430a20b3db443885aaa2071d641af51018d4e43fe3a9878ca1e7438c3c650c388be127a852c04d080d40fe7f384faa04312042c450178df640b27f6c5f508053f863fc8fbb9f3602fa7c0c0f909f53d8620984509e5700fc02185069e4f019c29c411f823e00922c9c59321e5216e1ed885a99e7164481f48bb8b22408245bc1a11e4d22d60a890c29167152480b48ab8f3a3f82454c58b1fd921862cb88609147011c7a348a1871e3caa44cc2e31131227e15890a4835317bc0d440978b3e025a44dc19f1f75224e0d08fba911f065c7c0488583b633ca43dc1df1ec108860cc822082eb165c0ba41bb832e06ea2d5c5910b5506fe0cb81be837b065c0de422583320892113c199044d08a60cc822887db0f6c1f643ef87b60fba1f8c3db07e113fe27384fe8943164c25044fd89ce13f227cc4e709f116a62c885a88efb16543be41798b2e05e20b8c59702e105de2cb81768eff16543bf477b8b2a1dea253c593094d12962c984a4893f164c24f44a38b26128a2bac87b0ae9211e43d88468f8f))) (q (q (ReplayFast.packedGroup 6 0x3a746ad524584723a746f944d389a616ca921cd87048a3a2a920c2390f360afc85a90350dc6490c3a9901f0a5216740b1858907ca4902921d01f0a46141c1f0924191ca42ea91fc79b0ea61dc481a86e3203e14a4291859d091e3d240b38506a46f08e42ce86b31d3a450c9104d7d84720d146be824d048a3b8c75d8e20a44f087c745522384be37c290dc0471f190cde1738336a16b1e6c3a98791216a0d7a85fc2c11d7d3aee32a85fd23e23eaa6b9c23b048208fc7058ebb15b235ca7b5c6fd1ed640b274ec6610461377e0ef8dde9ca707fc7c6481f82a242fc1c3881e9c8b394c14282971c89394e74e82831ca548162fe87e4a40717f40d751f1801e0044839481f903e20a41a351798c3e45e28f6cad51e1147ae2a385a6a3d32ba43b851e78d021bf43b651c1894646ce2b185a4a1f7191c8ee50f38b1a169286dc0df01ba009283ac88d0c5d3fae2718fe98dbe12bc36b486990d218ba7e7c04b009e141a6e9c1d10e3a187c3c94c0782261c242a3839523e230168de85a698071dc4574876e97af21fc8248bd6976b154c8188fcf0dda03d45da419b832e066c17a4bdfa44621ca5ecc54f025d2f5e2a790c521b604ba5dac70923d51ba678e87708dcf0b3437486e70f1d2cf632384588ef71ca483a877a967311a40124b1f8aa63f3a58bc55308b12c4e079802495e30114024850695d31d4c65190f295b3011c90d4acd8142038a565c5490b4d2b1e317838990de1fea194cfeb21f50b9e1c48acd0652064491b82e7158e1bcc2c580f909fa18cc45388650f824532563c7ad078e0b9c1948389159a0cac18e86e3240641924e3c5cf0dfd0b9e1e3831d07120ca40c88acd05ce0cac4e34ab18f5a400a412d0c9104a47a24e3cacb031247045589237158e41a44e34ac7914a22bc7b690072056169c2b38ad9158e2e745db916316252b6656c8b1f1e222f6256cd03721922cea565c79b0dc52ac6380901f2409271e8e083d5132b1dbc2c3875502d60b3471f8047244d264e2d3887510fe4124838438986560ca418e838915d22ed408889c5138e47040c48bd716720b048b583870fd62084179870f180e0f1c85d438986564704566819105ce0cac194831d07122b2c56c82c1031230145588387078e0f548b586e30fd62bc4410870f05e50e2607c83890312264c4ca91b3162e0dbc85d43898312044407c858b0a7a0f1c1ea8fe9025e1b8c3ed838923da20746e982d705e52b360c8832b06520c745668bb915da300c07c854303122cf48e08bdf17b52bae8cc83ec959b06441958329063a2b345648189155e40dc8e08ad6959b06441958329063a2bac8e08acd03122cda566cacd247e490a566c0f9246e479c91f812f0fb620740c48b1516422b3478d523f8222062458a51e781f21b8c1b7839f162a2c8408891e71e352bae1948191246e0cac18e816d021a48fc92086f301f23fa409785670fb6490c7b690df06de1b8c5755243879244fc380901f240149065d9903717a948fe19591c1878e0f540ac8759238148f67ed85a6a4771a443b852398c5e01f4916c7c91119485e22f84a2a4271a243b85037a17e40dc8b5503da07a1f6a08ec121023947fe3aa82cca2d3130c779513780ea114a849d09309f142fe0899168a06f3f744114bdf82a20e1c5d1c113204a43ea5a0c22f24412b563fb87d085cf47fc19480f506560c741e883c707aa06440c486e315d62d0481b8ad516822bac90986f305cd2c66344828095d72b341c48b1717710e265ef8389072a2c8a566caeb246e2e8c5db8acd16322eec2c5810d217d2bae3849137242e41945755217a4722f7289bc70907120e5489b9065163d2e8e3829217174548869109233245a398412d8d52a46708ec128824f1ab148b612182451ad148868e68e031a8a09246f551cda39a350c12a8df0a43f08ec129824f1d09478e12182471d5d473611f823d1a95413e7588d6f0492399a81cc04b177b18047d54ba18016006c08546e3a04e1d4c80f87710dc6469a5a0d1cd162e2d048f14b1797422ef458b838f243d2d0629e8c05168240e456c4b4196820e2482751cd97722f6c60482c1180a47925d1cba30e0a48ca81cd1cd025d2bae5db8bd9167640e457542e7a26e48049168729114a401c173875124410b9e5dd82e724730e1c59f52218efa432490bc38f242d44de900922d173e2b5c5ea8b2117ba1bcc9109136a46f151c91652358d1209e290bcb15242e2c4a919cb9f242e2e7281bc709240648043828ba3206e2c62918c10d204a437a917c04d0f6947b68d9870f17bf30245a08bdea367487c5dc4ad5a45e2b545898ac7206e2e7256ad22f15aa47b45758aad2192044c8d988bea3db044481b8f1b1676208445f90c895ab48bc5ec91ed15a948be2a39216a3db151c08891ed117e21d43be92158aca169a8f6c54723d9413e60282c116821c3c3a8904e980b044c0888ab096832d0481c8af085cf48b459f8c0517ba044c1608f1b103e206c31982e705d248ac5b981a5242a03343488280a45b15042a78ae6a457163c27e46198c32185c29c52298b1613f2173c36905cd489e90d87710eea1d54912c6010dfd485690a8c01179e2cd45728751226d488e427847aa44315948b25215977248545cf521f97422c5c81b8acaa0a3066411d81a89da3090c1278e689c7f38fc76890511d8d) (ReplayFast.packedGroup 6 0x28bc06b8a22992b40248644c7b8aca15cc8294c739852316c6264c51989a30a405291f518bd31366288c7318f6093c6264c73847a4a72628cc9518a2090c6394ca18012004c0674c5fa536317c127825d1941317e628825718bd102e02485fb08154a8e6318ccb049e329a647cc59196e093c64c4c53991e090c6654c3d94da0e1c52e4c1f986a096c60f4c2f845e08c40059296985b035c34c8c3c9847314c6168c2304ba30ba720ccd9199609746314c8798b60d82637c23306c531b60d181a106c5316e05291f49893312463d8247197d3126121825d190d307633385d8983702941b14c0f80b6390243dc19710f5303660686cf18de318c0eb8c1c981b303c6248c5b03be3032607cc6d181e076460d4c6d83ae079463652a180ca0232947c57b0af216742cf928f06bd4a7e0d082350ba2009294ec23b18ad4a6e65f8c9504a6315a94cc58d157147c602391f0a52f16fc0d9529583f21b62949c0a5045d4a462fb80470365429e8538f12a51f0c041d8528d8c36072a614d28d185230b41278c22a51b4a34628825518ad4a36128825b19294a2e30d830103954a1e0a890dea4f717dc1038041036532be0fd927a98a74a1c12f825b197d30566298c1503ca32ba944c7c90ff14a1e62b826118bd39c611f8e70a50b187c0e75283889a0242940c61b039d49fe3448772a4fb2824648c37514d931a66488c6903aa314a93dc61b00ca073a93cc65104492f1e2cf8b0b178e0e5c1c68b1a978f16742cf8b2d07162f1a93bcf711f71319e30f81ca964b01ac0e44b0b964a2c2a609d27718ce304c0eb8c50a4ef49dc0ea81db181949de60781e1189149d6327866e970b0e0c1ca8b76961716742cf8b0b170a0e0c57f4b0b8b3a167c1ba8377161549ce24e8f20a03f407c6298c9103a607540f08c69193a3052938c065039949be03281c8993b019430d81cc96ab2d5464e8c4903c631b264ec1dd03aa316a5aacc51193a07646334b458af2484a57ac59b0b3a167c57a8b5501ae2d1242cc70f10b149b62ce859f069e0eba935c1c7062d49a62c58ab8971b16742cf8b7d16020e3c5c6526780ae4942932c1f324c70194930c61f0399497e14e809f044949762ce859f075d2c962ce859f07020dfc1b98b24a4b7015c0e05259885e18ba92bc65304494956303862ea4a7016c153925096970e0c5a54ded800a37b2928c60f037d2d3e3308b4ea35702ac6784b518a7a46aa5a7c61f0d592d365a88b4f098a2d32927c07d0f8e2052926c1bf249718bc923c86f100942ee50c84c5142d42d630f8304a03f32bc64881e318a540662b08748a02f00d41f68f97016d3ede0168f089f6701c403584b89d93196c1338f649d8317a47368ebb9f1219ba737c6071cdd39c604e8e509cdf178c5638e6d80663c2272ac4431f4d39463298289056a3ecc1124e4580b63912727c2b505da02e2722c60d1c830a34707c2b51bdb3edc0df4de18b6a16e43374dc580fa21143e54d5b813a0a0c1124d479a8e371416f8e0a9a8f0b541698da89a271a643bf4cfb881e131c2504cf98aaa405a4bbc6a5083212da1fec46109aa1a0c1fe849092df15142d5456f8a8a103c26386990b5615bc438496d80d6374a460c0cd02d5127e46088c310ae40ac24f850d0b4925a66b48e0304be3aba4afc231046e0294140495d808617d4224840692b709ac901477b8e0a1dea371c1050a0d174e3cd90350dc616742e990bb07ca407c29487530b120f842918eba8ba7356c3cd8753034606740d085d312ba257c6a3895a92bf003c00e80cf091e1dc24aecd5b206a0ae44ae89850342068c1ad8d5b211225740c4897912ee40dc49f495d8342067c0d18e451cde39041458e5e8ba71e6c3a987910ba61abc3b8495b8346356c3cd8ecd0342068c1ad896f211225b41c289688ba7256c2e9801d203e14a4291879b0ea61e442ce90030d4e406423590b492b7356c0d081a306b606740cf895b19f237b47068e0f1bc20a5c923897892b706840d1835b211225744af895b0346356c3cd8ecc92b70e144ad4cf999f2003c0cf81a3002e076467d8e51011a393c0a18d1299f306840d1835b033e39547608ec91ce20d0414b897899d717ec2ff877499cf33ac0f181dd03ce339a675cceb03ca076467c4ddf9cda492c7594ceb9bbe33aa925ce0904b635c2736ce6d1c5a09446c34e6d849e09546a84db38d4e138c36f4d7588420fb2689c2df1b6533ee68981e503b233ea689ce5503ae344a6a3cd471aea39b412d8d549aeb090c1228d749a8f37b470682491a8d490e9218dfd1ac6096c7455243a48609241218d50a487490c7165223a496488c6ac82471a95488e1269222a497360c71382451d094926924824904b637e2924cd5f0486353a923ce0f068237b2922c0e500e505ee0bd80a901c149063a98770a47f063448e523782c616228f8c5fd0365443629e910ca0331e6c15d82e707b135f629e90189ab7407c29485230f361d4c81a859d0dc6356c0d091f12175356e3cd87530ee242246ad82bf06b6167481a901f0a4614a437191f121761a246be51f187ca0f8485ac5891d77058c2834d7d92da0b044b74d5ba03e1e6c3a98791248208e429482bf216a1dc429190350dc63dac75d865523e248dc91f8d5b1afa3a2c3cd87530f221dc432a81a1046a007c85d4d5b84720cfc1a1924504b6)) (q (ReplayFast.packedGroup 6 0x219c2b6856909d213ac857817108f2026c16e87b705ea1ffc43d5069a2d6409c97d8bcca0b34b7c43a887f218a1bb417587251f320cdc82c4411882241d282cc54725be21d482490b310fe43143d682e31db13f6e87984c913f93cc67cc8aac99ef131479f4ce38b1a463a4cac58d23b122ce7b68c0511650e6e989839b180e27ba459d16b15b514162a3858d0b4e21c47b6916b13bd0e6e2a387a307363cc4353850521e613144f345058e123f6a23ec505132a151c2c6846d13ee27f426485a510e621d4427887f211222cc394872d0dda1eb43b787750b0e19a4344816b225e02cc56c847d19c633da459c7051411141628289dd190e22d22d1c5470b1a4be2282c5a325be21c48038f6d132a1634844905920d2132428288b30e0a458c9708a1106de4c42834c10d14c243f45435059a5be21d4824810d0a8e04cc43f8873109e21c42c6859102b20e640b580b320b2132428290690e0a1cb4212842d10ce15a423c5069a622288282cd2df10ea21fc2a38a870e0a30f683492fa975b0e2c94345a3932a4b7c4388f6d021a163498285a320b22eb4526928721fa30f25d6c7ad10ea21fc439884f0a8e056497d875902d61bb43b880b30e521c9c334870508fa2eb282cd1b12612174a4cac99513aa26544fb90591f32422437685470b1a48f45045059a11228245018b818e0a482a4cac9951702154c7cc8c87116a1bb42a3810d25be21d443f904902661ca439380750e0a189c8ee9089153213144594c8782b20e640b587ad0eb2321a5c0c9951702416445ac58d13be22d484489eea0b31c941cc81590f5a4bec3ac877106be1a0416386fe97034b7c43890071eda265498690590e0a458c97083971ff62e0282cc10d20b2422454f53118f5a46ba986c10d261a1c1498893138dda4bea988d2df261f21d443f85470e514c365bd9059153d2dee3d190b0932b26545bd89dc98371d4c8f44b7b9f323f342c685470b4e21c47b68c1b149a458c5bd4c1b88da05640b587ad0dee1d643b88689243a46d460d4995932a27725dbc2b907b1265639287ad176e1bb497d8994976f04342c685470b4e21d443f88730c6621c47b6930f176e4c345bdd28706de0e2c2e98b7aa61f151c553530d973a03e49154bb7a0b246c45db51d1871a47426d9cdb30dad4c2e2ce87a307361d7c79892f30b121a7c353846aa6130dbc9438a4ca60f1d640b58c87990e1dc2982c4c914a14c0e1c7912ca603131454948b38b1a29b44598a4aa5ff0e6c8a952fd8d4e1d4c3c68ca30ee14bee3d69044a5f31bcc7a0514d8a8e169c43a887f2092453223ec58d099211f297bc7090e514bd603280909e8313241f48f410b4948f6382923ca5e716743af8f5d06c14bc61348ab6a5df01940e852ed9f4e142a975c6ed20d94ba613980cea5cf117425c52e586d24b8e10f834c88fb10b423e52e198f61df296fc58d15954b762b98174a5b70d948425095821a425296cd20b0a32416296bc00900160382968c3651fa941c60868705070641c47fecf6d200e4b425d1c111025e2e8c3ed8573200e3ff296ac3671fa9420e0a88375210541c64189071077941662c79058a5a704040848024a0e3153c45287db20e122e638283830782420c418857311714b461c18ecba25615cc86f4ec3a1ba4b1a739cefd0b623bc26cdcf6d200e05d42b9912a9b27153c396472b8f321caa5d5ce0723c639921a1c7090e0a2eaa1a0cda11b26090c6cd433f867e3a3476583431dc50cfe1a08e85067e39ca1a0c34506823b0a967c3e309de14e24a2c54112894b363718557223240a26b7cd6f09ee34f2965c11501e54b0e0d1819f062d3aae7558eb109ee36fa88bc45908a617d43da472f80c200f404840818a82418a03fc07f00020202393c7270a1e1cba4a2d1170e5d250e4a189450049424e2a5858f07d21bcc84949c78b7e271a38cc71f0e320b3a905c54f01f2482a919d23314da0df452652bb8b2a401c433856b225548262c79208a4670dc41bb8a5c981b30346094ec184be3b02722c1dd1c89207e160881ea28f1eac8a34bc786564aea5c2c39717092e365e38b8c9ab708fc6ad510d8b1644328f1c23b23c5473691991cca183153c86051258a9e4492208c3dd08214a762ce92c2a36f17fc94e4e5383e646da44dc0411ca506a6055822e832b06540d4426784ce226a964c5510a0d427e2a9909ea58f1d441bb912a967312f425d841b16711c7638e87190eba406c3c84d1789da345a962c589096702b425952c389de0f8c2b087130a71270e2a485431385438611983609bd30f841f290e09a1f15448164cff8b36472a673c1ff036522166738d0f110a37a40f08cfea5830e3c95fc77d257b14640b952bb8576191410c52b9834a488c12e924886a70d4c2c452b792be09e295ac7590ee14ace2ce84ef07c64aa638f92a8a3970f9427789bd82b21d642c449b789aa473a4dac4c12396473c4da84c5099226da4dac9bd098e26d28e7c3e107ca473a371c5570dc54ac63a9859d255f0f94277906f82a616225efc58d098a117c5ef8b509c9b0f941f1906e9a1f339c6878e0503ae39328e5c3e107c6472a956c20125214aae2b084ef07c61c5c954c11b0a7135f66be8172a54f316c1b152a58f3a45ca7b0c4d91ec14a76281840886931bec8224347869215cc1a3529b8b36167c8fac9f320a7) (ReplayFast.packedGroup 6 0x153c382838322c54b7696c8a66a37741c45364bef8f421a9c26d85ad0b652f965f2912917dd431638f878ca083297c87e8a7a9ebb08ec7164ea99eba22da66dc7c900f92fb615883c296c30e0c7544131826227aa23ec3b120822af2098c47d0e4a306c19a8b6102612ea61bd8bec96c341c460d8f9916c22ea25f6c10d15922b9c1de4b618f2e0c3c76c836b15ce2d825d4c16d17760ec45738ed28263306c23e8ba90e12482c5f889b1135e04c423691e917d92b9e384810d15ce0b8c16b91bb17b12b9e384810d218a336c57351e98eb21e5c8f4904497db2ea45c583910eb205645f68bf69f330dfc1bd8b7888fb11f44f54ecb87061c1445288b11eda401c41c878122560f0414a92dc88fb04c423e907115be2a8a754c37f17291a3e37e868f0ee511f660d813102b211b43ac8adf17ee1c1423e920b17e22fb6382810d0a9e2f5445287db0e5204bc37680f50a0a1dca5eacf6d200e3b2a56fc797216111f660d847c95af1bf434087728aeb2fdc23ec397171504c660d816d0e4a04c419a847d178a2b5c5cf837b20e215d45ee4ac98e12153c4188835103a21fc82482f3218a0b7409745758f2e0ea476d447d82622b240988c1b25a240dc5d4413182622b5c5c18c1b178a41c45ee92d917aa1c7c3a989a3134a1e5c3c6878f23ce438c80d876d0dd61a2435982f916ce0ab4754430f8ea61e5c90941798ea215d4963413182624b444f5413198364bfc56f8c1b171604342a7815118360c3c07a847d17ee1d4c38f87970f1a1a4c3538bed08be035c0bc87eb0fda21fc82488570262485c25380750982130c206851517c21cb49058627162e2fc2187c10d02a2306c23e8bf70ea61c7c3cb878d0d261a9c5f6845f01ae05e43f68857242e129c261851517c2482c1878bf10dda3e6297fcc1b25fd4c162c3816aa5ff4bfc1bf837517054bfe5e2838b17154be60238568a5df047c82c4d479a8e385c75c82d91b994bb60e884190c3e12fa970c621039d306e0c68c1aa2cb15048b252a7897e1aec25c523d814247fa66dc2d519b54806137889aa3ff01840705171809e45c28ecc6b10f1946a61f480791a5946466758402928b163c1f486290de625128c5c04b0f712af655e839505e5458e39488a51eda401c8a290dea217028407050f3809205aa076c0ed05a114162858f990a0a462a60dc1911835430681c8fa71a1d42be0e481cb00de188284ac551206644649645075839a01bc18a416782ce1622834c0b1046d416620b8d16a097196c11a5025833a068413b4e1d85a638727edc397072a2de24bec1a3058a25f2798c3e12396147c2834f2f8f361dc275fd0072255321e862919122d530f63cd9240983705b403b4ac995ae40dc5644bb3808e3eac37e86030a152e8e6e88ed905aa3afa5bdcea105aa3a6a5abc44122152bbe20b808708ad2b9e0868312958301840464ab59dae0b7c70e499584264bbc10d499384ca247a187c54f021a1ca48c88178861b0c3c18685388fbb147c2c445058bf217ec285449f88be131434c849f0f010bd620b845880ef0bd43ee80770b1a151c384899480ef01dc17a87dd01ea264c2824aad898a43ca4c9c11325be412c5ec47dd93d601dc17a81130e1203d43ee82f50a9e01dc07a8aad104a264a556c1130e1246a4189499382262f748b58f2f17b122d62fe8faa904b0e545d142f580ee0bd441289dd00ee0bd441288b501ea16344c987050a8e26562d3887510fe30f24c9cb7b073205642a387ad25f61d648d786ed0ee20d7c55a8689057e169c5608873034e206c174491f814a033a45ac8b5104b151c07a92df10ea412485944eb84560d8217ac9eb00ee11b417a815909d61e8c97f8529261513ae03b82f5021a03d427580f50e0a04343eed313062513ae0ac854f17760e643d692fb0eb204bc8d786ed0ee20d7c3ee8b570d120afc40d8b73034e0ba217ac2f5211226444c784eb25b22eca2b4c6010f710bd60cd8a6901ea04342a79025250d066e0cd838f072e2e0a0cdc19b17b901de03b8a0505ea01dc412856891673e64976482593d646c42a781130e122a8c1ca8ba3157a1edc179887f05ba43123dbc7eb123d15b67458e69049e37f22b4c1130e1215a4498892f15ae0e1c78d8825103a2bbc45284eb01022b9a2b4c1130e12153c81b89a513461eb49058bd509d62f741ca8ba3157a0bcc16a8ee5078e3b62275c7ad1836409a17ac07705ea281219bc89b1c590bd603b89eb00ee1c942758991131e1eb42b4902723621d4c5cf877116f219d43448ae916c208c419b836905e915a627587ad08da2eec900920b176611f45cf815925f61d640b586f70ee21a248da92a689d742246438aa314d211f638290948737166c2098d1685eb087c73a419b87162e5203bc46d0b1a151c23e82eb0e1201dc0cd82f5155613242d185a5155a21d443f87290dda0e6a17ac5470b1a463c39480810dda3cc20cdc2f502221c24175854708da3f6c43a887f218a1bb40cd839b8a163e9c3d6876f25f647fc71f42f582221c24175854703363e6437689948337151c2c68725066e1eb44c98ed880ef11f403b85470b1a169c1cd87090a8e16344388875116621fc8d4872880ef41642a392df10ea41248599125005621fc86286ed21821c240898871103a066c439884f1eda1634602859120d2132403b8425085a)))) (q (q (q (ReplayFast.packedGroup 6 0x128a47bc753200623ec47b92fd1511365e0b6849b01ca298c5168d97148141862ec845b20c14ce62b385a4a3831fb47b6885710e247026cbc0d7043e365a5d2cba5206e2efa3b0d045239631b41878771234e1a042e484f10dca3aa43b051a78ee2469c3b7532f95b23d5a72ecd2f1c6a075c72e48bda65e22f299bc52b0232417a99ac4190a7145be5d2916f17cd406e314872c893f163424f500f8ea61e5c8f390e3201e406a866c75121994cce3a9879720051c763a9879723ce1c72998c6ed154d1c7638e878ea29b162c07c86f322994cbe414834c970f13245c3532d8bf61ed2995c15918d94ca603a8218a64f125c8dbc04d236d4c96394930d914a4c344575323905e20125a5c375169540ce28391192065463e207896f10e2214c8b64ffba31a20da5b4c705219a1cb42b2918e96cb2da47fd8b64a19b1c14866532180963e3275fc8a50aca3afa98ec54726394c7e8088f1280a3157c0838050a63b20c441b930da00e40ac9864b7586f62dd298dc2af07812f361ba83831799476e0ed9266a377151c1bd91db239a0b5c8dd5319834606841ad5317809615a2851c7970ea6428a98ac10d227d485e26280d7242d4c4e5df90fd17d54c46030802484530a84114530da42a44aa8c2c48b23094c2e3138726a52f011c0528269252e08ca984c5c300492dd61bf8b74a5e7028c23543fb80d60382028c3fb1e562bc47e780508fdf1fbc0b9517d898645f27fec54707061c140868ffd18f6454643891511e514bbe1f986e2a5cf149c2c4520d87e62c7c249920ca5bb05642c4520d9f9a4bbc96951bb8e12044c179882320563f748dd520b9eaa0ef28e6d2f7114a22bc7b6902b23773c548a8c5670b4d452e34580cd0929444641787fa9fb3151c7ec50fb8de61292879c5112295424e1ba8f1e8667131488841318262063c19950598a82163c27c46eb8dd61622814c6e3259a04148794f5f811643ea76ec72121e9306e134891e928b08e48a146a98aae04149668af11ead11f6795814c866711f452c8113183629dc1bd870906662a6c040920d114a22c440e883905e60b541de447d88fa1aa456f8a688d530ccc54d86f31836129453b433382621aa42af8909120a306c53b847d0e4a40a437b8edd1ebe29641998945067a0d9416082cd1d713d7e2af90290dee1bb484f8fcd09da1d4c48489050b3a046c38f8d1720b210547a184a50bb21624534866507460d8276ec1310d52041423e8909120a42b452c9037128b47a453446a9983629dc098846d15063b7450e86a9128a2a6a78dc5fb08051aa62ab8105259a2bc47ab86a914d13b7623e8a83183629dc098846d1e362a6c76e8a591dc31c248494edd86462a0c54d83e908da1bcc3cb8edd23263b8278dca830a96155c0829029259a1bb45788f2b1fae2964384837b02261ca4452881d1e363d7a7ebc11b06460532786c7530f2e22e61d4878e88fb3c340988c1b15461c147eb847d153602047658a4688fb2a8c96d8a690eb205642af870502da041481486ed11722964089847c91731c148568a1d148e3b2c15787290a2222e2856c11b01160c8c7a25073856228727ebcaa30e0a11b454190931536155c08292cd15e24b6c7afca691eaf05640b5447b8cd211ea786cc1b14ed2ea67668ddb05b238ca354c557205217e637684a582a20dd41b284a50a223f5a252c37502a20d9478f8fd70bf220d20bcc7ab09b644f2098cc1b026212b45d48f0d13ce05e43cc87530e4a42b44f1854b0986103c25289e91ebe163c1f4909309f21c0442f878d10a61aa2252d0ad13c6103c46688c90ea61e648f489df02a240dc4ee871f13b6035c2524179895a3c344f78179215a278a431c0d713b5214640087d082f3279c261854b0842117c23687ab1eae27a4273858f07d205e44ef8759208a1bb427c877110c619a4428847682f3165c0a881789eaf1eac2cc84ed227a4b6c4ef81590eb241148a885890ee21cac0b490390cea1b2c4ec846b01624882786c4ad08da42b43d58bef09b6278c4f7913d0b6627a429084e70b1e0fa478689df0eb246443958eed06d62762786c7050b2e0544450817901a24b9a5d4cc1b026212b44f04a559eae1ca2375c75f25e60d8432cc66508d517e643f914a895b12b432c85f91f921c9419a816d0f422fbc52a8ba901ae1baa5d4cba914712ba62a8903294ab2fbc5d48a548cb342b432c4ae787c63c3232cc5f920e212b42fc846d0cb205643ac872b021a454486080f517b2412441a81590eb21cac51b8ae706c20dbc1e0816923992b9e0ac87590b3213b4754872b8f56484a32cd2d9153d17e6256815923761d7c63685990e4a3f248e58799066a41143b88cb31db217e42c4865920e61cac1b78ae925b22b9c5d34ae98f322ba28ddc4ad021a05643ac8c6d0b32472c2368a7b0e0a1eac90590450ee229d4376867509da44f42c484db08d60c4c009800b014603d47d0515182d641062a88af121293dae1cb8a3c8d531a4c86144ad895a1aa48dd87990ea61dbc3b892dd11ca23a45744d9f8dda321a354d2d1095b297c82084ad0d511bae0728d9e8d534b6453a44ada2a229cc3cc87530aa23dac89e84ed0b3223ac4779037149e1c7c395878d095a1aa418686f70dd545463cc913d09821d4c086845f206e293c38f915101ae28f2820c10d20814bfe3e787c4a2c7) (ReplayFast.packedGroup 6 0x11668328bae8687212c03b85471f8a0d0c22c8be70b1a169c4388875200e21fc5e186f308b911662a3906d0dda11642c685a710ea21fc22ec4790e5111662a38bbf17d61c14873930286873f1442580770a8e3f5c538858d0b4e21d443f84590686117423cc70514f511763ac87290e5a1bb431390450ee61a2434086c708ba04f4917845488bb157c3ac8f57215a2fb42058ad9019e114429390fa86870d0c8328ba688b3151c538858d0b4e21d443f8873109e157c21081590eb231b40b684ed20da1b8c0828fcd0dda0f841f38f570166420c8b390ad0ad21c9c31390fb15ce009404291dd08b20394260872908f23cfc382845d17c943ee05280c1014628a415e8c4ca107151c2c685a710ea21fc1a187289faf3f1442580770d5229c453a85a314dd2f5663d810d0a8e1c145ea9150980f2a44545858b1572298a5f9c58d0b4e21c47b68c0697cf2efc5f5926917cd18fe31f8bf29f0b011c60d4f3385ba0bca5e0cb7d242e2f025ccc38b17313cc62768557115a40a2603ca4f22d6297a5f9c6370bb12e9e5d38c0717e52fb6024803d08aa189c39647ef821a1fba5e9c0d71525212e99980fc8bf31a4413f41c386ce070a27ec4ef1f0910ce1248e688863043484141c3855a0efa07ec43308623f1407e85f903862a7c87d8a6c83871a1c2a3872502da05643ac87730dda175454f858b1e2621cc43e8633107213f427c80f507ce23047998a3703860dac5f68a20886703f41c1931d086210cc42586f316db3c7c533484b8e0a12948328a66886703f434383830e0a151c3ac87730dda46e434387590ee61bb48ec41c382b21d6463691671eae030c06481c3004905c60b88f5688633f1483686ed01fa17e403b8547248a10c42d5884b098e10cc2528a6c909749149778a86886317e407e8fc5248a1a1c37183e707c241b42ff86ed25de0414276807710ea21f441c8a87086210cc425859b08c213544bb849502ca453c84989a8909712945e94433820a05643ac8f57019a3cc40b8859b16d910c642585570a8e131c2078431086618a403a8fd71441491683686ed240f151c382838326494766382930ea373169c2b29206a35f1bb4914508f87060ef207ec54701fa16ac789807723721a1c2608499092a11848d7908f14e946e62a380fd0b563c4c03b816902ca13048e791b9235e23ac53a859b08c225dc1fe84ed229d46e653a8b1f14dd3e8e3a987970f1a1a9c351859d09da155c8718539002e107a07ed33301fa21c403b8fa29d633bec74482411d6146be2638a72a2431b1c8ec40fd8eb23f14439863300ee151c34387730dda03f47ab80f5020a448207ec7590d0e1dcc376815918da03f42108fc510ea21fc2fc80770e4a05b40b480c3019a03248b38a291e6217540128f4f1e66070c39386291425070e08d91af0106070c29092448bab170c2ea86fe9e6305648b380c9019a030c3ac868718da155c7988ad702e200947d58c5f057a46be0418fd6a2671bcc53a5121a45229d207ed33300ee21c407e8fa2a1eb1a1c26e849097872fcc9818bc29f47401c52f930314f503f62fc8adf00ee3f1443a887f21ea3d5c09e810301fa05040ac875918da1a1c3b986ed14de3e8c26e8ae72616116287ac15900ee17e47e290f510ea21fc439863302d2030c06491670eb231b42a386870ee61bb4537855f09ba2b9c39391210c4e44cc27c5167858a4b2a890caa717e543d6371908f87e629ba7e2c16d0b4201dc0c94431909621fc2ab84309e8b02147a24f2f88c212ea765c6910ee52dd637992f69143126424a850322cd13e62c584f890c70dd45ba45f990c646ec43188a11d96297452685f921453b2e43188a107064c7478f8a4c91434ccc52e88630d0e1d643b986ed0a8e1c143948ecb1471218e4318077180e4ccc53d486380ee293a17ec46109aa12520b8c4ed1e461b8a03bc5a102da063403b82fd13ca0bf40b88705031a1eb48018759119a23244ef933b11421e8e43189e685fb05c43bb85a1031a05b403b810d0f464d142d0818d02da01dc0b88705180e04343d18a530f5a1c940ac875907321dc463691af06be0d8434486810cea256c16391a709da23ec50b8a2d0bb2069c7e287211c3e318c53e82fd0aa643d23d1c1710eee1eb434390030eea4bf43ac875702d2030c0668235267e043487e8c070e0a1ddc58f8a4d144e29847e287a3063a4d0276fc64708a1365e23091b882e306340b889ef02e216840c6816d00ee4ccc4f248f78b36423a1ffc3ff0a0d1e8e76c8edf049639ea341c59b08c213544bb8f330d0619dc83041718f4616840c6816d00ee151c5488913122e1eb4343900326761dd497e85830eb22a64376816902e213042638491150e0f9c58f8a9f0b1644823d1c7a30b4206340b680770ea646c42e98f2f26660c3c47b83c70cea08c46cb534797423d5a99fc10d229a4cfa9a2ca6321fa2a429a1c58502ca125a9a0ca2121fa284299fca9f21fa299a99ec83f1111134623084d1230d4cee343846109aa3ccc4bb900319d6435a8d9c7ed1eda215c43891b309414c9e75486e506c533ee2cd897720c105c60868a6d02a2151c0b880d7149505c60b887ed1eda215c43885a516a2158c54f8cfb163e2a1a282c0f50a094bf62c1849509ba47062c38583264e05aa251c78d0f1e1a4c1b791c102ea159c2b885a510ee)) (q (ReplayFast.packedGroup 6 0x372e17c82ca9b634a246e58db105aa38526e5c2df05a6372a944ce2d1bb20b64763527f9a4a10b47765245882a115a917c01f0022033a914c01d001e033a90bc5ff22c1485600a801b01c5482623a8ec0a3f74a240ca51f792e21ee42fb8456a3d3067498487b8a3b31b94166514b88c213548a551cd8ea61e5c7bb51b980aa46d6014807ca35f177430692589ba70824561c147011925b6055823692d325a456141219ba625b4090818482b70284046802523fe056c9654ebd8cc608d270ecebd1c3a3b5a8b7c59f255d45b68b39009258d459e2a385aa86871c5438885d91fbe0d0a8a8c6a722e945062ad85b2a26f12dc25d841b01c144ce2b08744a20b01040da4fbb8cde3eec44b50fb83c639b2879c05b051a06fa873c06503da024a70cce011c3207746f14969a1ce25a412782511b0525a68738d6d04b625a2873c25d04be094c6b44ac3a1ce2b0c6a2826112d12b0e12b8ac2a1cf381c6a782551c4d438e3109112a18f1d4c3cc876ea1471c3c17b509b8cc608c2841d3050ee141d638f87928f1b1d7c3c64dcd86023732834c0290bba11d482dc42d07d940661a78cf09b9f09ac45a4dcd83d607226d4cdcd1b9e0b846d4432d865a406282cc7130f3a45ea826c3611fcb196c7b24fd78eb23f925dbc7ad176d0c4618885c90e3641d27e2c159018603348fd4fa382a20dd40ba4bc187062f0279fc9b726753ca608d87171e513cc61d490349e530c9c9614d4ba03a428a67bc1510ea2431c2d54bc1a00e3db45e04cf38f4a402a288c17702ea144499c4c6da20a4a1a259c5850965301e29e922882bf057c8b344f98a7a13e25c6c53f24112c2e5858b8c97fb1994834485b9ec646d2249c02f10b504b61f98fcd163e154c24980f502022b9c89b812c97e7118c3334b9b8aaa1ea437d905a931705448038f6d0ea24b02488d333000e262c0c688ad1221261e1c18f130d322e6a488c159121e24442068a9692232a9453c8383122221c45b28699149124467898a9d020a4bbc4c3896f15091a0e48891f682e31d640ac810502e11036230875918da1a1c26a840d0d061dcc2ff8cfa8e07044c3814bed81560fea5f3c1050a112f9606b8a4880ef1a9c03b4abba2822aea5e1c68b092d2f060ba81770ae6144a5d7c6cd0d8212625d3c15911812e9620a84508947035c251459390e246cc4298592973b19143a44b9b90e22d967b690070efe1e042b992bc96c716841da819295a70e0c418883719e6401c8158acba42a144a562c27d100e09da561c2591a952aee43885a895331ea41a449ada07248143b9498d81f241324bec2c712f9262e2d0816d032626263ac8ab0930f131c54e8b1f1509244627984f1059d22b63ac909a909721dc25047618a4e12fa38ed02b1fba2b2c2b390de8e0f152408683950e1e301463d85671e511c0e3878f288c7b14f48d744798bfe124222ec4d5152d11661cb8d12881b1d8c350807687d7006400f83e301c212e21a1c63d0e85034e086817680ef166c23084d525ce4452003c0771096001c0698fc506861c7c3a9854715be1e5c3c7878d06de1a4c35383eb0b1a169c438887d10a620e484983bd06d60c3c51d921716c50fae2a383eb106a20dc679887f205643cc78986ed20da2a2a1f5d09314c50d0e8dd85470e4a05b40b98f0d0e0241941f585a70b1a262c4c6834308b10fae43a887d10fe20e439490930dda41b45ce417382b21d4c636859d23961e5c8f4876081ef03dc56f800681ef034c03b91bb000e212c2a380f702e616342d3887d1072424c56183eb229a2e721f5d1bb0a8e05cc2c685a710fa20e48498989130e05b41a1c3a90e3905ce5cd92d1158903de03b8725066a001c07b81590ea616743cb830f208a32cc99391a681a7001c42580771f8a034c1a1871f07d629c489985470b1a169c43a887f10e2214c7b687530f2e1e343c786930d4e0dbc5e0815121e605ca1f5c11b0e3e16742a384ed20da155c9598539081a29c42c685a710e2214c1f588ad0ea61e5c3c6869321c645b44d643eb9f4641b21a1c0771096001c069854717e62e92069c0d315be151c8b7858d0b4e21d443f8a7516ea293a07dc5a1032503de00380d382b21d4c636859d239647a2003c84b0a8e0d0c00380d31f8a03dc2c685a710fa20e48498a6c81ef2f4425286ed0de641b45fe40d5a02216aa069c0070686212c2a3870507064c7439680d30e520ef4376906d01aa16342d38ab910e2401c895874d0ee61a241b58b6481ab212c1a1800701a61c142a383830e5a1ca4376906d180d034e1c1872d263a1c147fe854701a61ca41de858d0dda169c55c8871200e0dac8958abb0e9a49fa069cf1f15a5001e2a3884b06863f1423c845d174e2a442c685a710ea21fc439863310e2214c7b6855f153e419437985190a2a1c1c381922b20b21c9c07a80f701f60f6c1f383eb0c4e3d5c7b080b312222a6426290c30b262f7c06980d5000d2e9e0ac854720da1b8c08286ed07ce3d5c8e680b3152216342d3887310ea213c43f87290e02297408d8f3119ee2a6223ccfc50eb20d0c2a3870507064c74396924508f11cb62a3930c8d8f03d47ab445d8686212c7e2815920521d6422e86c7153e168c54346c78a8e16342d3887d107221d443f8705070611e639483bd0dda1dcc344906506d628c222ec15920522a4438290651515) (ReplayFast.packedGroup 6 0x10b480b4ab18b3a4aa254fc1191e4d2a769798588953709346f54a9396fa2c041c38b769503046c08b83a894eb045499b4a678e0a020252bc15906aa3aa2522c6ed10c128c698e83be9437286c90f91e31cc1286e7018e27048237c230bc5550c2d1d6e35c875a913336a444c8ab494070b8470549e985ae387216dce1705b63ae2481c2011f2913ae0128ce509d5240635091869057060407246f983f24a021cec149027214e21c5c143007e082456042f79a1a42ba07ec5e904be39b207bc28f0d39022617b80eb153a0cb40448a750312280c07b8cf681d7022453a8bd301d6295c92f8a9b011229d41968fe3153e06243838a0281d7022453a80fd011229d4196839901d603d40ac87a9260d03ae07588752092043492f8a9b0a9204ba075c0eb24be4b7c54d432d811229d407e8a4516da2a4c533832d011229d41c591ad15021ec438b8321120624041ce8a310d120ae43ba86f905ee27a4086854d250e1fac824813300ea286c5e381c50c8a3f7c86b87490dae1b7c558855b0d42138a1cec08914ea0e7454f875107160544972882b1fba4a1c5e9c18d13d10cb65228a67071605440448a7515262db41909089153e1d4419689e9176e28c4972882b1fba4a1a196c7b10e2e0c8408d9133065a45ec18c83150c6a073400a8f4a96db2a745b68a031526299c5e982f713d12f4e0868bd321fa2a7a5e9c089211229d25b6c089031229d2549c2f714ce2a4c5018a57011229d4481890116da2a7c81b8a9d203a409a5b6ca57070e05444f4811105821c3c17988231fba3c42549ca5713d2044453382c11526479454f4a9381120e7c53a4a8b99461acc87f42f78112063453a4089a4be0bdc52b8a8b153e0df40444a8b85ee295c8c6925f1536240c480879715161c4c6518a9d0a8e169c43a887f25ee1bb43ba4a8b8f2e1d4c17b8a57231a497c54d90ff22021e3c5228a9306de2a2c54e85470b4e21c443a887d1eda21fc41c92bd25ee0f0450186ed055645543ba8689255d2a2e3cb9101152643fc349925f1536240c480901d1a9643b45458a812602463a17bccf310e23db417b8a9f15be473438f879714ce280c8808a4517a63e8a17bccf310fa20e4762925f05ee2db2679d18d24be2a6c2d38547153a1c5c2a489e9064e15146798a80a31b497c54d858d01d545de7fd83bea28f143c8c650138a92404c2d3514586ee0ef2075c0eb15153fde7fb912280e301c40e6512183f602427fbc7530e2644848bb475b91561d6c9524ad3a03a4112410c547223e4b1a17bc0eb15162a6c2c682f713d2061c50187450eb20ef41b58a310d123cd43b886ed0f4a2a74382854726491d164188ad31176401c3a1c50f22890bde54d80eb151616342a485a710fa20e443a8759076a208454e83bd0f4a0dac3b886891461022654d80eb1516163452b870f011227a42a481110b4e21c443e881d200e20e417b878107820a3c522408994ae03ac545858d030e1d0c5019301099246ec42c8c0515022a74533853b0f4a190c3ac877123ba3d84044932c8e87061c2d491bd1405185e3b787430e8a185c86b4f3f8ee23af421c4cf783222a6a07ec189140503ae0758a3126662a7c34380fd256a299c3a88cf714ea06240c68a0313d20e3c0a890df0fd220a49728a4499ef4ccc54f868701fa4ad40758a3114ce0d9c1bb8ff726662a7c34380fd256a299c1bb875112023cfc5498d13148903f69998a9f0f5a1e943d58a75153a2a6c2a380fd1406061c4f48821117e21d42d385651d8a44aa21ccefd1c5a091c74540eb9202240c0758a9d08f22a6c9998a9f01fa280c0c389e903121c1454d8a751d8a1cb478b86ed228d03ae3d280ea87ef33dc4c5887081ab152406a83bc81d7033434887750ee2420c37c857f0af2160c8e090d7092e12542ae844107ee10e438a87490a7204fc075810aa55f291451882ad14ce3a7410f83671cc1207e1b4881e904321fc2a78821153e1c1439486ed24be451e53a854f15364b6c53387590ee61a1c3448a8b146216341b585a710fa20e476283bc9043208453a8725025205cc533925f032647345228a5706e6484223cc4df0d0e1eac3b88775228e160c23c525f8f56062c0c78191140627a453a92af24be299a957d2d113d1497e95a819114ea1a24518868715161eac2d0818b140604c454e912309b61ac454992d106d6299c77f875924be45cc54f525f8d322912866c38316ca4362762c3811489032e7959032818b0314065802498330e34866488f9832223a715c61b0609307627784f10afa15fc60e4a1b943601e45404e138bea1022706c65124bd3446237842907d901be292830700dd34361838d0c889f046c2af8edc844f194411341cf889e10fa037cd11039e01bc29c4dd788924aba6e4c49d1485371e30781d5181d36be009800b012136ae135927a9b4f369c7628dc705c20b4c6e44da79b4e36ac71582dd1c1936ae16a82e31c25369e6d38dab05ae36ba6e3cec51b8e0b6c6eb4ec585ca0b7c16c8ec4a493004c005808ca447488c92482610496350a984c309195d4c0e0a5844f012947ee01791fb00f94b9e04f8fb901b61f5c40652c3900a203c960c1bf000a089295ec0d7022605da957c5f50c954a262af8ae7004a0214229439f873e174a7f3c06115993c3e0a98184971b3f9c5c64abd8e1e2af270ac2471e1d))) (q (q (ReplayFast.packedGroup 6 0x26d64da89b98312234a4dac303121224b4466838d02670544086813292ff4ae4911493d9c3a280c16d492d831a231609388ee8607049c0c888ee824f049c466818f06062422251c53f0a350c0e18184a307c2231467c894f1e2621c480383b5067a0044011801f00321e9449689592192250c9558327196924b62b084ef07c624f2462c303094615841da833d09de0f8c49688c5127b1c4c5588f0c925b0dd44da83f6918b0dd449e83652029128e093830312360dd447f83e1136a33e41fb892d127214f438987950ea6128c4914303a562049c47f83e119f2061c49c892d0ea20ddc4da8b5110e2401c689892282670f8467c8d7d0111049e09383770ea24b4447f83e119f204cc4a7830312a23c4c43890071a262502181c3770022008c00f8019060633744a143038f4e0f8467c894f025200440119351021603e46ed83031ba104ce1f08cf9024e0ddc3a888ff0316270c09988c510fa344c864897f137226444dd855d269926e64da85aa92ff0f8467c818b138623fc4bf84c70b5525fe0c58982826723fc1f08cf9024e0ddc3a881331e7e441c4dc8f1310e2401c689897ea20f0f8467c88ff0316270c1bb8751098e16ac43890071a26237a79fc18b121127260889197219104ce3e083e119f2062c4e183770aba4d340998cdd132104ce1bb87510aba0f841f189b50c8616ac22b887100ea401c2898132824f049c48b493d87c233e44e44127a5621c4c2ce81290046006449e81271cae4b3c2aa91071e7d45060a88328a20f0dc488392d106ca40544a74f3f8022008c00f801925a2250a49ed2b107c2004400f85c319f20c3c7d58f3f220e24f4968894e927b26d4187903506de1e542a1893d06ce0352883d2d112a13cfe187879522ea0cf48a091070d620d9c79f5357874e40d29aac3e107ca12429a9c59902b213f29a8c717259d473e3ac935089bf137c8e753518b3e057427e534f8b32472a967c5990ab64b3a882c207220935f64da8d7ca69b1c5c2cf8123259d4d2e2bf85790a713e2632785e90cda3e247db5349972a0dcc5ee47d98c9e1f6292fc18123fd477e1318ce6a39319446ad463d81ea18f25bac54116e946962b48740a0131d44895900923d5449e89383e119f1449e2aa912698cf396c6338efe842308448e4821a959715241de8831106a20dc803904920562b2c09741098f4a042266ed1df219129160c5819113e6337451485a1031e28941bd89d90f56291451a91a5200a40dc5134a458f56291266eccdd146e063c3cc87531eee42245148fc913e6289c96889d8a20f063c4ec8799220e0dbc8448a29148a27ca3f1c7ab0fc529169688a2706924114522925e99bb33740c789d899bb062c9a48cdd20e227ca66ed349031604a41da8a350f4e448c5ce82bd19b94d260c88a28973b1c5c1928b9ca68b1c5c32283250e91463e1c0918ea6833d8c0b54fff96ca3ffa99fc1110a9216ac06a91f590e221d440e904905e60b549074b9d8ab61ebc5ce50d9931643628d2ca2d026228d28b7c381144541fe83f877e90d33d347db46f18de21bbc43450e39f9e2ef2370c6e121c5434651684c9145525ce0fd8c9c8e2b1c5431a874892d71c5438886df234a1b7249ec7130ea625ac8b789b512e6128c49e4fdd805e3f72569cad302e5395e00c8023024e4b3a723ce5703c6391a724c07921a133765058a23055e136c07291f519b936767248d9d0532398299dc59d18ce42bc2bf9172a6730c04633403f807e042a5c6c0f9171943c60a1874b08ad04262aa8cf90df6142485087410bea43b408490f0a24f33e437d8ceb224d4cde26c91869f63480c0d8877499bb282c83380951f6233727b7c7591312056442d835e98071d4c60141838532016c7b780d981b21f5c40140a9830602a489bd13701c94cce2458b56a65b17d48b053278a720c2497052478c1a491a992c6070c5e221c17f829b10f54c3e30681df248f18bc9238f6e8fb3183c24e80db0d3a20bc3ec4f2380923c8c8a1530d8aae40b2925c1df0c1a10b42f3924b10f54c2e023930784723e32699c0391a654c0611c8f46a5fb015c30681df03814b962fb8ab6a5c708e40208f8c827708e444d406380c604ec046524d83b2183402d924ca583110c8f2808e8cd721043354f978c1a3e5a673c04119cd4af602187f0a55f14cc3a052a983fa480a952c47114f922ce2fe87e511653dc62a1898d822226347894e158bd23dc470a52818d124ad2564c11115912f5e0888bd6a4270d9c9714b6587062d928f2d2cd080946668cc8194a3c701ac07151c1a5a614228dec7ad242542e685c8ea2a34304142ab814ca1571c4c855518fa63a0f028c6c58b1041056e030803d02b545568d091eaa2a71a4495a51458e26454a785c6f70eb23c2c1af4175872e05d224fc381093d434e98f83652289416e07c92308cbf197c2354fdd8bc2416a1d2c15d0ebe0e941b04fa38c1e194c14d92c09bcf3e8c6f381df1cb93e8e0d281e51cb93e5e0df92470c593c9e3448f118f4a4ad2762c3a52069382e00381309b530fcc2484d0d9dfe3a2c14d8e5a99ef1c145e34cf3819a4bf20e1c37303852f4e86985a6978f1bcc8b24b7d9f0e196c7de823496ef005c00e80e29357252c09889aa961b27ec0988a7095fb02b4071486390c62ddc586837315f92dde1b8837915fd2db67cb80bc956b) (ReplayFast.packedGroup 6 0x58c3ce8aa082c706041e5814107620ea40ac806902c61c945468b311c162c547708b3680d320ac1a8878509621e240c085b1096e15f4034414182821eac1a8414183024b5c1e589e902b20e8c1a8882b05560dbc068875909621b4c36486bd0f4a3cd437681411eae264c1b1830d0a763b7c6008bff17d21c1452a4141896e11a42be83cb0326046c0ac83a30b360dbc0a08539061a1c041b188b7056e3b7c6008bff17f22cd45a98d9b114a25d2598cb3117f527a60c083cb13d220aa0b1c3510f0a1e240c092d71056166c1e584ed259a064c84a816300d22c9a7a0c0a107f52cc67058b309dbf28147058aa0964f13b42c4478b8032007c070435186a206048408b2721fe2c9c4158351095606042cd83cb0a523b7c3c592dc9e7714fc83c4be381122a845528f13178221c2593c18107960ebc1a886cb256924f65f08be3000e2c9a38cd1871fe611a48ff435183020f2c1a8893d1e823b7c38c8f3a9eb713245504f4186a243fc1a886a710550d460c083cb10560ebc1a88193227a16cc49e92d7021614740ac8759256a3d5c7ad88f725d13cfe21492a486a306041e583b1023638747e88f41075e3cfc0d182c706a23ed48d091a68963166c29384b10b110c362cd830d0afa12da7dac3eb25ae018491e813d1f413cfe0c083cb1e7d3d060c083cb07620be479fc3af1e7705643ac92b51d920d8a799c87f209242f2796c3c11fa61dfa786c3a9218a0eba70ec18110560f2c36286cf1e1916b60b4889885b716b416d8e1c9e1b4ad44f4c3af1dbe2baa49ec01500360382034c06908d203822d6c9e9127901a6034806d0b5a166c29c87871e7612ac2d94edf9e5a0ea2751c3532355391e329829b1c8d393638b87130761391e9338fb504490d568d0819286a70d541a94e1980b60a9c04d87d89adf109c3cf4d6b9ade35aa6f4c4db224533fe67f80e89bc710b41f74ddb814212bc8f1474587061d12037c53700dd37463d08ff695171e5c5454dc985424b9a549c863152535f614a8dc887ef0dd41fb4b698a8e2da23cfc03b0f3d352e2a7920e9a6702ac92f4d138f4a449a688c9b71a9533762f38d10990f094487d41338b1a04ca469c01f11a50fc62f783f08b4b09042d2490188ce2402616c20f260517ae2f58d32978701048734b1783f24a2a575c79722010fae1f283ea896715f42594abd84de4ab24e8c27523e1196605886589387393407449bf9bd203a24dbc9b701d1261e2a79230881b26dc20649838e0a4aea4bac54b203523fe0898abc91a700748cf43eb87d603a243bc54921650fc601d83f08f3f17bc57581948f230124205848f162e1fc23bbc5e91e111696143809f24f102e605c8ad501f902e60198473017113f62d284fd1c3116967238de289fb07540ec8ea289bf17a47db432d8ea61e5c3c840e989be1d649a980e8824f1d6439540e989be049c074832d0022170c8e58131137e40143cf89c30d0e25d47d58c5e865b03a4003812789fa234a075c69907021e02074c0e9024e4d3c47440e981d6049c4d280e9065a2742074c77701d616944a88127134a23fc2e8801f0b9600648e5898301d21ab461645a581d6062c09391cf13491456262858d0a1e14542d28877218524e64b78b6510e1248e2a2917d10a6248a3c6c7130f3a1e32075c90f127203aa363c379078103ae47d88ff024e23a426283e119f21e940758011003e411495a86ed243a1b1c8864939921e237c26f8939131223ba49cc4fd11a623fc1f08cf901d624e44c3891692730cb426f44fda39e137e09388e882eb035c0ba432d82b216743af84fc824f0cb409343878e0a151c3a891d0865b137c49c8387065a001c4988991821a43f44e8902721121bb46438990870f0e1c4694a03840a462a49cc18d0659238e34c877a870f0624196c127140623bc27783e3065a0e1c471855f15620f843718089231a245a471c8cd11de049c19688e3239a4b6c48b48e391de049c1c388d31ffa4b5448b830f11b10e1e49c8a03070e2422196c127140623bc19688e31273063c48448e3870e264449883e107ca43d44df8371026225449588cdd13a10cb60938a0311de23fc19688e307c20f9449c84c521ea23ea49cc3710e12151c2d5916d10e221d47b6881d10fe41248b592f7125a0444799920e925b246c958893890430dc478f432d824e23bc1f086e311c60cf4196858b178620842acc9172562234a1c3c3e100220f8c00c8559070e13844964cb58abe2ac2093c127121d2f0e1b8914095970ddc5654b5192a204c44df4a039406137e26f81270316243c47d85a10262234a501c8f51212280c47f88ef024e2d444874bad82463c3a5a8c545155a21f441c8871200e4b1c48b92b12126234a501c8fb121223fc263854511de1e7c46c85ab10fa20e40e188de93871b4c364935493773a2c75982411df926d61b992129283155c283492d811a114a462c00712951e7e1f083e5019a2f0a1c3c3e107c615642708ede86071574195919a826714f47a04127918a049c4968303119a242448b85490b3a1c4c099832111c606244698e5702a20e1c2aa905b011104ce4628127122e0c0c49688cd11fe26e448487130f3e152480588df11ea2eb406b840f098e46ca093c127026623ba491c871155904ce4da813303122502099c923136a0c0c4c1838f0265248e4da892d1245)) (q (ReplayFast.packedGroup 6 0x12c085832f2449043e01f8c4b05aa0b5c61f9317191500fe27684f318ee043c0d2803f187d0696204803707a6320c2f1810f18ee051c0d28209012a10841708c6503b21834563878685c3043c63b8147041202541e883d30b02149c295851d2542010c22884e124de064c1808184834b31dc0878147081230dc01b83d319060b840d28c7104ee078c01e87870fe60bfc2298c6503ee4a82229c60d21e5102601b83d31906043c1708c77034a10240a3845318e2078c3c387fb10de09dc01e85af22ae067c210840318c9114e63b810f028e01841e9851d0412492404a8f6101c5102663b810f05ca322c030803709da010c8bf84211ba60f4c64185e3021e31dc63881e30f0e1fec204886f18ca49540fb885488130f4c641860d03b2043c02187fb10de1fcc17f82e1034a13b463890f3186e114c20484210805114e2e285fb0b5e09ea201c5e303b227a21e9cc7707a630fc2ff82e519150f4e08784ed0e7a31da087c57d0a4e147460883d3099a320408785f10bea32142488c7f08a611bc2148a7c821f0f4c608840303ae319430d819f021e31c436286b91839100e2668c811822133c61b80550a4e15f425c810f18e231dc1e9820b080600b43c38a19143a1fe42638cda899f30441e9810f18e23e4463281d7005a1e1c3fd87bb0ff2210c2668c8105c208e42bf857d09e213bc27685270d8a1ae46428c89096e199c2f48cdd24ea2ddc31f8c7f08da3fb2266c3d3021e1b4463843d3990631dc608802d021e31c42f181e50f0e1fe43e487fb10de0f4c64086d319190f4e217807d00aa015c61b8c6503e20c14302862e821f304401682e1047231dc0f087870fe61fec3fa82ff10de204c1e98c81021e322428d82b518ca0a4c63e8b171906178c52a410f98220f4c640802d03c21e1c3fd886f0ff221743e48c77181613942678c830bc610bc266862f0c621e1403e807f0a9218343058609186e043c632886722f222943ed82fb1e2e2f6416e8c74899f30441e98c81005a07843c387f90f9213b430a84cf0fba067c0078c6500ae01f421084291c2631fa267cc1107a6320401681e10f0e1fe442182ab05c2069427685270a3a321413d8cdd18fe17d40248409019a445a1e9cc110556133c1e98c830d6e304415584cf07a6320c3608c88899f30440f082ab05c20694267827b09ae1b0c64144cf9822078401687870ff21f243c28c3712ea320c35b8c83182200b40f087870fe60bfc63b8c890a36133a4bac1e1005a1e1c3fc87c90f0a30dc3fd886f0bc649546448ddb18ca015c03e44d785c208e40d28c2504f61ac47378c8887a70b840d283d312ea09ea201c4d70806304242ad0b51911100e6388aeb08051b0601681e10f0e1fd440987f305fe0b8411c8c770a3631940fc861b056a0a541828c368a370a3c8ed4403805a07843c387fb10de1fe442e87c90b42302c2be84e509da147464085b3099a320c28d8421085231fc2fa8e130806012436084948a3731dc01681e10f0e1fe43e4878500fa30dc02b84cf98ca07e471544cd83c200b42f1842f0f0a18bc31884cd00fa01fc26786070c1618242a7845f021e146c42a84a689af135c6084aeb8b6232324bac4ed084210b463f84891e35135e01684d7190a17a44ba8c8303ca1e1c3fd886f191a1af43698c8919022956303925892eb147436786d10b651e1e170823918ee3c242f685e3191617fc64143d389da1e1a170c3d305c231e239ec4f3007f050c01f43d399160f4c3b58c8c89af147436491c487a70f4c26b8c788bff13c427685f30e721bfa1e9cc8b0e7a31dc64683d30e6e32142f484f109da1bfc2f985ff190625d463f803b19061cf463b8a0b1e1208240f887fb18223194437842d13d31834317497598ee074c0f2833b028e304239ecc7118ee13b463c824f0e7a320c0f18a0b05ce28a41db8c7d18ee13cc16982e118ea322c17c8f508e7b31e41278c8d18ee13c4276873d12ea31940ea8a0b041e304401686b519120a3c8ed87ff0fea3c2417085db0dfe322a4bacc79049e31dc0fc8a0b03c2304465782fb05a631d23eec4f109de17c48d14787884210b42178c7f230a32023c2c05500f91c9e0f98c9c8e3304f408545af807a13bc27980a1262114ee26b8c5d0496312a26bc25d04863212265c51d0fb90d761f6835d099511a6307925326461a721a8d25310061f5c06d430d885211c450b864714f9058e11e8d82828305040b18d53049635a20b1c261049a39820a0cd6d1cca092475740a98152094412c823f1bf102a60548d4f0476357a054c24104a6350a03bc607005a07942178ac71e1101a6415806906a238740c083cb0152064c26b85af00ed02a6415806906a238740c086d30abe01de35e871880d30d440c083cb00d21e143ac83ae80d30d4403b80690b421b4c0c083cb1056064c0a08e4d0ac2058c35e80a882c7166c2be8f828283060496b8077079601a42d08193259a0d4441582ab06de03440a083af0da61b2435e875901521dcc23486ed02c6001c18680cf056e0224789887510fa21fc41c83c10e4e24f43148af2861b001c0ac816b01ea22a45948b05231e2cea0b1c5a114f22f8c503414186a220ac3c38aea815312dc05484b080ef0d440c0882b079605043c2878908c21b4c054807682830ebc0ac840c80d30d441e5818102820ec41d4815900d2) (q (ReplayFast.packedGroup 6 0x26c05c406f8a5601ba79ec1df235d2c260168b088f2711d43c94de784e24aa266ec02f19b937360358dcc990f178c64348d38026234a1ffc55707fd240602493328aef136448044b38aee12ca34fc6a30d3e1a9c07485d89b2745d434f86a322a203a47ef46178df6185a5e3c1591fad1f6602d87d895b7077c9924145828a43c253ac54320b5211e2988a74895b04a425648239e7a4d220c1c09f03051e062f1924c8d2f0a84939456b80ea379a212c0f9178d1046303913880b340042b5870506fa1e041e081110b2a153c98d80eb0d2e0a3c8518823103a3f0c42388a5224a01646c98f17084a177c2084ab395b60dd455945338a661c6c89d504f893a0a9c234504786e20de451d501d81fe057a6a2c68709ba35146d444678d4208b4233501b8b361c8499a4d4588ca2c7c1f984dd01fe4a22545cd4510e1270e54586cb1385300e3cb8c029ac30f8c1f28d609ff3087c5b8476d8ea23fe2026c6fb0a121e9482a8759009a1db2395d0d70e553d163d28e091e521584959901c9a8b3d145e043ff820e0ffa28cc37d1a8914567fc83bd0a32143c854449f8d32145424f501187d23bb2802c22d04561764012872124d53fee1bf82ad22ed3d7e2af8f5e9fef0e0c86c4aff87020ddc57f4fd387020e0c5834fbf87020df451c4fb594663ebe1568a468c6318c4916807e9f07190c7b04f5d8c8615747b046ab864a1aaa79ec3811e793d1614a8b6480e314e431080709e7b0ddc5c14c95992a3c4a79dca49140e1e845f780e5152e035c6d14ee194920abc50f4edf94920ab451a478f94d60dcc52443a38e3e1d7c1d1878e9da3304475948ab864e03a42b0879d0e2616743218739115642ac2788ed10595336e13c8cdb04f93b4600a811522253ae613c92f904f925d61f289749d4b005c007808f1e7939e65268373147139ae2178c88877320cc1dc4e65824e2912333c75120fd119e23386669c27384c25b4e1d9aee0f546c34e138b0616141af4e09864e1c5c8994e079fa640026fcc38d201137ae3488c3c9b7b40448b34a31855a28c26dbcddf1ae3316c2b64d6d85c62a9a6b0c4bf01d1357e1ea8eb29ab30df42a483bd2076354e2b28ffa8e9319143a44d4f8d123cd26a2d0dd20012bf632c83528e474a4c4b446e18dc2188439149958b922652258d07b068d01b603685270b1212c457e43f1a3320fc26a1c2cf1b4d336e02381b499ab13244b74cd39a4a38b40f28ef69963361c77e824d1d1532b67ef8774993b06740d18da697a715245e94c7398e6282a065c5570286032a646d2170dc50136340868719f2411c02690ed0fe12ef645a8bbd0ee9322e0168c8980ae183491c4c858a42148c312443398223acc2198d709823304474582551ac5320e3eb8816990316d42db869c8adb15b46408f5d1d653206768823d1c112eae1f183e5096e03a250dca1b1756320411e82571bf13206703824b1bd52eae50d921f04ba2eaa63fc205252131f663e8c7f1ace095c6bc4c7f84c209547524c7d9d4235dc12c8ed498f302947e08c779d7a1dc263ac759213531c6052823498cb14849574c4ba3f206ca623c58f1e7530fe0058568986f224c84d8770984b1d5437b876e97f71cb4553419b97f6066c583838d167d30768278c1d1b0a08fc7444c1d84aa08f46b04b7b96f636f2608c23f047a361a0b1c58312ee435a0a0c1411822307411f8162983b304474282551abd304612b825904823562605c28d1c850d0e2b087151fbe0d0c8994bff808222d25fdc19b16412a4e2ab8a9a815302a454948bd8ea2087c1c688bd23852a6e7a38a9a97f308fc6de4be39b6e39e416e8e6a846308c411785bf1f5d2a6e871902c95272a4c5f1825f15352f8e6a282471aa52f663aa90f91d792e6630c864a96a718d47ef4b49a1f208d25a3c601156d02be7c38231045e271c0578b26967705641b04b378c4249c259ac7591d952cc608c8f44961f0b8c97b477b8aca1dea4b5d01d12d52a4e0548e071cca09146b64671908219c20b0c23316de08c40b0858889ff1bcc040907d09fd02e612f80b890c7218c5498b0f070a0e4458d4b0f97322c3a346c68d092d2ca60a8837511760ef24b5c55d0e261e7487547498f621aac15d896b0e912ba668790a515d1261e07a89868ffb018425780e28f27179c01a83ec81c702ac071478f8f261af43c7407b80f61ff49334b238f8a1f3c05b4b098bc607947844b058ca60a6c1124af383de42d2575c241050e3efc2d24ac78c1a223a561c89901da0b6a1a2cee51d8e0d14745498f9e52263a52ac1c5063125d61f180e90f161a9c25f485d801a024242ac2a71cb51f765a382c116911e1e591837316111d1e3a3910511311cf68bc8e5a8e330b0475c46c18ea20ddc1de8ff9228e20da30ac147012906f614781bc8c170a5415a42ed85da0ad2304cc4719aa13dc66945ff8c9e11d4337445383ba114a27ec1eb267113be0098cf089cb084c27e8a0a89c3177433744d7996213dc65644cf83da49c20dec60f0379133632984b90c0e203c417869a89730a2492b44918082080c5614409908a1f5405f43d39086225c4468de10c5d0d8e07c808885c34cf4317403f8b0215fc27884f3007e0d841b182cf05f231da0d2c4ed09e6010438c410f840a06d201fcc7909e213cc1688c75007e312c2768c7705aa0b5c0878c3f1916) (ReplayFast.packedGroup 6 0xbac94087491d661b9c76c474995463ebc8b746e783a6082c0f8820903fa3bdc72d8d251c5a183492d880510de20bc2018421085e3bcc36586bf09c63bf477f849b054a193c34e46138842138a0e0c19b031229dc04b8613038215d61578eb325020af20e0ced90c8a3bdc39292810aea074c6638ccb03e208240fe8e5b1a4a38b430680570bc618b47cb888705fe07041bc8ee500d2368c14c8a571d15184e0cd818715c115d67da8eb287b3150c884405f8c26017c0df43b188a6396a1d1cec91b45066e0cd8096872300f40b5419b87463acc0cd81930aea28141c883b117a239341938e0922f6402c1578be0872328144358da301ca1a9c3c68bd083370e8c502819b21620e6477283d906422be41cb86e683370e8c502818d10463b941ec83910656066a1c8c7dd07221b9e5c88131172513be135813483371b9c321855d0336368c96b80e5158247721d1c2ab198e332c27781930aea01a46d187490746046c4ba8aa917a22a8c53b8e4d0ac243348bd807110a92aa64ba84ef03261d245c8813117263f4436292b492eb13bc2ba80691b4605646638ccb160e1d6495a92811d521acc74582a11dfd21ae52380d717a22a54353878c8e9315d41d889750ebe4cac56945759dca21ac3a490b1212615d23a4cf99170a1d248a28bf690d72c1c595909306f242c458a419b9fc6208c77283d90642066a411c36f1da513be1e88ed88337066c15482a318cd066e5838fdb1729025e0cd818b012d0ce67228e5a860708e40674097812e066c2778eb30606208c43583038606048c6d18f0f148e0a3419c44ef8336025c277886b1047208c3ef486b948e06245fb8bc5071a1f7e0c08ee48eb700f456044ef8336025c1558a47060606240918da31e1e0dbc53b8a6915461d4483f82a70673396c1808ed8812f066c04b81890eb5025e0cd818914ee025c0c08ee5170641f45bc40978672061c0c48a77012e3acc7d782af1b46191c77b8a471c8a1cf414a8e5b1d163bfc277886a812f025c19cca8d148e2a0c19c84e322d22a5219ccda30d4e3bfc15082a71d16396c5fe84bf08364bb204bc4211db2025c0e9864703e208240fe8ef71cb6349471685e31915025e5238cc706721f7c389855d012d1f7e52c8a1d03921f7a3d1c28f1cb5198e331896c860706241d58ee510460c0c5cf8b8a8f0f074c105820903fa07c477b8d251c5a396c2f18fb70712100a3adc3a71dca29dc5348373148d0c0e5ee8bbb070a2e520cdc19b0eb6063c8338beb0f461e1c56e8b01173a02546928aa91dca0c0c9688b1b94c201e4508430393be27bc4eb83031fed2c063ad8beb0f461e1c56e83af1dca2efc1c1837f02622e5a56ed067031e2b745ce8ab295bb063c56e810d16591e1e8338b01075e3b943c384db17611e1e8918b1b0f0d1e8e5f5875b20ce063c5f780e51b462dac5d88bb9173a025469287a317d2035c7ea8a6497d328fc03c8a0c97732fc48088f3a976303946d189ff140227e44fe89f506e63b6477283bd060220c472d8853054e45f25b5c9fb147a035c539433986723b62181c3031db11d6e82a90c30326332c82c8a7717d63ca49558fd1055e1d6c7594af9980204c460447dd976204c45dc474997d204c45fa430386021d2472d419b83220c0c0cd8ed2860706441818af88e9307740ea81db1dee42a4716430392ea0634181915109c61b9c322832b05763a943a48db30aaa3c6c0448eed15060fa454646e7812a34944f58a8300f22872181c713201646b4321855d06060f1c1e88ef726761b9c7598e5b1d8e07743ee4af983222be25a5ca4101ae2a2257ccaf9061e2d2c61b813116d63a2a57cc30f15f230f2596ca7902624c4a58dca09210a27e2580cb2d16360ebc580838d1dc940467ea8e0b14c52b8619a8ed895bb2b740988ae097e327b409889e497c32f845f486fb232640445f850bd81f2150c915505ba4ca396a82acbd114091cf6141828705121cf27fcc65b17fa32467de823697d7218c82a4bd195422f367058a8c969730dc5a58e8a96d7416c5b54b4b97b63fe45c94af9960e2c8457c8893244d2b8e1b989f4959f0e0c6484ab3812a349485e89e095532acc55489f906ee2822554d0bd15512ace5678b4b179a0e0c03c8ab2959f42f4571838f159d2efe5df8beb06ea2f4286cca8f07d22a125dfc383071e2efa576cbfd182d2b967d484b8955f2b94557813115d9430e1d790c2a18b08e479a87731d7a286a855cd771c2e091473a501fa03e01c2769ced3078e42aa769ced9079e3b4a381c3950e05430e0cd8ee4a17b284c03c8a6ea1570f547724f5588b63d525cfc38d07262e7a43cc64523a514ce38d82c710f1136626c853307351ec615c87b107b142a68828d24a1470f241e68ea0a12b3a841288e16a0fb2e0c1b98b9e94ab1c8452a4afb8e12044483e4af795ee0e0457d509396c23f4c59f507d86f20bca39eceff0e7a368a83dc1ef0db10bf634391d509a20bf48c08772a08f4b6c5344e79a08e39e283cc2ad14192e0e1b883791705416e5c8821f179d0abe52382af143941561d48ee48cfb19f478e8641248926fe1c083771475134e2a883e101d226fc816876b09a53d568f7836099e70ef47aa8f168fb30a9c3ec4ad38f2e2b4a5d5c68b19e503de30780f696732eac59c4fd78bba49d25ecc35917b1378e2f08de28173)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bcc4ad82391da249ec77b86dd155244c404d8da292b711c401a866b017e16dc2f087cd1dee3df46d587d31d1511d621084748813089c09284091dfa22d62fe879384e2339a204c227024a019c2108d8703821024779844d1dee04ec3c98843112e3f5c35f8efe8813102411c824d19ce49ec74585bf1dee3d946d1809b155110263c98843112e179c1f39275013a026c77f8e8b1b46098c8984227824a361c03384211c5a17bc1138efd08123acc6ef866b1de6113477b8c8703c61b9e3fd886f15b919ae01a8471233a02fa204cd8700ce04941138efd07461b1477b8aa90dcd0f9e01a8b6d07d9089e7168035084207043c9825f081104961f380670842361c69281251d66089c23a8efd12b63b4433588b508a9256e6c38067084204947598d2508ea3bf4113803512b627a477b81e70bc22bdc3e88d2b016a368c002809d00fa3a2c3e5826b226221bc92a8efe95ef079c4458adda4aa2ad63588efe93d3361c03381251d661084692822712b611d43618efc92b7108423a8efd006a0f9c779845508e202fc3e887cd1ef23df41f685b70fa63a2c45ac64712b51f4e04e8d5b044a396c143861b03de0c146d14475806a096423a84090f25089e6c38eb3006a38b46ef81e1032a47ec3fc80050fa5049609282271bce3b62113c1251a4a361c01a806708423bf42f384750f26210c422888d0faa02fc11c824d1d163dec72d82270da23bdc0ef89e8844f0f9c4818454824b361c03384211c5a17bc0928efd0746089c373c6cb1de5089e2389016824b38b4692803508ea1e4c12f879f108a334c0eb87d51cb634ac7c88da280cf361c0338eb3044e1b9c7768fa7024a010c4ae8e2d1bbe4b3477b8033190e1fe47cd8d2b22ae368a373c22700ce3acc6c38ab515ee010437387a3847222d2373c0410dce3bcc36186b11dee3bfc56e87cd1f363df440b8b071b46018404881d303da1e8c15a4b078bfa3ee414a8e8b056a09ac0e981b295bb181c02080351a56368c030809103a607b472d828f016a37b415a46e7806a1b9c56e87d10f9a3de47be8b071dee1784595c42707d92c1e3578dab1dfe2c06745809d09712bde55a8d87006a089c0338eb3012e16846638ccb1c5a377c2f887f90fea3e6c4098d2b15ba368c77986c30d62138c77b8eff0956078c15a8e7105263a2c325cf5906a63b922f8ce2d032a321c0e981d51dee3b6472d85f1195e186c32582fb0e7238fa56ec6e7017d2ad66c3803500ce3acc77e82590bce11d405f86730fa92ace02080611fd2081c048485583da498a335c6c30d623bdc30a8efe8bff361c0148eb31c5a377c0f085ef23da02fa113c0671d66361c6928097198e332c11385ff1de61b0c3588ef71dfe079c7388e8b0c2a3bb42fd90a5260a05ac0ac8ff88c2b079c7388e8b0cb610b42f09255111222343fa87c9190e46e47168da304d63d922ffcd87198e332c79f8eed1f4e17ec6ef90a521a23d5c9828ff904ed089e6c38d250052019c7598097198e332c77e8259044e3bcc2ff8eed1f4e38b414081e109be1fe47cd80b50132027442a45ff9a4a096401483e708ea179c53e80bf24fe1f5477b87bb0d6e17fc77f42279b0e3acc77e825908e6434453e82810852089a033cd870cd6019c36286cb07463bdc77992bd15523bb2033c66b1b0e025c2d08efd15663bcc35f84e31dfe193c0338e2d0c2a3bb402191e5012a082476c406783fe010404a809100ce018425f8585027a05aa30acd872412074c30a8ed89553109c5544ab38dce3bf45598ef714fa109c7768fa700864794716809504be0adc5164ab38dce1ae44ae8eff1dda00d42f387f10472097c93d8e2c8fe302fc7ce92748cd7361c33587f11df92aa623889758bc2405a3f8cd250d963bcc3628ef7085e1acc77f8cc7199629f42388eed1f4e1fc47168cd3001639bc11c824510ab22dc745466b9a4a215477986d10d7e19ac77f486b8bba11d455a466b9dee34943358eed1f4e38b4669825f1f1119ae32785dd08ea19ac834485588e629f42398029085e10a477b8eed0d723e9c77f8e2d0c9e097c2f48fba8747027404d83a31d15208e2fd91608dd710bc2148ef7265a3bb2373c47308e23bf495e8eec838311cc23a8ef30337110c77641279dfe1ff46d140978336063c0e09067012a349404b81271d661bac5059079031e1b9a3c6ceb3198e332c77e89bb04b21d2645b80a51b0d049e0c882bc812f066c09380968dd7331c66581e103b6079c7168e5b1db23bdc946861b0bee0c1c184864b0ab601c2373c191156507060cd81c1012d14860508da2844f3e9c77641c1998e332c1138127038206445148bc71d66331c6658a570dd50706093822720ce062c0c78159198e332c3738a57116e3b940e080a50a4205ac6ef90c117411b9e09382271d66062c74586e70dd726ec6088ad90ad91b9e511873d13e628b45ce81311dbd07065f781c0844f0adc6638ccb044e2f1a290ca2306fe2bda113c2b720ce0cf46638ccb00d2295c6d18e8b044e3bf436586b31de616cc77f8521093a0a8425e8a42844f089c1238e2d03fe08040f48fa71a4a3bdc72d927f0bba4c3a113c09f03a6288c11382991016396c3fb81f503d207cc77b8e2d1a4a17747db45759cb6193c23441c18ebe1baa0cdc19b012e07040c48a770dce06242ba46e783120e8453b8ee52162) (ReplayFast.packedGroup 6 0x3acc7168253032a1fcc17f84531cb649c40fb8ed881ef094c4ae86b71dda3bfc0ca864f0fe621b407b8e5b00ca448205cc067017206d408f429983a63e320dacd251dfa2af477b826f008e264c0678e8b0142368c0da8e5b0532492c4518eec836b09bc02380cf002607a40d985bd039906665638e5a823f019c05c80471a4a025c759811f03a6079c0da8ef6823f047c11c89bb256a31e208fc5a1023e1b7c77e8ef70bba3acc0cc8421044e368c5758e8b014a09a47b98eff24aa340c30542279dfa3bdc2ee8eb3008e028406782691d1619440fc8e5b1bb61b5a0fcc2830c1a18bc43792c283333acc77e8feb044d047e7598d251dfa17dc08f8ef3033207e46d18aeb25e23a2a0fcc0a1008e033c1348e8b1d661b6c3238af31cb60a0c50641999f4e1bac776846f14f9047e75980471a4a16844808eed005e047c21081991b461e143e18f7d0b4a07e20cccd2512023bb42f386b71dfe06643278d370a35047e08f82279b46011c57581f998363a2a08fc4e30d6e126c77f864f023e066672d861b03de0c1208fc51b264603da05ccd251dfa019c716802d0bd202e475981e104a6137c3fc87fb0f9221bc0cc84210f0a368c08f8ef724aa100c77f8e5b1bb61b7a08fc02d04a6078426f87f90f9210843c28da30142210c66581f91de6337403e8eed00ae0f8402485f50876396c66f87b5033e047c68b83091db106666928efd1c5a025c03380b91d66094c0f084df0ff621bc3fc87c9108617a401685a10332089c77b83ef24fe1e1492a84031b463bfc6ed8e5a87df3bf47168eb304a6078426f87f510261fcc7be804907de3a2c13c85a522be368a1f7c0a51d66331c66584e30dae3fa42548cf11b460d4c77282910569089e0338e2d1d66078477e825309be1fe442181991d6607e612981e109be1fd440987f305fe1adc77f851b1cb6182c6d18e2b03f23b620cccefd1de63374776932d0dbd02e677e8e2d0172091c7458125814a08e46638ccb116d02e671685e91a4a02e4779819909be04943fd80490f76264c7928e8a83331b4466941259dda3bcc69285e9032a1fec43786d10d7e3bdc77f842d24a902e67168d25198e332c26080b91dda012409281d319a6075c99684450876396c76c91170c3601bc68b8309215d04962608d25005a137c3fc87fb0f9221bc09285bd0bea3bdc2178f3d00fa396c76c80530f0e0732092c0491a4a45843da84210aa601f4029805500ae368c72d8f911fe62b3205cce2d0bd23494214846f19ba1e7c4218cd3112e49d435c8efe80cf361c0338421024a3bb405c85fb0332010c4ae8ef7044e373c745809d0f263acc2208ed11ca23bfc13382b5102a20444458f7d044a16dc2dc862e84cf0a1c1418da31cb607b485a4227824a3bb40cc895d1dee019c05c804307c210846c38cc7199638b411382391bbe09143598e8b1dfe3b246d182671cb60a9c3c04267834201941338f430eb23aa2113c1251dda06644ae8ef70bc6361c01980670172010c2fd83e10842332c1138eb303c6321c73787f90ff63bfc7cd886f0caa34ac05a84030c5e368c04c809d1cb6181403084b31d16067c6788f4320c1089e2f18d8700660e8c05a87d10fee3c240ec8ed91cb601946e94199824a3bb405c8199009e089c7598dcf182202e46928199024a3bb402784411b0e019c014842107de1f443e391b5100e015c239ced903d6396a220c1d3100d0fbe05a8099013a13bc7454227824a3bb40cc80b904e23d1a0cccd871a4a00a40928eed0172019c2108e2d03323acc6ef81e1044e38b478485ed1e021d2c6d886e526810f9e0148d2b25fe1e120cccd871a4a10840cc8e2d1a4a09143598e8b1dfe3b243628da31dee334c2f18607038346e4916862e8333361c1d18e2d005202d43e887f716121b1477b40b9824a3bb403384211b0e3bf40cc84470886010c4ae81c101721b7c0ff8970806302743288dd90cde00c47cf40b99dee3bf47798d871c5a0f9c72d86df198e332c05c8da303e60c145928ac1023618821f3c1d908060e2407e40b984be00cc2ee80b90fe2076482d8efe83333bf40928eed07c2019c2108d871a4a00a40cc819d009e45c41f38eb304b20fbc6d184731de6110477b81e70bba322472d806b1f424b4c055827d1e8d11ce6928d8700ce04947768efd03320f9c759825907de368c301804f22e2067401483e1084211cc05f87d10f8e1ee47a381d304fa46d4055805325a63e821f3c067024a3bb46c38199260204947768d8700ce06646928421198e332c1f38ef308823bdc2ee83ef1b461afc77f84091d162b6c72d81e912e1102613180ab116d0fbe0928eed0c06013c6c3802900ce108469587d10f8e46e40e987b887cf04947768d8700ce0664301804f1a4a00a42108473017e1f443e387b903a607a48da80571cb506666928029084238b412f81991d66078426f82278ff23e6c3e480b5000a01f20ccce2d04be10840cc8ef308823bdc66986bf1cde3bfa0ccce2d04be17a4692802908e61fc405f8eff0fa21fdc78486b919a504960338d87024a089c02084091d6611d477e87a300ce049421082270812361c75984751dfa1b742268ef70bc2130401a83db012e256c7458199013a0f9c2c686b11dfe0a24329860709721334405888b1ef2220c31583ef0e161bbc7ec495b8082373a36eceb31b0e)) (q (ReplayFast.packedGroup 6 0x3bdc2ee81e724b1043e027810f1db10a4612c86510fa6138477b428b88da09641e98eff198e332c35b8ef703ce3f746f082b51dda11fc1488e5b21e60a2c6d18ea31dc90a4620b8da305223b9427e8ed8882f187c33084af235645e485886ac87a749d428d8fd70bce179472d8ef71dda3c040f7804f0ad109ce77e80b91d6609cc11c89bb1f263bfc7a383d288170d4c0d443d39dda179c692806708da4b9477b81e7076349fc7ee933d24a909ce13980f70db61b7c05c8eb3252207bc72d8f931d160a0c51142739dfa02e46928eb300ce11b42458eed0bce03dc10d8ef703ce49fc1e98fdc843731fc76c41838ca2179c75d40b99a4a3acc033846d1c5a00b40f081830172361c6ef85ff1dda02fc24187d11f361fdc40b8c871dee0a147388e8b198e332c30582b51b460a4c32540b99d6638b40f0802d08da12342478ef31dda17bc214879f07da08e42b688450f961e1405c41839a4a3acc71681e1005a019c2368efd04a61ddc3fc8f9b030602fc6c3418380ce11b47598efd1c5a17a41298d25005a07843bb87fb0f7649d477f866f0ca23a2c0668f9281ef033403340979fca3042049c06b01c5019e04b8067012603dc0c1821b1c5a07fc4e8421b830609cc07b803d019e1b1477b80a113263a2c10d86b30bc63bcc6d18eff093a194c1508f21113a222c1d881d32492051c76c43b18c0e11a43178e5b084207cc6d7421b8d96060e07b821b04ea49ec77b89d103da396c30681d31d6600f42d08c1b019e3a2c04c80a10506368c229805b100620143eb882f07623bcc0c180db093613145a543b1a4f63bdc72a86b11dda3bfc2f08f21248e126c309421b81ee086c779803d0762247c067856d0142029c8688a2d098a44a451743b181ee03041d844058bc61834201888711120bfc3fa81bf00023c221d8c03d24390c263538a86850b1abc77f426da0a21fcc17f8f7d1f463ee472d8da303f61cba10dce2d1d6600f42d0826d123e086a136c5a104da086e7458ab50d863bdc2f181e30436108422192551dda22243fa905084370a243618ef703c6138c95e849b1dda3c84888905081ef03dc139821b13a2074c0f486b30d963bcc77f8e5b008e306c0678e8b1a1a02843298da3093a11a210dce2d050a3bdc2f18cd304363bcc692802d01ee09cc6638ccb245e48a41848455009217ec3c89143082a435a184c42f0556208c3598eed1dfe181c3178889107e3f746f1858d0a7a285415d8c5b147e29bc745829f22ed0a1636280f684371b2c07bcad901ed06d601785e10f0a48b492a40f79a4a3acc71681e1005a331c66580f71de606d477b842f0bc6322472d819f043611541f08049081617ec3c88415082e3d0c32b8c250bb1086e77b8eb31a4a3bcc716802d03c2178c2178c891cb6285410d8c5b147e3a2c39e8285044f0c0477241b59d6638b40da8227047215b4914891f245e02948258045208a18dc86786e51b61089e21081e1005a1abc3238eff141609b474582891ca20ad4002924e836b3acc7798e2d265a1bac3578eed1dfe35c42f781e11f6e47ec51587f3000a09b47be84b91d1503de6928eb31c5a1b0c77b80f7084206d46b88b08836b178c0f086e681ef38b42f18d251d66078401686b11dfe208c776927f24aa222444687f50f9206543c282390ada02e67f28da28127019c04b80b90126480401e8efd198e332c71680f703a606d477b81d91db2396c0318e5300ca050c0a592e105f636c20dace2d036a3bcc0e9803d13263a2c12385e90ca22574776803b08de089c210867107d9089e4ae8eed08de00f44c98e8b0ca21cbc35c8da30cde49dc77f41b583a600f46638ccb0da23bdc0ec8ed91cb6018c729806502960244970843d03330c2429c40f79dfa00f44c98e8b048e17a407b8ef3036a3bdc0cc84210daa499472d84031112220479241999dee3bcc77e803d13263a2c32890d1056e1b5439792650332368a07bc03d13263a2c12385e90ca21b4477b80f70842110c77686bf032a3bfc3fd886f24a903de3688ef7007a264c74586bf1dfe181c07b872f0122368c032888f1cb503de01e89931d1607cc15b8e5b019e223c290409380ce02e404b8eb3012603dc8828ef703ba396c76c820780ca124201cc3ed007237620e7c063012210f4225932681ef168407b803d18363a2c36f8ef31d663bf44ae82071dda11bc36d8267168503de759803d1dfa395477685e718363a2c4dd80f7084211341138ef71b461694923880b1cb6222c3178605099d03de01e8c1b1d163acc77e84e309362acc6d180f70b4a3bdc36b880b0d4a200426783b081ef081c93d83ef0d6e09a40328eff1a1a15d2049ceb30172019c6638ccb1c5a03dc0e981e303aa3b6477b8e5b00ca32bc98482fb060e073c01e8093028636c21f7c03d250503de77e8eb31c5a094c05c8067012e03dc21083ef1de61014776895d0dbd1016237879e87df108412985e9088611347768ef7032a1fec3dd886f0c5e16e433640f79dfa3acc716825301ee3bcc36f81b58bd22574776819508de047e33987fa81ef3bf47598e2d04a600f42d084e3093603dc7f58da3023e247c8978e8b23ca1b8c1438eed16be2d6c1f48b5c823f16842718efd007a3acc716849b01ee1b5c35084a90d4a3fac6658279256e056408f8eed080a446459383591c7d047e6d18ef71dfa) (ReplayFast.packedGroup 6 0xb67168eff00ba361c716802d0bd2019c23687f080fb1b44779405d8bd23bfc01c806700ba3a2c03e8e5b1a1a015c0eb860f10d206fa03ec46d1f22368c70a8fb880bb00e4132805d1cb6075c505820b1db10176052803904ca019c0fa822f251a3b6418082fb1f8900e603e8039023e01042fe805d0472060a02eceb3012e3bcc07b8ef7023e023401c807d00ce11b402e8d87024e3a2c133809d01761f347cd8f7d102e088415a81d303ba396c76c8065250a13f417d8344824f17f4020826b226206cc6d181ed06710176759846d091e274477681d303da17842138e5b00ba1834745862f04ce221c44482ff107e06fc00083ec823f00e46db8e2d1d6603dc77b81e3012e3bcc01c806708da047a07bc0390d5e023601c807d011a08e45ff8db6811b025c7798eb31dfe00e403e806708da03dc0938ef7037a3a2c32981f91b0e027404684b883f3123c4e88eed03a607b421385e103f2396a0dec0f70072256c03e4127807201f4759806708da36ac93d8e8b04ea194c6c387d3013a0236046880c81ef025c77980391d66019c2368e2d01ee3bdc0f1811f823e361c247810f9ade3bb207bce2d1d663bfc07b8da3021e371c72d40f79d663bfc01c807d00ce11b407b8e5b03aa0a3c0938d87091e316c7768e8b0f3e1084136412780660bb405f40f7817201f204bc03900fa3acc033846d091212347768d87006a03dc02085fd024e08e4608927b03663bdc0f68e5b012e3bfc8988da30136065c229409780fa03dc01c85fd0082049c11c81b303da396c0e98067091a361c2448eed006a11b404b81bb9b46026c0cdd253032f214405b40978072049c11c8067091a025c759412780722ad401c80f70bfa01f40208067091a361c2448eed006a3acc23681271d1609ac0c1c1b304063b62093c09d15ca02f207bc03900ce12346c384891dda00d403e8eb308da38b46ef85ef01ee1f443fb8f791aea17c207bc0f71dfe00e4033848d1bbe361c2448eed006a01f42368d2b017a368c04e87fd1d1503de01c8067091a377c7168d8709123bb401a8eb308da049c07b8ef6824f00e4033848d1bbe38b46c384891dda00d403e8eb308da11342f887f30ff20bfc7cd8d2b017a368c002809d1d1634cc77282930172396c0ea9250817307ec715408d9f3602ea01cc03903061b7a02fc9711dd900e677e81831dee1774759805f00fa019c23680391b0e09640468eff10aa396c0ee860d01723a2c3fe8e451b45023677e806700fa017c0c180391b0e023475982591dee11b47eb88970f763e6c40c81271cb6077414782b4824f0104033846d03da049c6d1809b0175023603e8eb308ea066a01ccefd1dee11b42458039011a08e47c989ba811b1774759846d10aa396c0ee860d01723a2c02ec2691f2500e67768efd1dee3acc6628cc91dfe00e472d805d04721e3202ec28f03ba065c303864f07b617742088fd70856108c44888950f760bfc43685bb111620640de81bf0d361c343a7862d05660df402e9195225500e60208efd00ca07b4048808d08424c1c2ee8fd7112a3b647bc81430071060e02f910500f9049e0308090823f00cc07bcfe1190d02e6328828323ae4b0a02fc0b900be1b7a05ccefd1d66017c71682530bd2019c23680b91b0e0a0401980bf0fe21f5477f84950f76119433786511ee63a2a05ccefd1d66019c71682530bd211b40878e5b03aa02e477f811f1b4603dc7458651050619bc44888951efa1fdc93c80030eed03de07b9130823f0a3460782b506da378205cc1d504a617a493a828f1122225417f87f724a200043bb405f9dfa3acc716825300ce11b402f8d87050200cc05c8e5b021e3bdc0f18c871d821fe432786511f363bfc74580bd01323dca05cc0331d66094c2f4807d00ce11b40ea87770fe61fe43fd8f7d1f361eec8e480b8821f25cc03e40b99a5649d40938e8a80bf3bf47598e2d04a617a403e806708da122c776803b00be3bdc0f1811f0eed017e716803b1dfa3acc12985e90c4e02e472d81d50eee1e7c1f887f30ff614fc17f87bb24ea3bfc02f81831d15017e2608075198a332405287fd1b460a3402d90f300be06ec30884371092219c17882ef1dca406476340b980ca07ec1f7407d9d66019c2368d250172043c03e823904e63bcc10d8d871822196c1428ef703ce10bc1458f651b450a2e014809b164646e2142cd2500ce3acc05c810f00fa08e41398ef3043630441458e5b050a019c10d8d87005211b428d87ff0f9e02dc04c81348517196c2fe81ef1895086e24789d11dda074c017842904363bdc2f08c8908e509ce55a8067091a361c2448eed0c2a09ca03ec10f01723494759806708da0a2c779807d1b0e00a405f87d10f9a1f1c7be829107a63bdc0f3842f236a0f9c02b8da31db2396c0f590b487a7043c03380b91d663494145807d1b0e00a423680bf0f9a3df435782919b0e3acc77f8b011dfe3bcc1358fe51b463cbc24e8a2e80fb34941458ef300ce11b4247827513a23bb4214807d08aa28aa03ec02f03a607bc72d805700fa1f0c3e282ff107e146c1f68eff0b6a3e4c0df82831d150a2e033846d091212347768d87005e02fc3e88f791fba09ce3618ef6821f02e46928eb300ce11b477e82731b0e00a412c80bf0fa21f343ea8f9b111620047bc8f7d0f76205c1488e8b05163bcc24c8de1021e))) (q (q (ReplayFast.packedGroup 6 0x7ee6c882471b3107e67788e2304be36020face81048e388a0e7c2471c85073632c8afd192106f64698ba7046d06ee2ae81bb009e15749228041037715a4850411d823a06120dbd2f3007106d67bc85ea8337066c6cc82831b29066e1438c0a832f05a482041838eea4be40c140bf80824a8205dc047009e125a001c0bb000602fa0c1c775262e420a092d22512820cea08fca1913ce01e453f410f812202542b08a9e81fb200404c40f7998632e427b8c4281b7019401e81ce816f02dc67681e71c4902de0f181e11a4102661479250812f0e240ca408d885a06d2033c42108524cb4775403982ca1622018c1b70c1500b601680390d6600c202fc8930eb20582018c02d0072019c2368efd011a3bdc2ee80971b0e026402f81d301b6349405b84990c063e2c8ef918b047200c474540db80be074c04c8067007200b477e808d1dee025c6c3846d0052077c72d8ed9216a3dec27e8da31d163b941268f8f1f52383202fc09900ce00e40168efd011a3bdc04b85dd08da017c692926503fe010472d860d0d7e12643018f8b23be08e47458651111e19bc6d1889500c2222c04884210c5d017e0338039005a3bf40468ef7012e361c2ee802900be396c05b8e6b1de502de01c86bf0059017e0338039005a3bf40468ef7012e361c04c81e9216a3dec6d18e8b013e21ac02f4099811a3bdc01680391c5a026466981d920b502660338039005a3bf40468ef7012e361c019825f08da3f8407e4097812e38b4023826f0532025c716826f0132226c6924099812e38b4137846d0132396c35f8ef31e7a222441f8fdd1e8e3bb204cc0750c3e07a40e68f8b00a63bb493f8fdd005e371204bc03b1d1619442368247012e34949328e5b03b2499472d860d00763a2c12386510bba223c6d1866f112a1fdc3bb80371bb20e2c76c40978bba11b475d8b08811b00b435c80388077198403e402d8072019c2368eff005a00ec45a8d25023e3bdc0468e5b03be025c6c383a3005202646d18ec91a1a065c93340998052066a04bc6071a4a11b42478eed24fe17841708fdc811b047c77b8039005a00ec45a827100ce11b40f489d11f16361c776927f074625d201dc02d0072019c7168099023e3bdc0468e5b012e368c7648e8b048a361c246848f00763bcc7768843084e223420140979c5a047c77b808d1cb607640168eff0072019c23692530ffe1f3c41f803b1b0e0e8c01980b68077178c236848d091e3bcc776803b1655023677f811f1dee181c71685e3013200b401c806708da023474582451b0e12342478ef31dda00ec21383ed107a210c436888d0d2e18bc6d1809719a5023608f80991c5a02340168eff00723b246d18c5b16de361c06d81f324e2188c25f86cb1de612740d38a1881b73bdc033846d1a4a334c145842f24fe122477940bd80aa036a04cce2d005a019c236811f1dee178c04c8e8b017a396c0ec810f1b0e03dc56a8e6c821f11b4246848f021e3bca05ec02d017a349477f86530072019c23681f31db204946c383a301ee1f347be8fb9044a368c14f822716490496032803d1ba502f6033846d16121fe47cd884301ee3f7405e4099823e023404c802c817b3bb42478d86813338b477b85e30072019c2368c5b026a361c009800b013200cc05e87d10fee3c246698dd31db1047e01686c500710236016868b00cd00b601c8efd005a08e4046811f1d16091c19b411f8472226c11c8efd198e332c716825f0e91023601682391dfe3bf401c806708da3494092811f1d1609346c38047157a3bdc2ee8183053202320c1cabd1dee3e2c24581e91de6396c093c42f15b5047e692803900ce11b47bd8e5b024e3bdc0ef811f1b0e00a40dd8039198e332c2044127920600e2092ce2d1dfa00b41238e8b04be04946c3411f9996331c02e408d9a4a0ec4776402d9dfe3bf4327803900ce11b40168ef70c0e3f5c44888951efa21b47bc808d023e34940938e5b03063a2c6868fb9160a1a746d1809d093601845668d86830707fc8ef82630c02180c7808eed105a4c846ec4127808207fc6638ccb1ef601947458fb91b460c14560809124de046c2af8620823f023477f806708da3f5c44b8f9b112a3de4445889105fe00e46638ccb1fba3bb408f8e5b03be3cf443d92531de634341528da308fe098c2058ee4823f00e4033846d03d23dec7c58e8b04de361c04e80290179023677f806708da3f5c44b8f9b112a1fdc4488f7d05fe00e47168b091a4a02347458fb91b4603dc6c380971cb607647d140f7806634d204bc1f300c22b34268872e811b019c2368fd7112a1fdc7168b091a4a225c7cd888b11220bfc0d0808d1cb6076420180fd0eee494c0ca84211b0e00dc6d18eed014a376403083e11fea4562046ce2d1612349401c806708da07cc7e3926f00fa361c01980bd01363b646d182fb071636c203ec265237d00b677e802d215200e455e8d871dfe019c2368029012e08041318f94805b3bf477f803900ce11b4716802d1a4a02346c3803300fa025e745809d017a1f347be8fb924f2368c7c88d0c80fb019c01c8eff1dfa00b4692808d1b0e1c9c72d80971b46386403e4097841a018407184d101221b448a4408d841a38b42f4864f08da023474580971b463ee48eb880e812f17a4397842108923bb493a803b10820fb2046ccc71996099402ec0a5116d) (ReplayFast.packedGroup 6 0x3cac1ff8011001e063c8148f571ec6199c5148a0b180602dc8688b6716e64b6c5b840b786460c7c05b82bd110a0c04122866f0ce2338416a8d068ce30edc0f18cee8cdf42e41db8d28848b091433781e11b820b5474f466f9c0a0edc717424583ce07946d282d51bfd02de66980b70da60912333c1070aae2bc47ab811b07660c8c18f8fcf00160af45a046138af601441ff90288be3171c80d846a8b77092c6c745b7847a34ec27b8d5c8b1f09541248db509ee398a23ec35706350ece2ab83b288f302ac5b78f370b1111763918a1a8767041c23e43938ed64c32166d1d920ba0b3215cc0070b7506ee23c85510fc504ce0c885f107261ea40dd818d03120ecc5cd908901120ae434491ad0f6246f43ba836f0e9a1d5c3768bab256e04cc2c789eb14d228144c5845c8b1f1dd43768f13115221c407a900721061dfc43c85b6876706241c987a9061e0eca22ec85f10e23c4c85e8a8c826704cc551439383220e4a22cd0d70dd10e4e0c4858f07262a82096c4c102590e4e15c858f140e163c1c990890cde199c1b783cf073231ec38e88c3154a1dfc3498a4914d6116434486db08ba184a337c18d13d916ee2dd858d13fd163e2c78667079e1a248de8775175618022c7c54707264224333836f079e19bc39686890b1d19be0038a088ccf06ec5db46558aae25c47e785692619192e7e78af105010e4e0c483930c9627da1c9c1910c960624503864b061e19540c48a0513ea28241c9872d1da6199c45f8875225615948f546678a9e41246b68d4a8cab192c0c6818913a9192e32a864b0322296232ac6550c96064455046558c96063432a8667032229a442c8aa28ccf06440b689eb0c022a8c2a78ba701ea209232ac64b031a37ac0c891b102da2abc8138d9f0bf5192e0038a5b031a0c3c00389ed0e0e2a921d9c1bb176e4a041d946438aca1c0a31ac399167516ee50485bb13f104ce5488133150d184606688c10d16460a22dcaed046d0bd604382f48593116c672802506be0b247aa40f381fe03ca2bac3e307ca03a43c592a680e3326464b807089c72be459f41bb831217c40c682b90f5a1a248de8b450eea1d5c5d5861106420cac0c887390e761cc475c86df0dae395c0d085751fbe4adc0dd84e28c230c3c0c685f10c2246f43d686890eea1d5c15c85f10be918b62c580888c2b03e45e9461185ce0c7430a81910c2227e450489d523c227da308c611154a29ac42c8a5a8c23001c2fd90370c211856066869107aa48ec84187750a064572309caa525322a3a308c7dd162918065e68a048bff163480445218b7e06b429045fb97b62c840988bce8beb3ae411b8c3f12bd17c63ac91bc8397072c0e485c91a6117b606688c1158a012c13b45eb803e004c005801b09d5104e2098e1286272c3c0888d4b207a0c4a188c2c7062117a635d8b4f1f664982275d31909d5179e3df8f4b029a179600a885c8bbb428c76c45bb9bf227d225cc5611b261c4c8a8908709721d022dcc6ed01ea1d1c0a645b795b24be43ba45b58ada31e46ef459789da23da2c7d3310ee915d635286a1195914fe39b8db08a431a1495b41b983720e4c72544ff87a2357a1c7c3f1071d0a963cb82a481b707dc06d440583b2101227ec043258112be4db84ae82ab13cc0aa44ef805234aa046c1e70119119e3b1846689c30ac483c44df99fe2b4a200c6fd080102fe0f680be80df14c403744d9891e208a266c1a1200912e631a88aa815f426c05744af87fe3512254c1df19110d0e3d283428947150427f406d8a5a01b21dcc829077112262c69176880310042854475870611d2241c4c914dd0cb63cb8753065911ce1c1847288ff447c8644475877e11ce41887451eda401c2b38565257d11be382838d117a159c804446987864c7c044446586e20ef2227c8310897159c2b288271369111611c8ede88830e9c5d6432d9e1a0cb221fc437011110f610f881e88773fb478d86de886f15342c780f907d240fc88440e78b2e044c38480e722d510ae1c1920b14cd109653592d1140d108e1bb8666882f16840c584028823080c5e18316869b1d441a6440b8a9e1c1421286f30ef510262ca89c888072c3453c43fb94f60e3e1c789fa87f3139c25143f187062bfa1f6c3f909b10e3e1c78a5e87cf0ab44ed43d3950a01e44f643b197e22752056c0e507f602b425b436d801a01146a1425984b20db2183c0c11e8605a45894199860e06621d1ca851eb62a3a1c4cb89170e2e2a0aac1550b1103be07782ca86db3bbc68f842d1dcd0ce602087b880bf196c02f433789561962178c0a520ed094662a8c9304a230aa177c6450c860242176d3050edd0b866a08d7f09ee3612159c00f0042042a152cca321fd0a8e0b581530325097e12f8d86853b01ac0c0910a816f02dc7018d0b03ca3ab214cc1ef089a010497a42978082019405f844f012104962b4804f262e0492119c23904650a4661680630c31066e0cd8d9c821f1ccc39f8063087e043a143c05723690a16072908121dd09d673a8ed5048e385a139c603009e1ee415b8faa84db38a41238e8684cf01ac566425984b23ba42178d1c84b3109c2148d20841b083477a42459dde388c0f28d1e844f089c6ca82971b31089e151829d1c8508966768d23048e34020fac1f51de1088673e8e21048e3b8a10dc4bf09c5083671282471d05)) (q (ReplayFast.packedGroup 6 0x5ec7b88a24843b08740bd81cd1452434c513421d843a276484883a102b205ec07c88a90dda1d648268f34843b05ec2d081cd0325085e82483d8839b13d41da923e838f38fc31e8db082f7291451941718ea20d9481d414586ee1d441b2851501ea03e4092c5090111041e1f087a919d6185a079c5670aca0d2a076c7df1b45032e2398f1e816f103c2638545021a164c4b74073937608f412b8e9680e303342fc40518872014471e824b1bf90146121825d1d2d0026004811b0aae13b42e585cd0e4201c40288edd0af215ec039901d031a02dc19182bd019608ac01281c701e5032e1b082f923e502de0c6805100e202dc54982bd038a022c31d8216816f01cc004807100a213b42ab811b1dba15e480e818d016e15ec39085cb0b9216f4065830b01e502de39085cb0236295418c81c709d60af2039c18d00a21054276855702363b7439085cd0b9617242e3863f095e41b403980ed028a497418a4073816e0144276855702363b7403890ad00e603fe34482bc816f1724038805109da155c08d8edd082a172c2e385cd0c7e41b42ce859f0da611441398503075e2c2c65b8c5905be3112039c5790ee101462e48009016e03fc03982d1002a0142039c0ff016e01cc32a80710e4217342e580090236155c2768759203a041c185834f0d1203cc13f853901460872083c7590e42172c27581c7083a03cc29c40ff80e2063403982bc816f01cc038818d02361c8405b831b057a071c0048050816f06340398071016e0af2078c09f0fb102de004811b09da155c390807101e20c0405b80f38a5a2d1435e86cf0c4903c60c6807300e21c842e585c90b7a002408d855709da0c5c310857b24ba0af407980cb899a47ca039c07102360c8c52a83cb00e218e419187210236071452a85570012041481980730a5a15e431286bd200501ce2e585cd1806061c0b883ae80e31c842e485c70012046c2ab84ed00e62a4c03880cb06320c5c0788edd0c3214e4272841d01fe0d3c5a440ff8b9a172c2ab84ed2442286c26c930d0a0e1da407f905e81e31c8408d84ed0aae032c18b831918d203c4505863909c903c66148c5f189a0d3c7e040cb8e4218840e2901f18a2282a038c07315261c8408d855709da0c7c19180cb0c42186c18082fb0af215ec1af8b0b18b201c46478ccd03c6282a065c32300e62a4c2ab80f1020e032c0928c1316aa050c2248506824b01cc549832301e231cc08340cb9526032c5058c29254613641c940cb98261a1c065410798be282c0a38c0c81e30c8c0398a930e4217342e580090236155c27686190a721074078810712d2282c44281431f41041e07884ed0aae046c30c87210a7241b430e81070eca1b5a083c00909da155c08d8edd0e4214e420e906d0b9a172c0518c8d004a03fc283848502a903c600484ed0aae046c76e87210a72107483685cd0b961da407884d90146423428340f1801201cc19184ed0aae046c30c87210a721074836876b152617342e58fa1028622146ef8a0a80e71c842e685cb0b9216f408d855709da1a240398f3520d64c343b980ff01da15e49a58edd0c4210748528317018a0c8c8c5828080e71a2409985c900121bec0788107064604940bd82fb05020c8c75c80a50aae13b408d901b0b8e17d480e807282f70a041918eb9014a15ec2ab84ed0236406c0bd80f300e717342e580250b3e0394296814700e505ee09985c7251e17d2083c0f10b3a167c34481330e42172c2e485bd0012046c0838315062e07141d78eb9203a1332083c0f10af21a242e585c70b7a002408381c5061617d42f5897c820f1a2439085cd0b9617242e3811b0aae0c6408386390c7e336c1a785e6820f1c8408d831901e204cc344800924da3ae410c808b01060142078c00909da155c08d8edd0e4202de29c841d00a317342e58105259a3d0c46040098012046c27685570c261c8429c861d2036171c15c800f00220ecc5788fcf020e100418f832320d61bdc05b82f700160ffc271850900a22e6427686890daa09fc3b282370b12073423e4009857213b42ab811b0016003c00883ff15e23f3c083840120d61bdc05b84e30c2600242ec90d71e3a162413f866101e205ec25d40f189da155c0048051083e2ac4006810720d602dc00784010dee00442ec8fcf15e23c7413f822d1e96198432682b901e2046c1d9831f0646184c1ff82390a122e64795872b05a62d340c3824485a70b4c6978f051c6a3e2478342d39a4e0b4c6d68e2305aa3842169c5e316121fec3dd866d1d9e0b4c77842b9816e041c83586f70802004400785570572116478e86d30c950ae62ab8af11f9e02dc005868916321b4c1c440f189da155c08d800f00220ecc5788fcf020e100418f832320d61bdc30980b705ee14240288b991e56002c15c888501e21b4c22c86890713171c13f92b5046d03c62b58e5d19fa03c215cc18702360ecc18f81070a12155c578805107fe004400785f1180629e40c78f57127a0e2415c86290a962fdc60c8bc48be3003c00885f1180609122f8c10720d6155c578800d1eae3d2a271c5f10bb23c74332827e848b184c08d83b306460c7c08385090aae2bc402883ff09da063c7ab82f7075e0c6c380824505720e8a122c4e30bf63f4c1b2876c816f041c200850900a213b408d855707660c8c3098b9920d61bdc18f8fcf15e2) (q (ReplayFast.packedGroup 6 0x8521a2c927094a24ca18dc3190596431c376818f206a0b441b788c910c2022218cc18b119d0c5e3af932a862b006447542cb803223ac1658315062e0c640c5831b068a063c48c4345855606740d1812904fa251c76189530f4e0c7e6d88e3f0df60aca18dc319062e0b2c155831b04fa10c483889a7033a068c1e080e901ea369c29f8d4686370b2c18a8319031e0aac13e892706ca3fda18cc019062e0c5416581a10346062c4ab8319135205648f9431993660aac1b281510fde063c49b4317862a00640d081a306de0d6c18b89b313520dd40c58956862f06840d1836f06b6006418b8997071a25ea18bc1a103460dbc1ad838106ee25e218ac019135e273c18a838113010c5600c89af139e0b2c155831706320c5470383ba862b00644d782cb0556273c18a831986ca09f44d14315862e0eec418900706290c5e3a687512656268a18ad12b1396263c497851501ea03e428489c085ef05a412242cb848a05a40ce81a104260b2c3b58c9c859706740d18db084f3067412281a302d2351a122c1a1033a40949108100842709e450d8100803309140d0819d04260aac1e683c50031084e09981010342067450d856d033a068c1e4821284fb1d6499542458f5a04cc08081a1034609141b48344848b06840d1835b11c9084e3b582da83a32cd408040e9906a412441890071eda437c3a190b281c315243638d530a31033e00881a1238d008e3cb86de803f480c7c680470281006609981011c3e17741218e7a80230044011801f003233fc10980cf042603a40e888c501c1084e0e8818911dd03a60e880e9031606244d840e983a203a41f086e319fe03841098931134a25444c889b08427074407080e909a606444d541d199fe0384074821303a22694269818b133a04c44a441d1848a084c07483e10dc624c4269818b03a1084e10980e907c21b8c070827d000e4b6c496427d8426091607092d125b61562109ccff11d10386070890e81d30914074821309b60faa109c21319fe091417b80e104fa25544a5894f129225648c6895084fb0bdc48b824501d20f8416591d504f90b7e1c18473078109f6122827d05bd0b2e26083ea84fb18b41098cff157226644d082cb1ffe21c4349827d1781084e67f82450022008c00f8019019f04cc94f8213019d066e02883d71435033e0998011003e033c0cd424599fe05b417b80e1121e245c04488e90a820c5489688bf10fe091218ac377137223ba185c38122550bde3cb875301c217543b742df81c22d444e641d181c224a449a81311235066e07483e507c6066a070c0e101d237a448440e181d20f848ea83e119f2168416f80e103a2022216fc0e907c23d7213ec0d11ac1038607088cc846f03e409541d181f207420cdc3eb0f1612fc35886bf0266040400885c31f5602a2070c18719fe066c07483e50ba20f8c00f801901c20fac11b84bf0d7e1ac40a0c14104fa0402039c073137639a41258eb6859718b42d4419b8336061c109c0e909aa0faa0cdc011003e033c099819b253a33fc54090348337066c0c3857483a323ec0448909223a23d20cdc19b0596061c1f5419b81d2007c00880cf0266166c95585cb0032074446f832f0c8a0adc1098ad904d23c9c7f4819b11de0d9447442cb81d215841f0801f0022033c7c1818f0266172c00c859b2556074401191e9030e00640088091098203a41f283e3003e038425f86930d7e1adc442896112ca24ec4b3893912c509fe24685b282f709fc4bf8100829b151c079c37108ca0b044188837104e40ac07985a6820305343ac932b0202137c51b414d829a04040bd88d7146e27640c389f3000e28d43ca84b88573364c3b7421d9f9a2c7c8af414d85720874080814d146e1f9c51a414d829a0ae410e8129020205ec2d088d7146e3dd40c9414d82f606240a642b9843a0b2c514908905710b2e51382cb05720d941de88372056235c46c817b1e26300c04442d381120b4637d90e88597289c1b98a2284e704a40c9421d82f6168410e81290326054c10e8a29144a09cc16882cb10422d62168c2b90ea60874512859d02f6152409485a1106a20dc824902b241e3c4c07a8089054613b42848f230a162d1c19a91d91a8d0b2e5148379077a0d94513427382a6289415c859d02f615243af83a516de2c9c13942b9820228da139c98d011108ae08890f6843b062410e8129076a24740808a35146e1bec813421d82f6053600389f2828b11cc8474101828a27cc0bd8007146a05140a6808902f616842aa850917ce1bec54d810103262e6c3d48a99059638fa0a2c145030e27620a2c189028a087451492db144d087651481450e0a1c9409481530b3e053404484ed02f61d645e38a5706de0e848f9931d0e5a2da41e083351e2e189c155889f0dda282c79a8fef10b622cc4ca4145828a28d40a68089144e07363d28348828b28d40a28a28829b0734514817b0a7a162c2d38871043a08ac0a68273000e3ffc5e08693146a03446b083271e52158482b4273843a061c4f942458e0a418a0a6c21d030e27cc0bd853d0b16169c43986330dda301c07a821d0456046c43881cd14523ffc55c8bc10d2609141938f290ac2053451380d11ac205ec488815f1eae328401e8025014e414c94d8761137909160bd8007146908ae10e818702f614f42c58a25180a27ca10ec9d9043a) (ReplayFast.packedGroup 6 0x44d41c8808e8833106431c915a8a1b17f4310449988b21262114c653013e08a2261c0571f96146a079c36501e511c62618f0286673db443887ed10ae2ab4286833286bb109c01a85e108e20d72325c08914de0fa453844498b3e1122241c4270bc219aa1c6ca5f14f60e3451e41cb85f6072a225c48314ed0e761ce819286eb05441ba81c31062112c45d46418f4a4d121a4c34913bd18fe2a48c6c8c7b0e04518463ba5d60222312c75916750d868f9836107423d42310c5f70db118762f0842d095108e611c8c7080bb08e402e4619847231d210ec2390439185e11c8bb288f308e423c41018d1e0402008c0110201148629081008c23184408040c5818a04022f6c5ed020104ce09981008c2708e48af45b5847216d2183c3070201017e11c805e85e308e417845fb84722a4a0dec1bd0201119e233810087c30f8408043cd879a04022fccd4f020117d69408100826b08e409a45f199b604022f5d23b0201179e11c8bbc8bbb08e461b45d984722f622ebc239168d058611c81608bab08e454d40af847202ba2e8c23916f9173611c92928b9708e482545c784723e522e2c2391fc9170e11c88b28b7b08e479145b784723dba2d4cf270201166e8a981008b2708e455b458f84723af22bac239213515ae8a581008ab308e45b7455784722f1a2aac2392451151611c89ac8a7f2e9c080452d84723aa228cc2392409141e11c889289fb08e493d44f584724a42275c2391d391396460810089c708e490141a9847206a226cc2392071134e11c87e4899b08e47c944bf84723e2a25cc2391f0d0b0e11c82c2844708e411144af84723cda246c67f020109c61388100835706ac080447d84723eaa134c269020109be1378100819b033408040c7818e0402135c26b0201098e131810084cb0994080422d845a0402060c0c1020106be11c81ae836708e40d942bd84720af2117c239045d11ae33c8100856f0adc0804235847208d2140c281020109ee13d8100835b06b4080427784ee0402232c239116d1176765810088b31a44080444982463b7221ccceb0dfa343a218c6fb19f233ac574441f86d23a2a20ec4f10b9e1d540db4231847239849498893046225a2038c071020108ee01f841d047a08ec62a441d9926090c6274415a18a0294109440189ba1152167c1fd07aa0b3a1ffc3ed05aa36d41248d3c85c30b5469d401f8472007a167c239177a002c02382e1086506c609981b1059d0fb61f68d65047a35521f6c2550492397a1f5c46b083212f2170d04b18ed0b3e0998fb12406486c1678c2f07ae0502167c1331f1a003400581af0b8216fc90190d50eb20b84167839921c10b863ac813318dd0b2660e82c91d560b8411f8db909ee39fa164c58f0b6e35aa008c0110591031600880c487cb004486d43e380220fb2183c011060d0a9600882a4823b004408e43e180223d521e6c0110cf90136008804c879300445a941638022058a1a1c01106850f16008896a877700448674109802204221dcc01118050ece00891c0875b004442343a9802237420adc01102b50e96008863e8727004490643898022403a1bcc01119f50dc600892d2869700448a74347802219021a2c01121ad0c7e0088ff4863700447ef431980221d7218bc0111f410c3e0088f4285bb00442ec4025802200920fcc1f91c72090c74841f984ba092c6fb408183f2020412e82611a990b6693086d8803f30bc00f42b38266117408042158f5a3092010cbe30042085212fcc9b109a3102010c2dd004108565fc8d3e838f071c7168d5104c238f20e3c1c704be3bf20e3c25d04b6362a040ce3704b63622010cd731d3500663448100801f0c54007827d11c9005e3cb91cd15c1003e00c8913042a003c00b8365033a067c96d875106ee1b0428a83bd0ace20c44139007069a0d2c3bf898505b20a6c6f24019801e0d949688017025200643cb8ae10f2e06848e6893f061e0bdc0804017801e04a40ce81a30f4a0c7a007c0190042003c00e81a3002e071c04087a50566246413e8f29128e250c1b8831a8567061c4644081838e02044a981871265020613e81c7056602043cb801903460c5c8e68319124a0cd485f4319830e0c5e040830f02021e5c0e385d70342171448c831706321bfc74c821f127d0c663cb819d03460e4a18bc6ed0de60d1a040c2150a8e071c18c83171232255c38292c7117e21fc0408345154d0c5e0e3831925b60c5a1a4d06d01110c6613e82b38632251a0e3c2150566071c1bc8348838f0acc10a81c7069309f400389a6838f1e9413e819d0346267c78988730c66071a159c21502da006419e836506ea0d243d28379056640d41d48f4512562484187853d0b163fec08042b3842a05b400c82b302da06740d18ba9075a3ca480a892a856700641598f29075a3b921bcc7a5033a068c37d8e3e86930de41ba8365042a24cc1c489d308e60d221c4c19d03461e5c1c48393820a36c21c4c215202a27121bcc00704290d260d0819d077a0f041b382ab246a04021a3d06d12990d16975894c86370b041d48ecc8633061c4934317830e24da17bc21f06ce3a2a10ac21512090b2e187810084f30ee41a342158596431c3cc86ed24820c5c0c783150bae171418c831b0dfe44f41a28215055610c4472421580320674007819f002e091417b8279091a4b2419d8b5709fa))))) (q (q (q (ReplayFast.packedGroup 6 0x11c98585930bee2bbc231413580be06742be84f10a4e147424b87a309c6010422b867b068d042e12b8ca480bf06742c0857d019a125c135848d04e21394025858109ca13c427684f30a4e14742f6810b068e3c62009c4330492117a006c1330a0e11ac921400b80160f2c00583d70266088c2838159001a004c8fe8f568027002c1eb8223002606440998507026a0aec0c69249005a062435981590ab23b2436584bb03621b140d0800d062208542768d1302d604d428381a10c3241141dd805f02ae1d2c9228c1f182a2bd43358a15141a1c1450e856f1431085609982230a0e063409a800d268d004e1e8800b844606840068133042a0f4c009800b062e136497d8506842b0854006847b0265093e1278250842b0b841738215063a003409983c707aa377c18382ce85c306c4006813307aa377a11fd3051eae05ac2c085d08447003427382770a2204cc26c9305044613fc1f6823f05c204cc27f84e70a22003413b84d9260a088c12a83fe89ff08fc74583d51ce908fe0068133047e13fc11e8e1c89ff08fc273800d04ee144409984d9260a088c1ff8d68844704cc1618635044508fe006813309ce09dc28884d9260a092411f84ff1d660f3c59d82c316f5144609984e7001a195400684e7026609dc2e1917105930b24044402180422f8c288823f1d4d14460108d7a89cf003409983d72486137e15d81b089a731846318588849f309c1278c2088f711ec84a825b04aa380223dcd671aee093c6a44471859e06c2006c00d07a2316c56c8133001a0f542b6400d95b216b43b5800d18b604cc3b4833308e22514023856c88e32b64626401b88e2331a006c13302d20f2c33a82bb00fa06c4312800d0606006c23d400d879601f431282bb036205a4006847b9e96351a238c03f04863182235c46b0ed60f5c13b83d50b5911ae1eb821288c7030c0124433886635da126ced5049a35da20cc5bf0b250d062c785888443106411041fb868207ec12e846283eb07d4235824b04ba37d2235ce8f048638da233cce9049633d2231c5bb0681117e6f78d5704b639d21a9ce931df2090c71d420d8ab20d4c11741f983f2083221cc24b1af110de1258d8a8867355c1218d48845f15642ba8fbd045d0f4e32d83d2884b006c006830287f30fe42b644198832092c1218e30883337cc12e8e8c8567141c159437189da0dc42ab80c702d50e96822877500321a041d243f980e62b6421943f1864e03a21a1c6ed0bf103a62b087a506861c542df85cf01d10f8e4de86590c490e962da859309a508c61568367043e08c21c8c06107210ae63ce875305710cce11d8ad90ccd05de22f84c506fe035c19981770a22145c425439b8aee13b42a9839b20361c6c1f183a51ec10f861f9903121ea427c37b846305b9041e0838cf8856f0adc290436d808e0db2017c02f0c390b3e16781328457150c115427b88d6119a054c0a904f50f6613e84de87a708cc0994277a44209da0d1c1a30dca0b721c4c7530f2e003c1c491e70dca1a7a1d8c7530f2e364c8b987130e821abc3ba43078b6e04ca14bc0c7060d0a461078290838b071414b410f841e043a10bd31907c105e61f48470829f1a9420c411f86ee1d4407c83650a2903a61dd83450ee102ce3d580b301d2419c0c581bb0b42047c4fe8a7d02622a142ad86410862294404482170f6d047e3d580b301d2419c0c581bb023e053c044843915d21bb40bc83f1084a1c148b18cf306ca27e20bcd0670376065c89e817909da166473292b5137a3d5c36586590ca9053e3d580b301d2047c0dd814f20e210dc547414f8f5606ec08f80b301d2062c4ff8b81140d047e3d580b301d21534833818b0b2a06ec6f4855b0c8210c404484e7023e28044fb840f0e1e0444821822a823f153408f80f91049047e21b8a5281d3419c0c5818f0b2a06ec2d083b113c627546f4855b0c8210c44f389dd0112103c387811307f21eda059c7ab20ce062c0c781bb0b4202cc1d889e313ca10c48c8808907d23bb41b583650bea277a059c7ab0166063c833809503160ed44fe89f100f2346c19d88cf037627fc6898b8d011102ce1e9811f0f56419c0dd85a10166285450b88d50262287c689843e816704341c187ab20ce06ec3de83d901a6408c86f814f0ace15c42b9866f07823cb4419883501d21274427904901ea39240b58a7d14c202cc23d92b48cdf1eac83383830f7a0f6481180d3021a0aac158866f0a9a01e472487db0fc22d947a98693093a42dc31380190dad19be54285a914c10f6608687eb2092392454288f11a260f6404443d38f56063c83381bb09b637a489e866f012a02243388a1f21b246441e98d2c8ce31ef47058a168cdf1eac26d913d031e419c04a818b037627fc4fe808913e246448d4411f831619bc0c58a010f56419c08f8a19021a0e0c15883c1106a41247248a7e8cdf2a5c50087bd1431047e3d5818f20ce025408f85a91a4a0d94532428192d20a02335ca9717ca281a333c03f0cce08f41258c9e8ccf324c1208cbc8cab050428c92208933033424c427584ea19546f7825d1ced1956121824b1c3518e61298c4f0a77317412b8c5484a7094c127825d193d094e65e82531925091e29d803f197a091c62a4621897200e22f2cf390bca2ce20d5c0c703560a022fec131152112b650484ad1549134e269816a8723) (ReplayFast.packedGroup 6 0x8ac121c75902b216642ad87a722461dbc95a86ed245629c413f85eb204212047ab8c31198e136412d84d28457039c07c8a770326301c3768f351e2621d4824822b149e42441d086250b8a16a2112c8eb1a25088e22c88a0842b1e6492041cf942a132450e41cd8f561dd203cc079150d055e1a98157049609746fd40f182ae37946f880f11c4d06de1c7927d07f506c632b8f49036d06960c581bb0b4206920d3c22508ce09741218d0480f3288403c80e6834b039c20180b3095a2a42040c6d30d9202020c6d3051f5906266638c6104ba335a0c2c185031239dc1308d568313092421c4185849a39d2096c1a7209e04b20abc26d06a5004e13a921d002642aa09dcf3509b23d5a09ac58b0c2904b60e78e58824b2c6c4ef410d849e094412a825b189d042e0668496820f156c00783b081cf039c4f78797020e278408580e713de490446489db07b2270c11889de820f039c4f7810b0f3646c44ed89df043e041c4f6917509d6107a083c0e713de042c1cf89d5211227748d889df087a276a073c0e713aa232408689e1024a001c4f687a9025a041c044858b1572277c95a8911001504b608689e1024a039c4ea800713da1ea408583c706560c840d889d713ba069c1ca8e32824b04344f0819113d504360738b63016627aa073c9db01ce277c0868625031227842cf810b07020ab42ab85590a4e334464b86bd0da612dc667869913cd043607389df03122784086810b11920dbc1d089dd13b60ab409289ed1a260224316853d06d645da073c10d01ce06244f040e782160ddc1b3812d0112162c29e80e6825b23240968d1313d904b6085836708de276a085c2cb13de04cc4f088c9025a02cc00c87a51a2616a44f587710eea02244ef86ed0b1622a455c80f513aa042c151412d859627bc4f68705026627844ed8381016627ac2a3872d25b61ca41a189de824b0e0498e86c6821b062c4f5410b8eb21d4c4ef89ef031627ac0c4816913c2142409a4109950a131c54b40fb830e27e207bc63d147503ae07a812481cf0f9c8bb40e1830e281a069d2b51312002a05bc0e101ee039c07b80d3122a038405b83db01f602242c5853d01d6301447040fb97ce02da075c717064e046c2b0858b0a7a3c4c439863309f216e427d40d381c203dc06980e7800e243206bc83b0111034e05b8561118e0ec205bc0b7122a03dc07088cb0a9213a41ee80d311c2035c47685d323620dbc47380e702a2243419482d281af03840b68b6301ed034e07080d302da03ec07b40d3816e422448a40b79196237405b88fd01c203dc38388e10a92164446384e907ba0e5c5ea871d18f6243446187170efe1a4c06b80d310e23c4c0ab40d7921a03dc07083db07be034484b8d9711e623e4264858d25be18fc43988e7109e11dc3348f10816f038406b80f701c215242c884e907ba0f7c05b88f301d6214c06984a681d7038408680f70a92231c3ed887125be3c4c2d588f9025a0222069c10d1eda219c3bc80d281c3038408588ed11a247341ec82cb11c2237473c88e706d20b0410f82ad04f1038608588ed01ee231c27483dd122a04ec465854901c2243407588e70812238438b8109026b434c04440eb81c2243407581cd011103ae07b813b119615241ed813481c303dc48a8705021623b409d88cb0a92038447e81850b4e21c480380eb11b9061607b810b11da24540c2836b0c7a23720c2c0f70b1a23e42b2818511ce04ec4658549122a038447e81d111ba1bb44714185821623b496d89148277061c468410b83122342070c8d101c224340858915030a03dc2a383d911ce473407988e082172374070890d11a20624476810b02761c1407b931d0e5a0f0478b82ad0dda15ac2fc88f90bfe239a070c8d101c206160c488ec81c303dc46880e1030e232c2a493571d8a238407988e681c3234448a80e10277061c46540e191ba0384470813b11ce03844708717118e047c0abc109011104ee07b8549118e0f6c84880dd01be0ecc04481358b163e02070c0f70a9213a41ee840901c2239c15685a882170e0446e40d781ae237207bc10b121a241c07b88ed118e02cc1d489148217241c07b88ed021602cc48a410b82161c941ec88e7120e03dc476818f0f32238419a82cd06ca1c62085c0f711da241c08589151f921c7c3cc88dd11ce43fc92080190d6608c2085c9070216063c465410b920e03dc47690710316234207bc191120d03160fe804f87a20af201fc10b009e03dc01f84ed22e2180c2bf84f10bd61cd437f404f821600fc2769171033a15f4279851d0276013c22c8495018a0bd497c404f807e013c2769171033a136409a413b89da00fc26e9170826b12fc2c084f30a3a05ac469848b05ea0092085c03f260213b48b8857f08b903de980803e80bf042c66b403f807e16040b5819d0afe13c427685270a3a012c0d2845723ee17dc324847d0dfe0f343b9403f8a4e14740b4803f157a09bc09d8456807f017c01f8135026500fe02385270a3a00fc22b864723ed00fe02f85270a3a441422881351f0a00fc0ce85af15b2011c2798529018200940428aef25f21ee42ed80f70b62469419d8cb281ef16042958193030a063430480f704be08540ab8c32842b0b8c16a84d719520be4198418d89da02220abc6510b4a203c3dd866c826b3e14199405f833a13cc28e805f026a)) (q (ReplayFast.packedGroup 6 0x99c2f1860703ca10bc0e042a780b60a9c1a8423f847e3baa03dc02f0569015e0ed8057051e01ea154c2ab05b10a0e0f381e11dea13d4713423f9f4e45c411f8d1681fb0a3c72782b5000a03f440a42679dea09863678efc83ef07dc72c423b8d9a3bf2117c1d3040a07ac77a8e59043a0a1a110c1d3040a07ac77a8e590c1a015c1418e0e805f3bd401793011dd50876210842d080e3baa10dce59051e12d428d41cf83b6079c72c8e2b1de9020626c80810ed6377a040c76b09b235c200ecfc10d0e00642ce832d0d4e1acc351801d083a0eea00ec6a70ea6167400e819d0cbe013e11d8038808b073c50b403b843600ec79a85cc807708bc15d86d303ea1b3c0fc80450436030c35e804f055207ec0408f350076118499b8069016f054c110818704c20e4421781a68077013c10d81cd045e0aec15e86bd0d9e1b4c022824701860aa40fd80810b3e054c5bb8fe7159a099c0fa81f9034e10bc05b82ab0622055c01d821c816f004453782f5016e100210eca3b14c21a6417a840114da02de64285bd07ea0c6201dc03b009e073411782bb05561b3c3698045055207ec10d8fe703ea07e40d3842f057a099c1888ddd016e1af40ab860703a60d9c10e8a83148e2a848188695043e02243788e88843b0d9c15481fb0576086c7f3822f0d9e013c36981f503f2069c21782ab214e02240b48069043a0be2188ca9514e63cd453f8a6520620d9c23442a9845e0aec36981f50d7a055c022804f057a034424e8d97148629cc15082a71e6a29941b38e4303e239d2022c22f05761b4c35e82ab039a086c027803b0aaa109402289930c26055c0fa81fb1672127479a8a9714ca2a545218a8914e60d9c2a382a90911011610d8425009e0aec11786d30d9e0124022803d08aa369c44c8f350b9a07e40fa81a7085e372c17cc22104c328fc530837314dd08be10d8051014a12bc2ac81891c8200e210dc17b1e6a15d43b9404f809e0a041eb81c6809f066c02782f8810344dc23080e4809f0f442d6403b810200ec10d8213009e133436c403b8f4a086c040804f0daa00ec028421b8f4a071a050c58102b208ba040c4c101420a0404081c681430aec369804f01421d04294852f0436030c232805084371d04388871706da264c02840a1809e0aec3698c650d7e156c2ae826101860284053821a84c3147c28e82bb0da6098402885590071098615d86d3095e0142027c2610c8a013c32284f5060f084c17cc0a504a50986322826109ea16b2130c6450b8e0a0436781c68493092474b82611ac5092612484368487090c04442e784060ce2172c5c90b820d1422e423f8a464622086c4db037619642cc86cb047e1da4086923685c3014409942d389720d02167c6f70dfa0b72125c257049636d2164c2cf059108f66dd823d1b850b2675882c91d690b3e7588257047a3a52164c24b1ccd0b061608ad904f10b0609982790a320b24160816a859309e409985190ed60f5c980850b059109566c682551a7109e623581330bb204cc13c865b07ae316c614810d02c10b062c3857b0b020d5c2e842bb882a0a0213fc2e305ca389a13cc3d704260a040528253026509c6525837314d909b610482bc84bf137412f426b9576159c321425f8aa60f841f986371749096e3728f6302d61dac27285d711a6084c129cc5f0c721192127c2ab049e084c62f805d050109460b2835f0c41093e129853a815302ac05080a8848703e407340098dfa1bdc00482dc84570dbc83a8862844b06740d0821281ff293c07f8a790486004407383d90596297c1b482c1147a0e1410f84b1242107460c380e681ff00448ba8693020e29dc4758d1122a20f145388a73124629ba008c0df0112089453c82430021037e12880dd14ee23ac115818713f6001c1f88a7881bb03740dd841681bb0374112808881bb063c07f4011802209440444011834a29dc53c825b02a6039c53d80dd14e200442c68a4f23c2297c8f5915510ea1bb48248f350a0a352a06eca7904b6054c47580dd0b3e069453d870514ee097c26e8a6f03a2093c53940dd94f2096c0a981a514ee039c2a78a7b0e0a160c7f786ed0e5221fc53c8a7b01be1cb453780dd163d097e475859f02a60744539868714f636a4537824f8ade28f20e8c4ed09aa11841fe89770695037e53d88bf10ea47ac8b38565098e44ac539840d071903762768a7901ea05a406e887523d6459c2c684c114e21a1c45040dd86de167c53c854f14f621fc8248aa71a961bb45278011071a155c0e84011849a29e45388a7b11d6039c12d81a50b3e048c0a98a7704a216348f5808910ea13b41278a73073629bc2258a3d1e660e1c5098a5f029e42441d0875901ba037c2ab8ad706e20042127ca7714e216348f58871200e094404484ed0b3e126c12783a107c5093e1278a7a84b7039c4fd8a7b0e4a069453b8f6b17a9094653d80ff14f21c140738251262a27ea128c0ff14f2039c0c5914d14ed093e52f838d2259093653c8243830e063c4fd800714ed08ae0c78a770a7a29ec2c58a4f030e30144fd40ff81ce08ac52f80ff0316041c4fd83fb02a229d207fc19302a629dc2c5822b14be039c2a188eb0f4a0ae453d847f149e3fc437686ab0eea03fc1d2422b81ce150c115818b13f603e412188650f8242ca115c0e70a8629dc2c585a710e618cc07380f90a86) (ReplayFast.packedGroup 6 0x1084214846d1f4e3baa01cc03104c600e4742406580aa015c6c18035006e00c434980651d5e098c0f48f91060a3a145068b250c460a7c0568ee30246019c1d386991441019e01a8ef11dea00dc0188693197e28641ae9115047d019602a8057006a00dc0188693055605045f68065052606047714065a0f6283202ac0571b0600d4778803700621a4c6d0809b093a0a9c72c80651a4601546e48e8504c63abc14a82b5190602f2032c19d008207b416c4057806209bc01a869300ae348c36c91050061015e018826f1d5e09a47428289006a00dc3498066806b3b5401a8d2305f23abc01b803100ae08140f58e59051e146c17f881100f5015e2608e73006e019450982f91d5e130450e805701ce15242d5887d10720ef41498a0c80af00dc0328a13006a348c17c8eaf197a32fc0948139027e05240c38dd513e200ac003814500ae287c5108e590e260c9c86540659dfa018e1ea8ed4806b0be401a8eaf1d0a0a2401b803100d6283201ac2f91d5e00dc018806304d2360c0328e590c1e3b540378da121e6026c3ff87cf006901be030849080cb00c402082f91d5e00dc65e8cbf03da019405f92f50532157c21084431dea3bac2f0925510de20643058da1019e045459b40638062018c035c2031da9018e9718030808707fc17a4035806a00c201cc037006209bc723809d1b0500d605a8003006a11b472a8eea806f00dc6d081d30086099c15e80310072360c1318e8506323ee44068f9b0136127405a80011b91010e0e980311d5e010c0318d2303ce0a0c77a82690be1018e0188043008e3abc01b8da103a606743498063017e025472c81dd1dea113477885e51af9018e018804303a64a5c76a814b03a600c4021804700c63abc65e8cbf1d0a01ac77a81dd166e3962035ced5028637540a581d30062010c02380630ad23bec01b8da1197a32fc2fb84f50522043c7dc8dd71732202c77584210369010e76a80310086348c1738031006e368475780431a4601ac2fb8ef51c8a081c72c406b83a64b8a021ceaf03a600c40f381db1daa3bd472c85f70c362c5c50181af1dc6074c03780370d2604cc0e5818d260a3c3c11581b6806f074c01b8d230086073c757404384c200dc691803103a63bd476a81df1cb23dec6e681cb1d0a3b8c1ad833f053e28ea01cc267057a09ba01bc03103a6010401e8ac08063389c01880370072010c69180610622074c65e8cbf07de3bd40ec80da808707940f081d7011900f60a38ed4807301ac72c803d0502084c0188cbd197e00e491e8d2300ba010a01cc06b1cb200c401e80a90502084c1128037197a32fc0be8465019a010c19b8d2300c200e2035c031007a02a41408213044a00dc65e8cbf00d63d04049817d095600e601c84af0cc60d6414b4043807a0a0475780371c4e146c7a68096807b0be401bc0311c4e1a4c77880771a46018476a808f007a099c1c5820904c209b46ea8ef5006e178c303910f0ff621bc3178421084e02440218eea807b00c403b8d231daa0a0404f81f7006201dc6918ed51d5e0a0410980b91c4e3bd401e80a9197a32fc147814722ae108423284048173083c04fc1470eb5023e713808f1d5e078c0ea8ef501723962047c1d31c4e32f465f838b04c23bd40ec8e59033e0c145928fc70c460c0417d819902b6052c0bd80950126104c4b6408d9d5e3bd47c88e5880ef389c047808d1de23bd42f18076811b02341308eae811f0234757808f1daa082c17a408f811a3abc7138ef100621a4c77a85e304ce0af40478e85024e0c82047ccbd197e02ac0d48559226e057423c408d849e0aac1408e2703c200c410d82ab0d26019c149829d1dc5019e7788a0d0db2191c0668067147d00c67138da10382027c7578213052a023c69181e100623bc424e808d0c16205440887f710da32047db408d9de236840528ed5011a3964827864d046502367578ef11b4212743498cbd197e065425e84bb0836160c2c2820d04a216f417d8eeb0df2023477a4195a52a2862018cda1013e023c6918e270382084c05282531d5e078401880979612065477a89011dd5023e04f8eaf0382389c177808f00a6019472c81d501321ffc3fa8307032a3bac2458443242e05a477d827f1ba9023e17781c1007a027c1098da11d5e389c349823b1dea1b5c303809704b6023a04bc1e30bc6108426e844324aa0bc404b8eea84b7089401e830f1d5e389c0f18213014a009418f8dd5259600dc18e910f0576096c181431d997a32fc3f982ff21e6036a177cda1013e3abc77886931c4e070411282130db20bbc7978d7c85df0294178895d05de01946e38e5885df3bac01e82ef004a0c3c18e86e3063e02246ea92cb09ee3bec2f98f68863b00f4047864721c9027e04f831985f23bc206dce5901b63b5204fc3191b4207041328e851f72203c41782a10ca6027c691849d0d2e3bd434e87270c1e396218cc267013e348c1368ed4813f01d41338d231b4201540e08cbd197e3bf418e82bd00ba3684742809f03a60c6415383219cb207c476a431d84ca3a146e48319893a1b4c77841c19c4e0a040bd81c106230a0417cc6d31df90bd615e826787ae3bf20e0c1a11b42360c3498ef1093a070469182611dea0d7477582671da90b662f28a1884cf010c65e8cbf0412018c2f28a1903b2396459b844725e907066d08ef11b06))) (q (q (ReplayFast.packedGroup 6 0x9d200ec627001a01c40fa817b1fce485422a801d105602da015c62703ea084c0bd81fb093a05a46a3826d08aa069c2178a7e804f167c837402388c225dc16782fc80371a1c3698212801b01c40cd8071001a1d643b385b5001a0f443ac87690eaa2b0a006c00d04260f5c3b8400d803609dc011800c803701c4243801b08d615ec62984d280470f2c59d401b8186121c01183d700362cec0ac89bd07321a0a00dc071090e055401183d70ede0f447a58d470036059a011c487009e01c200fc7371ecd00763ac815d06c1000e0c8818f00061e840174003a0ce063c073818b0376000c0e68215256a1bb400881b701662a1c5488a0914da4a1c0a887e90c66311c0448431032e2a944c390828007063c07380030022062c0598a0920ce2a1c0dd8a91003a10fc36586810032419c0dd8551032e2ba42ea810d04ed007605981bb03161684891802280070064833818b07b20cb4359800314de28fc1188a608007041c5f780030ea6431c1ec86810cea0064833818f01ce062c0dd86b30d621a8c1c484eb010216cc21d801d01ca068c291852504ee091445c802b003e104412c836b16d60952001c1bb0d861abc005913d0112000c06f88eb0549000e35786c30d8a44f40dd90670876003c0dd80b300060a945484003a0ce062c001913d011216840bc8a85026227f2001c1bb0b422a5c544818b02622802000c0010006000401383b5031e3bf4017c7af0349009e00080dd0f663bf2011caa50bfa2822001c7a11df9000677e8063004e001475780031dfa32f465f8029030e039c0178a3d148e00045258d5914721e94222908514760e842ab400180023be40118efc805f000c0028eaf1dfa000477c82ad0022008e35d86b5004500a64fd82ad13e9009e0028eaf00063bf40008ef902da064c0138ee30f12004415882ad0d763bc41d78a4b148e05647ff8911011200a4814402782da064c0028eaf00063bf4013802f00221e74126402f855a138451c83231da9009e175837b01fd000e77e800300023be435e86b51d5e3bd40f381dd03c600f46918e59017e389a001cefd00023be401980270326000c77e80011df21af435a8ef5005201140d591e5259a3bac044864b084e120c4fe8a7d15062f7c7ff830914fd00a60008ef91dfa1ad477a819302521084014802f143a180404586311a4500be21081292176022c6918631000e280426289fe8053064c7af8a1d13e2001c3d28a1e804f061c77e80011df2009c0638169018200a4018802f00671aec778403182a6000477c87890f061104771811d0242068411388da805f13046d08dd500023be465e8cbf02a619740738efd0d7a089475786b51dea391472c861f0d5a00ac79a87730b06058c7d982b7055100ae16783628053000477c8efd0066000477c8efd005e32f477e800302fa000477c8cbf02a64b1435d8ef11daa05a46ea82ab0052348c01584b3085e0aac0008ef9197a32fc4de876523563bec74282130bbe088425490b51cb100a6112875b00c2080c14b821306b246aa013c15302da000c77e80011df2360c0138037044a3abc1408141017e198472c86bb0d6a3bc477a848300523bac6d0860300c212cc8d5837901c500a604d805b051a036422940279dfa000477c80270d7a0a02013c2a31b06348c01481530006000477c8cbd197e009c3e884ef016a368404e92c51d0a1d648d5402780023be465e8cbf02a619740018efd0d7a012c07a8d8301ce3bf40008ef9028200bc3e388011a463bf40008ef9004e287450b858d0a92169c43a9049241e283c97e8e59216a11048488bfd0bd1009e313819d1a46000477c81ad043a08bc8dc82191b42187c8bc91ab0a660b72001cefd00023be465e8cbf08da009c2108035019a360c00187d10fee20047bc87c7007200c4713819d0082064c15181530cba010c691828b1fba0a1c6d08eeb1cb20fd41f9861f216a45e40f582dd03d214cc5d0845b0281010e05f8e590c1a010c0298061037e368401b828d1d5d010e2488ed480830674210812900fe348c09e8041010a0c5a01cc0cd006a3bf40008ef90072064c019803d83ce00f46914039830e00dc757828103ce077469180bf1cb100de00086bd1df100d60008ef9005e3bf2013cefd00023be401380338d7a3aba018c033221d009e77e80011df2009c017c6b51de9009e15580271b42000477c846d019a360c1408141000646ac3e8853f050a3de4025818722ae348c7ee8eeb236e3cd2013c2ab044a11b40008ef9019a360c1408141000619843e888011ef2114c72c861f037a133c6918fdd1dd6180c8db82e505b900160008ef90d7a3bf2000c005000200c401381e905e9009e0028001006a3bc401b80310d261b6436d84fd03de13d469184bf1b062ebc1868eea800b00040188e59004e00146918ed5040a00ba002ce59000a00d400080310d2613f436c40278062000425f8eeb006a3bc40028eaf006e1a4c36c850d09fa06cc69180270852130a002c00105ea000401880051a46080401740058002010c018400180aa00c465e8cbf0072348c02080011cb207b405f92f5060a157c0e290ae800300c401c8d23006e000413181ff1d0a0a6c506400180ae360c01b8eaf051e0ad440a881310021f3c04c8001000a02d201cc0571b0600d47788037006201d401480651cb200e475784c301fa) (ReplayFast.packedGroup 6 0x2f9c07a887701cd00a60668459050100769688010801b26fc1384009800600dc550800d0052281c02180e700a62a940048a6b15720fdc934858d0982022454781050c21002601b8aa10086014c5528029140e11cc00f80e712222a3c0048a5b04d60f0426283a3152e3d7c7704009801a00a45038aa112222a3c01b804300a62a9400c8f3508e6007c073890b149205dc54b827b0012022400e8f1280870114014c037009600a400680191542074409481530b3e242c3ac8f350dda3fc404484ed02021bdc02b8a5b02460e8484880392206085c036822d058a1c8429c85010086139402dc0c707ca2a7202bcaa103a2014c01b800d00323cd43768ff101122a9452483810a92012c387933f098201542d3858d151e14fc281849880ab04448fa4053801a0b2a025c1d1001a0b2c552804b14d6054c01b8377001a2a848098acb0b1a03d42728a8e80972a8400682cb154a00dc5248381202615942c6851500962a3a006c037088a00dc02b878f154200dc02a80e70a92014c4859177077e162c2c6883701122a3c815825f001a4754084911a80af01540738053154200dc0ac83d90eb22a9423a8d59140e296c2cf8039214e0224276852c80ab014c02a8a6b01c22a8401b837514910156550803707b2061c5528475140d014e1b5803680530d945354001800200a2028c0010499013e00081b6809b000407f404980020e72021c001054500fe00082bc8077000419d4025800228f200dc0010669003600d85810af6161c0068025091e19dc980816104ed0096006802526020a02006c01b02ca00ec00d91830da615ec050800c8077006c24786770d924c042bd85810b0e0584921402582ca006e3439301004a05ec2ac8495004a05ec1408c230da6006a012d301004615fc2bc805d0009008e000848f090a122c02484cb0046149c27984ed007e18e412381a1014a00ec15e80252302021c59e403f89da00fc7d24023891e121424581bb11ee162400093010b3e0394011836b16d630ec12e8c34804700049808c5f057a074c01d85310b3e315c6658c490d7a0294119864d0046010c0f981f106a9010e65d8c6b1872413c6604021801e0ee200bc0210b3a013c00b899b0ea61e5c165924113860ae43b780af07f1005e0108053009a010c1b280010062005a026c001009a0142029c001009a061c028c04f163a010c010879705960cb427582f71605013601080510086000c54182cb06ea001c026802080a3000c5418021009e00c40038bca80430084543404f80a60084543810702e501360188b8e808b0004139404180020eaa010c04103a2014402280410042014c021800f15562c740b8804e8083010c0948051008a2a0c00780210082344c0268bc906ca090c565404d80421e940218051008a0104541804d0556047c7f88b1d0dda054c1d2405180020154094816d00a2064a02ac00f0042010c0598a8300a605141b5836515a203a41f887a5003204fc19782cd030636c2029c041008501360268043008201460598042809b010c026836514c10136021804d03162a0c0c3802100a2266c568854916fe0e048bb858b1a262f22028c043009a062c541875106ee108c1df8831104e401c3be850f22ee159c1a68a3f00860ddc01082a10f4a03b2026c043009a063c54182df009a2c740298051165d014e5f3802080a3063c5418021001e14f42c5847f009f0fc4588404d809a2c74555804306ee1d440108365023e145484c8b2e809b010c05982df150500860218a850042063c022804320e2039a025c0f50a7d01160c589fc80870004537402180424b6c53040418eb2008419e827d150a22b402687a50b52464495a90450cea0f2418d860506d6332c6638eed1dee155c0b085e10c563a2c1fc88870d663df477f822900d2368a010ca830e4a01040108a8703a228fc1c0804280831c940b9402193fa01045428a83240e1bb401085f880832a140208a8280871c14396931d07823c5c15683428083001c599403d94962fec52340118002004201cc3a1167500de0008a78806b003c68940338002064a018c00f057100be0008f3080570dbc2ab402780020cc2011c7a5138d00861b58144803f0dfc1c18b97000e2d8200eca8b0781004e0ce81a10009002e09b816a8003002c000827907aa0f5c00981328003034c000401b8ab2071c0c48c1700f9004e6a382db02d20204140400b8016006c26f83cf0266004c00e820d00be331a00ecca71996095c66c40138016006c26f83cf0025002e56c800a8037002c00081330c4a029420c8232801700040998159027604cc005851921161e8a000c13300021774000801b000a002c170401b826600042f38471008e012c17682c31745000609983d700020acc235400187aa0f5c099800107aa0f5c0998c7d00160b0428c867b0ed6234c11a802080032b640b485930bae16fc11c82c900020b8c00e8ed48003006c0008db9048236fa00ece7504823a8200dc24b0479004e0398132801b09246584005800a01c43438050800b1a1c0388213000a1b3c0fc4005801a01c410982bd003607d40bd800f0d7a00ec0ab876517e6008c00e80e5019207ec0618b6b06d60014009864f03e204b4078401d82f603240bd80710036091c01d8765004e12142c2859f0146003c10986bd17e6008c0ab800d003a04740c3802b003e)) (q (ReplayFast.packedGroup 6 0x21d42d385650b1a003e8008a90800f4864006808900222a8c52c837d17ae2b2445f8006801b453489f811114b1001e02c8a46800300043928601140a00cc02880050eb2056400380170a96002c551801f1fde10343768a95154e103c45289831eda366c0b78175148d002e1ec8004800f1c9401980510002281430092ef01121bcc0038a590e12044c1bd8b75114a22c47b6881d10723c5417983bd0ace0b548b240078066000430092ef01121c940288a05000a001c07a83d90de615043928aa3003e33dc75f8aa6800f4bbc044800504fa056429f88d32116057c856836b20e600fc5738c93085632d4551400180660014003800100160034384870513ee2b7c504400d8a8e4194044906d163e1bb44ff8ce30e51000600b80070e4a00cc02880050016000435489ff0b460222005c0f5020a035a000c0050eb205647ab853f0002022401186e280030dac00090a6800b0094073802100a2003400e80210012000c002802501ce061c00783650c02162c5948ae32029001601280e700060084004800f00a2061c00280f5020a0224379883b094a2812002c00d00421d4c2ce800b004e00342ce87530042002c002801302ca00940738051001e00240c3800306ca116422e802923061bb415584c1094a0f0c6de8a04804f0014050801391a6139416984ed004d002e4698021001a1d4c005801302d6139401880c50c2e009c1994013801a008401280e700a2003c0048365005a1d4c2c28165002617ec013930101121a349a186f3035e1dac0fe8c1c8027008401280e700a2003c004818700060d94006875308b2117405d86ed0ad212941918a05029a27da005c8d3004200940738051001e0d94009800b001a1d4c65580310b0a0594017845908ba042c05d8569061e020c59891a11e9d00be010802501ce0144007800906ca003476c87530bf6009c044802f030900c63a9859d02d623dc27281b10bae1dca013c5cb046a271c3b9400b801600940738117023614dc29a852b000600342ce8137009203bc6a3400b801a009407381170a6e14d4295852500060084004800f0ea616740ce800b02063f3c023808900a201240b58585004e02ec22c8367005a00be3b586f31dad009e01080090a4a00343a9802501ce06740058fcf011215040288003022e046c0078601000e03cc4fb400b82320c3c1d6800a804b000c0068797004204a4012800d0ea6003c1b28ed900363ddc0194025801a49040078315054a0b2c01284eb043e107a010c0310019003e0068753001e039c01080090f2a0b44083876f011240345344021801e039c006800314d2453400ec0210111003e0c78a69001e013c004400f801a3d140c3802e801b00ec004800f001a009c19780e8801b00dc0018a6900760024013801d0022039c2a48041006a02241218f131fe2162c438887310ea1bb4803863320923dfc27d812f002e003480983e90a260dac531874d08b900d601d80350011010601b8011000629a42a4803b001200749198a4d0e1e356499f836b00aa13047b885a70112163437d8a6308ba033422c8808806f00ec004801d00060044021803701ce0d948f0804514b100de021803b001200740018be7030e02240208036808700ec004802700860042022d0d301d62b2a01dc0450076012c027c00701f5012e00880450076151c00e870501ce012c9198a4d263a1cb418983bc8097011401d8011003a039c7fe89f90b3e4534044804b11ca151c3828027001a28ec5fd86ed00320adc3b9874d068a44ac0a7872111862994815849f0ade16ac531801709820e4a025c04500760074008836b01ed0116022801c8077000c00e804514d1009e00e80030022009c004904700a6022401d801d004e0024008804b030e039c96d8a11001e153c12f8a630b1a013c2d3403b803a009c00480110096061c96d8a110076005c04a81250c52346c68a8b691a320edc3678d0880a7007401380090e0a000c00892db20ca29a2027c87d1072427451d404b804e002400e80030022013c02589f914d228443de854717f61cb43768a670691012e00e80270012011696d80108083216464a8a04806f007400189f7149a49a452c4027804e004401b9233003a000c02089f7149a032c52c4041803a000c008817113f229a447f81450e0e0b5c16a80e711522f9c0444027806e010401b8187004e004491987a51db500de0228187006a022400880e7006e1c5c00e8003023e29a409a90ed02490116007800307e200ca01bc00f006e0fc4073403782521bec04486ed0006090c01b88a914d100de37d8089003a047c008401d800600445368aa3006e039c2a4801d01e62974022804b0dda1bec7f8808880971c5c0738aa31226344c044813521da01e2022c01d00062a8c536803701ce152400880f314ba010e1b283250f4a3b6200ec03701ce00440018aa3003a28240a98a6d06ca012c02184e50089010e025801114da000c01b804301120d9455180e7001a404c06a858d09822a440668222809700445368003006e0d9455180e714960034809844f03850116548858d001a404a021c03701ce0024001914d154500de00e8187141100760018a6d15460044567801d01ce00dc0048365094a405431d4037800629b400e80e7006e297448983f0806f0044551902f23761fac7b68009209221c478980890a12) (q (ReplayFast.packedGroup 4 0x167c3ac81590b2e166c066845909ca03d48db8f0b114214046a5812b175e05fc36984350dc24ca4507400781ce153c0058019243200142fc86ed0e5222bc81588a5200e004c00b8011002a001c2d38cd50aca003c52940158b3e00140ac875901ce00640059219001a022459386650162153c39285f90dda1ca4457902b0036004c00b801104fa14047ab826504d2031c6a3834f1ea2047400a83910422072400e8aa314b2291c50e82af037100760088cd5003a2a4200cc00b01ce167c002875904fa05640919091074200e40559103058a0b1c00c808909da2c9c332846500da040416e87210a7217e42808f57037a016a00ec00517f62a9c1c088af205617e466a8501037a290200cc011229a03e45518a6719ee22942b290070616291a009c00b01ce00140ac801321220e840689103057e006404486f325b2453407c8a8d15461c142058abf14ce33dc25186930a2e229445388af0ac61344429881b1f862a541748237094217bc2494019800a05641d09103058e1d6401c90910156167c2768553213e112423282168027002c00880e70a9e167c39280050eb2056400d9219001a022427685531f9a001c0098a5d003a21fc78b86ed208a3cd481680190d921e8c2de847a803b22fc43a85a70aca3efc3be40138aa6153c5da8bd7117e) (ReplayFast.packedGroup 3 0x140008009000e000c3ac827d001a1e9482292b506d61bd433a83bb0016003c6638ccb0d961acc2ab8161137a01a492180a707d5003e3b58db700171d64005400d800a00044568008801715149974007800a00443f3804c8007000400485a90009000600180050002167c0c380e700160044009801700324864006808909da001c1b5802b000a1d6467983bd0dda20dc5648fef20560052003c001030e039c00c800b2432003404487250036004c00b80110a9e00140ac85f90dda1ca445288af103a40ac7e1800f000e47cc31282bf06de00f457d801594b23354529400f8e4a17e437b84ed002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31944 : (runProg 6 (evenMask 217) (s31944,get4 s31944 0) p31944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h64 h72 h78 h80 h87 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1028,(R (R Z4777 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1777,Z5831,Z1777,Z1777⟩,⟨(R u113 Z2557 113),(R Z7424 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3767,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1147 u94 94),(R (R Z4870 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1972,Z6426,Z1972,Z1972⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7599 u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4026 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1391,(R Z5225 u87 87),Z1391,Z1391⟩,⟨Z2197,(R Z6809 u94 94),Z2197,Z2197⟩,⟨Z2999,(R (R Z7796 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z758 80),(R Z4402 u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1581,(R Z5536 u87 87),Z1581,Z1581⟩,⟨(R u109 Z2324 109),(R Z7003 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R (R Z4798 u8 8) u72 72),Z1063,Z1063⟩,⟨Z1837,Z6042,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7453 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R (R Z4895 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2018,Z6480,Z2018,Z2018⟩,⟨(R u120 Z2816 120),(R (R Z7643 u28 28) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4066 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1446,Z5263,Z1446,Z1446⟩,⟨(R u107 Z2228 107),(R Z6851 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4532,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z5660,Z1610,Z1610⟩,⟨Z2435,(R Z7141 u94 94),Z2435,Z2435⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1099,(R (R (R Z4818 u8 8) u72 72) u87 87),Z1099,Z1099⟩,⟨Z1875,Z6186,Z1875,Z1875⟩,⟨Z2670,Z7490,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z281 78),Z3884,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u26 Z1255 26),Z4965,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2049,(R Z6592 u94 94),Z2049,Z2049⟩,⟨(R u120 Z2877 120),(R Z7700 u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4200 u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1468,Z5311,Z1468,Z1468⟩,⟨(R u43 Z2245 43),(R Z6908 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3099⟩,⟨⟨Z960,Z4674,Z960,Z960⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5710,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z7233,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,(R (R Z4850 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u109 Z1918 109),(R Z6346 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R Z7569 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4003 u8 8) u72 72),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1325 26),Z5018,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u120 Z2092 120),Z6752,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2893,(R (R Z7768 u28 28) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z664 109),Z4276,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1516 u94 94),Z5449,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2278 107),Z6969,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1001,(R (R Z4741 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5756,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z7400,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z4783 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1781,Z5867,Z1781,Z1781⟩,⟨(R u49 Z2577 49),(R Z7433 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z182,Z3794,Z182,Z182⟩,⟨Z1152,(R (R Z4876 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1981,Z6438,Z1981,Z1981⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7603 u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4032 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1395,(R Z5232 u87 87),Z1395,Z1395⟩,⟨(R Z2204 u110 110),(R Z6819 u28 28),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4472,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1585,(R Z5543 u87 87),Z1585,Z1585⟩,⟨(R (R u109 Z2328 109) u110 110),Z7023,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1068,(R (R Z4803 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1850,Z6056,Z1850,Z1850⟩,⟨Z2648,(R Z7458 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z231 65),Z3860,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1168,Z4927,Z1168,Z1168⟩,⟨Z2025,Z6526,Z2025,Z2025⟩,⟨Z2827,(R (R Z7651 u28 28) u64 64),Z2827,Z2827⟩⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,⟨Z1456,Z5271,Z1456,Z1456⟩,⟨(R u107 Z2233 107),Z6858,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z906,Z4550,Z906,Z906⟩,⟨(R Z1619 u87 87),Z5667,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7192 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R (R Z4823 u8 8) u72 72) u87 87),Z1103,Z1103⟩,⟨Z1879,Z6296,Z1879,Z1879⟩,⟨Z2674,(R Z7503 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z3974 u8 8) u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1299,Z4997,Z1299,Z1299⟩,⟨Z2060,(R (R Z6599 u64 64) u94 94),Z2060,Z2060⟩,⟨(R u120 Z2881 120),Z7707,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u80 Z610 80),Z4212,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1488,Z5368,Z1488,Z1488⟩,⟨(R u43 Z2249 43),(R Z6936 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3103⟩,⟨⟨(R Z983 u87 87),Z4692,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1658,Z5719,Z1658,Z1658⟩,⟨(R u113 Z2512 113),Z7246,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,(R (R Z4854 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u109 Z1931 109),(R Z6364 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R Z7577 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4008 u8 8) u72 72),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5044,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6780,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7777 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4314 u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u26 Z1524 26),Z5463,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2306 45),(R Z6973 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 Z3189 126)⟩,⟨⟨Z1016,(R (R Z4745 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1742,Z5763,Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z7406,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1036,(R (R Z4788 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1807,Z5978,Z1807,Z1807⟩,⟨(R u49 Z2590 49),Z7438,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3810,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1156,(R (R Z4882 u8 8) u72 72),Z1156,Z1156⟩,⟨(R Z1990 u110 110),(R Z6456 u28 28),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2780 126),Z7623,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4045 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨(R u43 Z2214 43),Z6833,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4496,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1589,(R Z5561 u87 87),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7073 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1090 u87 87),(R (R Z4807 u8 8) u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1858,(R Z6098 u64 64),Z1858,Z1858⟩,⟨(R Z2653 u56 56),Z7464,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1212,Z4934,Z1212,Z1212⟩,⟨Z2035,(R Z6562 u28 28),Z2035,Z2035⟩,⟨(R u120 Z2869 120),(R Z7658 u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z589 u28 28),Z4104,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1460 u90 90),Z5280,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2237 107),Z6870,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3082⟩,⟨⟨(R Z931 u90 90),Z4572,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1623 u87 87),Z5682,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u80 Z2481 80),(R Z7201 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,⟨Z1107,(R (R Z4840 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1884,Z6304,Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z7513 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,(R (R Z3983 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1305 u90 90),Z5003,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2076,(R Z6626 u64 64),Z2076,Z2076⟩,⟨(R u120 Z2885 120),(R Z7732 u64 64),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4236,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1505,Z5377,Z1505,Z1505⟩,⟨(R u107 Z2269 107),(R Z6945 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z988 u87 87),Z4708,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u80 Z1668 80),Z5731,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2516 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z4860 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1956,Z6402,Z1956,Z1956⟩,⟨(R Z2759 u62 62),Z7583,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4014 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,Z5055,Z1377,Z1377⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6787,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2960,(R Z7783 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z746 u16 16),Z4338,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,Z5500,Z1573,Z1573⟩,⟨(R u45 Z2310 45),(R Z6981 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨Z1020,(R (R Z4768 u8 8) u72 72),Z1020,Z1020⟩,⟨Z1756,Z5774,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z7414 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1040,(R (R Z4792 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u107 Z1827 107),Z6008,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z7448 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1160,(R (R Z4888 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1995 u110 110),Z6464,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2807,(R Z7632 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u107 Z547 107),Z4054,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1411,Z5257,Z1411,Z1411⟩,⟨(R u43 Z2224 43),(R Z6843 u28 28),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4516,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,Z5653,Z1599,Z1599⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7098 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R (R Z4814 u8 8) u72 72) u87 87),Z1095,Z1095⟩,⟨Z1864,(R Z6136 u94 94),Z1864,Z1864⟩,⟨(R u120 Z2661 120),Z7479,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z270 u8 8),Z3880,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u120 Z1242 120),Z4954,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2044,(R Z6574 u94 94),Z2044,Z2044⟩,⟨(R u120 Z2873 120),(R (R Z7688 u28 28) u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u80 Z597 80),Z4120,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1464,Z5300,Z1464,Z1464⟩,⟨(R u107 Z2241 107),Z6884,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3093⟩,⟨⟨Z941,Z4600,Z941,Z941⟩,⟨(R (R Z1646 u16 16) u28 28),Z5699,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2495 49),(R Z7218 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R (R Z4844 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1888,Z6320,Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z7535 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3992 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u26 Z1315 26),Z5009,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u120 Z2081 120),(R Z6700 u64 64),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2889 120),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4252,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1510,(R Z5420 u87 87),Z1510,Z1510⟩,⟨(R u107 Z2273 107),(R Z6962 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z993,(R (R Z4736 u8 8) u72 72),Z993,Z993⟩,⟨(R Z1673 u94 94),Z5742,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2521 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3390⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨(R Z1143 u94 94),(R (R Z4865 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1965,(R Z6414 u94 94),Z1965,Z1965⟩,⟨(R u120 Z2764 120),(R Z7595 u28 28),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4019 u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1387,Z5217,Z1387,Z1387⟩,⟨Z2176,Z6794,Z2176,Z2176⟩,⟨(R u126 Z2983 126),(R Z7791 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z750,(R Z4378 u87 87),Z750,Z750⟩,⟨Z1577,(R Z5527 u87 87),Z1577,Z1577⟩,⟨(R u109 Z2320 109),(R Z6997 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3229⟩,⟨⟨Z1024,(R (R Z4773 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1771,Z5791,Z1771,Z1771⟩,⟨(R u113 Z2553 113),Z7419,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,(R (R Z4778 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1778,Z5854,Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R Z7425 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z175,Z3769,Z175,Z175⟩,⟨Z1149,(R (R Z4871 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1975,Z6430,Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R Z7600 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4028 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1392,(R Z5226 u87 87),Z1392,Z1392⟩,⟨Z2201,Z6812,Z2201,Z2201⟩,⟨(R u43 Z3002 43),(R Z7822 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z764,(R Z4404 u87 87),Z764,Z764⟩,⟨Z1582,(R Z5537 u87 87),Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z7005 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R (R (R Z4799 u8 8) u72 72) u87 87),Z1064,Z1064⟩,⟨Z1840,Z6044,Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R Z7455 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,(R (R Z4897 u8 8) u72 72),Z1165,Z1165⟩,⟨Z2020,Z6486,Z2020,Z2020⟩,⟨(R u120 Z2818 120),(R Z7647 u28 28),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4068 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1447,Z5265,Z1447,Z1447⟩,⟨(R u107 Z2229 107),(R Z6852 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3047⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4534,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,Z5662,Z1611,Z1611⟩,⟨(R Z2456 u64 64),(R (R Z7144 u64 64) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1100,(R (R (R Z4819 u8 8) u72 72) u87 87),Z1100,Z1100⟩,⟨Z1876,(R Z6198 u94 94),Z1876,Z1876⟩,⟨(R u120 Z2671 120),(R Z7492 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u78 Z282 78),Z3885,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u26 Z1261 26),Z4991,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2050,(R Z6594 u94 94),Z2050,Z2050⟩,⟨(R u120 Z2878 120),(R Z7701 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z605,Z4206,Z605,Z605⟩,⟨Z1471,(R Z5332 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z6933,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3100⟩,⟨⟨Z970,Z4676,Z970,Z970⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5711,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z7234,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,(R (R Z4851 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u109 Z1924 109),(R Z6348 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),Z7571,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4004 u8 8) u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1326 26),Z5020,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2097 u72 72),(R Z6755 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2921 113),(R Z7772 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4280,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R Z1517 u94 94),Z5457,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6970 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1002,(R (R Z4742 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5758,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7401 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1033,(R (R Z4784 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1782,Z5903,Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R Z7434 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z187,Z3795,Z187,Z187⟩,⟨Z1153,(R (R Z4877 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1982,Z6442,Z1982,Z1982⟩,⟨(R u120 Z2776 120),(R (R Z7604 u64 64) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4038 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1397,(R Z5234 u87 87),Z1397,Z1397⟩,⟨(R Z2206 u110 110),(R Z6820 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4482,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1586,(R Z5546 u87 87),Z1586,Z1586⟩,⟨(R u45 Z2330 45),(R Z7033 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z4804 u8 8) u72 72),Z1076,Z1076⟩,⟨Z1851,(R Z6066 u94 94),Z1851,Z1851⟩,⟨(R Z2649 u56 56),(R Z7459 u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,Z4928,Z1201,Z1201⟩,⟨Z2026,(R (R Z6534 u28 28) u94 94),Z2026,Z2026⟩,⟨Z2830,(R Z7653 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4098,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1457,Z5272,Z1457,Z1457⟩,⟨(R u107 Z2234 107),Z6863,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3076 u28 28)⟩,⟨⟨Z921,Z4560,Z921,Z921⟩,⟨(R Z1620 u87 87),Z5671,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7193 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R (R Z4825 u8 8) u72 72) u87 87),Z1104,Z1104⟩,⟨Z1881,Z6298,Z1881,Z1881⟩,⟨Z2678,Z7504,Z2678,Z2678⟩⟩,⟨⟨Z292,(R (R Z3975 u8 8) u72 72),Z292,Z292⟩,⟨(R Z1301 u90 90),Z4999,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R Z2072 u8 8) u56 56),(R (R Z6600 u64 64) u94 94),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u120 Z2882 120),Z7708,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z611,Z4216,Z611,Z611⟩,⟨Z1489,Z5372,Z1489,Z1489⟩,⟨(R u43 Z2250 43),(R Z6937 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3104⟩,⟨⟨(R Z984 u87 87),Z4698,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u80 Z1659 80),Z5722,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2513 113),(R Z7247 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z4856 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1939,(R Z6368 u94 94),Z1939,Z1939⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7578 u28 28),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4010 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5046,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6781,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2942,(R Z7778 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4316 u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u26 Z1530 26),Z5483,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2307 45),Z6975,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 Z3195 126)⟩,⟨⟨Z1017,(R (R Z4746 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1748,Z5767,Z1748,Z1748⟩,⟨(R u49 Z2530 49),Z7411,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,(R (R Z4789 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u107 Z1815 107),Z5984,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),Z7442,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z191,Z3811,Z191,Z191⟩,⟨Z1157,(R (R Z4883 u8 8) u72 72),Z1157,Z1157⟩,⟨(R Z1991 u110 110),(R Z6458 u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2787,Z7627,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4046 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1408,Z5252,Z1408,Z1408⟩,⟨(R u43 Z2221 43),Z6834,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4502,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1590,(R Z5578 u87 87),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7078,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1091 u87 87),(R (R Z4808 u8 8) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,Z6102,Z1859,Z1859⟩,⟨(R Z2654 u56 56),(R Z7467 u64 64),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R Z1223 u56 56),Z4936,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2038,(R (R Z6566 u28 28) u64 64),Z2038,Z2038⟩,⟨(R u120 Z2870 120),(R (R Z7659 u64 64) u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4110,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1461 u90 90),Z5284,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2238 107),Z6871,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3087⟩,⟨⟨Z932,Z4586,Z932,Z932⟩,⟨(R Z1624 u87 87),Z5693,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2482 u110 110),Z7204,(R Z2482 u110 110),(R Z2482 u110 110)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1108,(R (R Z4841 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1885,(R Z6312 u28 28),Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7514,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z315,(R (R Z3984 u8 8) u72 72),Z315,Z315⟩,⟨(R u26 Z1312 26),Z5004,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2077,Z6638,Z2077,Z2077⟩,⟨(R u120 Z2886 120),(R (R Z7733 u28 28) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4242,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1506,Z5392,Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z6959,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z989,Z4726,Z989,Z989⟩,⟨Z1669,Z5737,Z1669,Z1669⟩,⟨(R u113 Z2517 113),(R Z7257 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3378⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1137,(R (R Z4861 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1959,Z6404,Z1959,Z1959⟩,⟨(R (R Z2760 u56 56) u62 62),Z7584,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z455,(R (R Z4015 u8 8) u72 72),Z455,Z455⟩,⟨(R Z1383 u28 28),Z5198,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6788,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u26 Z2962 26),(R (R Z7786 u64 64) u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z747 u16 16),Z4344,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1574,Z5502,Z1574,Z1574⟩,⟨(R u45 Z2311 45),(R Z6982 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨Z1021,(R (R Z4769 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1768,Z5778,Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z7415,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R (R Z4793 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u107 Z1828 107),Z6012,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z7449 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z4889 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1996,Z6466,Z1996,Z1996⟩,⟨(R Z2809 u56 56),(R Z7633 u28 28),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4056,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,Z5258,Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R (R Z6847 u28 28) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4518,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1602,Z5655,Z1602,Z1602⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7103,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R (R (R Z4815 u8 8) u72 72) u87 87),Z1096,Z1096⟩,⟨Z1866,Z6156,Z1866,Z1866⟩,⟨Z2664,Z7483,Z2664,Z2664⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3881,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u120 Z1245 120),Z4955,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2046,(R Z6580 u94 94),Z2046,Z2046⟩,⟨(R u120 Z2874 120),(R Z7693 u28 28),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z599,Z4192,Z599,Z599⟩,⟨(R Z1465 u90 90),Z5302,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2242,Z6904,Z2242,Z2242⟩,Z3094⟩,⟨⟨Z957,Z4604,Z957,Z957⟩,⟨(R (R Z1647 u28 28) u64 64),Z5701,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z7223,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1112,(R (R Z4846 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1889,Z6332,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z3994 u8 8) u72 72) u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1316 26),Z5011,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u120 Z2083 120),Z6725,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2890 120),(R (R Z7747 u28 28) u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4258 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1513 u94 94),(R Z5422 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2274 107),Z6963,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z995,(R (R (R Z4737 u8 8) u72 72) u87 87),Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5744,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R Z7271 u64 64),Z2522,Z2522⟩,Z3432⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1144,(R (R Z4867 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1967,(R Z6416 u94 94),Z1967,Z1967⟩,⟨(R u126 Z2768 126),(R (R Z7596 u28 28) u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u26 Z479 26),(R (R Z4020 u8 8) u72 72),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1388,Z5221,Z1388,Z1388⟩,⟨Z2177,Z6795,Z2177,Z2177⟩,⟨(R u126 Z2984 126),(R Z7792 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4382 u87 87),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1578,(R Z5531 u87 87),Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R Z6999 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1025,(R (R Z4774 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1772,Z5808,Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z7420,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1030,(R (R Z4779 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1779,Z5856,Z1779,Z1779⟩,⟨Z2575,Z7429,Z2575,Z2575⟩⟩,⟨⟨Z176,Z3773,Z176,Z176⟩,⟨Z1150,(R (R Z4873 u8 8) u72 72),Z1150,Z1150⟩,⟨Z1976,Z6434,Z1976,Z1976⟩,⟨(R u120 Z2773 120),(R Z7601 u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4030 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1393,(R Z5229 u87 87),Z1393,Z1393⟩,⟨(R Z2202 u110 110),Z6814,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3005 43),Z7833,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z776,(R Z4410 u87 87),Z776,Z776⟩,⟨Z1583,(R Z5541 u87 87),Z1583,Z1583⟩,⟨(R u109 Z2326 109),(R Z7007 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1065,(R (R Z4801 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1847,Z6050,Z1847,Z1847⟩,⟨Z2626,(R Z7456 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1166,(R (R Z4902 u8 8) u72 72),Z1166,Z1166⟩,⟨Z2021,(R Z6490 u64 64),Z2021,Z2021⟩,⟨(R u120 Z2819 120),(R Z7648 u28 28),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4074,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1448,Z5267,Z1448,Z1448⟩,⟨(R u107 Z2230 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3052⟩,⟨⟨Z883,Z4536,Z883,Z883⟩,⟨Z1614,Z5664,Z1614,Z1614⟩,⟨(R Z2457 u16 16),Z7190,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,(R (R (R Z4820 u8 8) u72 72) u87 87),Z1101,Z1101⟩,⟨Z1877,Z6204,Z1877,Z1877⟩,⟨(R u120 Z2672 120),Z7501,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨Z1292,Z4994,Z1292,Z1292⟩,⟨Z2051,(R (R Z6597 u64 64) u94 94),Z2051,Z2051⟩,⟨(R u120 Z2879 120),(R Z7703 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z607,Z4208,Z607,Z607⟩,⟨Z1477,(R Z5339 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z6934,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3101⟩,⟨⟨Z971,Z4682,Z971,Z971⟩,⟨Z1656,Z5712,Z1656,Z1656⟩,⟨(R u113 Z2510 113),(R Z7238 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R (R Z4852 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u109 Z1925 109),Z6350,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),Z7574,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4006 u8 8) u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1327 26),Z5031,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2102,Z6758,Z2102,Z2102⟩,⟨(R u113 Z2928 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4296,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u26 Z1520 26),Z5458,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2300 45),Z6971,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 Z3185 126)⟩,⟨⟨Z1005,(R (R Z4743 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5760,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7402 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1034,(R (R (R Z4785 u8 8) u72 72) u87 87),Z1034,Z1034⟩,⟨Z1784,Z5972,Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7435 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3799,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1154,(R (R Z4878 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1985,(R Z6446 u64 64),Z1985,Z1985⟩,⟨(R u126 Z2777 126),Z7608,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4039 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1398,Z5247,Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z6823,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4484,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1587,(R Z5550 u87 87),Z1587,Z1587⟩,⟨(R u45 Z2331 45),Z7041,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3599,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z4805 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1853,(R Z6068 u94 94),Z1853,Z1853⟩,⟨(R Z2650 u56 56),(R (R Z7460 u64 64) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,Z4931,Z1203,Z1203⟩,⟨Z2028,(R Z6542 u28 28),Z2028,Z2028⟩,⟨(R Z2839 u87 87),(R Z7655 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4100,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1458,Z5276,Z1458,Z1458⟩,⟨(R u107 Z2235 107),(R Z6868 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z922,Z4562,Z922,Z922⟩,⟨Z1621,Z5679,Z1621,Z1621⟩,⟨(R u80 Z2479 80),Z7196,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z4838 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1882,Z6300,Z1882,Z1882⟩,⟨Z2681,Z7507,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z3976 u8 8) u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1302 u90 90),Z5001,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R (R Z2074 u8 8) u56 56),Z6612,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u120 Z2883 120),(R Z7711 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z615,Z4230,Z615,Z615⟩,⟨Z1490,Z5374,Z1490,Z1490⟩,⟨(R u43 Z2251 43),Z6940,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨(R Z985 u87 87),Z4700,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1660,Z5724,Z1660,Z1660⟩,⟨(R u113 Z2514 113),(R (R Z7248 u28 28) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R (R Z4858 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1943,Z6384,Z1943,Z1943⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7579 u94 94),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4011 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,Z5048,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6784 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,(R (R Z7781 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4322,Z724,Z724⟩,⟨(R (R Z1543 u14 14) u62 62),Z5493,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2308 45),Z6978,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z1018,(R (R Z4748 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1754,Z5769,Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z7412,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R (R Z4790 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u107 Z1818 107),(R Z5992 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R Z7443 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3813,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1158,(R (R Z4884 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z1993 u110 110),(R Z6460 u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2803,Z7628,Z2803,Z2803⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4047 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨(R u43 Z2222 43),(R (R Z6839 u28 28) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4504,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,(R Z5580 u87 87),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7086 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R (R Z4810 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1861,Z6112,Z1861,Z1861⟩,⟨(R u120 Z2659 120),Z7474,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3868,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4951,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2041,(R (R Z6568 u28 28) u64 64),Z2041,Z2041⟩,⟨(R u120 Z2871 120),Z7683,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4112,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1462 u90 90),Z5287,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2239 107),Z6872,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3089⟩,⟨⟨(R Z933 u90 90),Z4592,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1625,Z5695,Z1625,Z1625⟩,⟨(R u49 Z2490 49),Z7215,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,(R (R Z4842 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1886,(R Z6314 u94 94),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z7517,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z318,(R (R Z3986 u8 8) u72 72),Z318,Z318⟩,⟨(R u26 Z1313 26),Z5006,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u120 Z2078 120),Z6694,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2887 120),(R (R Z7737 u28 28) u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4244,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1507,Z5402,Z1507,Z1507⟩,⟨(R u107 Z2271 107),Z6960,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z990,(R (R Z4734 u8 8) u72 72),Z990,Z990⟩,⟨(R u80 Z1670 80),Z5738,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2518 113),(R Z7261 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3380⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z1140,(R (R Z4862 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1962,Z6406,Z1962,Z1962⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7588 u28 28) u94 94),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z459,(R (R Z4016 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1384 u28 28),Z5207,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2155,Z6789,Z2155,Z2155⟩,⟨(R u126 Z2973 126),(R Z7787 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4352,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,(R Z5521 u87 87),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R Z6983 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z1022,(R (R (R Z4770 u8 8) u72 72) u87 87),Z1022,Z1022⟩,⟨Z1769,Z5780,Z1769,Z1769⟩,⟨(R u113 Z2551 113),Z7417,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z4794 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u107 Z1830 107),(R Z6028 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),(R Z7451 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1162,(R (R Z4891 u8 8) u72 72),Z1162,Z1162⟩,⟨Z2006,Z6476,Z2006,Z2006⟩,⟨(R Z2810 u56 56),Z7635,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4062,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1444,Z5259,Z1444,Z1444⟩,⟨(R u107 Z2226 107),(R Z6849 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4524,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,Z5657,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7109 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1097,(R (R (R Z4816 u8 8) u72 72) u87 87),Z1097,Z1097⟩,⟨Z1870,Z6160,Z1870,Z1870⟩,⟨(R u120 Z2665 120),(R Z7485 u64 64),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z272 u14 14),Z3882,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1248 u72 72) u87 87),Z4960,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2047,(R Z6586 u94 94),Z2047,Z2047⟩,⟨(R u120 Z2875 120),(R Z7695 u28 28),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u80 Z602 80),Z4196,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1466,Z5304,Z1466,Z1466⟩,⟨(R u43 Z2243 43),Z6905,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3096⟩,⟨⟨Z958,Z4624,Z958,Z958⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5706,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7228 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3694,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1113,(R (R Z4848 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1890,Z6334,Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z7552,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,(R (R (R Z3995 u8 8) u72 72) u87 87),Z341,Z341⟩,⟨(R u26 Z1317 26),Z5013,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u120 Z2087 120),Z6736,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2891 120),(R (R Z7753 u28 28) u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4266,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1514 u94 94),(R Z5423 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2276 107),Z6964,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z996,(R (R Z4739 u8 8) u72 72),Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5746,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),Z7398,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3433⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3764,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1145 u94 94),(R (R Z4868 u8 8) u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1969,Z6418,Z1969,Z1969⟩,⟨(R u126 Z2769 126),(R Z7597 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4023 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1389,(R Z5223 u87 87),Z1389,Z1389⟩,⟨Z2178,Z6800,Z2178,Z2178⟩,⟨(R u126 Z2989 126),(R (R Z7793 u64 64) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4384 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1579,(R Z5532 u87 87),Z1579,Z1579⟩,⟨(R u109 Z2322 109),(R Z7001 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1026,(R (R Z4775 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1774,Z5827,Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R Z7422 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R (R Z4781 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1780,Z5861,Z1780,Z1780⟩,⟨(R u49 Z2576 49),Z7430,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z177,Z3793,Z177,Z177⟩,⟨Z1151,(R (R Z4875 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1979,Z6436,Z1979,Z1979⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z7602 u94 94),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z500,(R (R Z4031 u8 8) u72 72),Z500,Z500⟩,⟨Z1394,(R Z5230 u87 87),Z1394,Z1394⟩,⟨(R Z2203 u110 110),Z6818,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3007 43),Z7834,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4470,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1584,(R Z5542 u87 87),Z1584,Z1584⟩,⟨(R u109 Z2327 109),(R (R Z7008 u64 64) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3244⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z1067,(R (R Z4802 u8 8) u72 72),Z1067,Z1067⟩,⟨Z1849,Z6054,Z1849,Z1849⟩,⟨Z2628,(R Z7457 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z4922,Z1167,Z1167⟩,⟨Z2022,(R Z6492 u64 64),Z2022,Z2022⟩,⟨(R u120 Z2821 120),(R Z7650 u28 28),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z559,Z4078,Z559,Z559⟩,⟨Z1449,Z5268,Z1449,Z1449⟩,⟨(R u107 Z2232 107),Z6857,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u26 Z894 26),Z4542,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1617,Z5666,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),Z7191,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R (R (R Z4821 u8 8) u72 72) u87 87),Z1102,Z1102⟩,⟨Z1878,Z6218,Z1878,Z1878⟩,⟨(R u120 Z2673 120),(R Z7502 u28 28),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z3895 u8 8) u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1293,Z4996,Z1293,Z1293⟩,⟨Z2054,(R (R Z6598 u64 64) u94 94),Z2054,Z2054⟩,⟨(R u120 Z2880 120),(R (R Z7704 u64 64) u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u80 Z608 80),Z4210,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1487,Z5358,Z1487,Z1487⟩,⟨(R u43 Z2248 43),Z6935,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3102⟩,⟨⟨Z982,Z4684,Z982,Z982⟩,⟨(R u80 Z1657 80),Z5716,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2511 113),(R Z7239 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R (R Z4853 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u109 Z1930 109),Z6356,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z7576,Z2731,Z2731⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4007 u8 8) u72 72),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5042,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),(R Z7776 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z702 78),Z4312,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1521,Z5459,Z1521,Z1521⟩,⟨(R u45 Z2301 45),(R Z6972 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 Z3186 126)⟩,⟨⟨Z1008,(R (R Z4744 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1731,Z5762,Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z7405,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,(R (R Z4787 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u43 Z1789 43),Z5976,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z7436,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3800,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1155,(R (R Z4880 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1988,(R Z6448 u64 64),Z1988,Z1988⟩,⟨(R u126 Z2778 126),Z7619,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4040 u8 8) u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1399,Z5248,Z1399,Z1399⟩,⟨(R u43 Z2213 43),Z6824,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4494,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1588,(R Z5556 u87 87),Z1588,Z1588⟩,⟨(R u45 Z2334 45),Z7069,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1089 u87 87),(R (R Z4806 u8 8) u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1856,Z6088,Z1856,Z1856⟩,⟨(R Z2651 u56 56),Z7463,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1206,Z4932,Z1206,Z1206⟩,⟨Z2032,(R Z6552 u28 28),Z2032,Z2032⟩,⟨(R u120 Z2867 120),(R Z7656 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4102,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1459,Z5279,Z1459,Z1459⟩,⟨(R u107 Z2236 107),Z6869,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z930 u90 90),Z4570,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1622 u87 87),Z5681,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u80 Z2480 80),Z7200,(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R (R Z4839 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1883,Z6302,Z1883,Z1883⟩,⟨(R u49 Z2682 49),(R Z7512 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3982 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1304 u90 90),Z5002,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2075 u8 8) u56 56),Z6618,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u120 Z2884 120),Z7719,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z618,Z4232,Z618,Z618⟩,⟨Z1503,Z5375,Z1503,Z1503⟩,⟨(R u43 Z2252 43),Z6942,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3117 45)⟩,⟨⟨Z986,Z4706,Z986,Z986⟩,⟨(R u80 Z1661 80),Z5727,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2515 113),(R Z7255 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,(R (R Z4859 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1955,(R Z6400 u64 64),Z1955,Z1955⟩,⟨(R Z2757 u56 56),Z7580,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4012 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,Z5050,Z1374,Z1374⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6785,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2949,(R Z7782 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z735,Z4326,Z735,Z735⟩,⟨Z1572,Z5494,Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6980,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨Z1019,(R (R Z4750 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1755,Z5773,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z7413 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,(R (R Z4791 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u107 Z1819 107),Z6006,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R (R Z7444 u28 28) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3816,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1159,(R (R Z4886 u8 8) u72 72),Z1159,Z1159⟩,⟨(R Z1994 u110 110),Z6462,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2805,(R Z7629 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4048 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1410,Z5255,Z1410,Z1410⟩,⟨(R u43 Z2223 43),(R Z6842 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4514,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1592,(R Z5585 u87 87),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7097 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1094 u87 87),(R (R Z4812 u8 8) u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1862,Z6118,Z1862,Z1862⟩,⟨(R u120 Z2660 120),Z7475,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3875,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u120 Z1240 120),(R Z4952 u87 87),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2043,(R Z6572 u94 94),Z2043,Z2043⟩,⟨(R u120 Z2872 120),(R Z7684 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u80 Z592 80),Z4118,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1463 u90 90),Z5298,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2240 107),(R Z6873 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3091⟩,⟨⟨(R Z934 u90 90),Z4596,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1627,Z5697,Z1627,Z1627⟩,⟨(R u49 Z2491 49),(R Z7217 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,(R (R Z4843 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1887,(R Z6316 u94 94),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z7526 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z320,(R (R Z3990 u8 8) u72 72),Z320,Z320⟩,⟨(R u26 Z1314 26),Z5007,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2080,(R Z6698 u64 64),Z2080,Z2080⟩,⟨(R u120 Z2888 120),(R (R Z7739 u28 28) u94 94),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4250,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1509,Z5411,Z1509,Z1509⟩,⟨(R u107 Z2272 107),(R Z6961 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z992,(R (R Z4735 u8 8) u72 72),Z992,Z992⟩,⟨(R u80 Z1671 80),Z5740,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2519 113),(R Z7263 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3388⟩⟩,⟨⟨⟨Z150,Z3761,Z150,Z150⟩,⟨(R Z1142 u94 94),(R (R Z4863 u8 8) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1964,(R Z6410 u28 28),Z1964,Z1964⟩,⟨(R u120 Z2763 120),(R Z7593 u28 28),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4018 u8 8) u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1385 u28 28),(R Z5208 u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2175,(R Z6792 u64 64),Z2175,Z2175⟩,⟨(R u126 Z2978 126),(R (R Z7790 u64 64) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4374 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1576,(R Z5522 u87 87),Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R (R Z6992 u28 28) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨Z1023,(R (R Z4772 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1770,Z5782,Z1770,Z1770⟩,⟨(R u113 Z2552 113),Z7418,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R Z4796 u8 8) u72 72),Z1044,Z1044⟩,⟨Z1833,Z6032,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R Z7452 u28 28) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1163,(R (R Z4893 u8 8) u72 72),Z1163,Z1163⟩,⟨Z2017,Z6478,Z2017,Z2017⟩,⟨(R u120 Z2815 120),Z7638,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4064,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1445,Z5262,Z1445,Z1445⟩,⟨(R u107 Z2227 107),(R Z6850 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4530,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1608,Z5658,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7136 u28 28) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1098,(R (R (R Z4817 u8 8) u72 72) u87 87),Z1098,Z1098⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨(R u120 Z2666 120),(R Z7488 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3883,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1254,Z4961,Z1254,Z1254⟩,⟨Z2048,(R Z6588 u94 94),Z2048,Z2048⟩,⟨(R u120 Z2876 120),(R (R Z7696 u28 28) u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4198 u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1467,Z5306,Z1467,Z1467⟩,⟨(R u43 Z2244 43),(R Z6907 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3098⟩,⟨⟨Z959,Z4632,Z959,Z959⟩,⟨(R (R Z1649 u16 16) u64 64),Z5709,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7229 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R Z4849 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u45 Z1892 45),Z6336,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z7567,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,(R (R (R Z3996 u8 8) u72 72) u87 87),Z344,Z344⟩,⟨(R u26 Z1324 26),Z5016,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u120 Z2089 120),Z6742,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2892 120),(R (R Z7765 u28 28) u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4270,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1515 u94 94),(R Z5425 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2277 107),Z6967,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z999,(R (R Z4740 u8 8) u72 72),Z999,Z999⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5751,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),Z7399,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3765,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1146 u94 94),(R (R Z4869 u8 8) u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1970,Z6422,Z1970,Z1970⟩,⟨Z2770,(R Z7598 u94 94),Z2770,Z2770⟩⟩,⟨⟨Z489,(R (R Z4024 u8 8) u72 72),Z489,Z489⟩,⟨Z1390,(R Z5224 u87 87),Z1390,Z1390⟩,⟨Z2179,Z6801,Z2179,Z2179⟩,⟨(R Z2996 u90 90),(R (R Z7795 u64 64) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4388 u87 87),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1580,(R Z5533 u87 87),Z1580,Z1580⟩,⟨(R u109 Z2323 109),(R Z7002 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1027,(R (R Z4776 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1775,Z5829,Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z7423,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31944 ok31944)
