import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s10863 : Store4 := (node (node (node (node (node (lf 90119) (lf 8560262142083443769480) (lf 3195179) (lf 90119)) (node (lf 6715326495144419672198) (lf 974937) (lf 112163273834572) (lf 6715326495144419672198)) (node (lf 31338833174565) (lf 12986944728738600517712) (lf 1080976072298594380) (lf 31338833174565)) (node (lf 106115288719513) (lf 16443662515) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 2617368583) (lf 1062970472298815684) (lf 3359067) (lf 2617368583)) (node (lf 1532059) (lf 5973385241) (lf 116559776448596) (lf 1532059)) (node (lf 1417385) (lf 8929278100447367282850) (lf 8707800026287440527368) (lf 1417385)) (node (lf 106115691405471) (lf 16577781943) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 87420906365063) (lf 62127843418185) (lf 3391869) (lf 87420906365063)) (node (lf 8191210140627843072142) (lf 761883) (lf 105564660236312) (lf 8191210140627843072142)) (node (lf 1089971177395601554) (lf 1908841) (lf 140749435043890) (lf 1089971177395601554)) (node (lf 1614019) (lf 16846250171) (lf 1614019) (lf 1614019))) (node (node (lf 14295408787) (lf 8855378520966094717072) (lf 123158389719136) (lf 14295408787)) (node (lf 1351843) (lf 761933) (lf 105565331488822) (lf 1351843)) (node (lf 7852040213) (lf 1080994218401956012) (lf 7852040213) (lf 7852040213)) (node (lf 5302198343) (lf 17248821441) (lf 5302198343) (lf 5302198343)))) (node (node (node (lf 1597575) (lf 15772262603) (lf 3178821) (lf 1597575)) (node (lf 10330573028832560988180) (lf 581655) (lf 94568201715736) (lf 10330573028832560988180)) (node (lf 12416524453) (lf 1585320401457315920) (lf 1004417075240370184) (lf 12416524453)) (node (lf 12953526441) (lf 958549) (lf 12953526441) (lf 12953526441))) (node (node (lf 40134926082057) (lf 100949364644900102929465358) (lf 3473761) (lf 40134926082057)) (node (lf 120957017735316) (lf 15101272277) (lf 105565331259446) (lf 120957017735316)) (node (lf 1581225) (lf 7852564517) (lf 738678309751390228) (lf 1581225)) (node (lf 17114341567) (lf 17248886969) (lf 17114341567) (lf 17114341567))) (node (node (lf 13892722831) (lf 123709085573325) (lf 3383707) (lf 13892722831)) (node (lf 12953329823) (lf 1007643) (lf 1008900884732313624) (lf 12953329823)) (node (lf 417829) (lf 16175145129) (lf 1098979474886524984) (lf 417829)) (node (lf 46734412161093) (lf 14093884496544902398014) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 954846693886673028) (lf 1728707) (lf 900827138461597726) (lf 954846693886673028)) (node (lf 10773348921001831055364) (lf 14832804045) (lf 1144014372453990454) (lf 10773348921001831055364)) (node (lf 105015777091763) (lf 69826572574799) (lf 105015777091763) (lf 105015777091763)) (node (lf 15503843527) (lf 3547567) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 2483134469) (lf 59928551661581) (lf 3375437) (lf 2483134469)) (node (lf 7969714099905612644488) (lf 1777815) (lf 94569275457576) (lf 7969714099905612644488)) (node (lf 12550774955) (lf 9445746397716005191840) (lf 7674584199774221926408) (lf 12550774955)) (node (lf 138001260109995) (lf 8523800631) (lf 138001260109995) (lf 138001260109995))) (node (node (lf 7379454317793767399558) (lf 8781650092566125265038) (lf 3178861) (lf 7379454317793767399558)) (node (lf 14765260948) (lf 15101272265) (lf 112163072114764) (lf 14765260948)) (node (lf 1974465) (lf 15638241477) (lf 801730904363253796) (lf 1974465)) (node (lf 12819325087) (lf 1108019664322756792) (lf 12819325087) (lf 12819325087))) (node (node (lf 13892706439) (lf 123709085573265) (lf 3506559) (lf 13892706439)) (node (lf 12953329817) (lf 1663131) (lf 105564660285470) (lf 12953329817)) (node (lf 466981) (lf 15906726059) (lf 1153022670682914852) (lf 466981)) (node (lf 117111747322053) (lf 9445881518900173848766) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 3691241495) (lf 102762089264516544363790356) (lf 12483657891) (lf 3691241495)) (node (lf 1026913085091496068) (lf 778319) (lf 109964049088584) (lf 1026913085091496068)) (node (lf 7010591510958326464662) (lf 17114718415) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 99135754527527676485861384) (lf 3522841) (lf 99135754527527676485861384) (lf 99135754527527676485861384)))) (node (node (node (lf 11074183301) (lf 990906280989769924) (lf 3391829) (lf 11074183301)) (node (lf 1269787) (lf 2023575) (lf 12886311056) (lf 1269787)) (node (lf 15906218155) (lf 1990885) (lf 7674674271766769500168) (lf 15906218155)) (node (lf 1126004372998013082) (lf 17114783987) (lf 1126004372998013082) (lf 1126004372998013082))) (node (node (lf 1207006482449645572) (lf 62127843434573) (lf 3506545) (lf 1207006482449645572)) (node (lf 10551960982613777367054) (lf 14564270233) (lf 131954281414768) (lf 10551960982613777367054)) (node (lf 102816619585683) (lf 7047274535) (lf 140748495519780) (lf 102816619585683)) (node (lf 17114325151) (lf 17114816755) (lf 17114325151) (lf 17114325151))) (node (node (lf 12013707411) (lf 132506252353741) (lf 12886237328) (lf 12013707411)) (node (lf 15101075617) (lf 6510321741) (lf 1080958479173025822) (lf 15101075617)) (node (lf 7852204069) (lf 7584194637) (lf 1153051259730493502) (lf 7852204069)) (node (lf 125908377247941) (lf 17249067201) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 12282159251) (lf 9003002018649834406084) (lf 13087801530) (lf 12282159251)) (node (lf 12282306727) (lf 1827023) (lf 123158188621920) (lf 12282306727)) (node (lf 1515577) (lf 1657386792662171728) (lf 1515577) (lf 1515577)) (node (lf 128107668906181) (lf 3178789) (lf 128107668906181) (lf 128107668906181))))) (node (node (node (node (lf 1106053) (lf 8560262142083443753096) (lf 3424567) (lf 1106053)) (node (lf 31337759285257) (lf 729111) (lf 113262785462350) (lf 31337759285257)) (node (lf 57727112241189) (lf 12986944728738600517712) (lf 1008922876307046484) (lf 57727112241189)) (node (lf 12953526455) (lf 16577880243) (lf 12953526455) (lf 12953526455))) (node (node (lf 11208417415) (lf 1695823) (lf 3375457) (lf 11208417415)) (node (lf 10671579275) (lf 6510288969) (lf 123156846215264) (lf 10671579275)) (node (lf 1581229) (lf 1876069) (lf 8781587002582412951560) (lf 1581229)) (node (lf 140200686117051) (lf 17248985321) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 9731956871) (lf 62128917192781) (lf 3416479) (lf 9731956871)) (node (lf 8191210140077751713934) (lf 680011) (lf 900814493675225112) (lf 8191210140077751713934)) (node (lf 1089973376418857106) (lf 62129453998121) (lf 855785095008075832) (lf 1089973376418857106)) (node (lf 1630403) (lf 958573) (lf 1630403) (lf 1630403))) (node (node (lf 10268876933) (lf 8855446076609906966672) (lf 131954482741360) (lf 10268876933)) (node (lf 1368227) (lf 15101305045) (lf 918834391085056054) (lf 1368227)) (node (lf 1499191) (lf 1067481769849749676) (lf 1499191) (lf 1499191)) (node (lf 13893181639) (lf 1157564758318907584) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 1597587) (lf 13758980235) (lf 3375433) (lf 1597587)) (node (lf 10330573028832560988168) (lf 974871) (lf 105563317993496) (lf 10330573028832560988168)) (node (lf 163830118498314) (lf 141302345375905) (lf 936823494652559368) (lf 163830118498314)) (node (lf 12953526425) (lf 16443662549) (lf 12953526425) (lf 12953526425))) (node (node (lf 110510650499207) (lf 100949364644900102929432590) (lf 3490145) (lf 110510650499207)) (node (lf 120957017735316) (lf 14564368585) (lf 1080963975791640630) (lf 120957017735316)) (node (lf 1384593) (lf 6778560549) (lf 801728704534691860) (lf 1384593)) (node (lf 12819325111) (lf 15638143161) (lf 12819325111) (lf 12819325111))) (node (node (lf 10671480971) (lf 123709085573321) (lf 3408255) (lf 10671480971)) (node (lf 15100813471) (lf 104576584825608356753915930) (lf 1080958478770372632) (lf 15100813471)) (node (lf 417813) (lf 15638012073) (lf 140749837697080) (lf 417813)) (node (lf 97926681079912863791333380) (lf 14093884496544365527102) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 1237015) (lf 1990867) (lf 918841536971112478) (lf 1237015)) (node (lf 774711505958748292) (lf 1810645) (lf 12886425772) (lf 774711505958748292)) (node (lf 101717107957927) (lf 17114734831) (lf 101717107957927) (lf 101717107957927)) (node (lf 13893165191) (lf 3178765) (lf 13893165191) (lf 13893165191)))) (node (node (node (lf 4630618117) (lf 100344827939109294114947140) (lf 3391821) (lf 4630618117)) (node (lf 7969822190145161576596) (lf 1827015) (lf 105564391735336) (lf 7969822190145161576596)) (node (lf 12550758539) (lf 843877) (lf 7674593206973476683784) (lf 12550758539)) (node (lf 855786745484361882) (lf 2089207) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 7379454317793767399556) (lf 8781650092016033906830) (lf 3375473) (lf 7379454317793767399556)) (node (lf 1302559) (lf 1843417) (lf 113262583742542) (lf 1302559)) (node (lf 1974417) (lf 15906676933) (lf 828752502127525924) (lf 1974417)) (node (lf 17114325179) (lf 1153056760108089528) (lf 17114325179) (lf 17114325179))) (node (node (lf 13892837519) (lf 123709085556937) (lf 3539327) (lf 13892837519)) (node (lf 15100813465) (lf 2056347) (lf 900814494077878302) (lf 15100813465)) (node (lf 466965) (lf 16846282987) (lf 1153022670817132582) (lf 466965)) (node (lf 112713432342661) (lf 9408965512754617893054) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 10671562903) (lf 102762974726248130400632852) (lf 12886311075) (lf 10671562903)) (node (lf 1026915284114751620) (lf 1040479) (lf 112163072344140) (lf 1026915284114751620)) (node (lf 9076653869361651925158) (lf 9372026984762366017742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128106595147973) (lf 3359007) (lf 128106595147973) (lf 128106595147973)))) (node (node (node (lf 13221666949) (lf 1062963875027697860) (lf 3490133) (lf 13221666949)) (node (lf 1302683) (lf 9076798002143725928598) (lf 109962706681928) (lf 1302683)) (node (lf 15906218149) (lf 1876163) (lf 7674701293364533772296) (lf 15906218149)) (node (lf 1564735) (lf 16577880247) (lf 1564735) (lf 1564735))) (node (node (lf 1171471) (lf 62127843434569) (lf 3449251) (lf 1171471)) (node (lf 8191075032088930599054) (lf 1777817) (lf 139650862809214) (lf 8191075032088930599054)) (node (lf 133603213631667) (lf 7449927719) (lf 828760198708920370) (lf 133603213631667)) (node (lf 17248559289) (lf 17114816747) (lf 17248559289) (lf 17248559289))) (node (node (lf 1220629) (lf 123709085556881) (lf 13087801488) (lf 1220629)) (node (lf 8265006124671624741008) (lf 794717) (lf 1144008873956327454) (lf 8265006124671624741008)) (node (lf 303125) (lf 13429734148749317144652) (lf 8707800059272789360708) (lf 303125)) (node (lf 117111747289221) (lf 141304358904001) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 10671546503) (lf 8117540287063797563540) (lf 112163273785420) (lf 10671546503)) (node (lf 12282290311) (lf 2089183) (lf 131954281644144) (lf 12282290311)) (node (lf 3825655833) (lf 1657386792527921232) (lf 3825655833) (lf 3825655833)) (node (lf 8560262142083443769540) (lf 3162407) (lf 8560262142083443769540) (lf 8560262142083443769540))))) (node (node (node (node (lf 1204357) (lf 5302231115) (lf 3506487) (lf 1204357)) (node (lf 10330428896601853558792) (lf 680007) (lf 123158390112352) (lf 10330428896601853558792)) (node (lf 57728185999397) (lf 1585320401457348696) (lf 1080969475899916342) (lf 57728185999397)) (node (lf 12416639145) (lf 9224480056519836713138) (lf 12416639145) (lf 12416639145))) (node (node (lf 13356032135) (lf 43435743043599) (lf 3408225) (lf 13356032135)) (node (lf 12550660251) (lf 6510288921) (lf 131952939237488) (lf 12550660251)) (node (lf 1417361) (lf 7047258149) (lf 9002947931467330224136) (lf 1417361)) (node (lf 140200686117047) (lf 17248985273) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 10671497359) (lf 62128917192777) (lf 3506557) (lf 10671497359)) (node (lf 10805829785) (lf 679963) (lf 918828892184739864) (lf 10805829785)) (node (lf 466995) (lf 15638257833) (lf 936849888300892216) (lf 466995)) (node (lf 1663171) (lf 1711434936395595868) (lf 1663171) (lf 1663171))) (node (node (lf 14295441557) (lf 696403) (lf 139651064135806) (lf 14295441557)) (node (lf 1400995) (lf 15101305037) (lf 1008906383632629814) (lf 1400995)) (node (lf 34638441930791) (lf 1080994217999302828) (lf 34638441930791) (lf 34638441930791)) (node (lf 15503794375) (lf 3187075) (lf 15503794375) (lf 15503794375)))) (node (node (node (lf 7158066364012550996100) (lf 13893197963) (lf 3424585) (lf 7158066364012550996100)) (node (lf 10330573028832560971784) (lf 103367511432038938879508502) (lf 94568604368926) (lf 10330573028832560971784)) (node (lf 163834346430498) (lf 9445746397716005191888) (lf 7674485120582419595272) (lf 163834346430498)) (node (lf 864792845495894168) (lf 16443547861) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 110511187435657) (lf 8781650092566125297862) (lf 3514795) (lf 110511187435657)) (node (lf 14765260954) (lf 1777877) (lf 12886425744) (lf 14765260954)) (node (lf 1974441) (lf 15906709733) (lf 828750302298963988) (lf 1974441)) (node (lf 105015911309471) (lf 1153056760913527000) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 13892706443) (lf 114912858284177) (lf 3441023) (lf 13892706443)) (node (lf 106113677910161) (lf 1810635) (lf 1144008873553674264) (lf 106113677910161)) (node (lf 958515) (lf 8855486620552901755048) (lf 1062963872007028816) (lf 958515)) (node (lf 97926681115941660810297348) (lf 9445881521099733975230) (lf 97926681115941660810297348) (lf 97926681115941660810297348))) (node (node (lf 2080579607) (lf 1744981) (lf 1080971123556745246) (lf 2080579607)) (node (lf 1026915284316102818) (lf 1810637) (lf 131953878990960) (lf 1026915284316102818)) (node (lf 101717107957911) (lf 140203773485263) (lf 101717107957911) (lf 101717107957911)) (node (lf 1646665) (lf 3408153) (lf 1646665) (lf 1646665)))) (node (node (node (lf 4630814725) (lf 130305886871749) (lf 3359055) (lf 4630814725)) (node (lf 7969822186296669536392) (lf 2023623) (lf 100067102031926) (lf 7969822186296669536392)) (node (lf 15772115115) (lf 876647) (lf 7674611221371986198536) (lf 15772115115)) (node (lf 1126004372998078634) (lf 2023655) (lf 1126004372998078634) (lf 1126004372998078634))) (node (node (lf 2885787659) (lf 1712209) (lf 3457393) (lf 2885787659)) (node (lf 34636696870927) (lf 15101272217) (lf 116561118625876) (lf 34636696870927)) (node (lf 16174653609) (lf 16443547813) (lf 855774099891798052) (lf 16174653609)) (node (lf 12819292319) (lf 2056315) (lf 12819292319) (lf 12819292319))) (node (node (lf 14027071633) (lf 132505178579145) (lf 13087637648) (lf 14027071633)) (node (lf 12953329809) (lf 9224371956932425629850) (lf 927836091842150430) (lf 12953329809)) (node (lf 958521) (lf 16040943819) (lf 1153049060304551992) (lf 958521)) (node (lf 125908377215173) (lf 17249067249) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 12282175639) (lf 119311307415701) (lf 13087801516) (lf 12282175639)) (node (lf 10847144912192706764834) (lf 778271) (lf 113262583971918) (lf 10847144912192706764834)) (node (lf 9076653869361651925142) (lf 1974385) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 110514274869385) (lf 3490079) (lf 110514274869385) (lf 110514274869385)))) (node (node (node (lf 13221798021) (lf 1062970472298815690) (lf 3424599) (lf 13221798021)) (node (lf 1269907) (lf 6510288981) (lf 112161729937484) (lf 1269907)) (node (lf 1400975) (lf 1892547) (lf 7674728314962298044424) (lf 1400975)) (node (lf 69823216672799) (lf 17114783975) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 87420906365067) (lf 62128917192783) (lf 3187075) (lf 87420906365067)) (node (lf 8191210140627843104918) (lf 761931) (lf 819749700382408728) (lf 8191210140627843104918)) (node (lf 837769598262853778) (lf 16040927463) (lf 855781796473192498) (lf 837769598262853778)) (node (lf 17248559265) (lf 17114816699) (lf 17248559265) (lf 17248559265))) (node (node (lf 5704458261) (lf 123709085524113) (lf 109964250185800) (lf 5704458261)) (node (lf 303139) (lf 6241820749) (lf 105564660367400) (lf 303139)) (node (lf 958501) (lf 1080994218402152652) (lf 1153051260938453072) (lf 958501)) (node (lf 8412670170696942895236) (lf 17248952545) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 12282224791) (lf 9003002018649834406036) (lf 131954483085424) (lf 12282224791)) (node (lf 8486322021408760414342) (lf 1826975) (lf 139650863038590) (lf 8486322021408760414342)) (node (lf 31339772715033) (lf 16175177961) (lf 31339772715033) (lf 31339772715033)) (node (lf 8560226109437932765320) (lf 3211559) (lf 8560226109437932765320) (lf 8560226109437932765320))))) (node (node (node (node (lf 1204359) (lf 13893214411) (lf 3547567) (lf 1204359)) (node (lf 10330573011789929414664) (lf 974919) (lf 131954483134576) (lf 10330573011789929414664)) (node (lf 57728185999369) (lf 1585320401457348688) (lf 950373879711924232) (lf 57728185999369)) (node (lf 12416639129) (lf 2007157) (lf 12416639129) (lf 12416639129))) (node (node (lf 1122313) (lf 100949364644900102929465414) (lf 3440993) (lf 1122313)) (node (lf 10738679956) (lf 5973286937) (lf 139649520631934) (lf 10738679956)) (node (lf 1974445) (lf 7852630117) (lf 1153035862943596552) (lf 1974445)) (node (lf 12953575583) (lf 16443580601) (lf 12953575583) (lf 12953575583))) (node (node (lf 113810124972175) (lf 114912858317001) (lf 3359103) (lf 113810124972175)) (node (lf 10805829777) (lf 1007691) (lf 954857689203769368) (lf 10805829777)) (node (lf 3825623077) (lf 16175145161) (lf 1062950677867495480) (lf 3825623077)) (node (lf 1613893) (lf 14093884496544902529118) (lf 1613893) (lf 1613893))) (node (node (lf 14295408773) (lf 1745107) (lf 107214867251230) (lf 14295408773)) (node (lf 1466531) (lf 1843421) (lf 1080963977670688822) (lf 1466531)) (node (lf 93696104730989123407855638) (lf 1957999) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13490512007) (lf 3219847) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 1089541) (lf 15772246155) (lf 3539273) (lf 1089541)) (node (lf 6789122479188201341064) (lf 1777863) (lf 105563720646686) (lf 6789122479188201341064)) (node (lf 1342130965958639626) (lf 8302034753247350751392) (lf 7674512142180183867400) (lf 1342130965958639626)) (node (lf 102816351084699) (lf 134706416615636) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7379454313395251101828) (lf 8191291231262545068174) (lf 3539297) (lf 7379454313395251101828)) (node (lf 14765211796) (lf 14564368537) (lf 109964048859208) (lf 14765211796)) (node (lf 1581201) (lf 16443580645) (lf 1098966279941685268) (lf 1581201)) (node (lf 140200551866551) (lf 1153056760913395896) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10671480967) (lf 132506252353743) (lf 3473791) (lf 10671480967)) (node (lf 10805780625) (lf 1810587) (lf 102266125402142) (lf 10805780625)) (node (lf 7852154917) (lf 7315742763) (lf 140753327358060) (lf 7852154917)) (node (lf 97926681115943859833552900) (lf 9445881521099197104318) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 3691192343) (lf 102762974726248130400632900) (lf 1144021518340046878) (lf 3691192343)) (node (lf 8412490009117514285188) (lf 794719) (lf 139650460385406) (lf 8412490009117514285188)) (node (lf 135802102669491) (lf 17114718443) (lf 135802102669491) (lf 135802102669491)) (node (lf 99135754527527676485877768) (lf 3424537) (lf 99135754527527676485877768) (lf 99135754527527676485877768)))) (node (node (node (lf 11074084997) (lf 130306960629957) (lf 3457359) (lf 11074084997)) (node (lf 7969822190145161560200) (lf 1630359) (lf 12483657872) (lf 7969822190145161560200)) (node (lf 11611234469) (lf 1925349) (lf 7674647250169005228040) (lf 11611234469)) (node (lf 1126004372998078618) (lf 2023607) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 909820593553129611) (lf 53331750412365) (lf 3482023) (lf 909820593553129611)) (node (lf 10551960982613777399830) (lf 1777865) (lf 123158188392544) (lf 10551960982613777399830)) (node (lf 16174817425) (lf 15369543845) (lf 1098968479770247204) (lf 16174817425)) (node (lf 140200551833759) (lf 1040507) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 936836693155233928) (lf 114912724066449) (lf 13087752336) (lf 936836693155233928)) (node (lf 15100813457) (lf 6510321749) (lf 1008900885134966814) (lf 15100813457)) (node (lf 3825508373) (lf 1941613) (lf 1153051259327840312) (lf 3825508373)) (node (lf 117111478853765) (lf 17249067233) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 10671546515) (lf 134704470204565) (lf 113262785298510) (lf 10671546515)) (node (lf 10847144912192639614982) (lf 1843423) (lf 116561118855252) (lf 10847144912192639614982)) (node (lf 9076653869361651826838) (lf 13577312605488510992464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912455598217) (lf 3522847) (lf 114912455598217) (lf 114912455598217)))) (node (node (node (lf 1105927) (lf 1062970472097464516) (lf 3490135) (lf 1105927)) (node (lf 1269899) (lf 5973385289) (lf 113261241565262) (lf 1269899)) (node (lf 1958059) (lf 1925315) (lf 8560226073697495678984) (lf 1958059)) (node (lf 12953575611) (lf 17114783927) (lf 12953575611) (lf 12953575611))) (node (node (lf 9731956875) (lf 53331750395977) (lf 3375485) (lf 9731956875)) (node (lf 8191210140627843104910) (lf 1007709) (lf 102266125352984) (lf 8191210140627843104910)) (node (lf 1089973376620322978) (lf 15638257831) (lf 1098976176351641650) (lf 1089973376620322978)) (node (lf 565315) (lf 16846315707) (lf 565315) (lf 565315))) (node (node (lf 10268876947) (lf 132505178546321) (lf 112163273441356) (lf 10268876947)) (node (lf 352291) (lf 761941) (lf 102266796605494) (lf 352291)) (node (lf 958485) (lf 1080994218402152620) (lf 1153055660864077932) (lf 958485)) (node (lf 1630279) (lf 17248952513) (lf 1630279) (lf 1630279))) (node (node (lf 12282159239) (lf 729159) (lf 139651064479870) (lf 12282159239)) (node (lf 1384489) (lf 1843297) (lf 1080973873275338824) (lf 1384489)) (node (lf 3825541145) (lf 9445818464107210014928) (lf 3825541145) (lf 3825541145)) (node (lf 8560262138234951729288) (lf 3162411) (lf 8560262138234951729288) (lf 8560262138234951729288))))))
set_option maxRecDepth 524288 in
private def p10863 : Prog := (q (q (ReplayFast.packedGroup 6 0x11120b6c2f702d90c06177830485a710ec20642cd82b20212141c397030e0eca023c04709e909e6046840a84bb0994138425b83c207ba12cc243048a08f427984f10ada13d2080c2f502010886036808884370bd40ce8564842f10b420d408d88921052042c08d050602120a0c267028108561338012832b10dc21a417385e60652087c2ef05b60edc08740b787e6111c05b82c9079105c60b8829902e506560ca80b68423019403a82af0125041617e8104841f0dbc1cc839d064107ce164810a83db10ec213830483bb052429941cf889e073621b8416812f0bd40ce8096821f0f2408783048397011405f418f85ee032c0c741bf89ba04bc24841bb85da02b20d6c2a3048a0c020d1c2d7071203b20c8c5750159063e03e81b50acd05d6025800c82df0edc085416d85ca09641864097876e025c2b24101820201b421780b702d7101c1fb4169835605d20b2c2e504b60c3a0b0c43b08050566213815788760fba04bc0970215053e1dd83b9064103a61c480e88283074413c413f80fa00ca09cc26704f104b6216842a823f035c188411d80b204f2019c0c70acd00c60188003006502ee05080ae814701741394035857600d2020c07b008100f6051803d0175037e150826501bd046e15b8347076503d617b82b301e904661db85690216043e211810d8892111a085c2f3072206741e44105835a01f42b540f581b203d2080c2a50609017e031805f001903de221844081d30a8413282d700ba03a207ac2e707c20c42076c265053a03a613985730ad1037e13980890832110c1f640dd877a0e4c17d83d903460f32034c56f088100d603a80928047099c1c683530641008621683f4803f083c16a401b855a0eba00ac2ab05d609ea009c2e903a209ea007c20d05a500060008517001e052428840018002146400781510a210046073811a800300d4007825d01be05ac289816902c6003c28880dd0036004408c85150a16000421e80128023142428380230036005428e801f0a2a037c0b5851302c6003c28880dd000210f41fc8010803f0ccc0c7819106a2043c1b1401581be05ac2898163001e144406e8015003e145407483f9087a00061fd83ff0001007e06f816b0a26058c0078511002a037408f811d0a46143419d802101ee0fec21e83f900d1006e06f816b0a26008c09c816f02da058c073800f0a220374290801107f210f41fd83ff0002142c28a801f0036147401c821109e5006e0b181c101da044c00d40ed801e144413b821a803f003c28880dd01be058c00883f9087a0ffc0b5851307f6000428a81110045006e007851101ba006c006801f01ea03dc19883390a3d00460078511002203a2034c06902ba085428f40df81be039c007851102ba04b40a040e981da01a60078511064a037407481cf00d1037e007805904b901a60818512806b06ec2934023801e144406e803502c605ac289802301be147c1928339020603a403483f881eb003c28880dd0a0e14240ee81f30a3e0ce408180f4800304340858315000203da07fc1e7001900d6073800f0a2204fc09e838100b214940b0850e8047003c28880118022142a009c035001e144406e810b0026144c20083e707fa0fe400785110022008c28d40ed8a3e037e1d485268047003c28880dd0046149406f856106260c9407a851f02ca06fa06fc00f0a22040408180ed0a310096155829a8047003c0ae8510802710241fc800f0a220044283850901c6041428f833f029e145c10b856101fe055c28e80130a42037c292815902c21464287816b01fa158c011802507060eac14d40df8a3a03fc1c0837d01bd06fe1d3851881bf0cb40df834d03da0734136838e802706fc007851107f200442b080ff0812037c108801306ea072c29281ed065e0d320abc00f0a22055c10dc15d0a49055e198800f02ae144210bc00f0a220c8c194832b0a4a14740abc381071e0e9c13b851902ae143a0a7c1050a3e003c2888147029e146410ac3a70a4904161fc800f0a2200441928561020a14640e7c0e3001e144412e814902ba145c292816b0702158a096c3810a49043e10b821505a903c604583e907e1038607080f081bf0d3c06f80350422043a08dc0590211043e1ad810f086103b61d3851e80270c9c0df801304220e240e7400f81c2003c07640f381c203ca08bc12d02621372034c3e507f603d201cc221059a086a003c00703ce01a415c8200801f142c08d8521022e145400780e1024203c419a83c30a49003e01a834f01be003c00e851d042200e41f5810f87ca0ffc08741098702050a075c0e101d503be070801d066e03ba076c3610a1e054c28c810901da0cd40af852486c3006407580f302120cd428c81550a490c5e1b0831706c915e622483f284bb14440ad850e84630bdc158825d061d010602082308aef0bdc15983dd06210a3e17b8249040e08ba118c09b017507e617c823083e707e40f9829a84070f041df832083fb080c14781fc86ab038419b80f286a70d541a982d48aeb027404f800c8ae710942b8c443083115be22184248adb0be40f18207048e08ba118c1e304610b4e0f182f7049608ba148c2f704a60b9418641958792025e1fa842d08a1023e04b8291011d064e0ca82d3032515ae05280bc8ad30bbc14e82d70609159e04d80bc8acb01c405b456380b205022b0c0dd01d1) (q (ReplayFast.packedGroup 6 0xb5c14e803309e608fc0e480c5084a15c409f403384ae00ca09fc38903a503be09d80ee80470e440d64003802613e40118003005a1262048c1cd0851018e11b812a800713dc16b829d04ae000c03182330ae210940488235018902462798013057213dc16b829d068e08040f184f5046e0312031c06304be1262031c0130572024414b813e8007095c009847308ea09541768033068e018c001819084af004c0678498827f0d1c100403385da02c2011c4f709f2126401184fb002600b406782b905ae0a742398475018a109409f8571046600cc048808f09e60c5c14b8359066e0e9c1d483890abd08ce02d82328067095c1768032842f085c1e2411d85e601bc1c8811d08a205f2132c143039e05f212cc4250ae2094616f805d04650756155838d03aa04e2119c38903d908c61db817c845f0b1c0be421b8af204340f9c1f3043508b6052802a84570674115810a8027004c24c420b84160862104c20905a9001e03f80068457114401080b884530284275422785660f74060421d8ae6074a0fec571084a0c020fbc25d0ae2109406241ad876e06b20fac2e70185076600e8354825708140a140138256004a03cc1d90271001e03c800c8007000c00340ed85ae03b20f7c2ef061107b6132827283a7099413741cb85de0c1a0d6c2f3079102e617a80b8831b0bcc1e5417d85e60f1a0b2c2f10455050e178822682830bc4114411d885a047208fc43b023d04fe2218412827b112421082ca823f1074146411d883e0a32084c2ef03590316177830280e70aac17481408087026c06280730085041e15d8282806b061c01a410381ce047200ac267002903f6073810881df09ac1c240c385ee0c3a060c2f7061902fe133827a817b0be411740b785f208b2054c2f90465028e17d83d281170bec1e7408581ce050a041c0e7027901ae073856280bf0bf4060405785fa159a021c2fd0179010617e80be807f0bec1e6403d85f60f4201cc2b1052100ce01680cf00ae00fc021805f00820b442ba81d30431008e12c84fa8027004c17382f70566008c1ee811f0931008e26081bf09f6126415982e705ee035c08f831105e60bdc187823502ca08c412884f309e213d41538029068609e2009c0230982004c24c402b85fa030a009c4f9054a0bbc0df801309e200a401584fb02fe00cc01c83ef0876109c16d830480670a9417783d509fa0b6c01981ec8073152c04580c700da1342019c2a500d60a2c036810f09a2066c17e8032805700a415282ef048a0d0c1848427087610341f781ef051205fc0454013837e11cc15b8013068e097c01c83b3052a0e5c1ca820103f6138401580ef02fa03f42a885550206154a01cc25f068e13e415282ef037e0f5427e82db060a109c21d83ef007213dc175817f007a011e05d84ea807313e40df817f04ca0a9417782db060a1094221842308920edc15b803909a2026c063808509c20e5c14c80a28073099415282ef060a109422184190846112415b806d01060cb42708027072e07f41d881c7070e09ba009c2b709f206fc01c804709ee05fc13384fb054a0bbc16d8305084e10ec1f7803d002613cc18b83590aad011e15281bf0ad2109c21d83ef02fe01741928313011100e627d84f9037e00e427b817f07c602a415282ef05b60c142128427088610ec20983ef05b60bac13382b7054a022c01e802704fa005400983a3067100e60df803909a213e427d8047018e0f8c09f84e102fa151412b84f3062e0d642a340838722067405b403989f613e41f182fb007208d411e824309ea13cc0f1820705da0874116821906660db41af403980da06fc01c817f065900e62b4842708760fbc27d82a5031a00e40df8569085610b421c84fb04ae13cc1ac8325020e0dea01cc1bf0ad210ac2168439084a110c20c82d704ca0a941928083020e09c41bd81c706ae0d6401c84f2831b06fc03684e102fa017404440a980da01bc268813f09c1021622382fd07220f240cd81ca80830bb4054402389f20b6c0bc84c1054a0bbc0df8305084e10ec1f7818d072e0c9427b82eb004613c401480850116016c03684d10136126406380a8804713e426082a505b60bbc182842708760fbc212844308260ca4020849905d6099c0bc82a5007a09f40098015074a13cc0e381d70046009c0fa808b00d601b4191829a80470e2c12f834705d611cc23a833b040213d414981e703ca081411b85750046084c1ab837e808313e424c84fb05d6099c15282db05de0c14213843b07de1094221841302f200f413e8013002a0cfc1d284f3062e07dc12183590ab900f6239847500b6019c030808900d601b426882fd018e010401e433f85d6099c16d827d002600541d3833989e6071c19d824306710cde19d84f5040207fc12b81c7066e13ca19dc1e3049a080212cc23d04b2012427a4047847a011c12c433989ea0cde1ac820504250cb615283270ad10cae103821c86530ab427b84c102f20c940c6432781e210ba01ec03d00190c96152856900ba109c21d83ef011201b42688499018e041427541b7808a02940d882fd018e02fa09fc2fb036e04fa051c41901450c8e17e84d083db022c0f683ee85330e1c1d841f18126023c14c802707620d040f8427983c208141b481ef04f2089a01ec2fd00790c560be806f01bd0c4e03784e086230f5c27e4217842e) (ReplayFast.packedGroup 6 0xd642ad821108ca03741de80b703de153405f82eb014902fe05f80da816f07040e180b7039210a422e8195056e07ec1a0837a84230b6410a41c5838a116c0e2812308a908361b4839102f906ee1b38369037611fa0e2c1c5025e11e2104c34304b507160e081c505da084c02a8218805701f401541fd853a08720fbc12f08c106ee1c983d903ed00f61ec803c82db0acc1ee816c823f06ec24140a585fa029408f41bb824611da0b4c06f0111044e1c48168806f0bac05080af001a044c02680368373028401781ba808b06e402241dd85d602ba0c8c2ed0321051e0a3853c835b03d400140f380a606c200ec01d01e5020602d80a68017077429d40098012002c040820c80af03240d38056802f005c075417181a606b2073c505025e12aa071c0e701c605c200dc01b04860ec20fac2cd060104ae046810d02560a1c0be41ef896a048c25041e5849e089a0edc2090641075e0968378835b0ad40fa403d872600f20afc15f0a5a0554297415f82a6057c2a44199834e07f2015c09b0055010e0da804280430e44010416583ca07fa0a0c08d021a05020a1c0d103020842060c2b305ce0302020c09b008104b62198439011a04b40e581ef057a09fc0a1414182ca0504143822e8323016c0f9417787b20e4c0d64079871a0ab403c4169853a075a0a7c0d5042503be1cd80ee820f0a7c0cc404b85e6012a07dc2db054a109c0ab842501ee0f1412a815f044103e62b8818c81670e4c023402f8166034401780ad000500be05980cf01a2096401780b3019e034425d402f85760bfc1f1802f049a12a408c84b4805f01d41cb8187020e0ebc19780f900ea00ba07cc19102d1025602d81a2805f02fc032814f03b602540d580f902ee03ec01742598166034412c424d80ca093212cc127000506ce0f281fa82230ab414d40478366011a059c11101660bfc12c80da8223044412f40c78686031a12fc12301aa122212ec3950765056621181ca810f056404341118222035412cc1250005044615280b305fe036c126805b0222048c128c17f04a109560aa83c484a304a40df424d814206f20b9c38701d90406152806d033a0e4409f8101058205ca107c2a5022102e603680b8823f09a408f4013840e091c00941e983d20a6a031c1e1041e108c04680628327006407540e581ce03940c9424b803208a2109c0a10375044616d811084170d6427341c78426071c1e2414f83a202fa042c1d1029e082c00a8085001907e616d830081bf01b406f41af873e06bc02340d785ce035c03d40ff838603fa0e3c1c7070e09520b3c24d03f104f6102808d027a0a140954085800e0092010c021033a059a02cc0590109079e0f58260804b079c0124229866a03820f1c2f903c6009208dc1a507b6046a10ec23f03920874062411184420564119400d80c2019c00640ad83660ef40508110813f027c056420d838609a414d4037813e083401b41b1836208a2122c2b10496030a0ccc2dd0331037e1c480de845701c4115420b85da082a0c6c2a104a101de1b480770319031e0848245085206541bd402584ce0092022c0c701360112066c09b0199095e07b83c4817f0bac05f425585520b8c09c4217871207b205fc2af017d07b616f821703d903e607c81ab02ed040615f82c9020105ae0b584530319028e06880a284870d241f14215840a0edc04840b7853a02da066c1a7019a0112107c2a303dd024611e8369039a05f41408287018a02440a141cd889e11440e6812d028609fc06240bf80ca02fa0a3c543028e14d20bac2d90486031200ec019003a02fa09fc13f060102ae17581f280f702840564077858e050a02fc05f05a20a5c054405780ee02ac02b809b0082019c03d8174829f0aac10a40b1813602b2055c2eb0155029e05382cf0161022e0a7803f041e022a119c2a5060108a60528040821f0e44087421b829a059a03bc07700ad02ae04d80aa840308140a040df80ba037a022c045008107f60298040831301740c441f7835200f204ec09d015507ce05080aa81bf0b7c06f40f3866a03ca0ebc2d703d9074e0a485388333072412e406b870201aa0c4c2df031104460888198802b075c0338014831301bc1c48188832304ec1c7411b873e046a0c4c17b01bd02260bd8088827f086c211411f838a0b5208dc36b0079028e00180a301aa04c425240d987be046a05bc2d70189028e00180d9014604fc00140a3816e062405184c3098e0b5c2b484250ae20642051c0030312047c05141ad83520dc401e4191897e02841c481ed03a6016c0e481f6816f0adc05b4021880a0584010844d03e502de00180a30006062405b819105be0e242648569084a03dc25f8189014215c40f6805b035a13341db83c506b207de26281bd85da02ba0d6c0dd097d064616f8003023e03241c4805d09ae01b406f817f02f606fc2728397069606f41d94115822a06620c4c189098e0a94281418985420a74264413f81aa128a08fc2590ad102de0c18189037e028c06a84890946125416b805d07120c52051c0d50941000e12b800305ce08a4056404b80e205bc1c8811f0899011e1de80a28027078c05b40038026000c032800305d6011a001c4f90096000a027c2d7053a08fc0e481f68097016c27b82d7053a012c0fe81ec80970e2427b40338056012c027800c8007000c27884f909ee))) (q (ReplayFast.packedGroup 6 0x15c407e404f8896042a023c121000500f61248170802b0054017c1250005008617381e4802b116c005c123000500260568003805e02d4004800300ca0082001c05d000500260058015001100be004800b005e005600a84be805f00bc0048015092d00be1c480cf01d60204076401780ca029a00ac0dd0005002e07582a503f210942b8804f0016000c00482eb02360e7c0d283d9055a060c01e817700c60054071836f00f100260018009025e129a005c003002e0024277805f016a0bac017801707b20ab4041800b03a61502017c01701aa125a00bc009005e005c06480dd09b5005e07582a5002e07e421284270ae2055c023804f831a02d2023c06f01d60a94055805b011100be07582a503f210942b8818d016a005c0bd820f00b6008605081dc802f002406e84e88013000c0178017016a0bac0238009028601ec25f4009808e000c00b80b505d60ab40058009005e013c0bc818b097a067401084bf0292067c29a404f8006005c05a82eb055a002c004802f01160164032806b097a067425f819f028d011e0018017016a0bac156800b001200bc02380eb054a040424a818303f2109c045815700b6094411040098012013a017c009005e013e023848c805f000c06880eb05b60edc0238017016a0bac24b8489014200bc119849d015e03ec02d8359041e12940bf81168093055c21381f8808f04bc0014009802e02d400180470342039400440478006005c05a84710013032404d81990012015a00bc00304da028c0248047009e03ac0948183026202fc27f805f0326005c063404f809202540c080750572013c049409580920e5c0c180d900be132c04a805b018f03ac1db838900d2131417681f3097d01a614e82d700d102560d180ea80bf03a40754049812a0e440638423021a039c02f816f04620d9c02480ef06d204dc06684d881df033426a405f812a03ac14e82d7027e123404a8391018e108c086823106ce017c24f813106d21292073c0470936031c211810d012a011c066816f09a5031e2b480ea812b025424a40c581f2109204ac095029e138c075829d05ae0edc09b80e7041605d407b8424812b137c0758497019a04642674047825206fc07582d7008e0424212857100ba04bc0638359093a0644089405d825e125a023c131008e013e04a80ea808f03ac14e82d701de1404027823f0392011c0628387084e0b4c02e84cb0576062c0f840ef85da07cc27640eb835a03aa05cc2e700f5004e2b6801300760d9c0b580b881d7000c09784a28163032c17380b0816b02d400140bf811603bc02c400b83b2002a022c04501e9021e16d808702a603aa016c38b005900561ca80be800f005400340fd8102041a02ac38900ba015207bc38904ad01a61ac806902e902761a2825c8107040c04e808281d70a9403683270465021e152806d010e08ca01cc2f700710076153801c81bf0f0408a40a986ce02a2024c04902cd013615683ac801f0134007408585ee094c0424053891e07bc06f848a8083066c029804081b7029c057809b01b5023e1338110805312a40c4848a803300a42454017802e03ac00c808e81c30da40704029892600a425740b384760a9c1c880b2814b08e405240b386d20784059405f834e0664029805e800f001c0f1407385f20e840f44039856600e412981d100e60e2c1d181b304ce0114174820303b5006e1cb82ad030a006a07ac073069903c61728249065503be02d817281c308e4100401d803a00a4078840e81af0d6403840bf867a0eca054c05301520a5c11640b5825e07ba038c3b7072201c40ce810b0896113407b8161078a095410d40b384ca0b0c08e40a586d20edc1708359040a04ac208843f038d007615380290411004615281f48017007409c40058016001402c801101150016002800b80160514052815102aa14c4125853e801714ec005814b029a14b41258548814b14ec0a9852a8117022c299815b0a59022e0a881530a51016602c815d02aa14ca02cc54902a214da002c05902be03f4002822880b3006402c831901c100ce03e81b5006501e6004808b06e5018e1568063071a0eb2034c0690789018e198832f0271015615081ec808f0b640fe404585d201e2010c071004100b61df80ee801300b4004804501ae116a022c0f5001100b600480f508f1002600481f7090900260528009005a06dc022847e805b07140528009005a011c08f823708f201541db817c80ab0da409b847c808f02940db8008807f05040ac402d836e11ea004c0a5038a07340e280a50266002408f802d00aa011c18f831b06ba0d6411b82d90396108c23c808d07260bc40d483d9037600fc2ac8201076a02d409e4047838a02940998055005a0e4c08f804706ce0d6411b81d680ab00b423e80dd090d00b6016812f090d00b6097831b063e0d7408f82ff046e0f8c1ac855d00aa153a004c46708d6047c004802d016611ba016c21108d9002605f831f063a11b408f846b06ce0dcc17d8393032a08dc0e081c300c604b42348377056e0d04004802d03fd02fe236811f08d608dc23380bf06ce06540eb40bf835e02fa0e6c12f090104ce09980a5838a02920bec2d9040a0734095817d08460a04062419586b211aa05fc21108dd02de15b81fe814b0294231813108b5029608f845f046e115c17f81c1063e0c6c1ba826306ba) (q (ReplayFast.packedGroup 5 0x3e007800d00b6001c02e8001096e124c00c817f0021003e256800503de001c02e8001096e0a94006805b03f2109c0ab81690952019c03084590142003c019848e801f00140f7800700ba000425b82a5001a016c0fc842702ae05a4254802d01420bac0ea806700c20ab41338459010e083c013817f0926006c1a58277016e0594149801f01fd00360008007000a07bc17580da800f00140f782eb00ca02ec2564005800212dc25680a109760edc0d1838900b606f42588069002a12e2000c005004212e401484b105ce00040f780070952004c0658245004612bc02b844a800f00040f78005004212e401484b106b212ec1db818f003a0102000c005004212e4014800d0196004c254839708b2000400780068003001401084b90052003400b84b1095e0904012830b008e0002012c029001a001401084b90196004c25482f708b203040128037095900162598015000900a60b68029000a12ca014c16d049200f402e84bb076e081c22c84ad00a200dc0f782df006a0152009c01d00ba123c25d83b7012e067411582c5007600a4009828f095e077c153804a8053123c25d80970582035c258401d891e0b9c25d83b701a6005c01e824503de12c4257803100ae013c25440058972011c249802b0162123c01484a9072e007406981870172001200ec48f0976116402e806d003a05fc2578053014a017c258402b897612e41b48223076e12dc03182db039600fc0488211084600ec11284b1011a043410680770952066c021802b091d00a625c84bb012e02641db84ad02c6116401480b903de034c052805d096202cc01c84ae8087011425b403586ae0bb410380f10656087c25b8235048e12bc1518043095200d42478045837212b201ac39707c6026c03e8035037a07bc13a827704ce01cc00d80450099010e0e58423021a12ec1db83910216043c11884ad091e066c0544029895a02e40698028806b063c25b80430ad2031402e403189620d6425d83b7001a07bc01880350083015402e4031853e12ec1db805b042d008e25d816f00460104247400d85ce15dc25c84b106b20b8425d83b708b200342548071095a00c4247400d85ce0acc061857705ee0094053809f001900c608284a9097606c4079803b096603840e7820c804b0e5c03f802503ce023a000c0310032000202ec00b091500760bf801c80a307ac02880bc80b306ac072805d032e037c09d8058803b08ec00e401f80ba007c02c401781a6005a031c4b7047a12ca001c135000500560938002800f0054003405f802a021201cc015007100ce00a8032806f005401b400d802a003202ec0150405016600a832080af) (ReplayFast.packedGroup 1 0xbc00584ad0012000425b800700ba0a94006805b000612a402481688007000425b800503de0ab416d800f00360e3425680a100b2061404e800307c5))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10863 : (runProg 5 (evenMask 217) (s10863,get4 s10863 0) p10863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u26 Z1526 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1532 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1537 26) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10863 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1888,Z3519,(R u1 Z8 1)⟩,⟨Z559,(R u43 Z2213 43),(R Z4560 u32 32),Z559⟩,⟨Z991,(R Z2456 u64 64),(R Z5484 u22 22),Z991⟩,⟨Z1445,(R u113 Z2928 113),Z1445,Z1445⟩⟩,⟨⟨(R u1 Z100 1),(R Z1995 u70 70),Z3733,(R u1 Z100 1)⟩,⟨(R u109 (R u78 Z654 78) 109),(R u43 Z2246 43),(R (R Z4807 u8 8) u22 22),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R u113 Z2521 113),Z6870,(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1601,(R u107 Z3045 107),Z1601,Z1601⟩⟩,⟨⟨Z331,Z2061,Z3874,Z331⟩,⟨Z775,(R u45 Z2301 45),(R (R Z4956 u22 22) u32 32),Z775⟩,⟨(R Z1304 u90 90),Z2628,(R (R Z7352 u16 16) u64 64),(R Z1304 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u109 Z3151 109),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u78 Z492 78),Z2098,(R Z4032 u8 8),(R u78 Z492 78)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u62 (R u45 Z2337 45) 62),(R (R Z5444 u22 22) u32 32),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1327 26),(R Z2784 u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z1789 43),(R u124 Z3309 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 Z1924 109),Z3632,(R u65 Z27 65)⟩,⟨(R Z588 u16 16),(R u43 Z2223 43),(R (R Z4736 u8 8) u22 22),(R Z588 u16 16)⟩,⟨(R u88 Z1026 88),(R (R Z2460 u16 16) u64 64),Z6008,(R u88 Z1026 88)⟩,⟨(R u124 Z1457 124),(R u62 (R u26 Z2965 26) 62),(R u124 Z1457 124),(R u124 Z1457 124)⟩⟩,⟨⟨Z161,Z2020,Z3761,Z161⟩,⟨(R u78 (R Z719 u70 70) 78),(R u107 Z2269 107),(R (R Z4839 u8 8) u32 32),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R u49 Z2531 49),(R Z7173 u16 16),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R u87 Z1607 87),(R u124 Z3096 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩⟩,⟨⟨(R u87 Z336 87),Z2077,Z3881,(R u87 Z336 87)⟩,⟨(R u78 Z806 78),(R u45 Z2311 45),(R Z4961 u22 22),(R u78 Z806 78)⟩,⟨(R u30 (R u26 Z1312 26) 30),(R u124 Z2672 124),(R Z7360 u16 16),(R u30 (R u26 Z1312 26) 30)⟩,⟨Z1742,(R Z3234 u64 64),Z1742,Z1742⟩⟩,⟨⟨(R Z509 u90 90),(R u109 (R u107 Z2139 107) 109),Z4220,(R Z509 u90 90)⟩,⟨(R Z906 u22 22),(R u109 Z2360 109),(R Z5453 u22 22),(R Z906 u22 22)⟩,⟨Z1387,Z2795,Z1387,Z1387⟩,⟨(R u107 Z1827 107),Z3339,(R u107 Z1827 107),(R u107 Z1827 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1962,Z3671,(R u1 Z41 1)⟩,⟨Z613,(R u107 Z2230 107),(R (R Z4784 u8 8) u22 22),Z613⟩,⟨(R u87 Z1070 87),Z2484,Z6787,(R u87 Z1070 87)⟩,⟨Z1510,(R u43 Z3018 43),Z1510,Z1510⟩⟩,⟨⟨Z192,Z2047,Z3810,Z192⟩,⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R u107 Z2273 107),(R (R Z4860 u8 8) u32 32),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R u88 (R u87 Z1236 87) 88),(R u113 Z2551 113),(R Z7296 u16 16),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R u87 Z1612 87),(R u124 Z3102 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩⟩,⟨⟨(R u87 Z345 87),Z2084,Z3885,(R u87 Z345 87)⟩,⟨(R u78 Z815 78),(R u109 Z2326 109),(R (R Z5212 u22 22) u32 32),(R u78 Z815 78)⟩,⟨(R u30 (R u26 Z1318 26) 30),(R u113 Z2714 113),(R Z7452 u64 64),(R u30 (R u26 Z1318 26) 30)⟩,⟨Z1768,Z3262,Z1768,Z1768⟩⟩,⟨⟨(R u43 Z531 43),Z2177,(R (R Z4326 u22 22) u29 29),(R u43 Z531 43)⟩,⟨(R Z933 u90 90),(R u45 (R u43 Z2393 43) 45),(R (R Z5464 u22 22) u32 32),(R Z933 u90 90)⟩,⟨Z1407,(R u87 Z2833 87),Z1407,Z1407⟩,⟨Z1863,Z3439,Z1863,Z1863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1991 u70 70),Z3708,(R u65 Z69 65)⟩,⟨Z618,(R u107 Z2240 107),(R (R (R Z4803 u8 8) u22 22) u32 32),Z618⟩,⟨(R u88 Z1125 88),(R u113 Z2508 113),Z6842,(R u88 Z1125 88)⟩,⟨(R Z1516 u94 94),(R u107 Z3037 107),(R Z1516 u94 94),(R Z1516 u94 94)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z2052,Z3831,(R (R Z272 u14 14) u22 22)⟩,⟨(R Z749 u16 16),(R u107 Z2277 107),(R (R Z4864 u8 8) u32 32),(R Z749 u16 16)⟩,⟨Z1292,(R u49 Z2579 49),(R (R Z7306 u16 16) u64 64),Z1292⟩,⟨(R u87 Z1618 87),(R u109 Z3143 109),(R u87 Z1618 87),(R u87 Z1618 87)⟩⟩,⟨⟨(R u65 Z440 65),Z2089,(R (R Z4010 u8 8) u32 32),(R u65 Z440 65)⟩,⟨(R u78 Z819 78),(R u45 Z2331 45),(R Z5218 u22 22),(R u78 Z819 78)⟩,⟨(R u26 Z1322 26),(R u62 Z2748 62),(R Z7814 u64 64),(R u26 Z1322 26)⟩,⟨Z1774,(R u124 Z3297 124),Z1774,Z1774⟩⟩,⟨⟨(R u107 Z554 107),Z2202,(R (R Z4516 u29 29) u32 32),(R u107 Z554 107)⟩,⟨(R u87 Z967 87),(R u109 (R u107 Z2419 107) 109),(R (R Z5468 u22 22) u32 32),(R u87 Z967 87)⟩,⟨Z1413,(R (R Z2864 u24 24) u64 64),Z1413,Z1413⟩,⟨Z1877,Z3488,Z1877,Z1877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1889,Z3575,(R u65 Z19 65)⟩,⟨Z579,(R u43 Z2214 43),(R Z4564 u32 32),Z579⟩,⟨Z993,(R Z2457 u16 16),(R Z5494 u22 22),Z993⟩,⟨(R u124 Z1446 124),(R u113 Z2934 113),(R u124 Z1446 124),(R u124 Z1446 124)⟩⟩,⟨⟨(R u65 Z128 65),Z1996,Z3758,(R u65 Z128 65)⟩,⟨(R u109 Z659 109),(R u43 Z2247 43),(R (R Z4808 u8 8) u22 22),(R u109 Z659 109)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z2522,Z6871,(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1602,(R u124 Z3089 124),Z1602,Z1602⟩⟩,⟨⟨(R u87 Z332 87),Z2063,Z3875,(R u87 Z332 87)⟩,⟨Z776,(R u45 Z2306 45),(R Z4957 u22 22),Z776⟩,⟨(R Z1305 u90 90),Z2647,(R Z7354 u16 16),(R Z1305 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R u62 (R u30 Z3176 30) 62),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u78 Z496 78),Z2099,(R Z4036 u8 8),(R u78 Z496 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2356 109),(R Z5446 u22 22),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1360,(R Z2785 u126 126),Z1360,Z1360⟩,⟨(R u107 Z1815 107),(R Z3314 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z1925 109),Z3652,(R u65 Z32 65)⟩,⟨(R Z590 u16 16),(R u43 Z2224 43),(R (R Z4741 u8 8) u32 32),(R Z590 u16 16)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z2481,(R Z6725 u70 70),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u124 Z1458 124),(R u124 Z2975 124),(R u124 Z1458 124),(R u124 Z1458 124)⟩⟩,⟨⟨Z174,Z2021,Z3762,Z174⟩,⟨(R (R u78 Z720 78) u94 94),(R u107 Z2270 107),(R Z4845 u8 8),(R (R u78 Z720 78) u94 94)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R u49 Z2532 49),(R Z7177 u16 16),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u87 Z1609 87),(R u124 Z3098 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩⟩,⟨⟨(R u87 Z340 87),Z2080,Z3882,(R u87 Z340 87)⟩,⟨(R u78 Z807 78),(R u45 Z2312 45),(R Z4962 u22 22),(R u78 Z807 78)⟩,⟨(R u30 (R u26 Z1313 26) 30),(R u124 Z2674 124),(R (R Z7361 u16 16) u64 64),(R u30 (R u26 Z1313 26) 30)⟩,⟨Z1754,(R Z3235 u64 64),Z1754,Z1754⟩⟩,⟨⟨Z512,(R u109 (R u107 Z2140 107) 109),Z4224,Z512⟩,⟨(R Z930 u90 90),(R u109 (R u78 Z2362 78) 109),(R (R (R Z5454 u22 22) u29 29) u32 32),(R Z930 u90 90)⟩,⟨Z1388,(R u87 Z2822 87),Z1388,Z1388⟩,⟨(R u107 Z1828 107),Z3372,(R u107 Z1828 107),(R u107 Z1828 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1964,Z3672,(R u1 Z42 1)⟩,⟨Z614,(R u107 Z2235 107),(R (R Z4789 u8 8) u32 32),Z614⟩,⟨(R u87 Z1082 87),(R u49 Z2490 49),Z6800,(R u87 Z1082 87)⟩,⟨(R Z1513 u94 94),(R u124 (R u107 Z3031 107) 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩⟩,⟨⟨Z193,Z2048,Z3826,Z193⟩,⟨Z724,(R u124 (R u107 Z2274 107) 124),(R (R Z4861 u8 8) u32 32),Z724⟩,⟨(R u88 (R u87 Z1237 87) 88),(R u113 Z2554 113),(R Z7297 u16 16),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u87 Z1613 87),(R u124 Z3103 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩⟩,⟨⟨(R u87 Z346 87),Z2086,Z3886,(R u87 Z346 87)⟩,⟨(R u78 Z816 78),(R u109 Z2327 109),(R Z5213 u22 22),(R u78 Z816 78)⟩,⟨(R u30 (R u26 Z1319 26) 30),(R u113 Z2718 113),(R Z7530 u64 64),(R u30 (R u26 Z1319 26) 30)⟩,⟨Z1770,Z3263,Z1770,Z1770⟩⟩,⟨⟨(R u107 Z545 107),Z2178,(R (R Z4330 u22 22) u32 32),(R u107 Z545 107)⟩,⟨(R Z934 u90 90),(R u45 (R u43 Z2394 43) 45),(R (R Z5465 u22 22) u32 32),(R Z934 u90 90)⟩,⟨Z1408,Z2834,Z1408,Z1408⟩,⟨Z1866,Z3460,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1992 u70 70),Z3713,(R u65 Z70 65)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u107 Z2241 107),(R (R Z4804 u8 8) u22 22),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u88 Z1134 88),(R u113 Z2509 113),Z6857,(R u88 Z1134 88)⟩,⟨Z1572,(R u107 Z3041 107),Z1572,Z1572⟩⟩,⟨⟨Z300,Z2055,Z3861,Z300⟩,⟨Z772,(R u124 (R u107 Z2278 107) 124),(R (R Z4867 u8 8) u32 32),Z772⟩,⟨Z1293,(R u49 Z2588 49),(R Z7343 u16 16),Z1293⟩,⟨(R u88 Z1669 88),(R u109 Z3145 109),(R u88 Z1669 88),(R u88 Z1669 88)⟩⟩,⟨⟨Z459,Z2090,(R (R Z4012 u8 8) u32 32),Z459⟩,⟨Z828,(R u62 (R u45 Z2332 45) 62),(R Z5221 u22 22),Z828⟩,⟨(R u30 (R u26 Z1324 26) 30),(R Z2757 u22 22),Z7819,(R u30 (R u26 Z1324 26) 30)⟩,⟨Z1775,Z3299,Z1775,Z1775⟩⟩,⟨⟨(R u107 Z556 107),Z2203,(R Z4524 u29 29),(R u107 Z556 107)⟩,⟨(R u87 Z979 87),(R u109 (R u107 Z2420 107) 109),(R (R Z5469 u22 22) u32 32),(R u87 Z979 87)⟩,⟨(R u26 Z1416 26),(R (R Z2866 u24 24) u64 64),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z1884,Z3498,Z1884,Z1884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z1892 45),Z3578,(R u65 Z21 65)⟩,⟨(R Z586 u16 16),(R u43 Z2216 43),(R Z4572 u32 32),(R Z586 u16 16)⟩,⟨Z1004,(R (R Z2458 u16 16) u64 64),(R Z5668 u32 32),Z1004⟩,⟨(R u124 Z1448 124),Z2942,(R u124 Z1448 124),(R u124 Z1448 124)⟩⟩,⟨⟨(R u65 Z130 65),Z2009,Z3759,(R u65 Z130 65)⟩,⟨(R u109 Z660 109),(R u43 Z2249 43),(R (R Z4809 u8 8) u22 22),(R u109 Z660 109)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R u49 Z2526 49),Z6872,(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1605,(R u124 Z3091 124),Z1605,Z1605⟩⟩,⟨⟨(R u87 Z334 87),Z2066,Z3878,(R u87 Z334 87)⟩,⟨(R u78 Z804 78),(R u45 Z2308 45),(R Z4958 u22 22),(R u78 Z804 78)⟩,⟨(R u30 (R u26 Z1308 26) 30),(R u124 Z2663 124),(R Z7356 u16 16),(R u30 (R u26 Z1308 26) 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R u62 Z3179 62) u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u78 Z498 78),(R u45 (R u43 Z2103 43) 45),(R Z4048 u8 8),(R u78 Z498 78)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2357 109),(R Z5449 u22 22),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1365,(R Z2786 u126 126),Z1365,Z1365⟩,⟨(R u107 Z1818 107),Z3318,(R u107 Z1818 107),(R u107 Z1818 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z1931 109),Z3654,(R u65 Z34 65)⟩,⟨(R Z591 u16 16),(R u43 Z2225 43),(R (R Z4769 u8 8) u22 22),(R Z591 u16 16)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z2482,Z6742,(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R Z1460 u90 90),(R u124 Z2986 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩⟩,⟨⟨Z185,Z2043,Z3763,Z185⟩,⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R u124 (R u107 Z2271 107) 124),(R (R (R Z4849 u8 8) u29 29) u32 32),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R u113 Z2549 113),(R Z7178 u16 16),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1610,(R u124 Z3099 124),Z1610,Z1610⟩⟩,⟨⟨(R u87 Z342 87),Z2082,Z3883,(R u87 Z342 87)⟩,⟨Z811,(R u109 Z2315 109),(R Z4965 u22 22),Z811⟩,⟨(R u30 (R u26 Z1314 26) 30),Z2677,(R Z7384 u16 16),(R u30 (R u26 Z1314 26) 30)⟩,⟨Z1755,Z3260,Z1755,Z1755⟩⟩,⟨⟨(R u43 Z519 43),Z2155,Z4240,(R u43 Z519 43)⟩,⟨(R Z931 u90 90),(R u109 (R u78 Z2364 78) 109),(R (R Z5460 u22 22) u29 29),(R Z931 u90 90)⟩,⟨Z1389,Z2827,Z1389,Z1389⟩,⟨Z1837,Z3433,Z1837,Z1837⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1975,Z3680,(R u1 Z45 1)⟩,⟨Z615,(R u107 Z2238 107),(R (R Z4801 u8 8) u22 22),Z615⟩,⟨(R u87 Z1083 87),(R u49 Z2495 49),Z6812,(R u87 Z1083 87)⟩,⟨(R Z1514 u94 94),(R u124 (R u107 Z3033 107) 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩⟩,⟨⟨(R u1 Z200 1),Z2049,Z3829,(R u1 Z200 1)⟩,⟨Z738,(R u107 Z2275 107),(R (R Z4862 u8 8) u32 32),Z738⟩,⟨(R u88 Z1240 88),(R u113 Z2557 113),(R Z7299 u16 16),(R u88 Z1240 88)⟩,⟨(R u87 Z1615 87),Z3105,(R u87 Z1615 87),(R u87 Z1615 87)⟩⟩,⟨⟨(R u88 Z399 88),Z2087,(R (R Z3992 u8 8) u22 22),(R u88 Z399 88)⟩,⟨(R u78 Z817 78),(R u109 Z2328 109),(R Z5215 u22 22),(R u78 Z817 78)⟩,⟨(R u30 (R u26 Z1320 26) 30),(R u113 Z2719 113),(R Z7762 u64 64),(R u30 (R u26 Z1320 26) 30)⟩,⟨Z1771,(R u124 Z3295 124),Z1771,Z1771⟩⟩,⟨⟨(R u107 Z548 107),Z2196,(R (R Z4332 u22 22) u32 32),(R u107 Z548 107)⟩,⟨(R Z958 u23 23),(R u45 (R u43 Z2395 43) 45),(R (R Z5466 u22 22) u32 32),(R Z958 u23 23)⟩,⟨Z1409,Z2840,Z1409,Z1409⟩,⟨Z1867,Z3465,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1993 u70 70),Z3719,(R u65 Z71 65)⟩,⟨(R u109 (R u78 Z651 78) 109),(R u43 Z2243 43),(R (R Z4805 u8 8) u22 22),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R u113 Z2513 113),Z6863,(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1591,(R u107 Z3042 107),Z1591,Z1591⟩⟩,⟨⟨Z328,Z2057,Z3866,Z328⟩,⟨Z773,(R u45 Z2299 45),(R Z4954 u22 22),Z773⟩,⟨(R Z1301 u90 90),(R u113 Z2602 113),(R Z7345 u16 16),(R Z1301 u90 90)⟩,⟨(R u88 Z1671 88),(R u109 Z3147 109),(R u88 Z1671 88),(R u88 Z1671 88)⟩⟩,⟨⟨(R u26 Z475 26),Z2093,(R Z4016 u8 8),(R u26 Z475 26)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2334 45),(R (R Z5317 u22 22) u32 32),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R Z2781 u126 126),(R Z7839 u64 64),(R u30 (R u26 Z1325 26) 30)⟩,⟨Z1781,(R u124 Z3307 124),Z1781,Z1781⟩⟩,⟨⟨(R u107 Z557 107),Z2204,(R Z4540 u29 29),(R u107 Z557 107)⟩,⟨Z986,(R u109 (R u107 Z2421 107) 109),(R (R Z5472 u22 22) u32 32),Z986⟩,⟨Z1421,(R u88 Z2879 88),Z1421,Z1421⟩,⟨Z1886,Z3500,Z1886,Z1886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z1918 109),Z3620,(R u65 Z25 65)⟩,⟨(R Z587 u16 16),(R u43 Z2222 43),(R Z4576 u32 32),(R Z587 u16 16)⟩,⟨Z1009,(R (R Z2459 u16 16) u64 64),Z6006,Z1009⟩,⟨(R u124 Z1449 124),Z2946,(R u124 Z1449 124),(R u124 Z1449 124)⟩⟩,⟨⟨Z141,Z2017,Z3760,Z141⟩,⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R u43 Z2251 43),(R (R Z4812 u8 8) u22 22),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R u49 Z2527 49),(R Z6873 u64 64),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u87 Z1606 87),(R u124 Z3093 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩⟩,⟨⟨Z335,Z2076,Z3880,Z335⟩,⟨(R u78 Z805 78),(R u45 Z2309 45),(R Z4960 u22 22),(R u78 Z805 78)⟩,⟨(R u26 Z1309 26),(R u124 Z2671 124),(R Z7358 u16 16),(R u26 Z1309 26)⟩,⟨Z1731,(R Z3232 u64 64),Z1731,Z1731⟩⟩,⟨⟨(R u78 Z503 78),(R u109 (R u107 Z2129 107) 109),(R Z4212 u29 29),(R u78 Z503 78)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u78 Z2359 78) 109),(R Z5450 u22 22),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1383,Z2787,Z1383,Z1383⟩,⟨(R u107 Z1819 107),Z3320,(R u107 Z1819 107),(R u107 Z1819 107)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z1936 109),Z3660,Z35⟩,⟨Z612,(R u107 Z2228 107),(R (R Z4774 u8 8) u32 32),Z612⟩,⟨(R (R Z1067 u22 22) u29 29),Z2483,Z6758,(R (R Z1067 u22 22) u29 29)⟩,⟨Z1509,(R (R Z2997 u90 90) u126 126),Z1509,Z1509⟩⟩,⟨⟨Z190,Z2044,Z3764,Z190⟩,⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R u107 Z2272 107),(R (R Z4859 u8 8) u32 32),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u88 (R u87 Z1235 87) 88),(R u113 Z2550 113),(R Z7186 u16 16),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z1611,(R u124 Z3101 124),Z1611,Z1611⟩⟩,⟨⟨(R u87 Z343 87),Z2083,Z3884,(R u87 Z343 87)⟩,⟨(R u78 Z814 78),(R u109 Z2317 109),(R (R Z5211 u22 22) u29 29),(R u78 Z814 78)⟩,⟨(R u26 Z1316 26),(R u49 Z2688 49),(R (R Z7394 u16 16) u64 64),(R u26 Z1316 26)⟩,⟨Z1756,Z3261,Z1756,Z1756⟩⟩,⟨⟨(R u43 Z522 43),Z2176,Z4252,(R u43 Z522 43)⟩,⟨Z932,(R u45 (R u43 Z2383 43) 45),(R (R Z5463 u22 22) u29 29),Z932⟩,⟨Z1390,(R u87 Z2828 87),Z1390,Z1390⟩,⟨Z1862,Z3434,Z1862,Z1862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1986,Z3684,(R u65 Z64 65)⟩,⟨Z617,(R u107 Z2239 107),(R (R (R Z4802 u8 8) u22 22) u29 29),Z617⟩,⟨(R u88 Z1122 88),(R u113 Z2507 113),Z6833,(R u88 Z1122 88)⟩,⟨(R Z1515 u94 94),(R u124 (R u107 Z3035 107) 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩⟩,⟨⟨(R Z244 u70 70),Z2051,Z3830,(R Z244 u70 70)⟩,⟨(R Z747 u16 16),(R u124 (R u107 Z2276 107) 124),(R (R Z4863 u8 8) u32 32),(R Z747 u16 16)⟩,⟨(R u88 Z1247 88),(R u113 Z2558 113),(R Z7305 u16 16),(R u88 Z1247 88)⟩,⟨Z1617,(R u62 (R u45 Z3108 45) 62),Z1617,Z1617⟩⟩,⟨⟨(R Z401 u70 70),Z2088,(R (R Z4008 u8 8) u29 29),(R Z401 u70 70)⟩,⟨(R u78 Z818 78),(R u45 Z2330 45),(R Z5217 u22 22),(R u78 Z818 78)⟩,⟨(R u26 Z1321 26),Z2734,(R Z7765 u64 64),(R u26 Z1321 26)⟩,⟨Z1772,(R u124 Z3296 124),Z1772,Z1772⟩⟩,⟨⟨(R u107 Z551 107),Z2201,(R Z4344 u22 22),(R u107 Z551 107)⟩,⟨(R Z962 u23 23),(R u109 (R u107 Z2409 107) 109),(R (R Z5467 u22 22) u32 32),(R Z962 u23 23)⟩,⟨Z1411,(R Z2861 u64 64),Z1411,Z1411⟩,⟨Z1876,Z3467,Z1876,Z1876⟩⟩⟩,⟨⟨⟨Z88,(R Z1994 u70 70),Z3722,Z88⟩,⟨(R u109 (R u78 Z653 78) 109),(R u43 Z2244 43),(R (R Z4806 u8 8) u22 22),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R u113 Z2516 113),Z6869,(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u87 Z1600 87),(R u107 Z3044 107),(R u87 Z1600 87),(R u87 Z1600 87)⟩⟩,⟨⟨(R u87 Z329 87),Z2060,Z3873,(R u87 Z329 87)⟩,⟨Z774,(R u45 Z2300 45),(R (R Z4955 u22 22) u29 29),Z774⟩,⟨(R Z1302 u90 90),(R u113 Z2605 113),(R Z7351 u16 16),(R Z1302 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u109 Z3150 109),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u78 Z486 78),Z2094,(R Z4020 u8 8),(R u78 Z486 78)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u62 (R u45 Z2335 45) 62),(R (R Z5443 u22 22) u29 29),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z2782 u126 126),(R Z7851 u64 64),(R u30 (R u26 Z1326 26) 30)⟩,⟨Z1784,(R u124 Z3308 124),Z1784,Z1784⟩⟩,⟨⟨(R u107 Z558 107),(R u43 Z2212 43),(R Z4552 u29 29),(R u107 Z558 107)⟩,⟨Z989,Z2435,(R Z5477 u22 22),Z989⟩,⟨(R u26 Z1427 26),Z2887,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z1887,Z3517,Z1887,Z1887⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10863 ok10863)
