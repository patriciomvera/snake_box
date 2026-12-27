import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39630 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 104465550524466) (lf 90117)) (node (lf 15033958558) (lf 12214255651) (lf 15033958558) (lf 15033958558)) (node (lf 9224227823600260169882) (lf 918839882200645660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761939) (lf 1004379691844468744) (lf 761939) (lf 761939))) (node (node (lf 79791760605864921497911300) (lf 3424553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347790445215167578120) (lf 9663873040) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 117111478853765) (lf 123155906297886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1826872) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449485327) (lf 98959536390168) (lf 7449485327) (lf 7449485327)) (node (lf 59928820162573) (lf 9371783753541599313964) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 9395699724) (lf 7181262891) (lf 7181262891))) (node (node (lf 117110136283283) (lf 107214597963800) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716797751741415444) (lf 12885426200) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1008921229322190992) (lf 139650191573046) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 134706483601589) (lf 855774093315080228) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1597587) (lf 139654889996480) (lf 134153170223166) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1008913531800387648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 6641584558137745408030) (lf 8523341883) (lf 8523341883)) (node (lf 2056415) (lf 1004410478438940684) (lf 2056415) (lf 2056415))) (node (node (lf 2885787659) (lf 3211577) (lf 2885787659) (lf 2885787659)) (node (lf 1044931881915941000) (lf 86871082516496) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893165191) (lf 7527091329569755938856) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3244397) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288670225) (lf 10603446296) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629901) (lf 8264961099116549947444) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944442740780) (lf 792711603501269006) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 12282159251) (lf 107214866432028) (lf 12282159251) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 16912449560) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 9371954898024021098554) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 855775192826708006) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1135019269370642508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287689398) (lf 94568603549726) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6241820701) (lf 1004393987374891044) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932939) (lf 3260741) (lf 42333143932939) (lf 42333143932939)) (node (lf 24741897609229) (lf 8264952072126085890064) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 105564391079976) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 7674611221371986198536) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 3187075) (lf 114910844559503) (lf 114910844559503)) (node (lf 32439284441139) (lf 918828887084204056) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 7822347327737772490804) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735147) (lf 93468420816916) (lf 8523735147) (lf 8523735147))) (node (node (lf 1946378251) (lf 954870333990141982) (lf 1946378251) (lf 1946378251)) (node (lf 35737953558569) (lf 927833887449874460) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 138551351017536) (lf 974871) (lf 974871)) (node (lf 8523849851) (lf 107763548586026) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 1144037463741677664) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 7084387480700872769566) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 14161362986) (lf 1843423) (lf 1843423))) (node (node (lf 774698310208405636) (lf 3440975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 7527136352371890192400) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 138549740404776) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 7010402336126691033100) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 112163272884259) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 918834384642424856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 7527136373262611120182) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 9002947938064399990804) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 878301994975412276) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1531963) (lf 12080021532) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 116562057658446) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2072701) (lf 1098975073886732336) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 17114816703) (lf 13153894456) (lf 1138821)) (node (lf 319523) (lf 1135014320695902262) (lf 319523) (lf 319523)) (node (lf 35738356244511) (lf 1008916274136809500) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007711) (lf 14966390792) (lf 1007711) (lf 1007711))) (node (node (lf 110512261111943) (lf 3309875) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824393) (lf 756683904920027152) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 139648580960286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 14161576004) (lf 1876131) (lf 1876131))) (node (node (lf 927820697673220230) (lf 3473761) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228210703) (lf 116553869918232) (lf 4228210703) (lf 4228210703)) (node (lf 100344827939109294114947084) (lf 105564659515436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 107761535320076) (lf 15906726059) (lf 15906726059))) (node (node (lf 116560313360530) (lf 116561319460888) (lf 116560313360530) (lf 116560313360530)) (node (lf 134702322458773) (lf 1144024264971190296) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745107) (lf 9371810782835944980538) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 114360215797796) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 127557308317776) (lf 1409359877)) (node (lf 99517145063557) (lf 13087801408) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216672799) (lf 7527028273677414498334) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 1004392886386851854) (lf 1728667) (lf 1728667))) (node (node (lf 10403029131) (lf 3506491) (lf 10403029131) (lf 10403029131)) (node (lf 102815948431499) (lf 6862945479326081286160) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 100066832859176) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 7010402333927667777544) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389073414974177288) (lf 3482023) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11215908654132547092496) (lf 819747494782369816) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898132620) (lf 7822257255745224917044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 936826793187803150) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 819742003734659206) (lf 116559171977244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407757334) (lf 774706000279355420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 7600959383852160712768) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365750) (lf 129753513033766) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 1008922877850550356) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356228145) (lf 7822230222052832739358) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 14161313828) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217707533) (lf 3342663) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416805) (lf 6863008529720864587792) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013061) (lf 112161460944936) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 8560081958509419560968) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14026940557) (lf 3416479) (lf 14026940557) (lf 14026940557)) (node (lf 92487031319405306755432466) (lf 1144008871808172056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297806) (lf 9371900851529957670964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 96766955749396) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671579275) (lf 1134996726899245086) (lf 10671579275) (lf 10671579275)) (node (lf 3825655849) (lf 1144006672784883740) (lf 3825655849) (lf 3825655849)) (node (lf 1777863) (lf 113263120072776) (lf 1777863) (lf 1777863)) (node (lf 8523833403) (lf 130853293113386) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 17046683683) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 9297996769550045495326) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1062972119015325738) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401540) (lf 3375445) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907596) (lf 109960827043856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15772262603) (lf 7527082324569524437036) (lf 15772262603) (lf 15772262603)) (node (lf 7047274569) (lf 6567707499954620760076) (lf 7047274569) (lf 7047274569))) (node (node (lf 1220629) (lf 878301992559493136) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 1135007169977434136) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 109963377180726) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 7010510435711887654948) (lf 2007157) (lf 2007157))) (node (node (lf 10671579279) (lf 1008913530995081268) (lf 10671579279) (lf 10671579279)) (node (lf 11585104749883086422042) (lf 864791188308672540) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 729173) (lf 139651802185806) (lf 729173) (lf 729173)) (node (lf 1711436586065690716) (lf 127555160834096) (lf 1711436586065690716) (lf 1711436586065690716))))) (node (node (node (node (lf 1138823) (lf 9408965512754617893054) (lf 15972810808) (lf 1138823)) (node (lf 1400995) (lf 12482723875) (lf 1400995) (lf 1400995)) (node (lf 69823350956087) (lf 1008922871206674460) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 1004392886252634124) (lf 1007691) (lf 1007691))) (node (node (lf 110512261177481) (lf 3424565) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289445) (lf 864770297587531792) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 7084360464600666636328) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 15973736558) (lf 1892515) (lf 1892515))) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 7449600039) (lf 139646432673816) (lf 7449600039) (lf 7449600039)) (node (lf 112713566560397) (lf 116559775957036) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 130851279847436) (lf 16846250155) (lf 16846250155))) (node (node (lf 1677910035) (lf 548888) (lf 1677910035) (lf 1677910035)) (node (lf 1098977826827436180) (lf 13825064984) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 113262180548666) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 93469628776486) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 130857722298476) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 927851487487967304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117051) (lf 92369580261406) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 1004407180038225934) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476787339) (lf 3408193) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578930204834) (lf 92368640737296) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874309) (lf 7527109343968265453608) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 90169080578056) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751733905) (lf 1008898681950502936) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644900102929465414) (lf 7822284277342989189172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598604) (lf 129751902421006) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10330428896601853558792) (lf 1597468) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855784546461073558) (lf 954849988058529820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002017000365523092) (lf 113262583201856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 7010555475006696325162) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 1135023662652096547) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028272) (lf 6863008537417445982238) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353237) (lf 1071979317867429924) (lf 16980353237) (lf 16980353237))) (node (node (lf 81000834017453136398098442) (lf 3539273) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 9297978747454954586128) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 9298086847040151207976) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 104462731952136) (lf 7449927751) (lf 7449927751))) (node (node (lf 114910844559497) (lf 3539325) (lf 114910844559497) (lf 114910844559497)) (node (lf 102816485367955) (lf 918833285130780696) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523156041) (lf 139650057355316) (lf 44535523156041) (lf 44535523156041)) (node (lf 139654017663206) (lf 1098959680723943444) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 837756402512576650) (lf 900827139132686376) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543157) (lf 1144008871808172060) (lf 4362543157) (lf 4362543157)) (node (lf 2023635) (lf 9298167929425630068808) (lf 2023635) (lf 2023635)) (node (lf 16980599019) (lf 801737494453698608) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833158153) (lf 79166716444688) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734143692805) (lf 9298023791147809767454) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348688) (lf 122607358115888) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43432789811215) (lf 3539285) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228259883) (lf 116557896908816) (lf 4228259883) (lf 4228259883)) (node (lf 8634004080183119200394) (lf 9371756731943835041836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 9002677717688710758412) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004497941) (lf 10939924496) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 12482723864) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573265) (lf 8265096208204882935862) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566549) (lf 7674611236765148987428) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 1135014320561684532) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911211163) (lf 1135007169977434140) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 138552693194836) (lf 6510288921) (lf 6510288921)) (node (lf 16980549869) (lf 7231979457584931782704) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1204363) (lf 16980385985) (lf 1044949469739221048) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 900827140743299136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341815) (lf 15033171996) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 14161117196) (lf 1827037) (lf 1827037))) (node (node (lf 900812293645844612) (lf 3408183) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044931881915957412) (lf 1143993478645252112) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893181639) (lf 9371756729744811786280) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 1062977070374420584) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854089) (lf 3211625) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288703017) (lf 819741997224149016) (lf 3288703017) (lf 3288703017)) (node (lf 114912724033677) (lf 139649520484396) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 81373390077966) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080563219) (lf 107212987154460) (lf 2080563219) (lf 2080563219)) (node (lf 34638441930803) (lf 1135023662652096536) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632852) (lf 9298113878533520130106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040503) (lf 8560081975002093977638) (lf 1040503) (lf 1040503)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9002947964452679057476) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 927853686511222860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 6715389548831227346974) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389402717) (lf 1071979316391034894) (lf 8389402717) (lf 8389402717))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 6715389541134645952528) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 102265856147496) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015049) (lf 3449251) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995944592) (lf 810742494416699416) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364644899552838074382) (lf 9371810779537410097204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 90169885884436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573028832560971784) (lf 810734798842003486) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 810740295393411100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680007) (lf 9298113881832055013440) (lf 680007) (lf 680007)) (node (lf 13872483031964266987576) (lf 9002812842170206535722) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174565) (lf 15033172003) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575601) (lf 8264961087021922041886) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 14966636582) (lf 794719) (lf 794719))) (node (node (lf 95117487743109) (lf 3457357) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 102264245534736) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 9371900844932887904296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 129751499767816) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 1135006070465789976) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523123217) (lf 8264979114614571089974) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144045712696983758) (lf 127553281785876) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1279072873654468620) (lf 1008900880973979692) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4362543145) (lf 900818886352863260) (lf 4362543145) (lf 4362543145)) (node (lf 1826967) (lf 123158993305676) (lf 1826967) (lf 1826967)) (node (lf 17114816699) (lf 855780690384846896) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 40133852274697) (lf 3227941) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728186064937) (lf 810727101253746704) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 8265096195010743402526) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843409) (lf 1044957720908464176) (lf 1843409) (lf 1843409))) (node (node (lf 87420906365067) (lf 3539287) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288653839) (lf 9372080975723843518480) (lf 3288653839) (lf 3288653839)) (node (lf 59928551710733) (lf 100067101294636) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541313192) (lf 96766418878476) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46732801187861) (lf 13086457880) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 918839882200645656) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 123157516910646) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 8560081973902582349860) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075615) (lf 900827140072210486) (lf 15101075615) (lf 15101075615)) (node (lf 1126004372998078634) (lf 1008908577555300380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 139653010145376) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 9003056039848619868208) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155655) (lf 14093884494345342271550) (lf 129754318340146) (lf 155655)) (node (lf 123158188507280) (lf 12215148598) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 954868679756480540) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 1004392885984198664) (lf 761931) (lf 761931))) (node (node (lf 79791760605869319544422404) (lf 3211569) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 1134986279256260624) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377247941) (lf 9298167906335885885470) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 127558314950712) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955787) (lf 3375457) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228210727) (lf 100059182235672) (lf 4228210727) (lf 4228210727)) (node (lf 59928551661581) (lf 7379562415175108132908) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 936825693676175372) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 107215269134360) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 1144019866924613656) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322158224) (lf 9372080996614564446262) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104664461525) (lf 936838887815708708) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7158066364012550996100) (lf 17047486656) (lf 114362363281476) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 12885426211) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 6715371534432717832222) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 1044957718492545036) (lf 1826971) (lf 1826971))) (node (node (lf 1812062219) (lf 3277113) (lf 1812062219) (lf 1812062219)) (node (lf 1400875) (lf 9297870661063897497616) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 7600878305864728363048) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 6272532570977943535624) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398541) (lf 3309933) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 1134993975837704216) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 100067638165556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 96766553096206) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671546503) (lf 107215269134364) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855654) (lf 17046683672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 138550948364346) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 936839987327336486) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 1144026468625399884) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019871287689374) (lf 9371720695450234617886) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8389369933) (lf 1004396186398179364) (lf 8389369933) (lf 8389369933))) (node (node (lf 15944059559941) (lf 3293509) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964965) (lf 98965710602256) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 8265042157312772997160) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 792708304966385672) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 63225878470707) (lf 954857684640038936) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532684431) (lf 8265096207105371308084) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449960527) (lf 9002776801278559600660) (lf 7449960527) (lf 7449960527))) (node (node (lf 3959660571) (lf 1008913529518686238) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558553) (lf 1008898681950502940) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 139650862661696) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615675) (lf 114360618450986) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128487) (lf 16912449571) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 7822257243650597011486) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 14966669354) (lf 1827023) (lf 1827023))) (node (node (lf 918813498284261508) (lf 3457359) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 792728653582860428) (lf 7600923328666862616592) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214667) (lf 139649252048936) (lf 5302214667) (lf 5302214667)) (node (lf 15503777959) (lf 7674485122781442850828) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 107212047581200) (lf 12013723795) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 954863182198259736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750363153) (lf 8265006136212335362102) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 9003056024455457079316) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399830) (lf 878307492533633076) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576115755) (lf 1135006070465789980) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 9371900865823608832078) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 104465416306736) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204357) (lf 17114783983) (lf 13959299128) (lf 1204357)) (node (lf 417827) (lf 1144021519950659638) (lf 417827) (lf 417827)) (node (lf 69823350956091) (lf 13422362652) (lf 69823350956091) (lf 69823350956091)) (node (lf 680011) (lf 1062972116733624328) (lf 680011) (lf 680011))) (node (node (lf 92918464454789) (lf 3326259) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104984289447) (lf 810727101253779472) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 94569274638376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 15571083368) (lf 1925351) (lf 1925351))) (node (node (lf 927828394321764490) (lf 3490145) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449600043) (lf 123151744991256) (lf 7449600043) (lf 7449600043)) (node (lf 100344827939107644646129676) (lf 9371810775139363586092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 114358605185036) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087049461892) (lf 123158389325848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517749035156) (lf 13690830872) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728707) (lf 109963645616186) (lf 1728707) (lf 1728707)) (node (lf 1135041812513980628) (lf 127554355527716) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 129756331606096) (lf 2483101701)) (node (lf 125906229469349) (lf 1135014321366990912) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 7600815249972386922526) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 1004396184921784334) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3522875) (lf 11476770955) (lf 11476770955)) (node (lf 129205167038635) (lf 7084306408210998558736) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 9297978760649094119464) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 81372987424776) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750796) (lf 3178869) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766697) (lf 864783491727163416) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854107422429315212) (lf 8264979113515059462196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 104463134605326) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13745439023113) (lf 116561319460892) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 810734797835190300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8117540287063797563540) (lf 109964048269376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913385) (lf 8560226090190170095654) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 13221798021) (lf 13221798021)) (node (lf 819747502366670982) (lf 14227767331) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047669808) (lf 8264952079822667284510) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 14966620196) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957888517) (lf 3408201) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416781) (lf 7084369458605781860368) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 9371864816135868874792) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 9127264264) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559501) (lf 3441021) (lf 114910844559501) (lf 114910844559501)) (node (lf 102816619602099) (lf 819754091852234776) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125265038) (lf 123157382692916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 9002803822876323872788) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550660251) (lf 1135014319085289502) (lf 12550660251) (lf 12550660251)) (node (lf 3825655833) (lf 810742494416699420) (lf 3825655833) (lf 3825655833)) (node (lf 2023641) (lf 8265096218100487585864) (lf 2023641) (lf 2023641)) (node (lf 8255266875) (lf 134151828045866) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 17046986878) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 9371783745845017919518) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1071979318270083114) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 7600977371862391160848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 7600869300864496861228) (lf 13758980235) (lf 13758980235)) (node (lf 7047274537) (lf 666609714423037964) (lf 7047274537) (lf 7047274537))) (node (node (lf 15944596496403) (lf 878307490117713936) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638579221) (lf 1144014369366392856) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858316945) (lf 112162400469046) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566579) (lf 7674593222366639472676) (lf 8389566579) (lf 8389566579))) (node (node (lf 12819095707) (lf 12080021539) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124557991190806554) (lf 954863182198259740) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385241) (lf 123159530176596) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585663037532) (lf 129754184122416) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1204359) (lf 17114833121) (lf 16375513144) (lf 1204359)) (node (lf 1466531) (lf 12483584058) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 14227767324) (lf 4362592287) (lf 4362592287)) (node (lf 614427) (lf 1004393985764278284) (lf 614427) (lf 614427))) (node (node (lf 756683911430455428) (lf 3506485) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 927820693310242832) (lf 128104447385737) (lf 128104447385737)) (node (lf 6912860231) (lf 8264952085320225423400) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 16376291444) (lf 1990891) (lf 1990891))) (node (node (lf 9346855575561) (lf 3260771) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449403407) (lf 756691601501437976) (lf 7449403407) (lf 7449403407)) (node (lf 130305886871693) (lf 123156845821996) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 134149814779916) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080579607) (lf 1597464) (lf 2080579607) (lf 2080579607)) (node (lf 1098977826827436180) (lf 1144027563506122776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135043605) (lf 9298086856935755857978) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 792724797640802342) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 134156257230956) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 954873085252239432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691372703) (lf 9297915704756752678942) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 1004410478573158414) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3440961) (lf 13624270987) (lf 13624270987)) (node (lf 1053936882281627786) (lf 9297915697060171284496) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120437257) (lf 7600896320263237877800) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956877) (lf 3375481) (lf 9731956877) (lf 9731956877)) (node (lf 864788446778294416) (lf 11274616856) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100948774286038799349235726) (lf 8265006135112823734324) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598572) (lf 130851414065166) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10330573011789929414664) (lf 138551552344092) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220161190) (lf 1008893184392282140) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729159) (lf 9371873836529263165504) (lf 729159) (lf 729159)) (node (lf 1693418338862825560) (lf 9002803834970951778346) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981061849222) (lf 1135023662652096579) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047669808) (lf 7084369466302363254814) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 1004396186532397094) (lf 16980353229) (lf 16980353229))) (node (node (lf 81000834017453136398098436) (lf 3342667) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577771) (lf 9371765723749927010320) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 9371873823335123632168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 107761266884616) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 133603213615283) (lf 954862082686615576) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412365) (lf 7084387493895012302902) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407344877774) (lf 104463537258516) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1279038238836817932) (lf 954870334661230632) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 31339638497305) (lf 819754091852234780) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728663) (lf 139651399532616) (lf 1728663) (lf 1728663)) (node (lf 16980598971) (lf 97868346441776) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133852209159) (lf 3522847) (lf 40133852209159) (lf 40133852209159)) (node (lf 57728185999397) (lf 711647907975200784) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 9371810767442782191646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 14161412144) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5301739535) (lf 3359063) (lf 5301739535) (lf 5301739535)) (node (lf 3288686607) (lf 123154966773776) (lf 3288686607) (lf 3288686607)) (node (lf 1679437) (lf 7084369473998944649260) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 90169349013516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190542357) (lf 9664225296) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412501) (lf 1135009369000722456) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556937) (lf 116560447045686) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 792723698129174564) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140077751713934) (lf 1144021519816441908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 102816351084699) (lf 1144014369366392860) (lf 102816351084699) (lf 102816351084699)) (node (lf 729161) (lf 139652204838996) (lf 729161) (lf 729161)) (node (lf 16980549853) (lf 7674701315354766327856) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1335435) (lf 17047716064) (lf 114361960628286) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 918841539252813888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576148511) (lf 1135030259721961500) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 14966423564) (lf 1810635) (lf 1810635))) (node (node (lf 900812294115631238) (lf 3424567) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8560081976655523119240) (lf 6198817656675055681552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 6863008542915004121128) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1099008066416705644) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898505) (lf 3309929) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477613) (lf 837756396002066456) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 6863008549512073887796) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 7674584203072756809742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080563207) (lf 107214463729692) (lf 2080563207) (lf 2080563207)) (node (lf 31339772796967) (lf 1144030862041055256) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007239381) (lf 9371900854828492554298) (lf 134705007239381) (lf 134705007239381)) (node (lf 974903) (lf 9002803832771928522790) (lf 974903) (lf 974903)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 6862963501421172195358) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321693) (lf 14161182740) (lf 6510321693) (lf 6510321693))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 8264916043329066860560) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 9297996775047603634216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 6494019600652427411464) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059465) (lf 3473785) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995911824) (lf 819749693805658136) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912858300559) (lf 8265042163909842763828) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 91269397528596) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269787) (lf 878300893987373086) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 819747494782369820) (lf 35737953558581) (lf 35737953558581)) (node (lf 778263) (lf 9371900858127027437632) (lf 778263) (lf 778263)) (node (lf 1693418338057388088) (lf 11408965674) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581247) (lf 100066161770526) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 1004407181648838694) (lf 778319) (lf 778319))) (node (node (lf 112709673787525) (lf 3490125) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 9297996761853464100880) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 123156577386536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 134149546344456) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (node (lf 133603213598867) (lf 1144013269854748696) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412305) (lf 102266795671606) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 129752305074196) (lf 7852679219) (lf 7852679219))) (node (node (lf 10478164980977407000588) (lf 13087637548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543129) (lf 927840484519739420) (lf 4362543129) (lf 4362543129)) (node (lf 2023623) (lf 9371954907919625748556) (lf 2023623) (lf 2023623)) (node (lf 16846315707) (lf 936845484885475376) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 819734300642705424) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 116558836432926) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 1071979318672736304) (lf 942183) (lf 942183))) (node (node (lf 113809185431691) (lf 3359067) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449485351) (lf 86863432089624) (lf 7449485351) (lf 7449485351)) (node (lf 59928820162629) (lf 9371765739143089799212) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108407095464) (lf 801717703244398604) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 83417800140907063963435012) (lf 107212987154456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 927847081589604376) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322191048) (lf 9298167919530025418806) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 112434676543674628493180980) (lf 801730897383931940) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15101075601) (lf 918841538581725238) (lf 15101075601) (lf 15101075601)) (node (lf 1126004372998078618) (lf 12482723868) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 9372081019704308629600) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 9003083061446384140336) (lf 69827243663423) (lf 69827243663423)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 115457101795695841518534718) (lf 134152364916786) (lf 77978150488493595035746308)) (node (lf 15033958544) (lf 12214362166) (lf 15033958544) (lf 15033958544)) (node (lf 35738356244535) (lf 12885426204) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 1004399483054063624) (lf 1007709) (lf 1007709))) (node (node (lf 92918464454791) (lf 3162419) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 1143993478645219344) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 9371954882630858309662) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 14966833214) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955783) (lf 3408225) (lf 113810124955783) (lf 113810124955783)) (node (lf 2886000655) (lf 102258473926680) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114947140) (lf 7822284272944942678060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 1098955282677432332) (lf 16846266603) (lf 16846266603))) (node (node (lf 98966046916740) (lf 109964249595928) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702322573477) (lf 1008916274136809496) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 105565599039546) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664461493) (lf 1044925280483213348) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 16913268928) (lf 127556503011396) (lf 1089541)) (node (lf 95119098552453) (lf 12886237248) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 6862945487022662680606) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 1071979316256817164) (lf 1728715) (lf 1728715))) (node (node (lf 5033517067) (lf 3359035) (lf 5033517067) (lf 5033517067)) (node (lf 3959791659) (lf 9371657637358869921808) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 7822239234749645635624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 6493893499862860808200) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398537) (lf 3342701) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 1144001175226662936) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 9297978767246163886132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 7674638246268285353998) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282224791) (lf 109964249595932) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855638) (lf 1144052852273938456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 139650460008506) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 1044926379994841126) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 13826023502) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019871287656606) (lf 6715425577628246376478) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241755165) (lf 1004399484933111844) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957921293) (lf 3342661) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 9297969740255699828752) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 109962437656616) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 96766150443016) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316510998665) (lf 3375485) (lf 97316510998665) (lf 97316510998665)) (node (lf 92484965266054652776169490) (lf 1008900880973791256) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297862) (lf 116560312827956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 6567833605142233874452) (lf 8523735143) (lf 8523735143))) (node (node (lf 3959676955) (lf 10940039198) (lf 3959676955) (lf 3959676955)) (node (lf 4362543159) (lf 11274616860) (lf 4362543159) (lf 4362543159)) (node (lf 1777875) (lf 9372081002112122585152) (lf 1777875) (lf 1777875)) (node (lf 8523833459) (lf 127554758180906) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 16912769148) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 8264979101420431556638) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 1004407181917274154) (lf 2089183) (lf 2089183))) (node (node (lf 918828891648401546) (lf 3539279) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062946280693907620) (lf 105562780467216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99740291179273090748661770) (lf 6715425585324827770924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 8781289767206029213708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 107212047613968) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 1008906378532012056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396576851988690042896) (lf 105565330604086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16846315699) (lf 6494001601647080685604) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399822) (lf 918841538447507508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11585104751532957909018) (lf 1144013269854748700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288981) (lf 123159127523406) (lf 6510288981) (lf 6510288981)) (node (lf 1711436586065756268) (lf 107763951239216) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1335429) (lf 17114718399) (lf 15570108472) (lf 1335429)) (node (lf 1351843) (lf 900827140340645946) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 13690830876) (lf 4362592311) (lf 4362592311)) (node (lf 1007699) (lf 1004380791624548364) (lf 1007699) (lf 1007699))) (node (node (lf 110510650499205) (lf 3375413) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402121) (lf 819734300642738192) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 6715425583125804515368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 15839420524) (lf 1990887) (lf 1990887))) (node (node (lf 927828394321764486) (lf 3514795) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449436175) (lf 229400) (lf 7449436175) (lf 7449436175)) (node (lf 114912724082885) (lf 109962706092076) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 127552744914956) (lf 16040943819) (lf 16040943819))) (node (node (lf 116560313360516) (lf 286744) (lf 116560313360516) (lf 116560313360516)) (node (lf 134152566751396) (lf 1144026463994478616) (lf 134152566751396) (lf 134152566751396)) (node (lf 1990867) (lf 9298059835337991585850) (lf 1990867) (lf 1990867)) (node (lf 1135041812513980596) (lf 129753378816036) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 134154378182736) (lf 4630585349)) (node (lf 99517413499013) (lf 1144021520621748288) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691405495) (lf 7822176178857304195102) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 1004399483456716814) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 129205167022219) (lf 7600815242275805528080) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729796874311) (lf 9371765736944066543656) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 6125057697579801018376) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750792) (lf 3195253) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318390276241) (lf 918826688060915736) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707854109071898083468) (lf 102266661453876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 107761669537806) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759301641) (lf 123158389325852) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617327796375) (lf 819741997224149020) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 112163071557696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913337) (lf 792726996664057898) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7231862348606289805445) (lf 3195157) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981128999074) (lf 14227767363) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1441187619047669808) (lf 98966650126366) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 1004407181514620964) (lf 16980386013) (lf 16980386013))) (node (node (lf 42334217805837) (lf 3424585) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 8264961079325340647440) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 8265069178910537269288) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 855758700152291336) (lf 7047274567) (lf 7047274567))) (node (node (lf 11879456905) (lf 3473789) (lf 11879456905) (lf 11879456905)) (node (lf 100617462112403) (lf 837768490630152216) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092016033906830) (lf 9298167918430513791028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 97866467393556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627475) (lf 1144021518340046878) (lf 12550627475) (lf 12550627475)) (node (lf 35737953542185) (lf 837764092583575580) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777815) (lf 116561655005256) (lf 1777815) (lf 1777815)) (node (lf 17114833147) (lf 9002866885365735079978) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 17047249022) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 7822284265248361283614) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 96762593738800) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17043571204107) (lf 3424597) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062946280693858444) (lf 112159850332176) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15772278987) (lf 8264952087519248678956) (lf 15772278987) (lf 15772278987)) (node (lf 7047028777) (lf 81373255860236) (lf 7047028777) (lf 7047028777))) (node (node (lf 46731190509587) (lf 900827137522073616) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864371) (lf 954865381221548056) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573321) (lf 113261912113206) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679253) (lf 8560036937906308562980) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546511) (lf 12080930868) (lf 10671546511) (lf 10671546511)) (node (lf 105015911276715) (lf 1008906378532012060) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 9298167936022699835476) (lf 6510288969) (lf 6510288969)) (node (lf 16980599029) (lf 130853695766576) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1335431) (lf 17114833089) (lf 1098982770468175928) (lf 1335431)) (node (lf 1351717) (lf 12482797626) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 1135023662652096540) (lf 8523358271) (lf 8523358271)) (node (lf 1007643) (lf 1004396184787566604) (lf 1007643) (lf 1007643))) (node (node (lf 900799099506311300) (lf 3522869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128104984289417) (lf 9663905808) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302181895) (lf 98967321215016) (lf 5302181895) (lf 5302181895)) (node (lf 1925315) (lf 1071979319612260414) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854093) (lf 3309923) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449600015) (lf 774706000279355416) (lf 7449600015) (lf 7449600015)) (node (lf 121510062301381) (lf 9371954890327439704108) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 7674701295563557027852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910023) (lf 138551552344088) (lf 1677910023) (lf 1677910023)) (node (lf 134152566636692) (lf 1008922871206674456) (lf 134152566636692) (lf 134152566636692)) (node (lf 102762974726248130400632900) (lf 9371873833230728282170) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041811574325428) (lf 96768163708966) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 9003083069142965534782) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 13423370312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117047) (lf 9371702681051725103134) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 1004417075643023374) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476885643) (lf 3506497) (lf 11476885643) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 9371702673355143708688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 7822257249148155150376) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 6494001586253917896712) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015053) (lf 3408249) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995944616) (lf 1134999473395925016) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644900102929465358) (lf 105565196386356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 134149948997646) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330573028832560988180) (lf 139651063988252) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107989974220161174) (lf 10603446300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974937) (lf 8265096213702441074752) (lf 974937) (lf 974937)) (node (lf 1693418338862825528) (lf 801734195918815274) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 175926222979120) (lf 7600878300367170224158) (lf 175926222979120) (lf 175926222979120)) (node (lf 1135030266232471756) (lf 1004399485067329574) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 95117487743115) (lf 3391821) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 7084387473004291375120) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 116559507521576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 114358336749576) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816619585683) (lf 1008905279020367896) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523155985) (lf 7379535399074901999670) (lf 44535523155985) (lf 44535523155985)) (node (lf 139654017663182) (lf 107762072190996) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10478164980977407000588) (lf 954870334929666092) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825639465) (lf 837768490630152220) (lf 3825639465) (lf 3825639465)) (node (lf 1827015) (lf 113263388508236) (lf 1827015) (lf 1827015)) (node (lf 17114816755) (lf 9002812845468741419056) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13745036271621) (lf 3178789) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112224777) (lf 756683904919994384) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 109961766567966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 14966718512) (lf 1843421) (lf 1843421))) (node (node (lf 2080497675) (lf 3424599) (lf 2080497675) (lf 2080497675)) (node (lf 7449485355) (lf 138548129792016) (lf 7449485355) (lf 7449485355)) (node (lf 59928820162635) (lf 7600878308063751618604) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108541542600) (lf 93467883945996) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801155093) (lf 13087408144) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 1144016568389681176) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 9298113876334496874550) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852564565) (lf 96768029491236) (lf 7852564565) (lf 7852564565))) (node (node (lf 12953313425) (lf 837769597188259894) (lf 12953313425) (lf 12953313425)) (node (lf 138001260109995) (lf 864793387331960860) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 9372081013107238862932) (lf 5973286937) (lf 5973286937)) (node (lf 16980484317) (lf 9002866888664269963312) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1597579) (lf 17047716032) (lf 129755123646526) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 954868685058244672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 16912449564) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 950363984375562252) (lf 2056413) (lf 2056413))) (node (node (lf 900812294115631236) (lf 3506487) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1044928033423917192) (lf 6715326490739862650896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512007) (lf 7084369471799921393704) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 6493884492663606050824) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398543) (lf 3342697) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288702993) (lf 954849988058529816) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629957) (lf 7084369478396991160372) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590572) (lf 91268994875406) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3691241495) (lf 100066497314844) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930791) (lf 15033171992) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237781) (lf 123157785346106) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800631) (lf 97867675353126) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 11074084997) (lf 11074084997)) (node (lf 3691323431) (lf 1008918479804039244) (lf 3691323431) (lf 3691323431)) (node (lf 140200551866527) (lf 7527046288075924013086) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820749) (lf 1062972117538930708) (lf 6241820749) (lf 6241820749))) (node (node (lf 15944059559947) (lf 3195205) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055131661) (lf 94567664025616) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527523827993837576) (lf 9371783751342576058408) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443613413) (lf 93467615510536) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879456911) (lf 3506553) (lf 11879456911) (lf 11879456911)) (node (lf 864788446778294416) (lf 837764092583575576) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405666967695) (lf 109963242962996) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 6567806583544469602324) (lf 1957999) (lf 1957999))) (node (node (lf 2080612379) (lf 878301993499017246) (lf 2080612379) (lf 2080612379)) (node (lf 31339772813337) (lf 837761893560287260) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 123158187999296) (lf 974919) (lf 974919)) (node (lf 1693417238545760312) (lf 1098971775351849002) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581233) (lf 9297978755151535980574) (lf 1581233) (lf 1581233)) (node (lf 1040479) (lf 1004399485335765034) (lf 1040479) (lf 1040479))) (node (node (lf 112711552868493) (lf 3539277) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 9371783738148436525072) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 9298167911833444024360) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 9002947931467330224136) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 837769590141796376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 9297996782744185028662) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 134150351650836) (lf 16577896691) (lf 16577896691))) (node (node (lf 1279072873654419468) (lf 1144008874291871788) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 3825541145) (lf 954862082686615580) (lf 3825541145) (lf 3825541145)) (node (lf 1630359) (lf 138552156323916) (lf 1630359) (lf 1630359)) (node (lf 16846250171) (lf 1044931877552980016) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 837748699420622864) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 9298113863140357341214) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 679992) (lf 942187) (lf 942187))) (node (node (lf 87420906365063) (lf 3391835) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259855) (lf 92361661317144) (lf 4228259855) (lf 4228259855)) (node (lf 44535388872717) (lf 8264979109117012951084) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 97865930522636) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 107213658325016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363446580124630417428) (lf 954868679756480536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8265082710607389065360) (lf 9371954895824997842998) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104664576213) (lf 97867541135396) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12886196368) (lf 954870335600754742) (lf 12886196368) (lf 12886196368)) (node (lf 1126004372998013082) (lf 1135009369000722460) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272265) (lf 139654889193596) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529118) (lf 11945836594) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 1106053) (lf 17114816751) (lf 12751192120) (lf 1106053)) (node (lf 303139) (lf 13087719478) (lf 303139) (lf 303139)) (node (lf 4362592315) (lf 918844280247222300) (lf 4362592315) (lf 4362592315)) (node (lf 761883) (lf 122604673761288) (lf 761883) (lf 761883))) (node (node (lf 110510650499207) (lf 3277107) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 711647907975233552) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 138549069316126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 13154017348) (lf 1876163) (lf 1876163))) (node (node (lf 711647915559436422) (lf 3440993) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449436199) (lf 105557411463192) (lf 7449436199) (lf 7449436199)) (node (lf 100344237589254090412032012) (lf 8265006130714777223212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 104463000387596) (lf 15906726091) (lf 15906726091))) (node (node (lf 116558232961156) (lf 112163272884248) (lf 116558232961156) (lf 116558232961156)) (node (lf 134702322573461) (lf 13422362648) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 9298023806540972556346) (lf 696403) (lf 696403)) (node (lf 139104664330421) (lf 104464611000356) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 872488965) (lf 3162371) (lf 129755526299716) (lf 872488965)) (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341879) (lf 7084306415907579953182) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 1099000914021089292) (lf 2056403) (lf 2056403))) (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 7181131819) (lf 6715371526736136437776) (lf 7181131819) (lf 7181131819)) (node (lf 1646665) (lf 8264961092519480180776) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 78074452492296) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035244958226898321416) (lf 3285391) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416572945) (lf 810740295393411096) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707800064226900869260) (lf 9371765743541136310324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 9529917454) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159239) (lf 112163272884252) (lf 12282159239) (lf 12282159239)) (node (lf 93696104703966975552176150) (lf 756691601501437980) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 7527172407557188288576) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 104464745218086) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 3440913) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 1008922875703066708) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581121) (lf 6862999530218191224862) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 122606552809508) (lf 8389369885) (lf 8389369885))) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 9371756716550672252944) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 8265060171711282511912) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 7010555456314998652936) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879456909) (lf 3391869) (lf 11879456909) (lf 11879456909)) (node (lf 92487031301390908245950482) (lf 11543085080) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191291231262545068174) (lf 9298113875234985246772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 792714902036152340) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671579283) (lf 13087522846) (lf 10671579283) (lf 10671579283)) (node (lf 31339772715033) (lf 1134999473395925020) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 112163608428616) (lf 1827033) (lf 1827033)) (node (lf 8523833451) (lf 129753781469226) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 16913031292) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 102265185058846) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 1044957720505810986) (lf 1826975) (lf 1826975))) (node (node (lf 918828891447050372) (lf 3211601) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 7527172381168909221904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 7084360466799689891884) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 878294295977984016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 12214255640) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 9371810780636921724982) (lf 114912858317001) (lf 114912858317001)) (node (lf 9224480056519836713138) (lf 747687701855387684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777367054) (lf 954870335466537012) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11585104751532957843482) (lf 837769590141796380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973385289) (lf 138552290541646) (lf 5973385289) (lf 5973385289)) (node (lf 1711436586065756252) (lf 114361021104176) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1597573) (lf 140204578824383) (lf 15838576696) (lf 1597573)) (node (lf 1368227) (lf 1008913531397734458) (lf 1368227) (lf 1368227)) (node (lf 35738356211743) (lf 13825064988) (lf 35738356211743) (lf 35738356211743)) (node (lf 679963) (lf 1004384090159480844) (lf 679963) (lf 679963))) (node (node (lf 110512261111941) (lf 3391797) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121808009) (lf 837748699420655632) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 6862999535715749363752) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 15839518828) (lf 1892547) (lf 1892547))) (node (node (lf 927828394254614662) (lf 3539297) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228177935) (lf 138546786828312) (lf 4228177935) (lf 4228177935)) (node (lf 130305886871749) (lf 8265096202707324796972) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 129751768203276) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 1335320) (lf 1237015) (lf 1237015)) (node (lf 134152566751380) (lf 1008919572671741976) (lf 134152566751380) (lf 134152566751380)) (node (lf 1728659) (lf 112162668904506) (lf 1728659) (lf 1728659)) (node (lf 1135041812513849524) (lf 134151425392676) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 129757942218856) (lf 1409392645)) (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691405471) (lf 8264898036627138740254) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 14966439950) (lf 2056347) (lf 2056347))) (node (node (lf 10403045515) (lf 3375425) (lf 10403045515) (lf 10403045515)) (node (lf 837764100167843978) (lf 8264898028930557345808) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259986953) (lf 7084387486198430908456) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 6493992579054663139336) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605734408) (lf 3309941) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 927833887449874456) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028331806735) (lf 9371783757939645825076) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 114358739402766) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759285257) (lf 1335324) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418983) (lf 837756396002066460) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 9371864829330008408128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986815033) (lf 96768432144426) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1105927) (lf 3293461) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 14228676692) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926223028280) (lf 9371756724247253647390) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 1044957720103157796) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 100065222246416) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 113260972589096) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 1044909887320424456) (lf 7047274535) (lf 7047274535))) (node (node (lf 14026940553) (lf 3506557) (lf 14026940553) (lf 14026940553)) (node (lf 133602945179827) (lf 864790088797028376) (lf 133602945179827) (lf 133602945179827)) (node (lf 1712209) (lf 138550545711156) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 9932570644) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550627467) (lf 878301994170105896) (lf 12550627467) (lf 12550627467)) (node (lf 35737953542169) (lf 11543085084) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728711) (lf 123158724870216) (lf 1728711) (lf 1728711)) (node (lf 16980599027) (lf 9003083058147849257002) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122313) (lf 3473695) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 1144052856904466556) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 105563719991326) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 116010288349232) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2080514063) (lf 3490133) (lf 2080514063) (lf 2080514063)) (node (lf 3288686631) (lf 113259361976336) (lf 3288686631) (lf 3288686631)) (node (lf 13893197963) (lf 98967589650476) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 7674512144379207122956) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944596496389) (lf 918841536031588368) (lf 15944596496389) (lf 15944596496389)) (node (lf 29140480991253) (lf 1008908577555300376) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858284177) (lf 9371873831031705026614) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389566565) (lf 93469494558756) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819095695) (lf 13087703092) (lf 12819095695) (lf 12819095695)) (node (lf 105015911276699) (lf 12214255644) (lf 105015911276699) (lf 105015911276699)) (node (lf 794713) (lf 9371954912317672259668) (lf 794713) (lf 794713)) (node (lf 16980599021) (lf 134152230699056) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1597575) (lf 17114603713) (lf 936856480001851448) (lf 1597575)) (node (lf 29140078370853) (lf 13087752250) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823350956063) (lf 1144030862041055260) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 1004399483322499084) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 792726454291169416) (lf 1134986279256293392) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 98531217785703672605851654) (lf 9297969753449839362088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 1062972120760156228) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898509) (lf 3342691) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 810734797835190296) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 138550008840236) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 9002947933666353479692) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 139651063988248) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 14227767320) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 116560715481146) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 7674638259462424887334) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 1135017070347386952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200686117023) (lf 6641602572536254922782) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1062972117136277518) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3522881) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578863022218) (lf 6641602564839673528336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874249) (lf 8264979106917989695528) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 747672308692598792) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956873) (lf 3424633) (lf 9731956873) (lf 9731956873)) (node (lf 97318323159184) (lf 1144006672784883736) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644900102929432590) (lf 9298023803242437673012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930401964) (lf 8781505941087655018510) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10330573028832560988168) (lf 810734797835231262) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974220062870) (lf 1134993975837704220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729111) (lf 116561118134336) (lf 729111) (lf 729111)) (node (lf 1693418338862694456) (lf 97867943788586) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2617368583) (lf 3473689) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 1144030866671910996) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575601) (lf 7822239229252087496734) (lf 12953575601) (lf 12953575601)) (node (lf 1826911) (lf 122606687027238) (lf 1826911) (lf 1826911))) (node (node (lf 112709673787531) (lf 3440973) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 8264979093723850162192) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 9298113868637915480104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 127552476479496) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 12080021528) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 7527109351664846848054) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017630414) (lf 114359142055956) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1279072873654468628) (lf 1008900880973791267) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 3825639449) (lf 864790088797028380) (lf 3825639449) (lf 3825639449)) (node (lf 2023647) (lf 116561923440716) (lf 2023647) (lf 2023647)) (node (lf 17114816747) (lf 11811618864) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061833) (lf 774698303697911824) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 112160789856286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843417) (lf 1004407182319927344) (lf 1843417) (lf 1843417))) (node (node (lf 5301854223) (lf 3490135) (lf 5301854223) (lf 5301854223)) (node (lf 4228259879) (lf 139647641436176) (lf 4228259879) (lf 4228259879)) (node (lf 42336231399437) (lf 8264961094718503436332) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542568) (lf 792710503989641228) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46731190509573) (lf 1135014318145765392) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 900825483422728216) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 9371900852629469298742) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852433461) (lf 7674638258362913259556) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100797073) (lf 878307492667850806) (lf 15100797073) (lf 15100797073)) (node (lf 855786745484361882) (lf 954865381221548060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 729113) (lf 138553498501216) (lf 729113) (lf 729113)) (node (lf 1139548161054703836) (lf 8560226095687728234544) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335443) (lf 139654889996480) (lf 130854635290686) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 954870336271843392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 17046683676) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 1004407179904008204) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3522871) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881915957384) (lf 7084261372214724771856) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15503843527) (lf 7379517376979811090472) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069))) (node (node (lf 26939175837705) (lf 3178861) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477609) (lf 1008893184392282136) (lf 4362477609) (lf 4362477609)) (node (lf 130305886822541) (lf 7822239241346715402292) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 93468018163726) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546515) (lf 107214597963804) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680295) (lf 1135030259721961496) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 9298167921729048674362) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783987) (lf 11140530214) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 13221568645) (lf 13221568645)) (node (lf 6912663591) (lf 13691805772) (lf 6912663591) (lf 6912663591)) (node (lf 140200551833759) (lf 8264916051025648255006) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 1098994317488193556) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957888523) (lf 3227973) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416811) (lf 9371720687753653223440) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877768) (lf 7379562412976084877352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 7010528434717234380808) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026940559) (lf 3539321) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 864785690750451736) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 112162266251316) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438324303) (lf 765693304271880212) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1946378259) (lf 918841536971112478) (lf 1946378259) (lf 1946378259)) (node (lf 3825655861) (lf 900812289282998300) (lf 3825655861) (lf 3825655861)) (node (lf 581655) (lf 9371954901322555981888) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 104465013653546) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061863) (lf 1135030264486920288) (lf 31339370061863) (lf 31339370061863)) (node (lf 1597507) (lf 9371765731446508404766) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 11409186858) (lf 778271) (lf 778271))) (node (node (lf 112711552835717) (lf 3359055) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 7379562399781945344016) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 9371954888128416448552) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 78074720927756) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 864791188308672536) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535388905489) (lf 9371783759039157452854) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846332147) (lf 9002893894868871446548) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 1144021519279570988) (lf 1302559) (lf 1302559)) (node (lf 94298575369917379513745432) (lf 1008905279020367900) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023575) (lf 139651667968076) (lf 2023575) (lf 2023575)) (node (lf 9372081034555501134010) (lf 1071953475719856176) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 79790579942186610048679940) (lf 3162407) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 864770297587499024) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125908377215173) (lf 9371900839435329765406) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 778296) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 3539291) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600049) (lf 94560953008152) (lf 7449600049) (lf 7449600049)) (node (lf 59929625501773) (lf 102266124582956) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315742763) (lf 9002812825677532119052) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371454885892) (lf 107213926793240) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716797751741530132) (lf 1008911876090232856) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 941365585509941392) (lf 138550679928886) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664576181) (lf 11006312484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15033680016) (lf 1008913531129298998) (lf 15033680016) (lf 15033680016)) (node (lf 1126002723126591642) (lf 1144016568389681180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123159866671304) (lf 122605076635662) (lf 123159866671304) (lf 123159866671304)) (node (lf 14093884496544902398014) (lf 1062947375842525234) (lf 14093884496544902398014) (lf 14093884496544902398014)))))))
set_option maxRecDepth 524288 in
private def p39630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5434e51b98082061400c80e6a2ff16343ea876690e321c48bf8450a36f0c347f651b58cca1f6421e8810a36704042a351b18b12193c2d651af8b1216b28d6c4790b5146ae2b584e70a4946a645a913d03c9469e35a8732a34b01bc0db51a38b1216a28d0c90d12150d760b0835ca33f070c0eb519d83ae466e42f8852a25706f40c9912b03c5418e83181b4813b12742f0409b8136001c04e519980f212ea8cbc173228b161c8a2519586960fda8c9c7c30fcd46461a09000a31f0d2c1fd518d877a0e928c3c65d230d462e4aa8902a28f19748a3518990d2078a8c3c66f120625548a3c86912a6451a8a4c647229145362f585872299227e45c889ea30b41148c1c44f2303242c8bfc90d116945f60b4838a91d7453c475517b920645e64aa8952a2ef0d2c1da5175822607528b9c65d0f3a10443ff5171920641128b7c65d0f3a10a43ff5149882e45228b6c5f10cdd45ae3ff916992a625548b3c8af089d45963e1865f033a0d0420d83e5114e252443581e2a2c7126426d5161a0f61f9a8afc949128d45768448598a2b7197c20481c503c545664a588ed0b31455e4829044a2ab23bc486894f0fcd23b649c88eca2a7161c2f28599211241128a8c65d0f8244b43ff8947229f25244ab514d8b3206d48a5c8eb1292214a8a4c65d0f8244b44a3894910d6255c8a3c1e30b821ffa8a2c59911da24e443081d6a2871f9c337907ba0f6251a8a0c6150fcd44fe3b487e6a27b2434438485f9292217a89dc7b72273242c486893ca26f103c8279135889e44ce434913192aa22ba897c7a5076944b63e087e6a257075c894c869224f255442e5125892212ea10ec0370439448e32784790b5544861ed85f7036d447e277906ea23b02ac39d46e38dc61b842f0511b8e1e1d4288cc6930d2e05941b151178d2e1a2c02f824ea22b01040735113927a21664868858a2231b0c2d38794a21f1adc37b510d8e1202ac16c82b49107220c43b50df8db6437a885d0ef05c503a605a863081cb039400480e8a1771b7c38790bb04a5442638482b0a20f1ad4882c6db05161bda87ec21321f9440e361878ca2031b6c1458924a1ff041c03185e0a1fb05841c390b6a1f719242d650f981620aca87bc255067543d6230850308ed43ce27980ce9187240446150f181ce43be28985210c6143b60b090eb80820612874c2d105693b0624e80228e3b0bcc76046fd8dfa1c72873c5fb0bc1439602485a70315422e024908aa1c71c0c39950e1839e073401150df80ca094a41fc943107d43763498750904f209c00250db839a0fea496c6c10e6524664968943123143662fd85aca1af14742878630910b2504442492f836e20d641a885a92432034220482f8c5614a20bfc77b02fe20bc497491f8dfa1b2c38e867f123e250448848bf9a7a1bb464a448d88ce1232414c06b0bc11c8645f882912421c82492c065049d220e4a18882906720cc492487f928221fa86ac20d00961b1c11b50d38daa1bda868c46900ce150c36e84a4a19f1cc4866c7050e0e18c2124c69d0046092434e80230f4e432e0d383b6a193083436287610472002c1b050bd8506083486382350d021a0c85e50c7800e0024127868b0565431636d86f6910f1c24159482b9056221a861c46700961b1c24450c1901a208a427c46700961b1c245417d82fa20be417884ea17f1c2439a50bd849e42ee00882b28a5b17341db45278a5a186c2934923924621064808840a173247c38f50b78ec20d8a498c20d00961b1c11a4879924224c443c42218d5a00d411050b58e2602dc15a50b381621cee38782b28e6f1cdc341873aa163255443450af8daa4152856c6d50de942ae35c86f4821b170c436893911e9042e0858011021942a63b083850f21429e1ec83c507b62ca2763c3c907ba2d7a75fcce10ee2335275dc29f052e1aec37a4ea9816e18c2752c7610d6e1e2a751cea51d463afc1798ea89d470bf41788ea29d4b3b1c75283091d7542960588709056d428e36f87030eb142863cc87bb213f114c84ec937127222ca37dc6fb18e9233e49488ce8df71bb461846f98df61a0437c509b8cc216242fc85e09d67098c12b8eb2a13319842b484e70a8d41c63319070899f133c26185e0a12f1c3c3a94e1d9c3a387c2f050958e220aca849c665088a3932848c7dd0fb61a72847d05703e642360e4802289bb126c24e825289af13742e484d6a117119c2d386c309191c2e386870b0c6142264829087929223aa842c6410b2e420e0ea88ed210324e4430507f8c760754336907d90be41ee4a48904a0f3138428350778bfa15b424c906f20e6136c27686d50ea116ee2e085bb0ffd41d6331849909ce159c2a350738cc215b4838c4990a9541be24c906d8cc215b42a3506b8fa61fda834c7d90eca0d8a833ceb51d86099c76447578e1e0ada3aac7570d161d52832c1b720c721a44aa8850a0c3197c0e287c903ca417e3ff905d90e224344ae505b8bc21e9c34e505983860f92473c7130c610fe645e894311cd0fde1fc862f07ed415e0cf81c703e5415635b86f4a0a70f4422750518e461ca434e504f8cbe06f4823504d8e4a1cac34e504b86820e92824c5f707961eda823c40f2085411632c85e50c6a19ba821c19d03c5410631b85610a0d19ae2f8866a815b02a40568630a07f05841b0503d840e087281dc04101c5) (ReplayFast.packedGroup 6 0x10748f1508d838e4232949c1490a454a462f787c90846461a8d9c667093215bc8d9528f8f361eea91fc7c90cba48fa924c0db0045165e2c385969f031e643e492488783031c0ec425184a234241e08c8b10263e0468c45a98b52341c23f8734a51b05c4945d0d908a93e067c08b46a51305c432092878eee4532942c641250705cc8a6521b8cbe486a940c5c10f75499e42f88b0913721b449c889b24cd34363768d0ca46f191491b51458c82451293fc20d071949f63f88526a4f705e48a25279808e061a93bc61f0fed23be1c688ef071d48ce1b981d687830f046894f81882e1e641ec865f032617dc7c09232a4eb2224416c005120220b2939c63b037a473632f91cca4e30fdc937c1cf0e77084439d526d832606d2932c7830d39498e0e7920189d618c21e0c2511a12322c1ec8413078147be03b81b6a0870d2c1c64abf8cbe10a48214ab98b0e05a42cc48ef808e08d2199c65f23dd094612883331881237e48688ee909722e4425488792aa237a199cd0919160f64199474f8daa1d3a199c8871a12322c0fb831f06663f6440984151a31225e3e9918e910f322c684864d0fa6100c21e843903ee07bc18f83331e420c7c73786610cf2114c7ed88af12aa225c443811702363bdc76180ad14ef00e4070488794ee2ae455f8799032e47d20dcc211110d06c60dc85b7036147d62139266a35b05a48915181a41622ba891c6150c0a075a86cc1b52167471445950678b0e17a40bc87770c821662683c589235934162c491229a0722dc22a4ce78cb247ac8c0905287830c7c59f425184a20f046204b3f8cb248021e0c7d3087a072c1fd82131d9a2cfc6738c8b078233da679c47f0b51339e59f87d3087a072c1fd82131d9a339a1e0c3c1063e103419a8fd899cf19648f5890b121a22d464583d9063e114c2068cf8967f341c3e981cb087a0fec1098ecd19e6196464585ef07922cfc0cb8ce710aa24e448391ce99cf06d40db816902e205cc03e8ce71a0a340c7b4c5890ca21e1c86c4ecd8f4a42cc8da4d0b882a114a61fc5eb23e92aee7cc827d20cd094664582511a16345455bc3d90cb247ac485890d116a0c7c22a4251991634249328251082a197461f91eb1216243445a832787b2498a128c65d0fa6072c1fd83fd04260cfc1289243069610540588c8b07b20c9c09b813d05663b347ec86830d1609b41308233124a3da2193cc8b156e22d4486890b23d62aec19383331fc52ade1ec905308a60c9c55b4251882a0942935c06f09b5094664583d90f3219741288cf7168a17dc0cb83a5112e3e064aa88af1266214422987bb04f606da128c3d90bde47ac485890d116a24f422987bb04f6098c1378ecd1f423e0402f8251007a1a0411a5269916e114a933c23d07514996201865d19160f6418f8453116a243448591eb1a25480690091eaa4c70c7c2295261832e0e9c13481b6a4bf1f0c3cc9250a4bb05cc0eb525b8326496620991358cbe44d292bc7990f8210548b549478f6e0ece1d98946a26710240c9844f2266456a8d4c65f064603bc8d48450a4ab457c45852538c8e05c48ec919b036942ce3ec843b039642cc92152518846417e32e905ea46317dc918524f8366420632280c710aa42040ea524d8bee191c2c381730ee21664925d2130f6d45ae32e916aa49317bc32c863b0cde240c4aa8953247d491e3e09240a443161c0b99220a48b060c0c08022a487199c0d281cb03e549063b99142a47f10843ff523d8386476291dc5dd0bb60ed291cc6510fed48de06381d4a46b139c318513b8bde41143bb913aa3cf196431c87c123cd48ce434895303c618543ff5231836a444c3db522f82f219043bb91448767252449a43b18762177c1d9522d90ca24344a7522b8c8205cc0c9914ca4531f0c913c7730fcd47768ee87b2a0bf417c0f152258c3a187c1fd52238b0e48863b885988b5b16243c385aca43f191c2fb8771232d48763cc840b22d5486e0f1913308a548668988450a42f101c2275215887645da909d087126948461e887770f6d45463cc9150a28719642f786392285483e1d283e511332264906c949114d482e4aa8896a41324d43db515d8b0e18d4822877722b9481e8bc893291e7255447985c2a40b1e7c3d1869ca40718548b95201a302114a8ffc61522dd22de45c88b6a3fb256c471c92911c547ee0b98771229947e603c81b6a3ef103422751f1837a197c8f851f582e606d28e1c65f0852470a8f9c1bd0cbe17bc8f8c63b0cde240c4aa886923df109482151ed8ee61eda825c79b077e412a8f5c5ef0c7619ba8f4c6590f361f2420e91e78ffe45ec33750b3a1660ff28f2c405089d245e19f83cb0749056e351867f122e22b444582fb07460ea40ad8348a3c70d0482c51e186960e3a8efc58d0c6147762de84bea3b71f048b751d982e2075a8a3c6bb0465449e0de87c10846075c8939146a3af449c4a951d5838e008a8e1c7c12386410a8e9c5ed0ac619b28e8c95512a645ca8e7c63b22d943ee2c490faa39b45b40c9890f03c621ce45c8872a39724e444d51c98c7617c48b681b5238f241c8e2c93910a9470e82e916ea26b44d40f151c19292251c3f451bf915e22d44aa890d10d2242c0f186070cdd45a6208916922e544c68988952a31319640e2866d120625540c9841f2311462e8c58868a37b14f43a951bb8fae)) (q (ReplayFast.packedGroup 6 0x4cde24c8546a66b065c1e581b6a6671e648f35331892214ca997c5cd03e54cb635e8732a65713a43185153834e454a994c95d264f44f40f3531ba63623a293ecd0708f249f2841c64702e6420c9105325885649ca991c193037a0782990d0890b294c7e31d866f037a4c76481931ba162078298cc5c103654c5e8bd866ea62b421c482866ea62703ac29a53118b2e421c987c9050cd9067e0cf8022a61b1e64985c7c10ffd4c2689187e6a60f252c3f3530580de06ca981c7870b614c061a68166a5ff1b0c244479589ce15123c7c7950d0a1e3a904c5eb0ee218fc2cc914d210e170490452fd8f92106c82f48838f3617ac2c387710c7e4124499893511e6421c25585948653220c19452fb89c214ca97cc6130a654bde353903ca5eb16c4861839491ef20b447b52f3895e23ca940d1c511ea17dc9408c3ea5e3191c8c952ef8bee05cc91092eda29606ca975c13701164212865c24321954ae63cc87c125714ba63b89048a5c3012c3638238a5b742c44818672a5af17dc33952b589c214c2948c85f12714a3637382a0a4c318ec970525f86960ec28fac4e70a8d47ae38b8528a3d3471c8e751d3878e4b5a8e4c03b007e16aa8dfc76902d216ba8cbc49b0d39462602385aea2a70684011512b878e4982893c65b25b516a62c485a8a2130f3c94650f58c724ad2874c647224d431e32c91c8a17719648df50938cbe44aa847c641232d4216333908ea0ff161c84250618cb241fa763c1c524bd3ace0e2929092ab1e748fa49498be246224a1c63522a525062f791e89273191c8ec49378cce424a494c42320c1249e32c91d2843b1acc10e491d8c8e44b248ac65923d51bf635086fc922708448844911842243a2486c6ab21e9240610890ba91ff0f6476348fd84c23aca45cc211218d0886103822083cb197c0f246738cb219ca1a3c20b068d0d261058348868b082c1a2447388c211ca23ac46108e911de23084768437081c10d45338cb614ca2ccc5870b3116562c385948ce3196433847ff8cba1ffa0f0c65f03c1079e32f81e69003197440047fd8cba1ff2402c65d100914e632d85388a6f196c29b45318cb614c229ac65b0a69087e103821e8433081c10c48ab917222aa44ac8b91129231e48688c690cb243443248bd928622f2426c943109921de4a1887691b324a446c484992522122464c9391191220649c888091eb24e449b489192722242469c94911a523564a488d4911f252444748ad92aa23d2452c9551149139645684e4906322b441848fb915a2472462c8ad1189125e48084969077240441d48a3924e228a47cc94111f1209e4a088268cff244c33f48f9922219fa47bc9150cfd185e47f861691eb23ec30b48d391fa185a2e1c8f90b85232647a85c2918f23dc2e144e591a6139224bc8c7092d20c64648496800b20c400252e78f3249463e481c524a14b96367824184120902971c19d03c7197c0f152e18be219b632c866c9a0f17ec3278d069007197440150498f364122823c65f208d33ce3288cf286bb084c1ae50df841e437a87cc21121f124961078924a23b084488e50a584224292854c6c5215142de10990b6a1930e1486444dd841e137296fc6df212d42561089094a0d3084c834475784221d5a11cc20d047108de1068236890f119c243448b88ce122a3b3c58d0ecd059e2c78166846708341194235841a08d2118c20d0461094e1078252855f0844157424f841e093a126c20f0499092e107824a8b6316242d845ab8b1216aa2d7c5890b5d13c623584f08913119c24445478cc6151a252c46909490ade10882b68563084415842b584220ad2159c2110565152633185488a8b198c2a2454b8cc6152a2a6c6630a992046332881086c7084c1b1436584260d921b0c21306c10d7e109835ea07f084c81f52438872490a8bfc79f22fd4436108910ca203083c88050b5842242d285ec2cf2179415e333905683e7199c0f952dd8936178296dc1e10c2614ca96cc4990ade136a96bc1970cd717c432c81b7238e19aa96ac4e70a5124be497890ea5a7481c3db52d18072024a967c23d1d6d4b360cb83a899e716243c18cf2a50f05d494352cb8cc612642f052c9884e479a963c37906f63dfa962d20d10d54b0e21c81a50769242e3bc890aa583191c8cf527b8ef249ea8b6c1bd2385236e48688da9217161c323890aa2b3237c4a7490b8fce05e48ac48558cb245b44858907121a24e449e8855253d473e32c91cea44317dc3239220a53f17dc1ee807d0dda4a7a434c95510d20cca93dc64724f519be32c866ea57f06f419952b58bde4ad295ec7c322854aee8ce81b0a4bf064c92f52b98856417a95bc64b0ad2148a95ac9470fcd4ace32f819303c54ac63208173233d4abe5a381731a21451e106914684a3342412892af1026344a957cab719154ab68988452a55705a48d742519a12322c1ec8d0904a2487468c425184a233fa954c8af08a11f463e887cf0d394a9e2b58522a54b187c31787f6919b24e446652a3a38e06c2468c855127222cc227485b90b612ec45c88d090cf22e443352a18c8205cc0d8919b233d4a7e94081b6a43b19743e4921ca53b1eec499895392aa19744a987fea537218494cd1c50361453e3e4865d083a1e743ff48a78f3a4a5491f914f114d4a5e31d87c90386108c8c3d1870b6e16d482f52958f92) (q (ReplayFast.packedGroup 6 0x1dcc94a54d38ee61dc46a154d1a9a25354a698faea9ab0aec1638ef4a9a70b0477c54d19eea532ea658f6ea99f0aec1648fc6a99b0b0c7f554cb857a3bcaa64c15d0351531e02394c58d8a08e2a5fc5ef297d530e0c99063256519ae03c866aa73701e49cd54c18c0a19baa5fc5e90bee2e5236cc6d90dae1782a5ec6350b3152eea41866ca9731b041708238a96f065c0da54b58eee18f49d254b388de165aa58d159225952be1959094a95b1dcc969c7c125a61ffaa55c7b7227219b2a54c7990f362daa6bec7990f3635f2a53c5f711ea47143dd85c10369529600482b285b30b640dc54a38c0e181482f54a186560bb2a4fc2ab0d39227e44f895ea93b17a43b8863f2749526e8a78959238a06d2a4cc1972461525e44a893e91bf237c4495495883a412aa49d049240e453aa48c7711a494a564a392289133065c1a0841d0f3a4a5444c83a4a91f070c32381d8a91b18ec2f793f4a917103c0ce90bb089d2d0e5a18d10a897512c2695489877a494aa43c171218d51660b8945896872d0c5a35083885a0d2c9124b439a122d0c5e781f903f62af462090831032345aa42c7990f924114210948392a6240aa40c865115142268449066a8ff0f748abc0770361063642f9156831306340058188a8fb15840639060a8f71dc43db54658db6094a5a1cb43179e1904684845b28ca2d1c9578d13208a2414483885f210e47148338599275a33bc3b48cf924f2467c67f5465a8ca2f3aa3cc193037a4ae2a32cb471a26519468b5477a5e2457c4355175832606f42f581730c824bb42cc88e911e242c4433917503c14c6e8af87e6a107064c0de908324424bbc089931aa8eb05c41eb90c6a8e7031c05e947188e651be4628004a8db010c070546b8162008aa34c0890045519e22e8d0ea6ab10cc9aa546182e65182a32d045120a421c91054638a7a160a434c869120549be1a587d928321e941fb926f102124b6384892ca8c30f2c904545fa582517683e91cea8b706f419990b11206473a89dc3d7227551661de81b4a3df0f748f754578ed2515647a9048a8a702ac1595451a6b2240aa27d20b10a15136a068544a89700fc246544988d618c29d5c7732755511e362878aa88b03dc0f052e9a5d244e48225443831e0ed2a20c6350cd950fe82e8802a87b064c3e0943b8f324d42a1cc7c10f3a4d42a1bc7990f6550d63b89344a5931e7496454338bbe07caa18c713056550be38980b7056545de2e685cb085a45daa16c1c52857107c0f24917922e0feaa14c89d239644f48ffc95923fd509e0e58896a84b10ac95952798696225c1c7838d02be49e2a11c043047150863cc87b6a83f1e6491f541d8de21bcc34e541b80ee0f7433554198696505e3ec83faa77f03c49df8534a82b184c284541381e204a2a08c0f103c1343e48391c51206482c0cb81b5036e05a4037838f053e0cfc11d83a6968b071420f92b296872d145a185f11a1d2d162f585e51689474e03b91d2a81f231443e540d8e9a1d2c34e540b8d7e1222a04c1bd157d501e0de81e2894b12942f052fd833a4bf2909c59524261ecaa02c7c31159500e3c7877902f23d72a00c85d2162221c9e3d3c703c14ffe85881e4a7fb1adc82a93fb8d1a1e329fcc6c3090d22ae1f288ab12a14fde439893ea7eb41f433753f3927a468433753f18ebe1e329f7c0a701c14fb61df87b6a7d71f6440853e98bb6136a9f3c1530a914f9624c8544a7c72414984c85f22be4c229f0c6110a114f7e0de81d6a7bb138445653db8c5a14a29ecc49125694f5e31a85e50aba11bc98853d581fe008a98ad3150b314f4e0328252a7a34e443fb50b991f242e28eec07b0dda47729e7d18b0cd94f361ab8766a7971e7498553c98d8e1232752c38b1d4a0e52484c8e312114f1e2df8532a78b154c95a53c388da13629e0c41b038a4b8a9dfc61303c14ef624c8580a7771c0c39a53b980be0a629dbd3b110a54ed642f81d4a767471c93053b1818e4dc29d7c193037a4e129d6c197079630fa9d5c3d70f6d4ea631587f6a74f03c449453a5a49616629d1c73d0ff94e860228488a73f45643f1539da3920a829cdc19301e206cc9ccd1c511c14e5e24880f1272e2382976d2ed0b314e5e46684bea72b06943d2843f07694d0e23681690b5513062fa87690b6211b4260934309754e4e2df81b6a72318ac295538f848a1e9c372538d807e02529c5c0bb0a554e2611587d0a70f1e9421f8810a70b03bc0f0538391b2218a97ec1c525f94e0602d8094a6ff02549bec01303094dee471886e813b018c04e53798f824ca29bbc7d10c612ae63b48ab8a6eb0f5c0da93738b821eda9b8c64510be23540ea936f8c26141a9b6c04101c14dae8a581b0a6d313a434e5361910e45e49b05367a0ce1ddc9255365a0a213a429153638f420d3c3b353618a624d7e30887fca6bb18543ff535b811e120426a5359a16245e48ffd1ff157d4d5e1eb877702ea48c29aac1cb0696490c1fd83f70fba43e29a9c7c10f321ff29a8c0ef0856079c82e87fea2274cd4889928ea69f072c0f9534d807602529a5c4270ffd4d2600c8184a68f1a343c5530183424c02893c0b10e75238643688e1224d4d1699a911320914ca6214932922dd4d0e2df87b1036d4d063e4933f8f321ffa99ec79926771d2440152ab8ed24aaa99cc70b0a8213c2947c3cb251d) (ReplayFast.packedGroup 6 0x57347318223185a329466c91e78f3224a266cc1c50cc619943308cdf19a6156c66c8903216207840c98b3699b319943308cdf0bde19ca65ac5e52881329611186630c46188433286610c32171c6528cdf19a632f42ad83ff07fa0d2c1c18385080632b48d7819d23ce3362652c2e10446188c31086610c32329465b83ff06960e1465387f7033a4de466e4ca585c2088c17886630c46188465285c10f3a079c8588903196a32cc6518cd186960ffa65ac5b50ab619ca652c663194a32cc2ad8cb5197618e43e094830ce132d63318cb30ab6188430c87f70f0e32d42f7863525b61854a5d4ca58cc6188c31086190b8e0ffc1a58383070a1fdc8d78ca519a232ac66b855b033a479e2f294412316079a652c7c123ce16dc2f29329194930b673182e10446188c31086650cc2199c30c85c7186a30bcae58c2507fe0ff41a58383070a100c61187f7235e30b2ae5c6670446199461a87c90cc230bc3318c2b0ab62e9c31d867112060bc417a95caab9b0bcc73155cba2f220025e0d297178130b66168c330f3a17948f347598dbe1d62ae4c66301e6333aae3c6630cca1d5281ac6df12493fee01882189feb198c3338e83816201940874e4f9c9e3a0c738826f1c8d3f3e22d90569cf30dd47c74e4f9c9e39e41398e449c9f09ac13c8e4e9f6739dc72e830b1cf50e8e1d18ff51f660c2c7fd4fcd884210ac61d43a3874640d417a8fcc87470bc417f8fce87430e8c2e083a0ab8b0e342d3838aab8701ac032854690f321e438f51bd8e061b7c8de55c1a186122401f82a0ab7f0204adec8c510794b6e078855b25b60792addc749100156e624885570a6556de3b08360aacb00e409895649b9337246e385571ba937262a9855d1b9156d63818730ab67120c29153778ca64ddaad8c4d10d7200fc24554138aaa504aad7c5ed0aae19b2ad6c5ed0ce5247e350891ea6c317b424885570e9219cc9b0890292b70194aa648e392b6257447191a10a6216cc33655ab8c76460c33755a99df23dd41668feaab4f0ac415b80ab05d9569616a804301cd568e50389930796293c5038993250626c2abbc6510ca6123275ac14f0b013ab675a826f04c609ec7564eb5aaee09d412e8eb4aaef55dc75755a19f8a3e2c15d8fe8ab3f3e2c78682c71fd134366868c8a9f3b3edc80083031f3956767c482c11e15566e1ca816106c94f3eacd93cf1dea0b0c77953cf858a4f3aacdcf0f1f1a0b047e35599826a052c2a35597801200640c35595800e004c0c340af83d202bc0835593803a003c0735591a03a3efc1628f06ab1f08ac3c2838cab1b005400b9204ab171b0411a558994ba28d42ae8a3eab0f212c4875585818e04baac1c6c5046522563bb8894a79f0b347b74fff808608c27bdd3cf03c13bee15d82bf057a3dec7ff94b91df55606056936caaff217c0e9557da0fa0762987c85f261d2256833817911e222541c0557b854a34aaabcc70f056155de1348f64aaeb517491e5573851e08c2ab8c0ad2a4a0382917c5e9245d4f4e360823283bb1b7c9e941d383a6181c0ee556f8ff252a2ab6ca810ac22e2aab5c5ef0cdd55a631b866caacf0114ab2c0a701c5558e03c9532aac302ac071555f8be2158c03c8673238e4cd248dc91b0ddd557602385b0aab7011c02585aaaab31a3c34a8752aaaf1a3434995558ea62042aa9c689001a1a6c0c2878d235d554636a86f52a9f1a0c3a9554d84a61e8c36f8810aa9720f4aa3c8fb0ddd528e0ce879b0bde10a4a519451a8a219ba682c8f5238a551a105c5fb1a0e34143b4816929310826104820b074d182e43788e310da197c07884911192182c29953b5a76a21aaaa4c5f70369551e2fb9049255606d2a9fc5f90c9254f43b0903f2a7d52663cd9498aa8b1af43c655438bf21924a9dd1a32a7646baaa0c1cb03fd54fe3c686c30b5554f68d791a302c254ee0248184aa73187430f83fca87f10a4a1f9408a40f1f043db92070ff954de3e893f0aa6b1b8c1295533818e157c09455318b0654a42c0552fa0ae54bc0f990850c5a12842a3552f8bba068c2a3952d89de008aa95c62d03e554a62fd8d04aa4f04940db5525808201142d55523a83a1bd2a90c08b010a008aa5cc0432971547e0538108a7674ecc61f466b8ac619aa3f1c7e301924f82a8ec5f10cdd546e37788fb10f95466361869caa2f10bc0e583faaa2b17342ee84d8aa27241c9305511a09244e48e7550f894203fc2a3473f8f8e1cfc3fe47918d261e42a4ad14f113e5252a86d2c507c9542e3bc8942a62b18d498a5509a81e11ca8b2c1c522c953760de94dcaa0f064ca435473818651caa82c6ef010220ec48d5503920a473aa80c1c70c6153fe29e8580a9fb065c86354fb8072038aa7cc55329ef138429a54f58ed248c29b3c5e926cd53760b8842520c5412e82594dd278153ce3e983faa9e307341b054ef832e064c62254ed8eca0d820cfc1a3033d53ae0b985eb037a418aa74c19703262eb2a73c79b0f322fcaa4bd49706fd492e3b8924aa9cb15e404885fd09b54a0e32081972505538e0de92b2a9c317dc03c9334a9bf05cc5ab524ba4961652825c19d2095537689e889ca9b71dcc95e504b8836412a94ac6392529418e0ce906325c54e6e248939aa2ab45542cc549d8f365272a6cc7d71021237e2cc88df06fd535e38d87e8a14b0b8c85282eca52b)))) (q (q (ReplayFast.packedGroup 6 0x3886111838c9c3f1e6489d4e1581f613bc2a34ca58c7e4e7c2cc4c2d8c9216aa3f5c5a709151f960038184888b17ac84744438fca18143f54329a39e45ec8a742d9985a111416c8ca51c42110c70a8bc106ce39dc7268e1f06523fea494c1bd1251389e439895f2675186630286152399111622186190889195e90583a68c33195c16d82d91782188430c87f70f0e2d0a32bce2105b6329416c8c8b0c32171c22287f1072a0e34020865702c20a8414b86b52b8e1b6c37a81870b521c247134e2b872a1af4714c38b0ec21e2a713ce151cee3a5417a8e6485b338847028ccd01560b647014e059cea38147314e258d2a0aca711c0070012043a710c45d09f5385616d86650cce38846218e1518d63f32710c2db0cca10ac20f84251a0231ac67d4e1d883e310a70bc38307f5385633286671886109c61c4e13855e0ac40048dfe9c230acc1ff4e0f842608441ff4e0d81560b62705c05f0125382622991311005381e18d8c8a9c0b0aec7254e039d1e39d41648e4a9c03010cac54dff8d0608d26c4c0ab055d35be35d8cd9808608d2669c75b0691333670d8ccd1c95334613782c7191533361638e74999707149594cc7807a08d2659c081196320ec43d4bc1888e13ea32bc6610cce050c0ff42db97820c5c32b82da994b2f0418b8c6097832f0427d4c738dbe09325e0c45d1ce9195e73a865717823a02635c6230c42463a630ce4f18e631ac738825904e23182639ce4f04aa3914723825f04ee39042ec8e0298d7095412b826b04da395c2ec8e0698c309547278e550bb23812615c05f049d2f0612f8e588caf095473a8e8104ee09e47048e8b0bb3017c36d824e85b70b6c221c45b09f50b6e27d82db01761764111832b05c6571c41980b10885176631186210bb20fec1a586571d091d3e089805100fd195e33386570cca199c3a74aa98cae1d3e61a84251959195e21584271845176627d85d918c2198c33286670e9e38c45e095c9185630d454d8749065e3a5473b865715512f0607b8bc08e9f198c333810b01620cbc3ab874f1d2931863328c610856107c65e4c618cca199c61a84211849176627d86630cca199c2ec832f02161d546308c6b1c560c547354c6b86160c2471c4c618cce198c0858e651c620c3474a45d985b602ec1748c6118d617647324c6b8cc6199417882f705fe394c8518e6a98c3198c3328e771cba0c0c7d990a31ca931563ce92fc9783198c33286610cce33346158cb31782334a221c6630cce3fd42218296985b19843338aaf822207fa419caaf0e9f20cc17f874e906720cc73b4aaf9c723a5417e8e7a95530be472d4937849e005c34e49298f82461a419c30105f638c47fa8e5a8eb30a2437ec05f0dbe093a2ecc2f50cc6199474a82ef2146396a16dc6630cca1d5416d424180a609022ebc79926c10b6e16d8e9089f7199433088228887016c08742db88860b6c1808e2f0cc6199c27d45ad8d961bba16dc443062e0b6c17182fb0602384c7fa8e0c888b1994330881a888717542eb86650cc217642e385ad1cea110c1688e1d08b2208a221ce750b5a198c33384431c3e3994ae38e95061a1d64718444388b219943338443088916b616d86230c42100c37e83fd07f60d2c4198e170b5a39c41ce8e551fea195c71683151cf516b633186650cce24a46118c5518be1d2473d85ad0cae0a62494c6630cca199c2158d6f01ee13ec71648338cca0b4c1688833125210ac2098cad2942359a494c8330cca199c6118c5f2942105462948338cca199c2138425081a24a461a46fd85b61bf441982d305a2199449b8aa9155e32f420994a11b112abe2158aa9926e19943338c6b184a1054a508c60926f1084332841f0cce30d42038929a94231ca419c6fd1c2e02ac3ab8e7b0e9f0c4472a8ff5062a38b237ec6630cca1bf472e830b0eaa39ea37ec74f06ce24a449b887d10662aa418582b90cca19845578e670dfa30a63f0881a955f0c4418a8e53220238aa554c30b1c2a0b7c7344937840e0ae410e8219043600ac01a86a70d621ab449b8aaf05be38847008e0f1552389a557ce0b1c7a3a6c74b8aa98b4e56c2494c6630cca1d5449449379d320b7c71149298cc6199c7128e6b061238e43acc13502151d3e16d8e110e9e390c4948937028e1d6249bce430cc619943338937065e042c3aa8e29061a394249bce4312533914ae382f51ca11d6672186630cca199c0858e290612393449b8443955e110a393c7270d391d3e16d8e1105a239143a78ff51c52195c1808e508caf198c33286568e9f0b4433186670e9e13ec714474f9c820be472246578e1e1d622d6c6630cca1c3c3a744ff81621d5a16dc2db05aa386a27ac1bd0c76075216dce1b05b613d473a44fb8266042a27ac2230cc6573461684f50b5a13ec32b84ff0f3224a45578aa9029203740998cb11c6a154c6594aaf8c461884668465789f6528c2d644fb8cc619946698ab50292037409984fb199516b6331866718562a6c0a480dd026613ec61444ff8cc62a9c651814901ba04cc65084fb8aa638d227acc2d2b9a0b84111822f045a195c33286610cce18642e38cdf185e2abc0a480dd0266331c5e18e371bfe38d427d84f509fe06f4719848d0f323294653842925c621ac42f88d303aa1f040b485ad19b932963338661185e199466f86230c4224a46688cb6985b) (q (ReplayFast.packedGroup 6 0x92e125824d00d21b8ab2ac5f921f64bfc6165653849e01a41da5651a2a61782b27c0b7056d593624e8e70ac9702141218296ac930a84a0e9054ac8f084c1aa8248ac8b41542d856438f0e4bd282ac2a1052e1b6c82a5641854658fe19f83e8ac7b088ca50563b82c20fea911c5e9244532963e18ca48a7714ec31847078d7e1c1c398563987ba2ce2b1bc6c1046d58d617196338e121cc2b18c709056d58be2e585cd076958b61e59230ac571d7c3ef5629893a022426c5627832648c2b12c6830d261e32b11d6092a8958863af87df0d064fc2b0fc05b0125587634186930f15586e2f485f7172d57963cd95e4ac331f0c3e08cbcac2f255c91f561587620edc0d08362ac27584c17255c78532571c15056138d06569a33fd6090cfd58460c99410ac1f171c318560d8ec2575ab05c6bd0d7e16c2b04c6850d261cc296dc65f25b5372e2f485f31b95581e8b28cb691c713842a9874911c6200ab02c49d09b5580e3b995e2ac03154cab45455877e5152affc6c10471418e2149062a7ab1e6c1e5819d246103ee07d93d4abfb1da41c654bb8f3210aca5d55fb85520ff2afcc71705d152b636282369b4310ac20f8da0a8ab1e64a5646d3a8aa252a33fc6bd0f150d261d283a906921b4c33f51ff90da47faafbc3cb0f3623d48e59049074a57d63b495f3867e0e3a928c79924a1246e33184991ce1125e24b891aa7734ee41504d559aaa01e456455f187aa2c4aaf7d07b232514b62e5852cabdb38c411193b9a7720252af5c423268157a6077831d0255579e1118298abcb1e646c055e38bde19bc48388f5238a4dd2a4cc3cb293157865018a0700454ef626c93bd09ad577e075854cabbb229415283e8abb7126470a53ed8f364fb2aecc28900be025a990c55d08de4c8433655d78d8a1e32aeac6bd2ba756d4a6c87309d5319943ec8ea907f9574603c84c0ab9f2ac403c8cc4ab9b0f741eb8c94a40f0f5c90355cb8ee21dcc6a252f5a5ea46baae4c6bd14714bd62fd92f4ab8f017c12947e3a2be2354321871b0fc556c69f8878d06ae0feaad2d179247d1e463418790ab3b08341c5558b8aba2ba2ab9c0ef15b154b63bb8598a9ab17dc0db87bb00de1b9c14f54cd854a0f9a2d4c7f70bf616a2a65d23f18cd531e3b688f6a97718643ff54b584560e52a59d4b307960f5c69154b396ae0efc5b35483a4da471ca8e54698e2e1da43fb5459885637e2928c19324a14a1e2279135116218548af9226a40f481c2e09286a4ab49542285441800e002408354278bfa15b48b1501b8cf2406a9bdc4e101e207849bd8532a303114c8c083a4a2cf105c8b39379a16245e49bc516f8c2a45aa831c197036a418c428861522f245baa0cc7e927c318149f0516787b6459a943c63d250d50163d3849f2135254e3cc841708a6486c457861512a54f7ea0e939f8bfa15b424c84d309b600fca345379882e4d6e99f861525654ab620592ad1d214d1633c902aa67719e47ed5339a16245e40f28615267d402e38d8da29b7317dc1ed87ba9acf19e48054d378f361e646b34d319a6e1dcc3b88d309a6f34dc3bb8db8a66f088c14b5335a03a3f1c1f19002a6530ad43418238a62311a42c585e0a5fb302c3768bc4a5c7035406c802293573f947f785931e9126a624e806c933b161c31e88d2905726a44d580228f7b267c4ce80228cff20ac33f47b58f6a16d43de52db838a5012652c5e919494ade1ca838b0ec20d924e4c9c91396008a947c56f266d49ee3d2879f06c1485638d8c40a40f17dc0ba94b4a3f745642ca51ef8cba45e4479860d267d46a631e94b2926f083c49b518f8c7651428c3c799240d0f0632283c0a2ab065ca2c51498bee47ba89dc5f72689444e2fb9112a263104c8d44e7986f239e2873c2bb2999428ea6a94caa11f17ec9ad5019887650627fdc5f7251d3fde2fb933489cb18ec9ef446588ca1392418c4631061125e23184969feb06f48a447eb8d861faa7d9c05d29913eae05595a49d5b00f4ab94e9b81620aba74cc439284d0876103821c921b00cc48647658ec61a4c34687530eca204274bc5e50c6a4c42616c5f918593a561c494c699e717ec6794e918f92102c99f4e8b86a645fa742c33f07d20a8c1744e818c8e47ea720c3c5226d242e2f4890a91530f94454920d227a255c7204e7b90e2079273bc54b0a921284a964e2d869608ac1148e2c9ce3162487345318aae12442984e6b8c6202cc99c4e698f4a4852714ce290729242e93d86151215399e0e586670fa6194c3184e6589c256e2725c46708d21a3c34385fb1c95397615983fc9cb3403c81983771f19279e72c89e70ee227c272dc68f0d0e1bda72cc7770ee6295272bc77922a9395651f871b13b5394e233846b256d39462fc864923453916235869508d21a3c2b88e449c9f119c235864b0aee148a726c46708d21a3c34385fd0af2392e26984d501221bda723d0191fee097c7d54ca58ee23292722c7510a8923f63a8854c84b73ab412d88fd1eda09b475c4e43ab3a3f0a720c1c51c7b108c3ff8e398b82078a51cd5a705c928c63e98630945f28bc2a9855d146128be51c8557145d096e7568ec91ef2096c7cc4e378c6a55f465a4e35a4c241f491e4e33834a0eda718c22306560a82488c2c905860b347eb8fbb1e0202ac4884e2f87b65522716c3b104860914870909107f5) (ReplayFast.packedGroup 6 0x5eee31a81750eee578abdcd20d07cd5ede2ab8db0af6b0f2c64e57b3a2d65ec6bcd844eaf5f0584023818a8fd701243f557ad848601b2bd5d04d2f534b8c17457a786362d1abd2c3c507b62c0a938c7a524e14fce3348822a5ff16ac97f91aea53b1e6494e87bb0c0a4fca94ec79925395b0e32980dd0e5e5cfa9bcc3db032617cc32f879926f2105c82f893310a24acc30687bb22425b0c43657a3a6c65e8682887f6a98317bca60579f833a103c0f354c1915e22d48bc91a129815e76109820f07715e6e458885f22455e663c390faaf2f1da487d5795837a05c4a6157938efa4f32bc8c22d05c5522e1e885ef29152cbe07b8b2eaf1f2f940ba8c16af1b084c10883f6a4731e1c91c578b8ca2590abc4c77311ea4fb2bc3c5ef10d25c3abc2d50f21c15e0e21581e4af031afc35e91a291370674212889b06655dfe0208186aefb466c9365271887640641a5927127d55dee111832d05d94ae60c992b8aef3191c38d974d245a1fa28fac56b23e95ddeb5d8902aeeb106cbb15773a8ba523abb8c68b0e655daebb5893caedf256447a87b2aedb48142f048eba61a23ac911576ba3425c8abb4c6970e655d9e2428524a0cb064c83281e09caf18fc72b531b8aea11e429251dba3b64c6c4ab57658f024d8abb1c63923995d862ae8504a90718e4a41547b8bd251ea1d9c5e90c7e1dc4b5383b323255d7e228975da4ce0762badc193033a2da28ebd1d7233d5d66015821ea983530499f5757888e207abaac32315e95d4e933844eaea3103c0ce921aae9f23e4495574d8c8a03340ec4dff808602ac16a8dff056524663bd89190ddd5d2e0e288a8ae9318fcb64c7712325248eb64844e8e3f248c38f417d82b205f2ba3c5ef2e1e243c45b96959206482c85896948dd31ba447b5745882649caba1c789090616c2ba0c7810ecd5cfe273856b0a515cf63d88442ae7715b46b652019406281c90095e0ae731c6c67c573785520ffa0bec17d11115cd63fc96fcae6742cc22a5731818a0762b97c3db22662feab96c065020d5caea9280e2ae5312048e495252ab60132b93c31f178921c643881e2a4b706f492d53d98aa24f62b92c32315014e0e27093830a0d5c4e481971320bd5c8e2f7970ea44718fc911572188f217ec760808709a95c7e6e386ed19915c761ed94c2a4ab1f0c92a87e6a4034384900571b86462b0ab8cc4831ca15c563cd819d074a22748d0913d2e295c5eb538933127a42c48d09715a08e5c4e303866eae231e3c315861d27e2120c35e85228c0718443019226ae1f18e433754ab8bde52aa9ffd3ff115d5c3620992869a07340c49f570b82ea4822b84cb871722156454057078ea64faa943c77307a2113c45988f526e64a1c3039134a6e716dc9b956c9ad9244d2881c5ab220646bab4ac79b078a5a52b82c41303c95c0e32187e90c221412b80d22d03b1500607884e1280207629e1c48f27855b2645985b72d915bfe86885e0adfb111c40e5131837a44c2b7dc2f307cd5be62238824adef06f41ed925aadeb0f141e883db16955bce22396f18cd22092b4ac40f033a5a5297dc55325f55bbe1ec83d1192d5bb623796e6add7212c47856e3882e5b8ab74c4e12cfd5b9e2f4863d0b295b96b698630adc71e644a985b72da95b6eb6d94d31a994b763d392dcadc303bc2159338adbf1e9421d93eaadbb3b0426c56db86ce534c3bb8decad7f1e143bf869ca89712642b685fd2896134c36196bf0fed484e2f49212adb30f4490e56b38f3245e499c96b310055b5e22988b711b9113618d844cadab427c3db56d38fb23aa4b68c3fd2d9f1c4c27856cd8aaa41e2b65c34b1c415b2647a9372a3f747ec221567f8aaa14ca87dc5f921f5572eb3f95cb1a9d5b1e2de92b4ad8b17f424c856d09a93b062348ec0ad8712bc4644d1d87ae0f2c68e526b836e1b9c93551998abe4662b60c5f92a4a5952a25c56d093217f4a259426ad7f1afc35a84d2ad7b454cb2e92caad7742c45a2483f907e20e2b5cc8b308a55ade3739426a6bb0f6c2fb8799082e4d72b5ac22505cd5ace075873d20e54c160b49304a6f7197c27080f10aaa4dec0f085b92d63234c43556af8cf23a82b56c5712a1d5aae8a987a52c995aa63b48e509caf05d472b56a78f360f143db56a581225a8e35a86f4ad43088c196964aad3f0c6c689569d863e336ab4dc7710fcd4706321871b089e44d4458861523815a3eb478022ad331e8c408569788564c32b4ac1e707520be4229535ba16245e49ad56938f3617dc45788b3241623d48e283a520920dcc0da56918ade41c2b47d1530486021407f84a100d95a3615182e2ad17004c12181a7216e0ee29fdc68127f55a261ed9132ad0f3dfc7fe968586de3d3a455c8ab23255a0e34386990f195a0634c878aacff572c3bb8df0acfb1a3c34c87a9262159ee343868f0de959e636c86f4acef0a5c86f82a0aceb1a3c12748fd8d1e11a434a846b11f91a463448691041e083437a8298a74b17a49d25673814e59c602d8106acdf45e440153c980964f22b36c3d707963492b35c6830d161bdab34c047046d4d763db8933216245e49ae92b2accf024414f5665808e57fab31c2230729566eacd838cacc3029c08347df8d061a143ef565f82c20d8ab2ec7a70f424132b2dd3b901120a82b2cd0c31ca14d460c99350acaf1d743c686810f51))) (q (ReplayFast.packedGroup 6 0x4382c49d60b0b6246bc28f85fb274162464068754b11f1b6c492588d85721cd2802c2b906690dee35d90c486df0dbc79c8f8f06e63df21b7c36f1e9a0dc47ae436f86f60dbc802409380220024049588b8eb60d1ac37c02d30de0202c44c6a7043d09061cd8240b10f0694c15862f03e552de1e194b683cf03dc0ce81e6a3f317d48fc588580b6547ac41c1a50f4a4e1c1db874d12491b861a5925f076a1b844925881880e11429b5d36b0bcd4f1e44390b1037a4f1a9c1c64521f639440b4846d2706074a0bdc15902f561fe1c3903eb0fb1adc3c6587b8026006408458798fb2206ac3bc15f03a14c760de931d0ce161d60de879b113561ce106820f052d61c650789ff14be27a48b289c2b0df32c410e586d8c2a1fa2c35c63b09ea217c48286709ef706f42f7863b1ef561a62f7931eb0cf15840649865b062618eac3812aa27f44fc87d467b8fb248d427385d10a5214f49f5424190fe2214120867b068d56f6ade8472b0c358dc1748230b0bf1e643cd8d26b0bb41f49605139a2721ecac2dc03d0d7608da0c5c58f0b12062a8dec5250a5646f4408881aa61f190c063930f291d59a61c49668b0b3014401381130101615e05882b6b0ab491487d55a980b6025400481089de756a477956e5887a072c3ec86652dc9614e0e587d9236a449c1fe58519c2e0a62c27d54d12b6068c0f944bf8bea16fc0d684beae5317ecb94584d885a38b41a583f707620e2c1c68245048649143c48781055a1a72716c42d1c59612e38882b4b09340147c783692025611e19f83b48a6b221c8bc8534b08b17dc1ed87b6b087191c42f915f25825e5c8c9584190ba251496092f12f2f05a4bcb4d1da2f2221c3a48d1d0ff960fe384870507f960f62a285490942041ac1dc73b0022093ac1ccf731f0a098c7b355a9b07256a41638f0eb0730b341648ef89de73e3477995a8894b1b8c25258378f3a0ea2c1ac711056160ce0b89092b06318dc2b08670a7bb196c31b93dca4334864748582f82be0612be7c5632f9d60b620395aab0571e9440845358a6e14d42de935e9c131d2420a83231c1160a64819179121e22dc90583db0f32065c20883a910060bec22946a1804e1a842819827896a11cac12c2d72bfd608e0bc8eeca1f31c2487c52958bde4a52c10c1732985607e0c99474b03b4f048c5d18b2e45606e31d8940b0331dc495e5447a88e0e3ac0bc63b0cdd594e1d8868d0f42594ac0ac1a70769604e0b99092b023071420481e4a97b0f3c89953cd8bca52f28d4c7a12799372e2f78dca8e0f143c38345e78bce46a2b27c7132c9d34161e58d049c5b083471655718b1255c2aa9c01f2aa547762f991dca6eb17dc9ba4883832e220a105c3cb0415182e2ac860aa86b17a4a1a5489832e5222976c5eb25d957be31c95ef2e1d1e4e1c287610f255b86b708902a747123c2de93a30a9938f60e2917921621f2471e51df8cca477ac07c6df22355fbe0ce97eeae2702c4b9653bf81e2156cb8986710806240c40890b1110e1cf49df580d85160ceac05c169128560262b195acae27156c33897131205601e85891791002200c30a8e38b00b1b143c9580385d258dc1714ef385963bcac00c9030ce15ffe0238238affb471c0d957fb8e121ccabfcce952cca1fdabfbc35507695fd623584670a55591e1ab96469e4b1f043f44ee39dc6047c79255bb885656eabf9c0f71ad9522e07b948aab771f04add932712ba16dc8d0970ea64f56ec4ae80f7264d514642891c52162241ca2857f18e161d424aac3c712a95edebdb8daaafdb01dcbf6513da34244f4a28d51d0c0e4aca30cc5f1032610a43ce94510c32181c82f57ef8f3a417abf6c3c7036d5c4e44390b101e2079c0f285bf25f15b9e0c981e6ad8f0c8c567552d8bde54b268ec5532d8d2d3e68e8b4f077e2d7aa34c619032617bc3cc935b2e251416b7394690a09576e2b795daaf9b17bcbe6548b8826079a256d48b09595fae111838aae8f0f142078452817313ac05c5717af461dfc34e87852f4551262c59448ae2b1e948d884830b9a5e748dd569586361142a23d447071559beb378902ab3b1b743a950bb8a56149c2738582a08f40cc7e582bf1fdd2466109959c8d9b139c2a446018e5e1fda256c5ef2e2e0f1420797150eb6067485d84532e8e1e6c32f96950cde411433986070c02411c43688f5239623243dd83a9095a1a8c3668263123154b631a952ca753149c29485a727515fa60c98e2ea0f741ec3f4515d8bde348c8ae8d72a50f102494357e78b1e16341b257e5864a33e2bf1c55b1ad947b61e891eca46b198c91a57e1890a16aabefc31d1fad5f7604d86f904b55f6ea9490fd1a0d5f66a948d0729eb05a4a7a57d788ba0a82be9d0750de94efebe993beafab13a415953bf8ab64efabe9c5bf0a6d47ae05d91eaafa3107cbb1542b838a50aa2b3c4e70ace4f928efc4e70e9a477abe7c07902595f361eb926ca3bf1a7484891dea78f138407893c6a85703bca1557cb87ba0f2c650416786aa059a434c8690cd95ee6bdc8956a7eb18ec9fa84f4af93127c2f05089a1124112471c63711c55f1e0b98598a513064c1eb9288af8b107c93957c3801a007c0c257c1815a039abdfc6512c8705a4b21499d8ed2508227bc4f713394d9632985750122341c23c877d09ae1bc49b2941caf7b46bc2d885fb2185) (q (ReplayFast.packedGroup 6 0x1da45f78b67159e280c5038d1d2746394487d846d02d217dcb5b8d5b039607e46b283db20ee074c0638d6b1a0e641c6b48d6d00f21564248885b036114360e590fb1ca211b432485890cce2fbc56787d30c62137c286881320d6360438b850f1ad65b1c32284152dae142a83bcb672d6e356c0fc8d6507b643ec0b48e5108da2184c8291c51ada38bc0d8818f00de01e49a78d69087a41da286c5890fa618c45f780bb018e35ac28690d727515ade5b381f91aca0f6c90e8d8131d62d9c1ed8bef038643ec0b48e5108da191c96092bb10c264140378079294e35b4b5b8d68a3332d9c24784991ad217d48cc59078c921624b8c98a5246a426436e9090b20b218c46c8861119a2d9c5f798f51ad6341c6b485f500f2156489258f58c8a031cb6655158ee235fa9d1cd1d1ae645746b287711afe35cc5b383db17de05cc40986790cee3604af2865d243a356c9d1934f08065eca9d1cb6707b617ac5f781730c82161c0c785dd1c5e2144429883511e6421c49f85970f7611b425486e709a635a28aec771103235fa68ecbef16ce2b3c6bc86590c7617c4c7a866d12062414483917910be471468e8d730b0e05cc74b846d320a356c102842f22ba4d3c30d85cd031e177461f81b300de01e46b484d50ee21eb46bf88f3102a194c6c08d6b0b0248dc30a93a2a2bb63d46b999051ab6072c5f78b6702e63a5c236863b0be219b448391c50ed2280c503842f269e063c0d9806f00f201dc6b48ca92a2a1bc4379877122ba42446bf87f707f660fc1a9941cb20b2fbc5b3863b0be219b4482885f256134766bc8acf31ea2fbc5b3863b0be219b448391c5119a1da468e8d5b2836590c6b58d0731ff35a403c9851898205a40d881b30f6212fab21d41b17de2d9c31d85f10cda241442f923d1a46070c279930f246e590c6bf541b96ce17c45f786510c9e35fc9878d6a9a3b63ec6b28d79159e63d45f78b670c7617c43368907238a24143b48a03140e10bc0e5934f0b9a063c2ee85df0346640c30e864f1ad6347430d8d81236a1cf422e9475283663349128d2319521c3c1a998ff0a8e1d34a0682530b0a52d43799850b1ff2b3c5f780c71af22d9c31d85f10cda241446a8903110e280c5038d6d0b0641e49ec846d1ad250742694d1d959e1da45b38d790be263d45f7863b0cda241448391c531f63594217934f3206193c6b586511afe068c2ee818f0b9a072c48191790cce51d469198ff1ada1f0468e5903831e17345f78b67234646bc236816903664ec403c99019ad6341c6b458ff9406281cc7f861b09de49148d758ff8ff257942c4854d0e7a4d4c3fe8d7f0f7e63f63288630b1f7111c10258eda61a45e4c7658f5b1ea158c6b458f9888e208ac7bc0ef2f0563d62b097e320ea35aac79c169246d63c63e4923f0842255c9069058b0c7618c33858ef8fc22092c76cbef128a610497887711ae563ae4098d7ea3d747ac3f45401837a031c2aa9400b1d34f1c42e58b3844662cac71d8e32e45639e329906aa3bb5c8c48388cd11ea24148af885f17de18ec0ec80bb018e03146b58cf9236254a43b48d690886158c8ee87172c7a32a2c72c0c5025d638e482885f0c7606f40b481d6b1c3047c22a58df882a238ab90c19307b6254a386d6c708a913c638684f0ad734714b5c531b88fa18b430f85752a524c6c0af982f01ae5c84922447d8c5a187c2ba847d31bd63765f7863b31ba19bac6fc0db0a4963760e58d5b17de241442f919eb1b710843a487c910094f46329872f27a1636627a98d783ea316ac6ac4e720ea1264292813109a9634e29e8754b1a3634420f842118696346612842b197959a63629668b19f084c10783b0b04f1a94c1358cd83961f6421e83fcad331e644014c73849a31ccb4c58cb8d6a1cc2c64c64f08f2148aa0ac0c7282a4182c63c4072d294a8e951866ea08738b482158c58eee0f5c9d250b5a16a1c2407482b4a307460c8e745838b02341c2c158c382d243eaba8c1bd2ea1253646e88d910ce25348a0d14103b1630605480e2802b005400d8108b17f084c1088400b17b16341b140b381660422c5dc7730eee31f2bb8c69306c93e6e1338f9aaeb31a04bb8559dac3a4cb2358c6b12eb114ee2f0870b2b3907c60f8853ab1731f048b554cf8bea52da243c6bf0a2e1cdc2bd940b090e01243f890faa1cf62e4a6790e71f5d62e67ba8f8d057e3dba8acc77125e2456491152c7a58e3d3a1b8c37106da0ddc7be43719efe0dc47fe58b79cf24b1e9639012b16b0a448a358b3865638c414c805f2a9957ee01190e12bf562c6329872f20d5226e1e4889ab0db61b4ba658af8552008ac56c42b28d15f4601186e72cb55a360e1948f07ce02ecb4652c5883e2d14962905891531f240e284231151517e0e297d0a53b05c4a2f50598386533259fc7c320b1056e3a284110f3a17bc1e287b7253a056c59f58ab8776113a999c5ef2665626e20a87c1313562a62de8538b14f42c44529811adf66042438c1bd10e147de1e291f6a2d31f048b4532ba6561a72c52c5690d99628e3ce84112f656286035824eb13f0f148f252958f364a52455c7c311554c5e2f793171d2162760cb83cb036945a61e19168b1371e641ed916aa86750cc4085899882e601c9545897815651b2ab4c649239259529eec5532ad24f744815895af1a1f643d283fd2196) (ReplayFast.packedGroup 6 0x216c5f744c58e3a138c5b38bef1af218ec2f89261120a421cbe38d73090217ec62d8805159e031c279890f1096039401c80432a4a4ef4a0d8d5b11ca16042628ea101d604a409590df00ee0c5c14b8ca89d431adc30f861d0c36280c503854d0daa081421783fb2a721d84a4f48e58bf6135424c8d6d01e659fa38ecc5b09e62d9c5678d690b0a01e438e88e500723b52472cc5b16ce2fbc6bc9261121e212c5678d6900f25614a9984f30b0a031c271863b0be2241484397c71ae60814b218d5b085e0bf478a471d959e2fbc06384f30b0a2d9c6bc9261121e212c6b480792a66561438e80eb09c618ec2f88905210e5f1c6b98a03140e067c10296431ab610bc9a7471d959e2d9c6b480790022002404a8ea101561c72402cacf17de031c2798d7909c62d9c4028d690b0a01e478b8edd00720254465c01101c520162718b6717de18ec2f89261120a421cbe38d730bf62b3c06388d510be2014309904108da16bc42dc16903a520161e08bee89c72fbc5b38acf09c6316c0c981bd100a216c4658d790c76498448189052162217c0f0811303b1232e5678b6710b601e46b4806f100a138c62d8769119635ac6838d7322ba07f2465cbef037a2d9c06385071ae605cc2f5907f0e1a11b442e96c5278e35b2283cbef018e19140de8b670326394487d846d02d24ec491b886b10c664140f088d91ada03ac28384df20dd216e4028bef09c6316c0de8b6703261da4567885b1ae623946b58645018e465c72890fb08da05a49d8923710d6232c4298863320a07840d988d91ada03ac2fa8507233235a426f906ca32f2b3c5f788e51ad6031c322880509c6316c0de8b671af255f49304e9790be0762472cacf09c6316c402885b1ae62d9c0c9876917de341c6b485f511ca06cc0b490fb274635e4466951291cb2b3c2718c5b17de06f45b3819310a242c49c2485b97de06f45b381930c8205cc2f581b310a2214c8e290b110be421c48394110e1a48dc2cb92611ada02ec6b5846d1af2139c422c64b0ad21492402cbef09c6316c0de8b6703261da45678805108a35cc0b985eb0366214442990b110be078408b870c908b2b3c3b484e318b620145f781bd16ce064ca378d7921f605a40fe88191afe17dc32381b310a2214c858885f03c2045c0ea480597de06f45b3819300f2048408d8d6903c221ac42f870d1ae651bc6838d791ad663cc87d470d8c8205cc0ea44e3959e2d9c42d870d1ae6138c402806f00ea01e403b8071024232a4a8a8d690a9e23946bc864d108923965b385eb17de05cc5028a010ac2540c423c64110be421c0ea8597037e07043579470908b1da45b38a03140e17f440c87771aca07bc0f488131a460f6c6c0921d1ab61f4c83583fb307e0d4ca0e84d709b61afc8cb480589c62d9c3868d730bd62fbc0b9864110b61da456788451aca1dc46bf8805103235e2402c8151b02153c2b185612fc635a46b584e727ca194c39e88051ab6072c21787d307fa1fdc3979126900b2d9c5f781c303ae1f24210885d10c245e48e29319100921163868d732a2a2d9c3868d7317de211c4228d5a908f111c271870d1ae6216c10287d30396153c5b385eb17de05cc32086670ed2280c503864d0eee0f6c69181b120d6214c41a8813210e24fcaf285970f7611b437384b11ad217f426981ef0b9e126424d83fd07f618c405b835320a25b3a271c85b0e1a35cc74b8d7909c645746b280eb0ed254545b385eb17de05cc3208acf07b606c44298857210e21242cb96b7025a11b405d80c72fca4f446b5484587b64a82271ce971af21c346b984e322ba3592271cacf16ce01e46b4807100de3a5c6bc870d1ae617ac5f781730c82216c0758a051402138c4728843108a211c4439087238a165ca0a846d0d5e16fc0c896c528e635b497c81d489c72d9c03c8d6900e201d403785eb17de05cc3208a05140221744308887238a23b4a0a85970b7e064427148e5959e2d9c03880790e1a35cc2f58bef02e6190442d80eb140a2804472941510a6217c84396b70b2e1abca3981bf03ad23965678b6700f235a4038807500de3a5c6bc870d1ae617ac5f781730c82216c0758a05140216fc0c881ad2d8e2394478859709c711b435796c51ada14cc27084e328e15b1e56788b731c25ade56796c7025550565b38bef02e638ba74bcb670e1a35cc2f58bef02e6216c0758acf140a280465a8e97121e1abc42594151ad6418405d80c519f22fbc5b381731d2e11b43b493d12a294186094906100ea01e403881bf038251c2a0acbef16ce2b3c3868d73196a241442f8173018e074a386c85b01d61da4567870d1af25054a37c5630ac26402a0acb670be216443b48bef140a28049308905120e243c46691c510964e8c6b580c7025604a4190831d00ea01e40388ca919f250540b481712cc6348aa0ac8d510be18eca0a93b1246e1aa423a81bf038251bab3fcb6717de4984487884b120a23544818887018e1384c7a967f1cca04a4236848f1ad201bc2fd84d4a7471da45b38d070c9e63fa83bc10524891c363b48e5121f605a4236885b17de2d9c5678a03140e41dc0e9885f320a22c46b68103020a615469181f91aca0f3c3865077a0ee07e46b25077959e1da45b38bef018e35ac6838d6900f241da998c559266141de3b490fb02d22d9c1ed81b11a3b4714459870c90b7))))) (q (q (q (ReplayFast.packedGroup 6 0x7e46c095e518b6216e3e093508fc720646b244c589c62fbc5b387e31a46216c6bc886f1aca13146b9864102e617acbe388f1106a3472262c7e31a46216c6bc886f1aca138c5b38bef098a191c6bf88132bca6112262cb670bee3b6c3f18d2310b635e44378d65098a138c5b38acf07b661149b995e5102635fc3f3894f12a2216445b8ea09db71f8c691885b1af221bc26281fd1aca138c5b38acf129a218442f91c511620f6c9b98ea1aa4e115268ec3db26e638ba4a6c7bf0c2a19242c484c517de2b3c1e091231ad605a4bcc95291afe35a43e185591ab635b40e5923490b713142718bef16ce2b3c31d85f10ac615848e78d691ad6241442f90872f8e35cca379529235a216a49dc8ed0c2a4c1a437c4c509c62fbc5b38acf102e20646c08d7f0c8e44b44a2894f216221940fc8c5b032606f40ec811703c11f8e26284e317de2d9c56788431aca21bc8e28907239e35e43f1881707ae57943db486f96ce2fbc0b884e326e9210e0b883cf1086074c430885f238a22c40d8812508a9210e09181210fbb115485981b0898b138c5f78b67159e02f42628d650fba348c0b88583308a4dd4af288531026217c8af8d7f2246191c3f34583926a24f449f885f10b222dc2c147dd817a138c5f78b670fba21bc49a885f22be074c0b481731ae65e64421486f90de13146b28b6707b617dc05e84e317de2b3c3da984526e61b9caf2928523f255240db88131ae635a40b4806f1afe30b4a9494270c8e25342368d6b2d9a35b2437c4c51aca02f42718bef16ce214c41a885f22be24fcc2295e51026210e6bf86472281201630a81d88fbb13146b28b6707b62fbc56780c71ad6201468e87dc900b2b3c5f780c71ad613146b28b6707b602f4271806f00f2047c6b484550ae622cc47a87b526e61b9c94284d708f235ca3eec4c51aca2d9c1ed85f7017a138c5f781b1036e05a40b985bf26e635cc49d9529185a233c6b4846d0975160e0b883cf03a663840d84507a536074a262c0bd098a356c40b88191b0235fc21098ec898b02f42718bef16ce2b3c2628c5b037a45d46b987dd1ad6141c0638403256621ac43780ef10be21240959237025257a4190816902e206bc037807919f232a46168d231ad238c42c184cb1e511f7605e8bef159e2d9c27184c518b645d46b981930fc620143ee886b10da457c8e281b302d205c469197991afe191c89688171b0120165f78acf16ce138c8ba8d730c9217e42c486611406281c037807900ee35a465495290ae6341c23c881702d2135c26a95e52c4e1adc378849d296642440c1818124011f8e2fb8b668fbb2fbc56793af16cd141e5f78acf16ce138c2628c5b22ea35cc0de8193017a35ac06385071ad217d403c924f0c9217e40b495692d825aba38ec0c70c9217e41e08861238a06cc0b495692d823a7a283c4c518b6160c5678d6b17de2d9c27191751ae602f42838a03140e1c743ee8d6d223e41bc839862b0c5a13b439e881710320fec6c08d7f2a7e0d443b085f7230e4f7c1ee8ca88fbb031c9e3884328251c762628c5b0b061c745b38acf00ee32a40378d6b17de138c8ba8d73017a141c06381bd246e21749e38d6d0ada447cb628499211e038c2d38eee8e3b2d9c5678077195201bc6b584c518b62fbc27191751ae602f428380c70c92280c503816902e206bc61697291a461e0438e80e51e011c76111832b1c62592426587dd05563c0cc6083fc8b072b3c5f78d6b018e19145b384e322ea35cc0de8193017a03ac0f0886b10de217c46a8849246e04a40b481af185a11b4ab390792e763c0a262c1f9017912fe0c19728817b138c5f78b67159e28145008d790c7617c4930890510be421c8af97c71ae613146b5871d040a160c69181711c6a356c0e5842f017a35a46839529224611dc3f38d7e88ef1df43e9903f07f502f6930890f1096241c8e288cd0be201e40d981b1031e16fc0c88195097e4d3c25d86a501d6418406180bd104e22ec23b4583840a1c742718b6717de35e431d85f124c2241484397c71ae613146b5864f120e471442f8acf1406281c3f18d5b085e20140b4912310b6640c816934f0b06040c83b485b89c61e1c8a18d7e900b08146bc8b6717de4984482885f09c618ec2f890872f8e35cc2628d6b0fc6356c327915f159e54a440287871afe450c22186150e2e07648ee80bb0b3e42ea402cacf16ce13146b584e317de35e431d85f124c2241484397c71ae654a46b480790e3a0814217864f120e4714c8185b11db640b49a78485012a04142c147e397de18ec2718b67159e070c0eb81d902d202ec062952919f235a403c92bd1afe1cbc3c3963d01363b6a38ecb6717de35e4930890321622b3c9d78c5a898b2d9c5f78d7924c2240c8588acf275e138c5b38bef1af218ec2f89261120a421cbe38d73159e1314b218d5a898b2d9c5f78d7924c2241456780c710be074c62d81cb098a1c74333880509c62d9c5f78d790c7617c49308905210e5f1c6b98acf1406281c0b481711a463da43c48d7f0fc633e440d843d0fb263341fd82a90556067c9028e7106a23b02262c71d159e2fbc06384e316ce35e431d85f124c2241484397c71ae6243c425885f0902131442d97290ca235fc75081711a461f8c67c822d009a01bc0479585064232a2750cacf17de031c5b38d7924c22396abf890490b7) (ReplayFast.packedGroup 6 0x28e2a9890510be240c4438b6717de16fc0c88195278a14cc051850c8dd32d9c5f78073098a184c26f84e11ad6194c2ba85250176517438644b988424162238cbef0c762d9c2ab9261120a217c238861303ad11c65b38bef0aae4984482885f1206221c248863b0be223b42cb8471279a1abc2c386590a6256e425c80a30a1a06449d987ad1191028e04f80a30e1914365028a010e8e1d0ca6344b980a206540d940739afe01cc6b98bef16ce05cc2f584b91af213e63b8931489732fbc5b380731ae605cc6bf8771244223c48438835126a34746b288171afe01cc6b98bef16ce4884476894b0ee2191c8968d8080e72d9c03984c517de07ec0fb8d652dee316a060c1bd24b101ce5f78d7f0c8e2d9c6bc85f100e6193c6b5970f120a217c8af80c11b0212e467c973930d912e65f78b671afe35e42dc8d230be25c3c48391c511ea187c30e861b098a280c503850d18b6064c939931f0972100c0758d6509f2356c1fd95392fe60d44155928f1ad24a7c65498b3319658f497181492a1d13e65f78b671afe06f42f8970f120a217c3e192c102d22fbc5b38d7f0b72348c2f8970f120a457c42f89031ad6196432381d922861fa405d876909f20e54456822f10de39f2271c13f03e512e65b3974517dd03065b38bef018235940d5932518b506ae0fa84c48183626c5b34073835635ac5b38d790be22fbc6bf84c52e1e2414483885f11aa457c47a91c500e6356c2dc8d23097205a441084e30e32468c2fd8d69253e32a437482230c8e074c89180c10a061fa2374cbef0c8e1ba238ccd7f104205a45f78b670b72348c2f8970f120e471447a890522be35ac3b487891a3a359438c973908851c665f78b671afe16e469185f1098a07d462d948330d602ec43744e39afe20845f78b670b72348c0c181690be25c3c48391c511ea24148af88d51ad6131423693710e3202ec2718d692186502c94f82ed065a32a2271cbef16ce35fc2dc8d231ad617c4b87890511aa457c410846d0e3205a49b880bb120e47142628a03140e11fc43790c724da063c62d98dd0f5607cc07c84e290df13145b383dd07b632a46b28223065a58d4a50482197de2d9c2dc8d230302060c2f8970f120645e46b584c51406281c2a7855d0aa635a46b685fb0932385492280872a1e03fc26a92d909da39dc845847f0e7a1b549a9869d1d16360225ccbef16ce35fc6bc85b91a4606ac6b580731ab617c4b878907238a23d42c484b9235e16ac3b487810f1220842a7855d0aa635a46b6849910de32a41ee87b526e649aa437c499098a280c503809125b21b9ca0e87b309da5134af2482188da1da45f78b671afe35e42dc8d230be25c3c48391c511ea24148af88d510be240c4438d6b0c8e131438c882110de0304654486f9ad62d9c2f884c5253e0f746b494ab0f6a4dcc2de95e50dce06dc03792d91ada5b9427085332fe6316a410c2db0ed22d9c2f884c5044632a41ee87b526e606dc13d826904963e8c0a98f928e335ce4b8144b997de2d9c6bf8d790b72348c2f8970f120e471447a890522be23540d58d6b0c8e17ec6b4855d253e32a425c82230dd333e4b9c80cd283112e65b38bef1af235fc2fd81ab1ad617242dc80731ab612e44128b6717de35e46bf85f12e1e241c8e288f51ad24a7c65485b91a4613145018a0706620e2c82a81f506a2053c045808518b6008c0c9931f1c2a5fca2dcc64702e2580a25cd2f51a45030632397030e2e5ce419682ed01764dbc0ec407396ce2fbc2f8970f120e2334482915f10be240c32c8647140a28040e187c32582523c97887e902d205ac0b780c10ed21dac3b784f90a02140c38c91af115a17ec2dc8d69097212ec03986e88f572d9c217843d1aca626c6c044c196ce473c5f741ab8356139c5b38d790be22fbc28684c118b5143626281f51049138e0c19245033e03f40f944c183265fcc98f448387b660b20d5cb6717de35e46bf85f12e1e241c8e288f5120a217c27185890c8e13140d586150f7e448c3e087c303b205a46c08d5b017654a433288251ad218c494f81cb039a073c6548c5b0662064c98f84832bc21214114808b2c89120e07584c5010a05542b597f283572d9c5f78d791afe17c4b878907238a233447a890522be217c27186590b12191c26287e70fd21da438b8d071ad214340b491af0b62206c41285c70b9611b4241929f19520cc44108d5b291e02ec294854f0ad613046b6806f035e06ac24884b90dce1eac71888c919f20b2c736482196ce2fbc5018a0708621f6474593eb0c6250340e58d6d18b6155c07b8193263914365f78d7f0c8e2d9c6bc85f12e1e241442f8589098a4b040eb84e51ab606ec62d86670c621f640fa882089c735fc5b38bef1a4605c46bc85890c8e1314271854f0ad615d49308e351ada35a448189051ab6221c42f893909ca06ec3098c5b0a62199c31887d90e923602271cb6717de348c0b88d790be2191cb87890510be457c0e9912323d51316262893517de14346bf8b67127a46848e78d79210e2b3c9108d7310de2d9c5f784c5127a46848e78d790a1a35fc323893522be217c2718acf088e07f42c187e7129a348a286cb6717de131449e91a1239e35e449a9087126645e42718acf0bee20646b283db1d4235cc40981fd1b023a446ad850d0f0e160c6914ea18c825f1a437cd65102e)) (q (ReplayFast.packedGroup 6 0x114c85096d5115e1a8c905917923de3824c1b96990da2016424b51ad832e46b27f9c411032e47e48f7885099f33fcc67c41b59a2e20640da4d05822207f25f7c73d01d662920dac1b51fe62cec6208d09036a2bfcbd39208836b3fcc0da8c410326345c7f98d090c9a2fbc5e78d11209e17e468251ad80f217d41e196b9036d3fce68b8ff323594bce1ed91908fbb05c43ee52d382e21904c6252a982e24a6a950c2591fb913d63bf84f4a53f1f24ba5529b8f320f44bd94ff39fe62d1a90cc32324313fce68b8ff325360f6c3cc841518822f3c9ad91911266214494f8d10a5374a6c68b529f8bee49b4bcb87b69fe73fcc94dc8191a113fce223841503ee2af419c8323253607dc55e8bcf1d3210e467788430cf23fca94dccff250b0f6c90e526f8c5a148a935d035076d3416682886ca31b210c6b3489f913e4632930d829239d49660cb879b1ff64bcc7fb5253ae9e1dea8c6c19706824632927c323310145c638b938a9f2f3e5cc1848e5818e2394c1847478e8e45c2904c3c52ea14806218926ea3d70c04c0351e9833a50a4c1b51dd9c7a4aa28eac8171a1144d60de9134a35b204c68c519b881648628ccc3db108d182e30588c90c1e50428cbc1bd31d248da8c8c4131db9461e07885590922064c9cc91f8a2bb556ca62515b8ed245d28a0c5f500f24e5a896c20f041a0a62894c3db1db920a6320925c894b20a425245e782e601e42f396eb2b0941f60de84449fb706f4272912903c53e8e2c795009f2f41f41e048e791ce10027c1c76130fd3dae7b58fdb1f46095c7c14f6b9f2e3ddc12f8f6a9f2f09641358f96a23f0cfc447837e92ab065c4aa50df86c60ed285dc03b26fd21a631d81bd10d141fe1e1819720ef4ac48cd8c3ea0e700b4c13506d8662599a830c017004206a4988502d886a0eda794d6b923f13c5e7d2826f1f25079e21281e69e2b3e5479183051f5d3b760de85eb30413b6e2f891549cdb17c46c0c1972fd935fe3239832962b2cec0ce8b149af315848e94d7382ea54b26b6d3ff089535ae2158ca89ad3560c39f82309acb1904c094d5b8c8a5002691c4052321334e0de819324a532a60de94c298b716d49074bef968e33e43748bce96cf60f408545198d724e8203fc83700fd052e0a5851901c909060ac824095cf193c39f4acf80220382503c15919a52816462883d0105280e01384fd304d280627e812115cd253615c873691f30ae4072417f82b21d6c1b9817e915b104cb8e486f832e5a4a423c1732411208645991f68fc724c42d747cf9d32207a3d6d22d25811eae0cb8d048e8f105cc0345bb92ae21ac3e485bb22b51d0e3598475281e087239fc04b2ab91c663b283628dd3103c1e194ea8d5f19040b984092125165e0cf85e08a6f12442ac85368a671844c5444958f321252298c5e90ee21e64969450da2461ffa27ac7cf26c5138e32394d689830c74c724495ab5e1d24481888722f24d7c29840a382e6165a039cbef16ce01cc051816902e605c46b98d230b1219443c397991ed216c48d78d791ad211b42e3863b122a241446a81b5092a356c3e981cb20d618c486b871709be5d846b5449597de028c0b48b6702e635cc03981711a465e646bc81ab1aca11c61ed85f7305906d6051816900e62fbc5b381731ae605c46919799040206ae5b38bef014605a40b98d7300e605c469197991af220548e78d81120645e40d594bb18b502feab595a51205028e03980a31af21f8c03980a31af202fc4098d80817f2fbc5b380bf18b6064c0de841703c621b48e28e2e817f028c6bc81f70989028e05180bf27e5028e03984711ab61f4c05f8d65014635cc328858916ce131433284c1120e47140da87871c5e5fa40c78c5b039610f4c668ea90c624d3ca18810131625b920dac0bf08e2356c260890f116e241c8e280730fa635945b385f117de348c1e7926d036a115462d818f087a4d3c8c1895b05ee3e7a249c31b08a911c65b38bef0c7651748cf40bf898a635c5b38bef00e620549928d8081472d9c5f791e916ce2fbc0518907239d028e5b385f117de131447680a31ada02fc61f81b300de11c46b4856f1c5e0f748e78d6519522414198885f31b202ec0fa815518b603ac98f447197de18ec5b385f10b2e11b403984c51406281c2f384b31ad64984329856b09ce2414a87852510be02ec06d80d703aa13d401181c318b6163c7338d5a817f198c5f7863b16ce17c42cb846d00e613145018a070326316c08080bf1ad2179c6b586530ad6139c2a485472a1e149429186dd0b9e036c06b87290fa2475431840bf898a2d9c0c98c5b020217040c785f117de15bc83898dd0e7a07cc20180bf1b0210f46ad948d256102feb3791ce81472d9c26280a31aca02fc0c998d6817f138c6c0847111da4f345f7863b16ce17c42cb86af0b0e19642628111140a280461f81b3005a1db43d6956b07ba23244818493092a45e404088370e7e23e2051c47116ce38bc5b38bef239e241442f863b0be223b42cb80a30066074a051cb67032a064448288ed279a2fbc31d85f10b2e11b46b486e90d5e01cc2628a051402028c6b5884708e615d405d88bb0a4e209c39780bf19f1138e2388d6917de18ec5b385f111da165c2368073098a1304482885f102a3594bf4919f1c5e0f6c9408c5b1ab6063c0d886e7039610f403784e309ad) (q (ReplayFast.packedGroup 6 0x267c4d983cb313a399c2c98581202d239640f9039035604b40078021239e061c48391c511ca2bc49d6896891cb473c48391c511ea18ec81c8669001e0074472896313fa0f2c8e98ffb1fee274c373806f1c62275407080c51e01258e3b893ad1411239681c846b0b16399c81b800f003a038c06385811dde05cc78183cb13f906ae096881f0cd22914007846b0b16008400e89630ab606ac4c48771196a26544828e6711aa261c071818712f263d4063859324b906ae3b484670bf6341c2d78979130e05a4472412d903e17bc522846708d227cc4b085fb147606ac4bc863b03ea258c81c855b130219cc3cd8907121e52ac47a884b07921ecc4be86e709b201bc347801704a603cc260812d12fe0c5caf341ab8bf610bc0e585ef0cce119c0fa9039237e33e42d586330cde241c47a9049035533e60b4838707120fdc1fd87d92cfa063c8f0899f19f226d28f0c5ef003a473ca8890c7120e282c1ee88f5238a1e644e781b30f6652bc037928ca37f17ec2f78467001e008400e80171a0e16bc8d181690c6619bc48388f520921ef44b48a4391ca27ea51dc467001e00840c296830b5d27e60b895e293e7207c00e801703ea3a1cad149e582e64c520adc9c702b6207e3578a1682b719a44fc815b103e2586328939888bf47844fb415b93f219a40ad881e84a31d2420a880282b727e42f78a4508d6162c733815b1436268c50f8a2d2c021e64482908720ce278c74c825113ed056e235858b1cce27e42f786af148a117c4f987991486269c4b08a3b122a240c4828907241645e484388f520ce279474c89fb2d4e45cc208876d0f8e056c4014a438f32637c52249f388d6162c73385ef14ae290c4da9601120a241c84391c520ce27cc74c8a0b275a265a83bc99f305225e2537ca2d14ae29bc4da9199132d28de51b8a329ccb41248df989c93f327e4b784e4f8ee2110a4fcc46b0b16399c51f87d9087a072c34a868f1c9e1d4ca1949a5946626944fc93ad1309393e52285ef2c02240c44385530cd203ac73294f70e7a46d42e58a3508ce11a4102813f026e13524a3c799128e24724e8ce4f20ee503a4b3c9d112cd28c6330846b0b16193451841e5837a07929d1c817143514d629a9800a56b154c31b85b50b7a19b448492b49d5f09e41398eae8bdb17b49ec8887274550661fd8e8706c1505607b9782a82305cca5b540f88ce11ac2bb864b0a494a469488904a803064c0de9444a7bb0f0c2069182a64301e4b57525d8b023bba79bc749084e3cda81cc01d002e3a1e08492428d5f1abc4d84e378c764972357c6af148a4c84743881514da1e644c98e37239d3a1e52293210386299c3e18e87207228fa743c5ef08ce58047438904a073264c95e90390c9e372a81cd1cf20722412990ca5d0d5e264c990881914cd4c864d8846727c6293c6168e51260705a43b487aca2e302ec386507781ba1cca81cc64708ce11ac42f915f03b245c43f4503793f64eb451d4e87a2be217c31d81c30f86523c9ee87e90a063a1a71bc90322f2636a520c65108ce003c5204e3588ce261c4c28995131215443b8846f2071372e527877114cd28de3b88a3692ef25dc4ba49db8ab625d2357c9db0d5e26c448a890510be372c95889929b97293c31d81c3122a241442f81d702d2119c2fd85ab0b5e19443b492bd14cd1abe4ed86af12ef393452e46af93b628a44bb8dcb14ba26c42fe8e3513261abc94289c714da1e944944e3580e6264c0cb90769b9726c45278dcb104a119c6168e5102d21da453387ad8f5a4bc26e5c9db001e17ec2338651148316ac0108dca92ef276c51484671c6e26c448a863b120a217c8cf816912ee29042fd9400948338d457849778c762454482885f233e05a448788b722be25dc9278af092ef070c23385fb2a5216bc3b492f112ee0f045204e37945226c448a890510be4ac44b18e35922a243c45b924e9b9750448d149db948a503ca0a89db0ca2119c51a8a5d0be6155c4c98673120a217c4d8863b1c6a467c4f781692605276ea0789db2b1215ec6e5967b08ce28d452e8a4f147e18d42379321206e1ec480b49db949e28d44d894151452503c52e81c30ca629142ab89151c6e243c05d88b72fea1cbcc6389daa82b2094a07d40f1451504e233800f004230b472894118f0e0612a07d67b146a264c1ed8467201240342588d66a433102c90c49d193a225f2a00c6510b554ffe3b88a1ea7c705cc8ac53df985a3a5472853cd8cd208029e3c43f310d274603c807713a14ece22e8e84a75f155c4b653a3920658029bdc19326f541de4d88073078641da859c5f7313e42cca5b53a1a33a49b29ccc7d32715395e2f58e56a72f105499f538b8cce072ca245385aab25b7a9bfc7532dbd13e62f784f8817f1e6405f53118526616a494c667034a4c42313c42b1251188631386210bc14dc657b8c8901e237a29b1d5872f9d4d7e2048da499a717dc1eb8cd2a6a35df40e9531d8ca2468a8a0c19322814c660a480e48d630ddc3585307a39e05c49f147938d8a1e4a97cc1ef2ce148260cb83cb2a92471cab5517b8f924cfc8bd956a99f3065c3ce962c91df49fc47748e3852e5194150489f84a63aea368c41d0f3a227c8a74251884e238a0dac1b503ee016667c81b51a2e2f3c0fc8d0904a2204c55e82551a321e6c1e28b47064617dc0cb84111e52) (ReplayFast.packedGroup 6 0x88270ecfcd1c3a3402775c58d0b123baa78bc3950fe238aa778c58d0b121e2a777c2cb1d193bae3f8878a9dd30a6412b8c8a9d931c0c35e87f10e6530ae0f7813703f91c7e1428c2a819f1bfc38f80ce9d73129c37c4eb7826e587a754c14128c53a865f081731a893a1e38187529d03565412745d98512176273cc03b19f11716406881c8acb1714b0743f988e60fe42b24e659fd63be41628fae86730ae419c4e5b8d9600ac13a84b72a3640f2729c22f0719393634086830ea13916053972c9c6b158c6e34e01802e00740834dcbadc24112500c4b3140114fe33185cf0a7e18c26bcd2c71cf23ce41bb8f5c86e30dc4c244d1d9a7e34f42af8ac2996319e42c2445788ae04f40f781fc810700ac10c8cb1010533e60b0818698b719cc31c907a9577072ca0b4a6f94520c8c4ba4a55887a614a4d2c561261d1ace31f89a4806f00dc359474f804e1d3a4f2c5e513c9293e2fb989c948b02c497c4a438c6e35e23a1c0370e85028e2f580a2947f17e4ab44a37877e4a52496c2d712591ac613886b0940f0dcc5034a35826259ca519c5eb1d4128c63ae987c930f1f6c4c348fd91fa04b2517ce4502590b861708e00816f02dcb67463d9ca604b21a4c5bf0691141631e8504945b1d2c8ef4a2b88ce5c52505c6532e2d27f632997a293ef065cafb49f3865657b2124d8cf049116a632885a893c7186cb6949db8c9a512a230c46128e5275632893a893a717dcb8e486f877e21ba4e8c0072cb5271e3cc91ee934b17a492549978bee4eaa4c4c1cf1d51261e3d09792930b1924b604537a3fa14da4bfd477278125f61468c2a92ef1584c32496d8c86217c8af83c103a618540b4913e92cf06f4b98496380724fba486c7db23511c8635285030e422432359c6b32a120872131cb9712162c3212fc64f2fc1097612e825f157609e413b8eb884bf097475b8f9304f63e9212ec25d04be09841318ece84bf097476182691fb9097612f826704ca3b2212bc25d04ae60e412f82671ef1097612e8f1704d609cc7cc425d9ece3d9413c8f6c84af095c12e92a0915b154c577481f846608c4341800905691ef67758ef106da3ba22ebc073047a338222fc341083607140ce83bd306632a43028c5a81871904061817703a9056e07b9704825b04b42eb89b102b606f42be845f145626541ed87bd232229523dec9950bee119c61681691159117e09685d71362056c2be881f08ce1ef44c1845f185a39440b4876912c64f544fb4963948a04b44d8815b103e1a54347940110e6257cb4b937f1459117e4c18cd313c6003c34c80210d0e1e2c0c38a1f0ee248ac1e5845e8f7b04b42eb89b102b615f452281df12c61a64343878b03fa19e43de896f1c6a46645274963825a26c4720864702b615f40de881f08ce30b472881690ed2075c7fa886111ea471468e8981270a265a2bec1df040113161a58e210565056e522812d0bae13140ad857c928f10ac993457d94ba299cadd8a6c82b7207c9c28a45025a26c4262815b0afa29720adc98b130206740ad457f84463a92262c1fb0d32175c34389630f1a119c3c58c2d02d2207c2fc812d136206f45228469102e15fc22d897514ce29b44a391c309a613542628e5b051a497a2bfc12d0cd229142bf857312ea251e4c98a350be6251a2bfc54f136204b4522857f12ee465c51f49638bae299c09689b112ce258c726877112ea45d44c94967825a175c4d884671ca2259c4c28a37146645d40fd896c92cf119c7288dcb12cd25be34a868713a1259e4b18a67001e119c7288021030e59ec4c9819302e64bbc7af84b51ec5258e2338e51149d251e2ac939a8d5f505482e82508baf1abc2eb881314b9175e4a386af0bae207c09681df14ba29b451881bb0f7a28d49bc8992928f175c51447bd9c9a07f2357c5d7025a077c9e645d7903229740968a45132620542be98ad136915f60c9815b81ee61a2096c6af142e04b452e89c7003a005c0ad857d2485056e4e3815b031e072c51881f90bae1ef43ec867527151ef63de89951302265ca5483c5082262e23dec46707b6299c3de8a6f141630b4728879b29e91ef61ed85f708ce003c010801d002e45a43de9199128e5aa44fe45d783f2072c5188467130628ac4fb89a30f360f2c7408a1f185a53d4728415b938e007400b815b087a4d3c2bec1f70211056e4e386670cee59f2096c9c702b61abc0968a1683571e6c0cb88f2825b04b42f78669148a007400b842f03ea15f44b18673120e47140849243269e26942ef85d70356205453649638ab64eba2bec1f5003a005c743845d12c207d421781cb025a199c5228467003a005c084934f0b9a28ec4b1857d2716468c2d587d90ed233e44c294a926c2265a2bec00f002e0254334864f145e15f476a80170d1e094c00780951ed6238c4b34963871218749128e17070a16ba1c4d1a3071216aa472c383070a16c22c5c1850b6106ae34a868f2e0e206a096c1f5025a207c21781cb0d32008400e80170356162c4f387d32831162e4b085818bf628ea0d5c1ab025a1da440f85ef148a119c0078021003a005c81c85810bf6341c2d791a302d218cc2c5866d120e23d48e288e51cca290c3de48e58bde62744b4458b8ab6154c4b74581948a276c40f81ab025a003c010801d002e239441585ef0ce6241c8e290390cd2119c235858b0ee2)))) (q (q (ReplayFast.packedGroup 6 0x1f543e6861d0c8e48a4485894f10ca48f49608b7d02d23f32809c17d1a69402637183b89feb05c49208b7e9f4f219c4a892289ed705f43ec8f6b1b09141e03c85069ed70d7c3ec8f6b102e3d446ce4f6b8fb234b27a8c7bf248119ae3ec866b17f5361e2f787732ed64fb2335cd870cd60d7c58094db161519ae3358c191b0f205c0be8c048cd70d7c0be87d90cd62fd4a6d8bd68cd70d7c3ec8f5117aa19aca2f8baa8cd719ac1af8f511b0e17c43ea87cd0fb21efc30e81f515165c8c48388cd238a3d8cb2f91030bf62f6403c856330a2450a7b1c1a5086a44ba335c35f1ea21f645ea8d870c7218745e9819707963d8c5d581f52e462a2c483866b0f5617ec5ec4f63838a5dd27a8c35f0fb23636a6d8bfa9b0f2f841af87d929b65eec5fb4c6987ae05d43bb8f5086bf0d7c7b14c478d721adc8d1435f9b0e311c7b5835f07ae1f343ec863b02e2473c86389050326217c91e8c689b0f311c1af8f6b02e21f343ec8d87102e367c6c68c829b0f311c1af8f6b02e205f43e687d91b0e36346384fa582e236362fb83d7083e32a2623c17d0f9a37047b588170f9a05f41af8df702e21f543e687d90c3a18eca81885f210e48f46c3843707ae54b46cc91cf120e471476d8d93036235740c787a503ea2b6c1da80792cbe311c6c64f6b8f9a2e826c9c3d72a91312631d9574924f4d8c49340978016025a623c5fb2205249e31d8926969b17c41e184052b550d7e3e68d4e82fb0d7c3e6817d1a9d0c2e1e285ef2b5505f60be87d906be5bd481b8407081a346a0bec62f02fa069421f81f30fb2111c3eb8b4d040a615c09e87d70fb2201c6b68c471f5e0c2c7f64c4785e20bfc7e44b4d82fa10fc3ec87cd0faa18745a693952cbe3f343c795cb20412d361af87d91ecd05f61af8b4d02fa2eacb448b0082fb2d347b5835f1892311a0acc159005e05f4c454c498c8e457cb648d93162e31241ed91833086312a6c9c64722be5b2422396890402610c5a94c479ed622c42278d9308a12d367b587d906be1efc5ea8c471f3206f47d2886b25662d327b5c7d906be3daa7d2c64710be457c0eb87e702d21da43b890fb1a513e6622382009ed7104c2038c469ecf101c6964d6d9ada3f8a795d2c129022cfa1afc35f07a240da488c773244e253c4a5885911ea4dd23bcc77308851d0e3e6882486bf100c79587a50e8606941af87cd0fb2111c3ea87bf0c3a209433b891122061e3c13195cb1cae3d740b88c128e871d0c1af87cd0fb2111c3ea87d7040207f433c87792bae5c44b118f6b028e0cb415893cf1ecd3daead38a391ed51de622382010cee100c79587a506be1f643df861d0ef243eca9e953b02ba0ed27b5d0e71ecf5c34620477983121dcc7ae82631cae05c47d3474386be1f343a185910ef23e923a1c74320d2100c7958f6b0fb21f54b2f81631ece3e6482b4f67888e1f543e687d90c3a3fd410047439ed63cac20187cd0fb2111c3ea861d1ece08043a18ff59f4e3f362fc91029f4f2fdc2048bb09ed7104c3ea87d91ed63fd47d3965f0e87111c1008f2b0f4a100c3e687d90faa1f5c30e81890bf206241da81a1030a54ec01d876907a21d0a7d3cfcd1f4d3fd679584030c5e06947cc81f29f9b0f3c7a74f998faa1f64897965f1f313dae79587a508061f6422387d50fae18bc0b481711f4e06940f98f6b040a615c09e81331f9a6184c0194d1080e2cf27ccc7a50faa1f343ec9615076a24947cc90689ed70d7c3e687d50c3a19dc881878f0ee63daa7d3c7d9080e2c6a7d2c78f1ed70f448094911acbe0ed23a1cecb202644443c695d70d6e1af48048f7f201a403c25a827512221d0a795c4071e553d7e03295349e5710343ec841318a21f641af8be716ba191c79587691ebe4c1c6ac4f5f8fb22d747b581f715b13cae3ec835f16ba0f3c3b99012901f191c3df861d10be457c0eb92ab0fcd0f360b889d286bf20243ec87cd06be3d7c7b1880f1b260f343ea87d7100e3caa7afc413080e31a2795cfe3203e3d7c7d382831f0e0dd41b48f532cbe40026c9c7d70fb2112440388091adb407c17a83011e55203e3eb87d9101e437c4039010901f1f343ec862b1fae203c0de84131ada405c6c99006901f1f343ec87bf18d2070c203880e879b0d7c7b187d90f9a1efc7d28c691866070c20383cd063e203e803880f20223f5c20390070896115c4578ff51e4d3e960de8fa4a06f20248034fa59f4a10243eb87d9206e40e4803880f2022437e17a83011f76615c79350398f9a5bba81bcfa50f9a5bbc80bc4090f7e401c6b6844b101e22bc8088ff5914a0c341f34fa58f9a1f643158cbb08260c7c1e68d6d200e3f5c6c9c0eb01ee03bc4078d9327ce2b6a1afcfa506bd3f3600590de9f4b1f34b794f998d02002c11b93fb1af10d7e7cc835f087e06943d28f630fb21f343ea840716e60f3c0b883b52cbe3d3a7ccc35f087e18bc0d281f30f4a5e747b187d90f9a1f543eb861d1f3241a4b2f80211ea605c40bc8b9f173207dc2fc909b0b5646bcc3d849f2a313e669ca835e9ecf06948974d23916211421afc8090fb21f541af8f670f9a348c5b483cf1edb101c8034f6b879e46327b3c7cd0fb235741dd840d200d3d9645288ae9ec71f3460e4f5f86260c1c795cf2b30ae3efa0bfc02902fd38e62c798bc90f3102492a46ad9c724c2a110c6ad10f2) (q (ReplayFast.packedGroup 6 0x34a68e789071a3f109c4fb4bdd972e473c48190b117334afc63d4b538656088cc598ea51cf20a5a50ec619143a2f7460a8d8717d5287650e86191a5235d42dc8d1e943b18645a98b991b0e2d8a30ccdd70c3228746094d99874a35de19f8aba943b2e5c0398d971aee28746cc83c3032e473c481920b1be62aec19f879b1b7710341d24d99a39e240c858904f18f528766bb8653143a287c6dd8d99087a6334a88876920d662c43948723240a295489f92618ba64d3a6ccd1cf120642c495f8c6c9aef49846db4d29a39e241c8e28b1d9db6351230ccd99102a186458e8df298af1174a6a4b1d972e304c03991cf120e47140fa8af10cd252fc3ce8e6d239e241c47a8cd52a220f2c7fd87690dce519a30cc8150c324de46bb8c1728b631fa30ccb1d1a5218649928c568c33186463d4d998cd252fc5cb8c1300e6473c48391c522aa3512694cbeb29462ec258ecb6329462c725fbc0c503a52db66cc8bf716da16e46945379902a2e6a9b7d355085a4654154903b085a0d2c7ee8c6b22ee497c0e581a524860fec37189252122410c35e963ca6c710c4b6f919520320d2c92f870f055218b40e6824d25be54842628e2d26c34a3c82a5351838a107ca868b44a6931c5c742838ea0c70f2c83153478f865a32919c193287505660e18b3f0c8e4bc4960948f2466056283cd6e9278641e2993c2ed05c65e04b1953159de63ba2987cd891de54c2e25286e30f514c26aad939c8a7f192c91a40b380ce173c318853f01654be612b825d007a58da977c41525514b1e2ae95aca5673bb47ad82c51e814a9ea8784e724954a8e2f892a2a54308f41d04f8f9f1e3fbc1638f12a52b1624a9297c09f873f0c7c452878eba1ea292ecd1f07962d4a925c0070022039a7e4c0530d9e5412773cfc906023c7a74ecee71d3a06bc77b52278fa60ffa7e1cfc305763f9a8fec46908d6151409651ef9fae3c04165900ea2bb0d4486d42b581560ad27decf7f1f760aec7eb4fb5a372624a77ac00d003e061c48c4da1885637ba642cfb51b4210846424e759fde3c4c15e8fca9cc73f5c7a4836b1fa5386e73a8e63057a386a732ce651dea3ef415e8f0e9f7b3f1c77ac2cb057e3bd27dcc2f91f211d9e2c498fc86b31a6c3d0802306b21d9a22fc17108bd3ed66d08c649e97070c3cc8f478f920a9421097b9247d3d1632892e122ba4c727a1c6510b613cfe15e8f451e960db47a34f3d9e7a3cfc7de83731f693cf679e8f4306d63ee279ec37906da3cf28f1d15d2345476e2118d64a38705940e850f18016059487850fd8032002c07050dd8ca25ca285cce3d10b9408601d8184a0031b14a114fdd8ba617441da4f87807a08c27c2c3d702e217dc9a84ee3862e049408c8ee29ef32f145998cb919c24f8c66a4edd8d024d1a66fc77319dd1bde21886f721a61e8c9f54cdd87ba3b7265ec1692be920ee21380728e9f20ec3a7424d849a0ec265dd25f2dbe0d2c126c6df049932de02d809302111f563ea875d102132be0e583fc995b1a3486e4c9b87ee53b41fe46018ca61802617cc2f0856337a648c62d039a4394295424f8bde4fb2126c24d049e1e94c0a4377a00e3e1c648837706ea408487e8f529923401c7c38369200122ae0e188aa991f17ec96e4c25ab9e2cca5decbbd04e209dc7bc4bbd9fba09b47c246a98d5242e2453c8a7186125fe20291e31eca62aa453c073114e32dc5de81bd2f0d229e03987e103be308c5e188a70c8e106c4bf9093166125fe20d816912fe1da49e0886b241a3092613c6cf11ed3096af98b3e9847607403948a7914e47bc66e48a7914e2ee464b8c8d1842323c0e28c2323863262611cc8d1842390440b8c90914f32ec4538c9b184a2ef47208caf0c8e1dcc40b961923b632f2453c8a71776308c3239229128a45e4af58cad102e4a1c64e48a7a2ca2e9c8b287730682070c32388a7115630d42028817184d337666e8c92a3df47bc8fe8cbb997630cc8258caaa3fb17bc3b9970f2bde241cbc48c9aa3df308464b8c8f303a323266ecca719ba581c617508182e6420461f51e1800e0cc411488e2a3bf139c95351d38c8e467471751bf8fb2100246dc0c710ca236c9b783c0a3030c8c206918093ef47144fb8169149d46a6bae844aa32f062467c838ca3230acca1782b1039e18c28c6c0ad222944fe158898905650c2e202830aa25f191c9845111ae6606da86fc5f5119a47149c984ba957710f455d413b80b614f409d90a6a18f0e14a5644738d5600cc23950a78162042281ed03d214e2caa81ed0a72f6940de353827520793e9e1608e489ed7194c2944f51826a547a750c64f246935b632792d482cf43848a98166901f194c29248098f1246ba335c5e3220652fa1afc62b0c3a56ca0bec66b06be05f43ebc817173919ae7a887d686bf0d7c3358f6b0fae191c7d3923c8faf1f5c0be88170cd60d7c7b581c30c8e18745ab8d4b239e2414483885f22be23348e281d7232605a4750880f0bf607d469e8ac30ac657423ebc809206e3dac3eb87d9100e313420f8d6ca0d357345ab50398386191cb8092f0a06f11740be501f8bf254ea80bd1c5149d404e003937c9ea33d441af4ff5848a0eda407c80f2a0506360c68e3696fb00249a4490babae59620bec66b06be3dac0e1864702fa1efc809890b1fea3e9c0eb490ba02619ac1af8f6b02fa) (ReplayFast.packedGroup 6 0x29263d083b49487088cb1e8977aac20b92465d0b9291d231642f8b6c817b02f460946aba16210aca714475800e232a05ec0bd03f202f440c84748c3337cc3a48de088eb2e5c05e88171be637c4a3c8c7a817b02f460943b787a6455a05ec0bd172d0eae0638976817b18641db86ab085e1f4c0e583fb067e20545848dd71bd6473c481920b22f211d40fa8af1018e15846f980bd032e1e74213880307560bec189897688eb473c487884b120a23542f8864524863a640fa80eb15e2031c2b0812900ea01e40388a4b149a11d46a246ab9bd60edc40a92491be51316122911a876f2e5c26283b71bd6473c48391c5163a01ca262cb971bd618641db84c50be2473c481890724161aac6ba91c511ea347c62b46ab8c3213141db8deb10362c246eb91cf120a291c688842f03961f6455d984f16a607d45788073148633521dbcb97161218642628a490312375c0fa8af1018e490c0758645172a1584c1885f1120a243c46a884b025201d403c8071076e29445298d4708eb05c4a3e93b10c2606fc0e08509000a1aac4628474876f07d4578924301d6375c0639831120645e44bb8317076e37d499982ff26a50ede0fa8af1034a10bc3d296df237a0eda5cacb090c3213149c98a4983ea0694921842f26aa0d2c370978d2586388411187a10f160e2c343936e898b13145cb462b8c5618b41fd44c5898a206a523d15f10be5d3430a84e2898b18645848655148e13148e7890321622e6403944c598fa2c246a28431232a480477a82a9055632ec94e84c50d0e5a02523cc79148e35c46f68b95037a52fca44939d1a85291e5ca8c791612195430c8193037a37b45248a4719a6350c6d0929d885a0d2c7ee91950f4a5b7c9008e6913121c3c1269153098a38b4aea838b0082528292ecd81289e255230ccd9718262e5c6f5861924ba20546f84b6d83865d3230ccc131bd62db430c8d969d0b1da41ca46199bd62c246eb94bf038618625b6c7e116da2e5c94e8d448c33190c4d287c315e22e5c8e797791206241468888a5065e186229bd8db0e9203cc29b4c17878e401a60ac4a520592c269cd8819273607ec57884f3197a205c9d48b09182e3a14a1e8c14a7534e6c6f881f918f607ec57888171be641760de8defb1ee4174b4b4da19bde1e643e08da120bd4e76212937f257d4e6e2798cbd1bd52e6e22d8b9a8d53070c354539398222e540c4878f2db6350c0b88f5ca6ff27dc43652af854657e27bcc7172c793a1660881f9176132f61108c1296c73d94a6649c1838637c4203924f0f863d941f2476b818a0c94baf46eb9162493a354c79d1e8d0e4674283908c33457c42f87c325821f9c65e81c313820fa2238c1c32e610a0616283e8844318641108b9708e236da110cb630c324dfc3d284350c7620545cb8c49239e241442f915f120642c45a28c7b034a4e4c1da833f205a08ec4838881114a070c1f08a4b149a37c40fa87c3257a4b04a4787e9167e2bc41f4876b0176031438b82a705e24abc35482212c7a3de403b86eb05014e4e5cb8c491a894e1620f815992062414452885f22be05629bfcb9724bb473c4819179283e37ca5b1c61916c601cc5cb8b4d1b6d2d8e0398b63172e473c48190b1189210649bf843724ba473c483841913ed497692e9006a6ff4f0463d4b9b88ba3f8a5b1cb6300e60ca46f94b6396c6606c5cd49c1854627029bec41920b137d66fa8b9aa67b0f4422a4de38ed262c252bc54d0259270642f915f03b21fa405d95f886330c641e48fd681bf037cbc846199826365c4e096f113822e5c30c866926fe490c10281011b6e490c0758e9914ae5b7c39e8d451a93473c482885f1206221c31d8171079e521c9be81d694af4cf48e7890510be18ec52b8d490c26476252bd1cf121e22dc4818887267a35246f183cf19ce51d422a85bf14ad4cf68e7890322f21054954933d1a814dfe4e093cca6fb184c2df85391bc1295e17f8538938327046cb4a1d920a605a4e0ca57172e186433489c1143a07d457881a503124df46fa87a52dbe117481691bd8dbe473c482885f0f1e46f46a24df59a9216e46fa537d8ff24c1e334881aa37b05c46bc81d31e921c7c08f8eaa98ff0c7422e8ef8938318642168a57172e19a46eb91cf120642c4983834b21060ec47ee98cf24924df44e08c7f0fb21e949008989197639a480c82230656454c316838b01be01248de936303fd4df699180eb085a0d2c7ee83b107ee420c40d96df2402262465d8e690e1e4b7c26282230656068483a838b030e00ec82a5307972e295c6a28c7da39e18ec63e8171120e4714be64c7d98fa62ec9834a57972e18646eb8a571b2e3a640c48d451b3705c4631c3d71e9d295e40a8a571b364c946314a57a39e240c858842d2f1a1f4c40a8653249231fc52b9323280203ac0778de315e2139c2b585470d9a543c2e7849f195a48d48289379a1c2036c2945249a64a31ea5eec42b212528761a58f631035189e31d86268c33186450e8bdd2de134a606b924897bb365c5ee807294ef024c53b4bdd97ba304a66bc54d0bba4d3a5eecb9717ba10bc0e591cf120e471447a86691a52335c40d87d92257613c22e8d77832e1e6c1e594d499af473c48391c511ea240c90585f10f363fec66a912b1aee37ca62bc42f0396065c6fa87d91576613c19f879b07963fec8958c5719ad))) (q (ReplayFast.packedGroup 6 0x39045908a518c9217e4410c7ab104103069bc807303ee19e461685f914a239a40d081a7031e10ecbc686490182264c20988712f4e0c7c97191e5166530b65288e69034e17740c7843b2f1a1f641a587a52e825b7c6438b210fb2192433083db185a05a48e981bb289202dc70a9244985b1f6432485f9185a43ec40484670ed2503405b81cf21c2043c8e495252e52055418b8455116222cc8af88f508861ed437d832d242a31da528c43b2f1a25bc5285379a6f24e4cb7b8ba081830f6c0605393adee5c345ab537983ee321c0fb8b21189a24461ed8773122205c430a912f23a624d49b948db82d2595223fc78908fe3942225c0c70c8a236c22540b78c9216243308631016e0ff29b7c7d30b1219843c3923921ae3942033c6610c9216240e587d90c6213a4275843d317e4e2c2fc825f033e008c9a78067213656348f4c7892e3139ee8f4975105f639ea9b4cc470de9097e0c1825ea68734a40aa48db916222d442f88db2686074a999c1692f31348e20498431a4529463ec932b087615dc3248e69034e32ec1a596df0876497c1228a50a65715dc324858909ce14fcb5681cd1a525d9c8704e338fa6373471953038cc61e9cbe4529d8c8a033418d975e8a6b156c3a48534a0b702cc274878320b5416612f90e096c7162405988092ed911360e18b6308993d96c638f6520b149de90291b494af11a42358a56a4ab1e1cb31524f8f0641aa924d04d247125fe0b8897ea41f1da41bf51f58c8a4e82455c6471155239e84888e70d3947961968223264d47765ce88991bf144de710860104261f4258ed137163946fe8708023055246fa8e8c3f729e20ff27edcc4d18922c825c2cd3b02e22e1250ec4e51fb6217c2db8a1ca26f0f0c89b46ebb0861baa8dec79d08220f0cbd951b7b0f6415a283cdd3018e141a4bfc40512fe5e6cc555041818e60c47cb89050c26235482051ad880e495288cd1190e15150e0338543214d4366848932a9213154c48494f8890312042d7489980e6352c44c8d9c8b6b5ec48b5844f0b8216d486c51ab82e20eea867c5892f02433a484c9090ce146262a3812ca3034b848c4517d82860bb28b0c47f0b5d316e3e18c5aa2af54a49818d06a297129468f50d3a19a1cca85cc46d2171016608881b5064a01622f3c55f0bcd42e626f852295732ae41c64937869646541d8962f1fba0aac37189369ca71e147294ffd882e477268dc4111a353ebe69784051a4d3d869278d2e9deb03340e9885f11621132299c4150e9214cc1284801808e0bb2125c23d1cde092c7c945338a66200273dc79d287d38ce96e904c9beb05e4a6f4df38ca646aa23dc7270a4e14a423d93689be3088c7108ab995720e2a6f6c5690f292a6e8b68a9a8ed7178437198a0888b1904222405988220164228876b115e18548e84de19b420f0cb5c4dd797ee016249dc0bb2ebd1116222893b1465346e2058d1a9b9b069c8a990e12e6d36dea5885989b4317aca0843bb8776628a6cbc1730bd62342393c72d0e4d35d62c9850a9ae30bb417280bb07da45f40ea477f8efe3a2a6a4c64b1a8f15a496a4d45834a39a26a1c12d125246cc2ff4c3f8c8230fc8a580a2809b03640264d41820254ac8d94d1f8f4a10fc7194d118f4a10fc3a14c9f993e46d266ac6d52a9e434a3a1c743102132f679191b71f5d32862b790752bb6039c0aa4c9f887a177c9a74c7da23a3bca2f6cca3193e17b46504c7ba2c25c3a5a9c68d16a50e4638b8390873f3ff47cf839f200d31e67eb8fe3073a3e5262bc1792a15309ec408b7097df10340394b978aae2e1a5a9c6930ea52d3608091f4963b39045b248d187862344a5b488b864617dc1ed840d032e1e6c8d6845323025b5445788b3241623d48e283a91b7252dc6c0823f0d46222c5034a4d896e3fda4e3d1cf120e471447a890322f2482c3cc85f7084e065c1e595111db63fec527933f074a271c3ad86a302d61f1c1a4488baa8e222a3eec3cf0fb9244632381711221292ec4c8bef1cf5270607e806c8e97070c0ec44838e7a62921a1c74b16122e5c1ed961b0686120c4e08df3250a1e646cb87d30396292c0398197082207dc57883231c12460485091ad1bc20cfc3738dcd0932276c1fd81ef2131292e9428d971d324bbc6a249c18686204c241474b963a2c2230cce4100e5120e5848343297e2e5c6f583db239e240c858920b090601cc0cb879b169a413c6cb8c7b305237cc55d833f1b75120e6f58cbd172e02f42418d972e8a31ec30c8204890737ac2418b968c333a6492180eb02021d2c39e96df0c311d2e8e78903110e53e46a48d408dff1f34080874d0e9607cc82696bf24ed0d0e5cb8b0913820f6c5258a4d1be201cc0cb879b1c8245a463d8df302de365c20691f7115e482c6cc416f8f36065c32383db03861f0c8f284052166483c45788b1116605bc0b583432416229442f915f11ea47141d483e7291e4bc43f48ffb1fee014c050876f0dfe309a4e0c0bd2de202f44e08b0916a6207405e882515e22e5c5ca8c7b0396406433c81891a8a1e3cae5817110863d825ccc0b30bc12e560ef81fc96a72c2405e882503ee2c765cb96f718f5294e23e90e094a34b7c3a991bf09d21c0c9bc49c19b2e02f440e8a510f4a294c5788b0918f6069421f984713812c2605e8db694a731ec0fb8dea94a302f46db9689172d) (q (ReplayFast.packedGroup 6 0x204c6a840e387820dfc1dd81f71a7a34fc071898515863474063932087830f041dd817106fe0f34204d2ef0bee0f6c6448ddf037a47d21e0c1f707760dfc1e692ef07810f364098066878305c41ed8ddf0a0e2bda1ddcb570a222d5c0fb806710262e8c1bf85f90c922a045c58b870abe2a041e89725082a112a1bfc4bb00ce102440986d906fe35444048c4c86ff0eec2bb86d908124bbc0b880671026504c3248c8914d606f4a5e8f85079a2b74bf48da50176100c03988530dd6223c3b487f106fe14a419f862a8777019c204881307762a841e08af68db310245ab851180ce204c2204409877607dc20483d107b629e2204c06710260eec0fb8ac3077607dc54081710bee07dc1dd8067282617e432485890cc22bdc4b89285255246ac56c840300e6072c4c386eb034a1da43c194210812447c49a43bb80ce504c2fc86490b1219842238111077615cc67995291a0e11e40fe927d16fa5f0c3be87f10a465494274819f0d3a126c36c84d289770f441ed8b568777111c08883bb03f9110659083c117450eee1dd8067102614441ed84410976160e6a8921d1a5912ee28883bb08820f6c0d280671026504c2fc86490b12198442184bb234646bcb8c901f08da5f0c0e38d0b0b061c82685c4e726064dda390cdd3243a362a2c1c11100f2437c459844f080646da25dc583108605c42fb83db00ce1f842c887690fe24dd4c2294210f6a4dcc9a2885310ae16f4884885f119e074c6e9811f0e4212ea288c067102614441dd8441834a044403394130bf219242c4866103961f4c9218439130e399cc5f905b0dd50eee088844703fa5bd4033864910260eec2888f030e5e11042b492d50176342c68d444180ce204c1dd85112dea342c22080bb1a37346c4598861089e074c0b88fae9a3717e432487ab00e511061dd8067102611042884d0ba43a34b48d58072888317dc0338813088e5bd408885f90c9211048db953b0ed2342c3cc94210646160c68d96d49a17349c780451196ae2e8cb6c8b708777019c40996f50222504c2fc86490b1219840e587d31cce48d427590371e0662c43be87831a16383c86c95250a22067c2d5930b0db205a47c190bb244e0b4416a825b052e338c03983bb19293c0e2fb8067102604443f081b5064a2d8c2e0910930bd342e2fb8067102604443f08d0b0cf23c0c421985f2e362d8cc58876917de5b52685c5f7102604443f080c5036a62c43b48d27284224fc2c188b72e36342a693cd671086048489d8d26a06f0444b8496f51acd28fe227909d3089261685d8a3e81c717e4324952501c62df44c2430b861601ca312c62d0c4939de8fe8e7682830504a7f502d8f4a40b2120c36b0481140e015903688e7140c23949638262258a775c6bd1dd53bc635b8ef0a2df0e14b064a45826e2912051c6410145300e05e8c028e3b13cc38e43498b7a0d228b5c5f724b145062f99850a26b61ccb2444778f0e11da331c43b312907c633181f08dc310b437049e3887e620a312c62513c506ae2fb81aa8e430b2c390424184ca09022ddc4230b75413e2b798d4a03705d4c6250098ab245024b3c64712cd3fce56e80729cf719242fc82ed05ca02acb954d23887632ea4b6c3c512d92e6676084da96c70f6c22a88b11166217c47a8dd72f2e611224bc6490bf20c9e3d588b304a3256402ad1730c1a1e64208880307b6114c0cb865d0bee0c9c128874505f660dc44e920b10b2231c4998ff700aa36e4c2284af0d46125a56ec6490bf21eac436904e933b4a740da496d882e39ea02cc411078a1e6402c860522d524a61918adc92231f6cbb248098bee06f49ae84170ed2630ca6147e5882a45bc8d446eb8c9217e433085892a7a407c4869719039a068420445b78bee3fca084cb7d236e1f94084440991ce1e9c80443c1882e0f4494d9053226a05a445985b721f623d44ce4067888e2074033840907822e843758b708783019c4888da3038610244048ddd0782217c45883db08aa0444baa480980ce24446d1880900e619242fc8b989013019c4888da3088e102408881fd087e20246a7884316c52446033840912221bac1ed8d8f018e0c8c22a896d116124461ed8067088e102408881fd0c9217e4488880900e61eac459832308a920262fc825f23d2192433085890f4a10fc0d2892921365e74404876b1a3d244648886eb1a592d8e203901a901306943d28d1f2196091484291bb015e02ca204c0670812019c1ed8b6300ce20225ccc7ab1166627a204cba115022dc40fb81c30f86610459090b1114a348c204981096c707dc56c8b6315e920264048c872d12368a404c3db10122d8ec2188b1242d20261ed925b18cd030647a94a72f2e1ed2033c44700ce207205bc88b00e5019e22380c1022207f40e586490bf219842c487d9087a18c49c598bf00ce19e405b84ed09de2e645b18007030661544048781240a30b6a0691b496c7198432485890c6213bc27685f92a5e067c082924516c52e6632486610b12474c61640b783961f6421e80b680cf07f40338b988183111c060881c94a34b849ef40c1888e03040fe91e51a8a01cc5288a8080cf10f40e587d90c9216240339235236d47960608af51586244454051d383961f649218e6b2dbd2e660fe8b99185b54fc55d4b998fb2072c32485f90cc2162492187a5034a2e62060c0c103ee) (ReplayFast.packedGroup 6 0x5e428383db0b06019c1a18507064a0f343b4815b02f262c4b8d8ac30bce34fa192c15b0fc205e40da8ac3064a06464f581908b2b165430cc81302b5165664481f7092f056c4098af7092e16522dad1972cc516560338343174629a40c843cd8c820f3224bc32315ed03d620b89532dc6114c0cc819b0eda1dd4457980726721cf43a2874101d603d447b80251ced110606384110c8217a43cc96d52142114c3b688af116245e442f88d522e65a6430a8611123e35d491b415bae6a056a1ddc05500e50ece0b983db0b6901569d68851238a45e4459805482b70eec0ad84970b2a0ecc0ad844107762a0c56d83db2562101cba943b38766056c1dd8497a5e62e821d9d6fd02b611040bc83b3092e2b146a28aa28767056c22083bb076616560ad849783ee321a1d9ca832eaa112c568415b87760ecc0ad81bd0ee21904209849723322dc20adc3b30776056c2f481bd0ee245140b491990c32141c209834b087639a465d818f2fd65e9c438450782f22d5a0adc1bd23321dc4320841302b62dd424bc7c32e9221e4c53894482b746640de877112460f6459b8e4116d605e45ad8447172a17a48a2816906965fac5a4929d2d2a377c458857702b6457c38b8e4e82b706f449183d9166e05e45ad86410bd2056c2ca8df108da2d24293831b1275056e32581bd11d223c4858886702b607645c980bb1a8d0ece1dd84412dfa125c1d991990a0e1e948cc877114e629f40d2843f080e611c4554511863e32e21d9d1990765125eb7e83bb233211040bc84970a0e29e46a28a72892f46643b885e9092e141e0fb8b20892f29ec206972508c30f1484f96a6888344c41dd844106462e845318190889710346f043cd82e60f6c1e6444187765bf42209199164111068cc87710c82110419191ad16e10ece5b883b300e511068cc8179088235145ab44418bd21dc419180730f360f140ca43cda29a17049d241959a061eda0c8c3db02e619042f4928b08aa17040c88195116222cc9d2885f210e4714940877503a6028c0d884b508c10eee033834282f30f441b3806703120d0c2f4864102f21ddc44a968511bd0c9e20b8a4a81c7075c933905281831f449244067879a0f6c07180672f32060c0b486490bf21e1c8d194130fc2162433080c1250a20241938c67138a41ac1dd8c772816110403984f5069638cc0da84151de911061e6849701810eee1e683db0182202419389c5250a319c03380e32f3205a4a098441237a01ca193c1f707760f340609285064e363c3228a130f321fe41ed86490bf2019c0718787234611b4bcc816928261f842c4866115b2031c225872119e6141c03981a509ea4b743e89249036a0c945b145078f5621844ac920303a9112e03c855f276e06c2193c0c1079a038c03386490bf23a64193807287770f3406092850ff20f6c03380e32f3205a43c387e11a0e0eec0fb872115b201e40d8885110a645e442f8dd70c021efc9cb40c1879a17dc1ed806701c65e640b480c1102632242098ca88183019c40980c103ee2bda060c3cd00ce038cbcc81690896204c6ef86450a0e36948cf886311b2070c1ed92bb00de218432485f90f0e468c236807931ea1c846f4856d22c61b9c060450790260f8474c807303ee222c57b444b879a0f6c03388130896369428381f722663222283c06701c6204c3c38d071ba60f342fb83db0c9217e48d1846d2f3205a43f08af700f206c4429885710be233c6eb81d30e5e02ec4ea8d470a9e44946f4444b80ce038c4098a6b079a504c1dd84411fe63222220c4f52f32060c3c385f90c921624330906b26de41440e790e10f4e128cb2843cd80ce038cbcc81690f0e1f841e68b21037a204c5d1841708962dc42208b8b0a0e0f641e28b3300e65b2c4ce450780ce038cbcc8169079a2c844098ba3082e1e64bd9444b882e06f43f08e3d1ffa16ec3e4921d253e217490683d9067e074c1f38b331c420af40da44418882019c1e6881317461e6459081bd131e504c3e9932b0d5e2e42220c3cd0813111c0fe43cd83ee019c071881317465e640b48a81079a2e2c3228409078a01cc74c8b7123ae3a42204ca81079a2e2c063864500ce038c4098ba30c9217e43c391a308da1624330921d16e2072c3e98e9920d618c4039871709be104428588dd2e4a49a21e6c06701c6204c5d183bb24322dc21ddc1cb26dd038e03380e310260eec5ab8c4d1aa20f6c404437fa93e0ff2071c3cd07b607dc1dd837f1a7e2b0c32280c701c634b40e18f672e3646a2071c3bb03ee2b0c1e683e1016e0eec32480670b1219843e981cb0c62038c4f68cf3282617e40d28439130e4b7434e871307f90f361dd8b56878359743fb43bb80ce0eec409837f088205c420443bb81c607dc1bf83bb07820f34977817107a2377c57b8da50c8a070c91e92bb10ba2184431885f110e2364458806f018e19141e885f91086030499e86e70232509c83c8de887830eec0b885f70c92038c0fb83d100ce33cc1bf94130bf2162433081cb0fa6204c1e092a92356100c03998bf034a4b744c388e7067e54f43b4949728410f060e581710bee0f44679858914d6377c57b80c703a6218444891c522aa5524039818f25ba10e44c388e7067e483ca9e43bb83ee0dfc5408b8b018e1914033881317461e641e897250fc9038e1e083bb07b6019c0718c4d1012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49246f286dd27b239c46e741958dd2069402c80f5032a0c2c21f84471a221cf419381b1064a14e60bc83db1ece460a192c9151206221c0bc83db290e312417385bf0376184c0f980eb020214e46c842e7922a241442f863b23b205e20cac17900b20c2c0ca8343079a1ddc6a5419580b2352c07a865100b2111c0bc86e9064e34440d881a5087e1e94bce87cd07b605c40ca83172d3a0b9c0dd862d0392071c0f48757064a19146ec872f01ba3dacbfa814f0ca20694bce87192a761724bd6908525c65ad238cd68b2f510c960bc817101ea194437481a507b601640eb92bb10c201bc47a91c526ea1da4a9d85c92f5a297484292e306490b9e3288589034a199c0f9870b020204cc27f8e6b0ea61cbc12282e70772085419f837d111a224c44388591b2616fc3a7419582f205c407a865100b2111c37483271a2206c40d2843f0f4a5e743e685f707b6442499e87dd0b7e170445788b1116601bc0ca888710be529c3b481d301761d3c0dd81c9038e07a40eb87572a7619142e485fb14ba1c6419697ad064a421238cd71f049a5b0c38c474f8ca2162439e81a50cce07cc31880eb0202137c29c8de48363069421f87a52f3a1f340e5924307f6633408080f9026e03f409e926b06aa0aac09681b10ea51d063ab82e8893f05e42fb83db305a127c0bc83db2306100c48a890f116e1154482885f1206221c31d8d2f290e05c417f82fd0b7e075c0dd861303e614e40808d94893f245448788b702f20f6c22a8929093e31247b0472b8dce36e2374c1790dd217dc1ed982d01ea01cc37481790bee0f6c02c879b12fe065c859907f313e101451f8169068622bc45987690ca2482c47a91c5235e0ea41e28ff70bf608ec13486e70eda01bc6498d3b053e01e41968ac08e4b1da43c389e506851ba63a786e90e8201ca374c0f50e9e0c2c03980591b3a10340bc81970f360f6c02c872506861ba49d688512416366464047258efe1f3402c84470b121e1c328923931621cac3928a5d14b648141008c2d2dc916d611185b48edb47dc20689f711651d3e18581790e9e4f74039474f80e605e41ed80590f36065c58e91f7081a22bc437920b1a563664625474b80de02140db818f25d51d062068179122a1c864fb8906878b1e6c1e287ba8db3139c2b5950f26851abe1a58df08c33089c1764603b0ee18c22f3c059190116ee096810111f916de76281131e4516ce0e481f28b2b1bb46e745838f623fa2283c0e50c9e55c224fc5ef158e0f44c1644978e9e21ea220d00703de3c9a208c0591b390a9e3e582a707cd0f663239228877746c4861417980b2111c0bc820087671054b4a417980b205e45ce8915121e22dc1d997a7184d0ece02c817907662e7448a890f116e0eec74c97a7267a2d5a1ddc439034a5d5c3d2979d1d990ece02c819117390c9e02c98fa82f305e43fc830a864b0894171430b80b263e20bcc17900b2111c2be417981ea05e41928b2106162e8c5b88915120a217c31d874b01761e9421f8059088e34444c9898f034a243c45b85ef305a2adcc4083d116660c5cb928d1f076a2d5c1118245069e1bfc84b82e286170c2c5b8432582f203d459087d300b2111c0e58e0f13262e8c55d843d319a0aa40c881a50f4a4e1c921835524d6081407e8101027a04dc84b81b18046089496f86d50535064648a890f116e47dc039417980b22e720adc0592ead04be45788b11166221c8af88f50c0614e42d985bd23d903d602c96f880cf361c58c405980ce01640ad83430c821f8407a8325082e44a409781b503622dc2097c06700b20d0c1928417225203d432085e902f22dc45ab85bb253e4874843833f07b22ae41118b3281eb019c02c815b068606f43f08325082e44a407a81b5025e4a745c5412f8f325e9c3578327172103d6033805902b619340c88343064a105c894896d0f3217a40de817916ae263c4c8898d132601cc27a86af172215c41d9906b2d9619dc8268b33093e0f6418f8e15025e03d45c3800b0b1e5af21d9d6c3171613d44c9898f0f321f4c32085e90ed20eec5c383b32dda11bc82688e92426127cc0386e70dda2ccc39e938e87771e644ed86e70f665acc49943b38ed22e2c3cc8641037a2e1c9fc96ed08de23a44789213300e4ce443386ed16660c04111832d1ae23fc2192c06700b20d0c30c92f3174506c620b81bd0f9216ec8cd885f241a1d2c15e83e68323016424b806703222bc420b912915010646898805980ce0d0c2ca8059164210541d9412f8dda0c7c850405983ee0164942812f00ce0d0c0c88ad91b1617f494283db0bd21e6419184151c1242842298d910dce22c424c856d09a6421c23680a2832301640ad8067068605e41dd8e9915865c6c0c8405983ee160c0ad81f7150205e45ab8067068617a43f08e9900e6104402c82b92e4a11046f18460825f07dc2839285025e2b64283806706860c940ad8e99077504be03383430a0e0f343b4928507b605cc192879902b61f8403c81b126d6214c42b883510be421c424893f1bae028c6dc846d096212a42db80731d32363c9e880bb064604ba283c5070b072dc4b92919a8a0f2a04192815b1d32019c1a187e10a0e160c3f082b92e4a11064c8898d00e62e2c1e284408a0f0c940ad8e9900ce0d0c2f487e10a0e160e02c80728a0f62c4b9284150ed2118403943258ff2) (ReplayFast.packedGroup 6 0x10a4bf7415b82122e8c40e815b16b206f40fd8def14f1056e40e82f103f6056c54142f1a0ba2e820d8ce3d30810646916891c82b710ac0ad4109864e06c440c8d4b064e06c440c8c8103220c9c0d88819021206246cd4109879a05c41eb8433200e07d46fc810905e2108456b42f188ba10cc80381f50b1206941d983a92c5e0ec47e791b7260624947eb82ff05e1042632885890fa6072c92186670c6210cc1eb845d03ea401c7a78fd70212150417f9010879b0f5c6fc88990fa610bc0e583fb02e20ecc1e6441188ba3f5a0d8c1b104a3015469a41b183220c9c0d8882280fb0944555807d15bd094603c8077197d06c602a841118de05c40d8818918c508fe0f4906e83630154684823f036207dc1eb817104a2112e02a8ae484a31e6402a8251084236120d8d4130bf2069432686610fa6072c4c381f70872490c70781b0888b100c07a444180aa3612208c05518de0f5c0fb8171047e10440e5864d00aa3d3c0c485f90882100c2228acb1a6e0942222c0550f3a2b94128c2511acd11060c487d307f611dca9e42518882094408d92988823111402a8d53084e1042222c6d100e510460b880551aa61e7480b825086ff42441bf43b388ba0eca1ffc0bb255d0bc67eb900720220bc417b8fbb098a3e7a1e6c42f03ea2b341de8427200d0ece7a7816107533d3c7eb818520420104765811f1e010df61e983bd194d0c9e0c8881d103607e462681f905ce321a192c77108890c2e3d0835725850b9e3b98171225e24d44299374854f453c3d5895884a321844ac850c832306441048b9c847f01546e14209903205ba0d8c0b307fa0fec84d82ab2a7a1e9c93241918322206a0cac42118cd06460b7817983f22c820b7c0551701056e3b9864722a1038e1df936680ab05e4b7b80e3122a243c45b8055032a05e41ed830b08a9038e02a85e680b33f5c1638f7e80ab038c0bc83db00aa245448788b7092601640bc85f707b660b40ca8cfe81eb1e9c7fa405980b2245448788b702f20f6c249405980b235140c8405980b2111c3e781cb122a2f040ad8073120e4714481920b0f3603d20adc19502f20f6c68b93dd24ae33ea02ac0e300aa101c02c81b11b3901560b7815b00a905be039805902f20f6c11f831b08aa22cc47a88af114a482c1b385f7088e1e6c0cb840d0412365c46896a7078a0e94351875b104a1f843bd892b110a281c0e183cd054e1824306816f08c6232211fc19500b206c402a836702f20f6c67e89d713b2070c203844f115e22c4459920b114a217c47a92b1054e05bc67b815b887e056a0b7c40702f217dc1ed879b032e05bcb5383c5074a0ea4351875b047e494a0d8c0551a8a2fbc02a843d02b705e41ed900680ab06c402c844703961f3c0bc83db00aa0c6c22a80591afa2f0445788b3241647140ad807301eb1f4c0ca817907b6065c6d0840d06860e943b3833f285e0ffa02ac0591afa2f040ca817907b6345467b841522d2065c02a8d1706861f4c3b3942f244e0cfc1d2920b239622bc12840e381c603d41738915121e22dc0ca817907b60c942498c36864b065407180f505ce245448788b7267a0c2e18d8c4085cf0b9c29c817d032a10f40e598bf1d9a0c2c173c17d122a243c45b89070c7606540bc83db00b2111ca438ce702e20b9c99e818f08064a8ca5381bb00de1b9c13d8205064e0df4c15873d06490df60be98bf1d990c9e18b984f053e381a07ac0e302f20f6c07a83b323060df419343b382f20f6c2089183061606941d9441182f20f6ca438ce7031e0ece20a849e81eb038c48a890f116e065407a837d189e0ecc61b437d922a243c45b819519ce4cf418d8415188503d60bc83db122a243c45b81951206221c8bc80f50616490c0758059088e0814080849319e214cc675430b922a243c45b817907b6115418d819502f24f7467240f58396199c48a890f116e2414447885f120e18ec0ca817907b65eec6738171267a0d0c20192a3294e074c18b806f0dce056c3e98767285e100419f837d042a0a8466840e388960c2c07a819502fa01640718c4b19da34ac21f93872af6101cabc8fbe81c706540bc805902e210440e1840701c618147b28d12879b101c22640f5832a05e41ed805901ea0f34328969f08aa22bc45991c50e32471447a817907b639fc73e80591a4234ac859916b0f5617ec5c2471982f217dc8aa807288970c2c02c844b19021e940ca8a552485112e185817900b21c6462c8c4b23ee103443743cd82f2065402c8343079a1ddc690969f08951c660ca817907b60164b4f8abb08aa0cfc457920b0dff01cc3cd81971b751ba667985fb25ba0302288d1531235065602c8447032a0802193c413082a313a0d8c17900b237e49428d9c832b01640bc86e901ea06540d8830b088e344419398fb122a241c8e285f707b660b418b81a5087e1e94bce84f51d32144450b96a10e964cdc37f83b5048a4b7c1a697aa864f06c448a890f116e05e41ed845483631ba407a819509ea069402c8447064e0c2c3d28d11087e5e740d883172d3a5a8468f83b5048a0d3452e86ff25be5eaa0d8c6e901ea065474c81b1068605e41ed805908aa22c442f92b11b3906c63748059088e0c2c68880f5064e06540bc81a5087e1e94bce84f507b6115445788870361184e122933683631f343c386010e7a199c52e8dd90dfe)) (q (ReplayFast.packedGroup 6 0x9a495d42f0eaa446c893892a905f08cc11886832949187630e882e92e318749c8496d80aa2c324a9c61f27b5252e6608055178924ee6de8055183124d60d784c492571b742a345978b2e43fa494c3051f8d248e0328f50923f247c81284b71da5247e25884b31dad247648e8f1d06063c7a48ec30f06123e4247bc8f71efa0dac79c48f786d20dd47a645b78b6e3be2473c70f212e576c15b48dfae4e301246ec6d5223523660088009013123168618d6d109d22c64588630823f047c46248d18c9e311a158c2b90561165e33385968e9f067c0f942ef8e9e3c7c1778f1c8e9f0bcc7dc411f824a047c78540d38e9e0a82068c03d1c150006068800101a5009e0138080919f1dc405e48c59d3e048c76a48ad915a3a7c08a8ea69163166c2f048ad8232047c76f48999d263a242c98e3a84f309e476b8277201909e613d82791d95225677382f505e63cca449c2c9205d22464488eb104f63e2a448c26f04da3b5a446c321152921e6522901c90e3129c2598519204d21be3b68a9490c71c0c169891323221f4c3ec8e4d0e6505460a8853d196d215e38782d128a5212636a897c90870a34c47480985aa44723f2c4cb21851f7603290a68ef71dec2b08e348f9f22b457647cbaa9661623bec2cf224d1bf614286fc8ef7562c576476d864630123adca8915fa01e45df474b952a302c03c8b0c8e6b0e7497247198a7a425a30bc0770c2d0cf615c833c8d571aac5fa841917d11aae203840d17cd01ee53f8b7700f62caa30bc0791985108e07780f71525105e384964f01d20ada205c3cb04110d7e205835f26be370a205cc6f1912102c633435f882e108c6c242cd838a5ac2163cdf70e6a344a0edc6850d261cca0bcc8c512ad056e320922311e223b4433894b03b61854b4d41098b0e028c85c86168197032c2868d4b00aa206469a40cb821205e4286815b01960b1c16681890ca20ae41af87ef0fe21aac7da80410a3e144cc17856526391aae16381090572056c0bc850d01960b341af966516fa1c621d9c185305e58ea1afc50d031219445be810905721f748dc8041305e0eccbfc97ff02920d7a1d9c2b91c06439cbea87cf0ecd0b3622e8822858f04240bc850d02b6032c0b882c7059a3d240b883430efa3d6c3ad82c905960afc3298f390e96608a166c10902f214340b8815b01960b32163c2b90ca20b347a482c705720b241658f391dda4b848008f42859b208c0fa833108b23d3c7a983d3185d032e15c864d1032032c0c48b7d07660b343ee80bb03ee015435542cd828e0b341eb8f00859b062415c8a510c9a198406682b916fa4f3c0c48055055e50bc84a906b0ece32446d640cb8c9a05c40658f49059a0d0c3be875b85723d6c16482cb057e3ce4c118f4100864004055906b26510b3615c8a5121f63ce43f882c91eb5032e08881710eb60d0c0a3877d0572608c16692b30196033497098b51d5a42f47aa8f591d563cec25a907300a609a4adf475b857229440a3875a82b705e40b8850d0212056c102876d031202f422e877a8edb04240bc850d02b60ae4328876d16fa4db43e587dd2cca1c623eec2b91cca3bccbfc87cf8fa6612a3e5c10902f214340ad845d04091dd67808f7f05823eea3b6c65102e2081415c845d1e921db4163cf5b0fe23d0cc4992e11dda0b1c79c476d85720b2416582bf1e721dd4776415b82e2056c0c483430eda1dee7a4877b1eb61df63f887771eb91dee15c82c905960afc79c98230eeb625c7a0415b82e20ae4528815b0eb60ecc3b68ef2876717e42c4864d0cc21fbc3f897811ca2407c0af90d707651db640c83388eb743ec3f882cc8e9f00e49dc474b9f563d0239ac71b1bb1143608481790a1a206a38cc1b929a1143640e81fb103a14340c480bd0f1e05cc38c450d903a0ae432485f914a21cd45be936d0a1a11741e6450d8572207439a8b7d26da0ae452885f90cc2117433c850d1de65344b8c97fa8e6b0ae452885f90c92162433090fb220658943af932d2ae246449e74719ab963d72166cf391eb60b3477646d18f82395a355cf8518dd1826ac1918104610f3615c83cc8bcf109c104453985064f3a0bcc179173914ce2b584e72f0a48d223bc42b1c4e50520bccba3021205bc40c817916ae07ec23b450d85725894b88932d0a0e3bca23bcba108ee2a0224fc0cd093d13165d0871b1715127e38d8f0e89273e341b4900288ef1dcc0c8c19112cd11367878dc10e3636b2208c055018a033457043cd9de65344bc090be8767433439a415b8bf2193433090fd0a0e1fb480f41098212056c1e68411076606f467692b903690ece68983b30369104668a8cf119a606d21e6c44d0212056c1e684111a9611dc40c8d4e88ef191c5ee816902e602f487d8769123a1aac4a2444d8212056c22684119aa204240ad83cd082205c40c981bd03be0f5c17392891f0a364c23b8dfb017a02ec429865110be223c22e81d70c8a376c39782ed042a0e043b4906b19091046669881903f62be41eb8411037a17dc7c28115023e419223bc5f719510f36084815b079a015469a844d82e217dc1eb8d6a879b056c08480551b7e34e40b88193037a01541eb82e71f0a55246e280bb10a2214c32690b110be075c3228daf0e5e351ca008db2876710ac6bf43a9877e0822193c3211735082622d900682b72e74104815a85e3) (q (ReplayFast.packedGroup 6 0x6fe3b487871a5d06b63e191cf120a217c48188a50be2070cbb992c118b602ec0b49348825708b41ca804105c5049e39382ec80eb05b4af781691d0901c640d898f239e241c8e288f503ea01c40938073032e01d457b8ffb1fee4524373806f1c62338a03ac197239e240c9058074824f01c40fa86671d3213d421981a5319e04ac5368af71b4a070c09381ad19c5049e53691cf120e471431d885528fe049c6e9412bb19e13d48e7890f1096241442f890322f21e6491f8a1715b206fc65c80f504460cac8268d6b14720b94b1e87ff0ffa1c4c38780bb05fe1d2418a812b1b22249c2a793e51b1506fe50b91cf120e471431d885528fe049c6c541ad81ea088c19585b501834134b0980c0824f05cc37480bc80e307d48e78907238a241442f86670c7601c468c8af708e2369474c842f03961f4c1fe8d6700e501c68e78903241601c4039819700eb1e742138cd7085e072c3e9891680e3473c487884b120a217c4819179120e17c431d86591d3210cc0d298cf283e285c56c8cff1422285418e80c514ee03d422e80710982049c2b185610ab603ac6c58d8f20ea3642038c79911ea01bc03c807500e227f40d681af03aa183c30a81bf038223243fe80050e921d1441849fd8f3250843dd8ef70ed21b9c07282a1271227f253bcad9066e32e403b83dd1d8629dc77b4cd7a39e241c3ce8659032e17c44819179084e1ffc30688c908c60ca450889c6931f263c5d18993103618ec2f7879903ea2a043378903120a241c905917910be23d491f8b711d3210bc0e587d300e60fec1fe8427067e0d44401933f0e7a1d2430a8b9119ae0aa46ba8b330656068c6b18169070e48dcc588b8a9aeb0f249504cd7950218ec5a3942f1a72031466b80eb30ce618c5c585630ace2e1a6b8c553172116d68e7890510be02f44f2870d0ed202ec2da963d001e4132374c58909ea1ba26b6c055168535ae3df86152492413405e91712c79359e9d68d65a85e1d9c05e4d6384464954b318f170ed252843d980392fa135762108b9a9a8f4b2403946e1834a1b849214d3b88ba3e4a0d1c42f04460cac471967703464d3a69cc31d150134de2138af69a5f279405e4d2780aa2fea479d3ad00e512ae2c38173014623cc25581b299ef139c2b5973f2a1e34a225cc7c909712016481890522f2217c40287fe82ff55247fb904502fd2c760b98b1c944326b402a8a20967f358c02a8bec814b107c0524a1d811647822d9ce9b0b660aba0bbc5e502ed25b602a8bb487cf25b45c0417782e605b6c2e970e82b3054c4a981f2814b070c3e18659143a605caf78903120a056485888a519ee05dc0b6940707ce2cfc052988b033649d268ec21128d642125c7c0f7171d342e42e8ced914a33b263dc63918f5088668582209a3754841504d15837a38da685c1c31c6d0e463e181c30c76473c4818905114a217c8af92c1291e4bc43f4816901761da41c84d038bf61daa67ed19d149d1b4e36992f099ef161c31f88d28cdb18e43e18cea89c71c6c06686470cda241446a915f27c2138a240c1830bf612023a5cc0b152a1d2c2b1914099e70f2c20c900699db0a940e1937d07d201cc19f939499d741ecb914ce7a58a3202672c5fb22c133463279742998728cc05e40e38f36038a638cb0d19962fea1e1c323078523868ed80bc8eb701dc3ad410d8cbe06743cd810d27811ebe44194348e571cac6e0460b98e201545db44918922156432d85f7032603c48c3900911c21ebc30543c38786065c2028f288a6f1e6429b4cbf8bf2472465d4cbda39254a465dc09500ba018484d4cb7a7021d3a648c1c51bdd32163f0881c98db1dcc7f0417982f24d025d8cc6d00aa2ec256acad500aa2a3a54fca9f00aa2a1a631cbe5162206246344c27984e2e02627cb81079601ca0f2c1bd03ca07842019442985f357462e92511b0530b64098dc0984f0f5c69a4bf587ae2f825f7cbe318d22c3a288d5db0a212f7614b824526d12f06b6f92430e7a4c4a5dfc79b25992e560c48be1161a31a46094455ae1a2ed2097c12f08a92e165f08c0d161a481c6094b7795f63154582472b80aa30722dec48f0b7a1cac26d4b63891e17f426a4b5bad766102595c42928a92c762f487710c7e36da47fc8ff2079056e0b9815a95e317e432487aa95db17dc1ed819322212b863b892128a0712dc659850295bf064c2f8931e94f71ad49dd86d52fa63a1a48fc91f14f52b7602a8c0a95af06a47384ad1999a1d9a567c7cf15e50b061608e9e959b46e42d74acb83d60802098c131310915466e48dcf1bb215446f24ac78686304a562cd6501792b0614c82970daa5a9253fd60b0e6529ee8148ed5096a408a160cebd05823ac208aca7b022a29fa55bc46908d6462253dca7b1dbd29fe79181171fcd29e63848a79122529ee77c811d1e15045609181151e5d29e63e9919094d33bb478485931e25047e08f8ec51df204847f34a519cc23e9c70c4a4b9f163c341608fc4947f0a1c1bd49ed826627b23aec75d2bad281e03488e2912b225465e49ed80ca07bcb30427984f23fa47eb827d1d8922464488f751d8a09d47f449eb83de5c4a4edc6df307527660038ace915b0ae415945b7915a16da4ebc14329f5275623c90aa933b02ac16a946c930b0f2c5aa444b88962a52177c2ef1e2925fe01e94ac92fb187c937402780a6) (ReplayFast.packedGroup 6 0x1c419a817d0cce01540d2843f0f4a4e1cbce87250396490c07c8101025a49ac1f391cf1206221c3bf96f10ece137c27893652f6e2f046d8477f83ea09441f391cf120a421c0b8952d06851c9612881f500aa05bc6248d8482df07d40b7425180e207d41284657844a238a312cb971721175e6b88b8a8b6f01c45ab43918ca62d342e79234866b07d49f94329a83e34b20c6d1cf120a217c62489391b4501c60c68071066a473c48391c507223a6432b8725316216dc3bf843d03961f4c707866712c20ca2220d1cf120e47149d643298ece492431287a30e9a46d2038c07100aa361419483910f9a0cd48e78907238a11040c685d706861e1c30088812f7e293a440c44100e5175e8e78907238a23ca194c44100e2175c02a83291b85175e03884410c7601545af8941170511062eb80710881175e32b80710cd222042eb820491030e440c687cd087e1e9440881a52f3a13d4038883111024922418c0551451175e19a91cf120a217c1c886570e4a10fc0d287a52f3a1f3440881c309ea063433483430e1a02ec4188881209a4a942eb48818dbe347a418c46b1a851d0609b820486530ca403945d783e6204407c813d0e81049e06e8126890b60d4abc9386831b0e442eb818c844301549d68d60831b0e44110805500e23424333863b0cb2195c3e68a2507ce28a46c291cf0e4a070c1528903120a241c0c6885f11ea47141a1847116da075c2c4865124722b946d6816912264d947a191af1cbe36ac24290d70b9245ac0e381c903d201cc01195211061195e03893f2844308841c885d780e20cd43e98e990396199c8e78907238a4fccc66942f0ece16de4798342866b01c40b74221872201c40b7833500aa342433488230f9a36148e7890510be16dc5b68221122648e22dbd1cf120a217c31d81c316da08840ec81d70f0e02ec0b494d112623d0a1c8c0712de10d3e357984d01790d361a78a4886334714736428187ba0f2c65541c19262239203acff700de3fec373825c80e301c440a8075174207040e59019102a01cc3cd83cb15760cfc18c8073032e33842eb83a703ea227457a88591cd9070603a8071086e20546d18ba10c7607040fa8af5239e241442f84711a2e0cac5d88073034a4e541a780f5102a368c0e18a6514ce11c468b832b0446335c3418a390e5a1af46be8ddc838301c440a807519c207d457a8321038109fe22e8fd8838301c440a80751742338422e83dd1fad01d60388075039640640398abb067e1f641408111086e613c0e0827f0633072c80c85b684ff1f6421b81cb2032613c0398abb06a66334bc68815132609fcc5982ab055229dc0d1427f886e2d1c22e8d3918f107060e08197239e240c483920b238a39b4aaf92e907961e6c4fb8a4f198a02f41d381692a520c3c17b83ab1991070659983c9064208f469d407580ea0704038843704fe0cac1118391239e285c50989051762421c03992210f4a06941da90cb069a0d3c07a8cd719d602f213fc075050201c421b91cf120e471413f80731cda33cc65c427f80ea07041408071086e199c31d87a5034a347c1da845d177e32e419083dd10aa211c7378d8b1a0602f203ac1c116e201d41118b4e80eb0a04038866716660c8451580730f4a069468f845d1fae39cc3b585e3257a01d43d88a3f1fd1070614080710c760c6413f81c10b6f01cc22e8bb0838309fc8e78905210e044442f8437244202f40d28d1f01ea16dc67f80c503820c740e98d67037605a4114871f03e64fbc22e8e9c8b6f473c482915f0be219a43e1977302da4bc403a89c7017605a43b487170b6d09fe31d91cf120a217c48391c5110223d42f88a1500ee360419080731a3e08ec8a4947f07ba4dcc0b48c5b04fd0c665b88b470f86342c238428180e20a040e5901900e62aec19f83191b0607d432b832b1761195e0cb8ab1239e1e6c1e5823d0cae240a18cc0710502072c80c807303ea11745408abd17620c6455842818c76305c0fa8ad91502070c3e185f118f6473cbb9816d0ed2240c4828169114a217c8af838f1a1e1fa419f82811579305e0388d83086e33b403981f515b22ac420c8c1699db01c46c184370f4a06941da81f515b21f0c8e78bbf120633b455e4d8383ea2a026bfd34d11c535f6c79839494ef507453b8d1db19a0aac55d8353283a088c1ca857f0f1242bc93b4ceb9ad6347467580229ad71e240c183949acf18ec0ec81d30c2a05a474291429ac73f8c697c3151e45343ea4787c30fd202ec7bc43ff8386523c3e187e907fe0fa2515c419173525c635a86f68b6f04443d281a51a3e03d41418285023e16dca98853d123620442c28a2b12e133ae84280a705c5335e34e8cb7a37660ac387870305c9316e3b4821507292efe0e191cf120a457c48188a50c765dcc3e180bb0fd21c5c9d94bb1a39e17c43cd95110ed227f2508ca111d892d3e2f7807494ef00ec65b4a15991611c465c4a11835e3f5a4fec90711ea0f2c7fd86e71a1d01c633480708eb704443ad49c78c7233aa4c7c3d72e15249e55b952e922f0f2c5df4909adea2d3a418c1a72f591ffe95389d888c702f45d840d1850a03421a4c46306911ff619489c68e9302149754745803243c2134c2691f911ba633391d28bab38e488c45b58c6e24221acc69906b102ce2ea80b28ac7095497c44c18c923f320e0c6472e61)))) (q (q (ReplayFast.packedGroup 6 0x2c823b1c0bd0bca18ec0bb87250cde241c8e2807111e62c82392c7f9017a19a42168725037a4114481881b24f206fc858842d24be1fe48ca980f069618ac91d879908ee5e0caef8b908e4b1fe4334881b085a01c493c81bf16411c663348c288d93463c0394509866601ca0bbc509102a02f40bb9045120a421c5b892211b45184637c827882ef142405e9045120642c40bb8815168a60645d04177817a01c45908177102a321a2dbc3cb29f914262848da50a1216dc9928b708b6f142429ac07118cd142628480bd0a6a4114482885f1a2914d694b8ba28a1301c46449485017913c60388fda88830cd4250908c87ff1a3c34a875123f90ca6109927e85a725dc17641d3a90212e2094c129250e1ea43b1838c82df084c344820d0d361e2c1c641298d1a3b74acd40718cd205bc1028129065217c48e78907238a45540398129065205c4038816f03a605f41698437039662fc40a8667034a5b7c3d292431ec60d5cc668ecd1a3e150c81a86df25be13c438c83350b1239c437485e10ef616747ab43298a6a01c40e984370252473c1948907238a23d416981cb102a05f428483ff1a4a44ac64b43ff8a6a04a48e78329120e471447a8905210e01c40b78669244202f403994b3032e557c7fd8ff70f3634f4373806f2fb217ec9de8d3f08da4102194c2d3039601c40e9881502fa04a40b781a52dbe1e9492180eb1a3e633496f8ac31a9e243c4258905210e488405e8335123634fcab18d3c85a7074c40a812905a631242dc8da285a704a403881d3102a05bc56182d3065202f42f88d4f1a5a01cc4d281970f36557ca598d3f2fb234f21e0c5cb0f3e440a194d1cf120e47144f293ad29210b4e038816f0252074c40a8ac3239e24148af885f1206229431d82d3272a0cfc22e8d4f07fe34b2169d1cf120a217c31d8d2d08e233ba0e9c129239e241c8e285f105a645540e942d38252473c48391c511ea0ca421781cb260e1f4c1fe80710782074c9d68ffb2092293c05e86e70ed205a432887ab31623d0c83585fb0d7e0b4cae088be878304a4194842f03964c1c3e983fd0cce074c2208d6483a7074c039432983a64c1c09485f102de18ec8e78905120e23d48e2832902e231248aa8d5f1592387c1eb9375017a4a8c3b48d551a0e17ec6ab931d08da15849d843b79aee08ec48b41d3878210cc98381cb0fa60fec1ab83fd2f1a04a40e981a5239e2414843872505560edc07a86c8876f0f0421981cb260e1f4c1fe81d30252473c482908702e216dc48391c5076e1c9415583fb06ae490cbc681a502de199c31d8611017a19442a080b30f4e39c41eb8c2525451c9621981cb0fa60ff409486670e4916de09491cf120a421c98383c10866072c3e983fb06ae0ff4bc681d3034a199c2db80f50e4a0aac364c5410d911c963e9942f0ece1b222dbd3070782074c2db843303961f4c1fe82ab02520fec1ab92432f1a06940b786670c76184405e86510a8202cc3d38e71156221545744611a39e24148438d728b6f4c1c1e0843303961f4c1fe92430162074c0388667285e0acc41787670f2206246bc43c1886605bc09481d3260e18ec03881711892473c4838ad90c22633c2db832b034a03d48e288f50e4a19441eb9375294e4a8c3b486e700de01e41508227044a1dfcbde8185004205843e883c107691dfe3008d07141a1f42392d1cf120a421c364cd73017918468e78907238a05c41db8c49197116de8e7890510be05c45fb8c4919fd0eae82b836283a70ca4219930703961f4c1fd835707fa490c05880eb2f1a14d409491cf120a421c0d2816f00e2199c1d580f503a60aac2a080bd02e62794051876908da62c44f78d3f209a1a749eb82270d921bcc69e454192c21944826924f0d39074e09491cf120a217c333942f0ece35b405e80c502e6074a1d5d1cf120e23d42f88d510a8241a464a832128420eac3b498b11a7d15063e9833719de20bca1781b905661d9c779879131ce0392194c12900e235448e7890322f20ca229ac16f00e22b0a284ce6d00e513c6bc680bd03121e3c4f28d7913ce13c2131c2a9193504a61318129102a16dc1d0c0731b0e2e8219ac5891d41098e19a81cb085e01c4094817d317e20540b78667034a5b7c3d292431ec60d5476698cd1a3e0aa42a180650fba40d42a08ba116ae264c13197230ee6008c1128905225e162445898b682532e8c094956f066a10bc30881cb0fa60fec19f83fd00e2199c48a8903120a482c8bc908716ae419c05e8767285e01cca5984271aea0e844018b3305f60cac7ec412997461c942db8335085e072c30887d307fa490c05880eb07f60d5c1aa978d02de199c31d8915120a243c46a90871096419c05e858912c219443b384df0e2650bc29a8b91020a48d4011956d1716031c1d581290a120c5c190806f0e2e2ccc3fb822522691c960b78a808c2316dc3088725174a361c5b546118b6e0cd40e5816f248603ac3928a85174a315c48a92410ee602f448189050c2a18443df912f0b12221c7cb8169171a193ca94923517124cc45c947259742491c2db44f1844e0dfa19acb71066a20545d094db0b6d0cd65b88f811745094684480bc82df09440fa8071066a05f431d805509e224240b78171239e3124a4394fd2546241c0c78d5300de072c21e94a7309e4d3c373813d04ba0a7c64e44f183ea) (q (ReplayFast.packedGroup 6 0x20c7b88f1b05e63dda02ec3950ed218ec2f891392a39013622e802f014a4c1c3ec8c7302ee013402e80610a12097412b88d9198e1a0c159953903820fda030c7d922ba31ccbc685890bf601840a78143010e0234725802321c226241fd864f0e6e4c5486382c480c317ec12e92d900c22cbc594819d30d101860de863b0be2064ca8e87a9263d01760de81770dce1be437b85fb0d061aec62386b52a720acc05595db1de6335464593eb0f2e17bcb918903120e42c447a833306121eea026c669005e029498387d918e619940de81770b1218ec383804d07ee18ac1fd82ab013a142412e825700de053c0a1803d013208bc496958d2a1e0174030895327d615442f0873d0ce2391c2f18907238a1224251409d87ee0aa491287d922ba31ccbc684bf013a053c0438e4b237d027676085fb04ba4b6426d812d0a9e04fc01186711352240c0c790b101ee0782026c7d922ba31ccbc6858906a602742e485cb0b9a178c9f5970f1206241c85891c50b3a16843c4916f0b36167c12b898916664c8c075804d00de053c3768ab72819013602680d48b3b172c9f5873d0bf6178c2e685c90fb24574639978d0b1217b41ca825702d2060c2ce8b331312064c0d9806f01a917b63ec915d18e65e342c48383045a1b94327898911ca0354233806f029e14cc3768b330c4a17b2376c1bd03264c8c0db83dd01ed1b96bc686692f7a186ca9c82a901aa01bc0a780992a1e15442448b330bdb391c251c6ed170d12263348551032606dc1ee85ec81ab06f412e8b33264603ac03680230666273a04ec3530fb2457463986652f1a162404e87891f0645bc12b88e716660354327825f01ba16ac17183f3091103560c985f1263e03acbc68f8311ce1f6463982570cd2229c06c814901aa4bfc55b80230c36187ca87837f0aa21e8c25186e50e7a17b643485ec91cf54a445380d902920354760814309b5229e17182ed05561cc204ec7d918e618ec04e83bb072a05a42d2825700de2ccc3f1c5f103265ff4a8e45a584ba142659981bd0c765474240c903216214221ddc383077616ba04ec7d922ba5e346838481013a0e542d2814f0286021c17182a91c9649122d2c5a5029203545cc45a585c64c9c15485a52db902762408d0706a61f648ae8c730cca5e340de85890c760e0c11797bd0b5e54e423382d505520aac902802327d60274b268087281a063c12e81550a9e19c47bd87a9920642c407bc0f70666328a383c7d922ba5e3437c86f70bf608bc6b58c470d721ad4a9c82ed055205240a18ec109a9130e2c484c3013a2b5a29ac8fd027e0ffa244c48901ba435c176450185c60b9405d814901ba04cc35f95b50e0e61ac9fa85490be2175a278c7811d150c567f381d9059640aa184c3dd16750b161c187e283cb0d2c1d881e5002e59d20f2d19505560aa41a58911035a0e2c1c6818303021e2412441ada32a0aa4635978d045a08bc8a98936819f148c7068524814b00bc216834b076218ac8ca978d02ee01c433481ff2e46240c85893070f4a480469196df08ba0794c2696cb0446091484b80eb156e4a3c0a79054805f01c40178c87005e2e8448a97771b4600be01780cf014a01c4a6d8c4c805f033c052802f2e46241442f948f257a1da43e189c7038601c43bd82c51f2e140490a8aa1065e06b2162c07118ed033e29a80a5819e0294017972329b6240c85882c5168a2d42162c0cf014a5c8c482885f291e1f0c4e394db0c7614044a48b56819f033c052c2c518460b14be2839706ce26344c885ef01490b1648a87a916e22454162890321624c1c9919573120642c499192730326241c8e28905148e00bc31d831506120bf41878cff142e17c421a98cf0f4a0cbc2788cb90446215451c95d52ba61ad41ca93051c612156341868b196d1dbe2b78499211e1442278c3dd10aa3e4c7d68fdf1b161b7c47342c5805e363a0c6c41f041105b66c38072819f06f40c6402f8cd201c4557802e81432dd48b68b5c805f00bc6d180a1037a00bc0c680cf005e05b456c80710c7619a41628d8b10aa229c19883e9976201ca162c177041601ca0b6c0a1019e00bc9838ad924e6100c48a89032162241442f84e5319e4c8c075817702d2334450b94011b22139c2b586cd0a8e50342ee834c819f00bc5b840a180e2319c017c5ef005e605c48190b1168a2e8401785ef302e240c85893c102ee16445a29384805f01c464384f10bde13cc95e816d0ed205a4af985ef02da070c31d8915120a217c0ec802f1206229495e876f0f86271c1f480a1058a033a487c2cb1fcd06365b8818d1a59242694891ce812f004c04b48b1ac3a1e2c85495c8910321a45b4484b8ca65e82128c333169505de05e908910962054128817716ae49cc2158d50909702f40bb884b2b96250a425c1771bea02f23e8c0d901aa059c971425182ee09440388c4c8e4b0ccc5b544f980e206fe33481fe82ef05dc39281bf017a13e482287a9920642c40de8508837f02f48228905210e179431d8669085a1d8c691881b174606fc93c476386962ae421691950d5e38b400e8e2489f31d8c05e807109f23224590881525d2321a27cc07118be2c6440a817309f231723b1c0bd00e218ec3b18d2319111d8e1a585e50cde24148438ab91be238b490089cc8e4b05dc3b18725017a1794364477f807a00ec1ca477b80e2) (ReplayFast.packedGroup 6 0x38c05e4509826e050c0a782e305da2adc84b87270a8e186c993450180760eca26ec01d0022002400c806081c7038c0bb8bb9099f2eec6c38bc681c7324c65380e31785132e5908c81176a321c2dc8c4c8913352c5ce8489183113165b28b03009a2da2261cb1116062cac58744bf80e6109410444a39606361c587448985ce37da240ccd30bee53746bd444380e2019c2f880710c7619bc48388f500ce05c4a4394fd0b82265c62e406780ce2c8a1e0d17f0eca0fcc51643a180e218ec4fc8b2086af54f486d953a86135cac99342c59c0223f2129d8c1219d0946bc68227044a45bc3ae93f11b9a0ed206ac0dd05aa54e4bde408386ae594a035c02f009a05dc0388669260e10c43ec978d01aa0cac0ff806b20260ecc023803b001e010447182a1052e0b8c17687a52dbe091496f876f2d4501ae0bb802f009a4c1c06a866900e210c419581ff0cca020c9fd806b04a2571c9fe8a310122238c14b80692c990946b1293fb2d065e343ec85890f4a5b7c86587530fa21dbc17690552c46022c327853280d758949fd96832f1a1f640de82252bae1d748b787d507ee18ac1fd87530552073407d95212d1e4a3c75d825100d5020e0bb802f009a4c1c06a866900e210c419581ff0fb2020c6bc8253058a4fac2e587a3062a16bc35c95c6858b19a403881ff101601ac14b8ac122f9094e3ec87a52196243416282a1026e053c0458ab704a65fdc03042c5adbe5e3436a82c50d0e1ad43e882ec858b335c2c086f4810705dc017804d260e0354334807108620cac0ff81bd044e0894162831527d60c24041825192120e82041c43127d619a4038832b03fe5e343ec8665037a05dc2c4806b053e04dc0a78085156e438403083fb02c60d6c1bf86dd010501ae33281bd0b1255340358069010717842f1970f120642c412881bd01065d8a184d31106110c56bc685cb0f461e7c1e08a3b0c3e0dfa184c6650b12202c36a86f50bf654a42d791af0fca133c912953902c60b542618154858b08943ec81bd0f4a432c12983b506aa01844f789091325094e2e681a114760182093d16f0ec244d206ac0710cd203540ff40f7aa7216c206ad307065e0354c71802f08621f64639804d02ee017407b825316ae049c12b8d871651094e3b481bd1212049c12b95111919049e4bf85a481ef03dc1d08b5681ef1f6463981bd12125d8c56f80f704ae109464640d5805e01349838431065e5e340de863b0cd25b7c126835731c60354b4193fb2c4a575caa2875305da02ec0a487d12a1e186c335957d2e1d03560178177009a4c1c21896df049a0d54197805d01aa049c6bc8b56824f05dc86a85af0b9a40b436f871f04f22cca06ad78d037a2424bb18adf01ee03542fd8ce511cd03de86a85af0bf6035617e88bf1fd10296bc682e905da0aa415582250d3a02768a980f4811b0e54162838e80bb1be437b868100b901363348071009a07fa041c42500e50186bc695fa80bb1bdc8878ce4809f17c40c9892f2a39013605281bd005e013420184312ec6189c8c58724809b029401781770b1218ec334978d009a2874198881b0fb24574027805d00de053c0a18137010a024455b802321c226241fd864f06a61cdc0308e77281a1e2411594b51de605a43f18b4680c306f431d86690aa219c448189052162217c18a81bd013a0ccc59d405d809e00bc334804d10361f648ae83312f1a02940bb805d053e0a844ad954d0456004400b806b011a018436c95c1010654e447283f6810750bc39d854c80c30294026804f00ba19a440d802f0fb20cc414f954d011a091c034895b037a05dc31d80610c4a19c4482885f22be17bc04181d909ca02ec0aa857b01aa172c9f589010ea61c0c73240d582d219942c484a52362202c3b4844305963f8c6978fec80c30294026804f00ba19a440d802f0fb20cc414f954d011a091c00b82a10456256c332978d037a05dc2c4863b2a3a240c48290b110be457c030864f013a076427280bb02d2055450882cb08861da474585b1071e436428b83f31cc902760de8333280233d2030c6690aa20182046c331053e01ac0bb863b0bf658a426d84790a9e052439b8671120a457c03085ef010647bc262973d205d020e4348b3a80c317c4434807280bb013c0178669009a206c19880a5037a05dc02e80611d761e8c36a93ea80c31f64aa686db00221bd434182b32a724da42f184812e1d0176027802f0cd2013440d87d922ba0cc40528a1d2f1a05dc038863b0bf61bc4030829700ba03ac09f8e4b010603ec24e84d513aa2b7c2eb86711ef624140ce8b15148e2d8202ecca10de21bcc2fd87d90cca5e3409680831352177c9f58753212e1a4ca9c805d07124a54265815481074574bc6802321c20fec1fe8353055a5072030c6f10de600bc334881b0fb21994198978d037a05dc31d895b04a6137400b80691ce21e7c02e924b02aa153c240867080bb1624327931b21b1013e0178669009a206c3ec915d0662029450e978d0446013c0a78143026e021455b98af05c5013e052802f0cd2013440d87d93166088c19881772cee0a5c4718247009e1bd482a96a3296a58f40b480bb0bde4fd2027c04f002e088c14b806b00d2091c37382b90cd2206c33282552f1a0d9c25385fb0de6593490287970f3e202c15581272d220b8c0a484d50a0205a402e85d71daa))) (q (ReplayFast.packedGroup 6 0x17a446c8d508793017c1118395071a1dfc9a6857b19f10e062138580835b2b4c2128aa4830706b402f85ed030600bc0ff83810792206a151c7c30386088c195963d05ca02ec1519039291e1da442e838d114a58fa1e4ca5d07910e0630c85ed00be0cac0d68183005e088c2e086ed02d20e02376cf2b0f5a0cfcafe461980e610642e0c1ad030624e21c0c38b072a4adc19f8769002622ac4718d5916de01bc89d41838bda07fc40d842f2f1a072c02f82230656633448487d915764064c5981a305560d4cc2786ed0702193c19a938b1a3a50740c195a90e9d0e0673c857e842b05c432387730bee0f5c6c992bb070217040378215251a1ee2052c61901491c7e9e5895911ea47148e583b68def1c7c69545ed835a17b424446ed85320a5cc6594fb05d91b8605e85a129a634845aa89852505189e6908425189517b603881fe8baf017c111839502d2527405e81830af7017c111832b2b36341cb048a42886f0e540b0838c84971e6c483945713f908be3768a8c835b206c60c805f035a07fc117824b13620f2621a81a5069a088c07a98cf0f4a432c195885519ae28e439686bd0d6a0e54150803b210a5594852424b8e0e08be54a81ad03fe347c0d287a524863514c6687dd1832264448388f5238a2f8458683d70ee65eec9b991f9017a246c60541ad9036306402f81ff00e606b45fd8a3708322f844c88721161906b621b80730656072c3ec984f161a264448388f5238a35da049c3d718d9017e02f8ce100be08bc1258093102e07e416285ed156206b4c688977186106b6618842d010606b43134327a67e27dc4ac422f80be3384039805f049607e419383c90af608bc55485d7186a0b9c4aa45d7832e501c9bf86268af7252455343c9902e092a193c24b03f208bc02f8a89177653a45d3881728722f22125c09303fe017c0388cda845f017c11781f916522bf4589881722da2cda117c05f0126092c02f822f1861092e0388b30845f017c0358cda8127017c5e2407797662edc5d594db175d017e11781f900be0f24643405f80be08bc2bd824b064e0f240fc8c6700ee07e41ee93e31d9602f404d809308ba19e48ab967129f604521e4c05f0af6175c193c24b0af608bc0fc832716462dcca15887312be57ac40b8ba4864f092c2bd822f03f2017c19387f9138e1d72193c22f03f20c9c40b8b24864f092c2bd83c916ea107c19341ad869607940d680bd22b60e32308c34b232a497c91d9713301e152a2bdc22f0af607e455041b1836223822bdc05f045e092c1e4866903f215ec0c9861115b64b9c57c46118cd207e42bd947915ed15ee5428a73150629f48748e3d02d2251428688a92bea4bc21e4c817045d092e117805f049610b440b81f901060b142d281ad0696079492f838d12c2511a1e3cba516e63154591424b845e017c22e881703f20f242bd832100e619841e38677049515ee039857b078e61d21e4cba1128201ca169c97f1a3d08be40d81ff00be01c46fb845d00be07fc038859b139e10dc333822f05a606943d28d1f272a0d341e485890ed617ec04d8610879302f445889a485a73f5c1ee83c916c908be2cd84370cce5504c668abb0dc224243ec978d22ba613c155835314ba27542c4822f0dee0dfc902825d04ae46d404d822d0dba17ec2cb874e845f08bc3c48d6b2fba095c68386b505a5275605e877113aa1bdc3c58fe11f363fe24eac22f04ae3a9435a977f05d9273e0388488938f0c846ae49a58ee23fba4cbd0b1085647acbc147d5932e2c1218cca8f0faa2a6202fc31908b6017a4cbcb0f1622324457d405f952a2c3403b888d03f20f7402f899328823ada4c9c45d1d85017e03b888d07ba11747ec8f211d864cec08b8ef725a2017c1878f9293235c3c2f88b0c86330c6440d498d885a020c0f2834b035a2ae405e4319902e0c640ff845d1a3e2a544bf8c19183a223468f9723120e23d48e28707161a0f7403b914928fe3b0c9b9816901a23a12383c70717f525feb6f903524850c6640b831892ef538c8588cb930822b124b0cedd1d0125569e5916d12b227dc610494995662a6c55a4941974645b459045d787ba01dc2eb4319983a01cc54a8319183124e60178d9c91a3234437b489b8f36226a49bc42b183d08f61e4823d084a3e82497c7d921c20ff2484c4310fb2137247ec7c120bd239e6418177176d23663cc87712ede4c323f1cb6f173e2c7c8b28b648e3f367c6328cd316dd117e017845f0e3d1bd634988d90d261f8c37a48d991b22f9a22fc8e71af6117c64148e78ee61b4c03946f58dea2fc246ccd8717f921a640a8c1e8fcb2054065471f8e3e367a3f1d04b17691f565389251150d1ea611680090bf219243d440a181422c6a3d4c25f06111d765ba905d163514c65fe853117fd1b96372842117e51c7e5b782e71a551c1ea6d8be086335c8c483831916191bd651b80728ddb2a5c5438a8f22ca2a2a372c419084e2ffa349cbb318362fb45fc916517bd19c66498b27177230849928c988cd7528c0394627837a334c6f78c988bdb2bf453a8b371626417459a45d7837a03bc2fb90648b4b19a428645a1817a0624a01457b954a2a742bd8aa288472a1c5468a991526108c79b447588ea229a131c1cf0032098a2cec68506c116662f585988b370c84579458188562a722bdc955084e472c4ac930c81c7) (q (ReplayFast.packedGroup 6 0xcac40b8677045e05742c48309011e1ea43c482cd034e04a20aec013045e30bc05e815d00be05bc11183cb275a4a0c41a8769127e0e547fd95950dce0f24718422f878e2da20d3c20b185d0186030810a83071f24193406180c205be0ae8293021505760098c1c824f0f5c2109006821707fc0098df700e23072069c177183902765f181771a99004e02f809d04460cac0c1801301a61ea4047845b014347a411186490bf21624330832b0cf2028408593b926d259e412281a7012a4cda085cd0708f20e1c1d8923b09aa0a342694107b19e6134308812c814316241ca952920aa4ee404a81a72cf102760c181f908b6060c06986490bf2205c1629553013a1624009866100be0cac33c80a116fa404cc3b81070216089c112818522a6058407a83b124760ed414282870f42136c34e890b219a1c2c274852905aa2252085c6490bf2023c0ae90bb17ba0a82050c18300be0cac33c80d30c9217e440b82c52aa602742c480130cc219a426090fb0f4232b43b0875f076248ec1da8127044a0a14143915309b602b4b2a8ded09d614a4496850d0216028418c8e631dc63a8a093d0fb0c9217e4047815d197a415204ec18301a6004c02f832b085a5e3433c816f16fa404c093808f044e089404e835a824f5e3432486eb2c4a169cb8880cf0a02049a0b7d78d0bf2130487d86850f420944ad890cb20b2023a069c18303f2034c0c1816f102e017c111822f0026198419582c50cea116c06fc12b1dba5874b158a391c5619fc77587272b2e105c1a680df22a504ae111832b072a10dcacb91972efe04acb18963c845f004c0c1805f102e10b40fc978d0cea19e4069834b24be5b2c8ca82c52fd6091412182a9021b0434b1e867f0d7a033c024835a821b5e34020903b06b61b0c06740a195162eac5808bd909222f6a009c18303f2060c009822f021a0c243b4805f0cc217e4111832b0f52023c8f482cd02d2205c050412984460cac4f996791f664152050c1290f5a0284a4c8072825304a4a7394e92462098c1e58bf31d8e2eb2184c05f06561ea41118e512b3615ec34690ab13e50b362c4822307164adca9481632cf227ca094cb0316ee2c42086c18303f2060c00980bd102e0b340b4810d025251840394129a2b20282086c2cd0026060c117959730ee05a433a805f102e02f431f85870cc204343b4961d2c5604a4a74859925da4534474806f1c623bc431884df04c64b6c5da426387962f9a094cb1104c623aa086c183002608bc1669595299205a433b805f0446205c09480bd0cc20e3421b83c92b365f9cbbf8e310d0a1784b1e9679091e1c5c0868ca5045e004c5f383cb0bad0b360c18013045e198402f8223102e04a433b90610cea02f431f832b07160e5495b8e291c565f9c3b4961d024e05940b187df2c7a178403786310176123c26f82cd207202840b992ed0326065c62842cd8c7e161c184810d06ba1f0c5da865f059a332a1aecbe7079614c2086c58715f62c1458185e902190c26131913b17e62eb47638be684c72bec582841b1605094e1b8835d1af1023e32485f9011e0024184422f8306004c02f832b03f2205c33480cb045e094c3ea83d717f61b94104425384c62f920aec5890cc254a46838b7d2c4a5884c3b82b7221628e2069c1830f1e02f440b866901962f8463186d11619004e0c1801300c3017c111832b00c2034c2fc86490f5227cc9b486d70db632ec14b40d380be088c195815d1c622744069934d1c5658f20aec2230afe56546bf406180be088c19585fd00c219243d4808f0ae6341ca94847908b63e0c067408f8c92198473d8253264d018602f822306560184718808f2b8e1a0476e91971c510186111832b102e15fcaca88e30de217f433084c7011e465c0c38ef1250e05742f0401388b6004c0c1805f0656205c0fc82c500c21a4433a86790846089c11285812a7e170431583f727f654dc16a82d7076614a4b2a4423ab8e0a844e893b901a61a04346938d0846229a009c06127fa060c0fc88170cd219dc33a8013098602f2067c62b019e0fda009c6610b12550c87d8c472cf2004ca644423801600e41b0862b0a49098e5e98b010e3e2f4c2148baa80c3116c02f832b0b02060c2fe80610c924c24a9f8589225a205c0fc82c50cc219a4131862b0cf21274870810707f641bc3ed84c102d25324a9a829f00de14343aa8423161a2ed423a85f729d206cc0778c1f267221422c0c0bd0306205c0fc866909871434261449d81125812149c8170b49018622d805f03060a4c37986f1102e07e416285fd0c92554c8488061044a54fc334861906ae0fec24e96570376426c0c785810a1a2ed4a7388fd183d16062868475926e2ed2030c64900be0cac40b81f9058a17f422d826300c20c2480995288527017c23a8293044a083405e86f30de21b9c0c1881703f2130c2d085ed0b011866131835a8bdb205c0fc82c50bfa100c13186790dda0d6e84890e106b6008a261c1890f1e17b42f48c6909862bea23ac18300be0cac40b80bd03121e3c6bc86f30dce1c84044849d08ea17f42b986188e430cac40b81f9058a116c03046ed893a186626a846d0c7e617c57040618de61bc4bc6909111c6023c03090e106b70fec1ad837e8bdb1e3c6318a8b17562c04a73885a8b8317e42c486612a8643ec009815d217654d414f4581817a) (ReplayFast.packedGroup 6 0x26ec4f4806b1335019e4d8806714be0b9c4c5406780ce272cc0f899480cf0b9c035897a80bf206c02f807700ce10d40be982b010600bc37b8c4b1a9a1f0c3238013065e2d545a2841f26a221ac1049093067e217c90681af07624d1c37e8ed081072f8c5d58bdf1602517c5ea40779036017c0338077005e1bdc0418b9f1f4a320a041c1c30f860f641738945163e42c4452942d083e5bec5cd407780ce10d403b808317f22c2c1eb841f200d020e6c68c1c80cf019c6a58be1189a01ac6a74069b19e037c3e880a480cf122403380690996607c5d0406980d60b9c590406780260cbc21a817d30561e9403393fb2c4a1d4c0418069127a4684b918c1c81071e3c26e98cf219609443b7905501165484280816680d34fec0be982b2c4a1d4c3c78769319e1e941268083161a45bcaa283d705da1ed406c851125f9019e60e8013065e10d45ca806900ce2ed2034c90d02fa60acc6780690a020ecc06f822515821c0c15082450d6a548a034c90d1af2035411280a505ae198a033d723120e23d43b98639161a024c1eb804f0f6a09ec5e2405f9036017c0339871005e01a44cd406780421a641b0968308ce003c0be8431076648942d889e700ce02144f440678166019a02fc05f013a352c0178be0813b017c034869308be1f8a034c02f0de9017e40d843100be1da4034808518962d546908bdf0c4e41249fb94e2810b2f840959511021901a6042806917da2ecc58583d7084a401a042c0850252038a042c4a30ed20f5c04284bf175902166c3824f176e24f4212913c80bf206c218805f00ce34844c28627200d019e033806980d20b9c1eb8481190501a658f8b65084a0ea2033cbed1766306c5858773077a109480a405f80be206c033809d00260cbc0be843100d25e34093812b29de473c4818907241623d407b823b2a9a0214123810d07963fec3cd83a70dce0cfcbeb917f07ee089ca4f410d988a01ac69240f7802604ac8e78907238a17c4a77858908620cbc0ae822501aa089c18a8811021a0ba407b829f00de06dc09583cb2cda01ac622415d852e0a640a182ed15821ad418a881082572d640358b16824f2f8c5d58bd316025c8c2128903120e514490588f5076d027604e80bd02ee2f4c9748b0080cf004c197817d086201a403380b280d3404c28086570765019e218817d002635e411383151022035411285890cca0cbc08682e9024e0574aa6828500d2077496f84a102aa17842a785e3025204ac033415d8c76004c1978431044a089c08682e910221374bc6866501ee41b414f806f010a5484870835b07f61d3436e81630bc2178c0ae817107ae4a8a0aec0670c4a04ae0358880824f05b460e410daf1a0b5cae991d12a720fdc299876481ef089c112978d26221b5475d8619212e15bc07f8154816702f40c4817718d2128a02fc81b00be03dc6a68bdf192602cc37040f7903603045f080f70167004c197843102fa31cc059850101be25c412e40b3886205f46398013065e01742b1825d04ae02cc0a78137028600f486a97bd05d208dc2d7861b05561a042e485cb0a8e555207bcc9700d63082060c1771729017e02f8013065e0304218817d18e603dc08683b301be036402382e306e20fcc81f8765066a5822086cb9d06fa05c47a740f797da2ecc11e8bc2818302f40c48c691739017e009832f08625e340be80c100be03dc1d9800b01b2011c1718371207e49ec34296091022193c1e040f79af2435416b80f680bf10c4009832f02fa31cc08680c10166037c6bc805d00be435431985af0bc619bc48391c5024e04a61eb95070885049ea7484cf04ba0f4c8d2410d961a038e033806b1741037e1d980d91001030605e818902ee31a458640b380260cbc06e82ed21aa149c0a785750df20974071864f0e7e0ecc2d840a1936a05dc5304061870206b2009c0131032028403081ff0866633c00981a5102a03040938c1914ba37e46ce84210f924cfc4ab9087021a0cac07a80cb09ea037c059410d821a336c1ee827e824f030403081ff01422bcc21998cf0026069440a87d303963a6418583fd055630646fc8d4b0f320f5c96980bd0a82049c07a8617013604344c94127834a199c09440c181422e72059c223018204aa050c06103fe01c400988150142041c0598127183e2fec3cc80bf247e18dc31a895d181a02f48d087873012341c605412780e210cc40a8c1f17f6049c5f040b3802610cc050810700e2633c0d286670fa6490c0e58e9906160ff41558be107ae5eec05e86510a8202cc3d380f51ce22f143ad809b111a264a094c589191e1502086c59b19b5042eaad952505d90186030807281bf1da43c38cc280c3004c40c810b00c2043409483cb0bee07fc0098c191bf2109c92e8cdb01be0f2c2fb879b032e1f4ca8b833f074a227442c8ff722aa01bc0d18d4a825307fc038810b00c2307c1e585e6821b07fc0508af2821707fc083cb9d00e22c3206fcd9d03064772050c0711529023e60f94a31831018640a801280bf5ef46bc401380c2017c085801303f205bc40b845b0cea023c16280de811f116c085801300be05bc111832b011e1ea405040dfb19e088c16d832b01bd018602f810b002607e40b78817085a0d2cb6591952106633c92f8679058a5fac15482450486041c0864013821607e4030810b00be05bc11182db0026))))) (q (q (q (ReplayFast.packedGroup 6 0x1be497e959f1b125682033d20110350176009805d179e06fc059833100ba1f840ae80670126178c03b970e812710d40be982b00261e94049864f0e6e02949709579024e3992049c06901263b24052415d837e02cc198805d0fc2004c334842d010617342fd962f06aa1c64b6f812b0e6e059c970916f02ba54e47d591ef17ea2c320b3c013014904ae1aa842d01ea633c19880130c9e04ac05292e102c745bc0ae412bad461c0c095873316fa59943438d1a81670174383842d00ba004c05985e30a5a5c3c482915f0e325b7c4ed8be108ba058c0098e651ffe439a0b1c7170ef102ce38c845d2dbe004c3f0842d319e02ca095c70314fd0176009812b037e01741988639122a2414483888f22be23d48e28cdf0fce18546778215168d04ae0df805d0fc200bc21680130cd2020c2f1962f2e1e0d544828a4702564b848b7815d0c9e34fc2dc8b8a82bb1cfc2c5412b885a1f8404185cd01ea17ec1988013103605f4b6f80a50e6e5a8c381864f2fae1ccc280960a810710b4c6783310026020c40d817d2dbe02949708069244a45bc2d79181076504a63aa8714824f400456640e38d7642b2034d2e123c5017600980e31916043402e85fb0df23434806405d8fc200bc21698cf0026038c645810d037e28ec30480830e3205f422e806900ba403c90a8cef2a0e2d1a034d6df085a633c2c480130c9e234477489db07ee0ff41aa83ad263633dc034410d87aa58e2071c7e1005e10b431c80130e3205f4b6f845d01c6178c296970f13b62414a9c83fd10be06ec0ec81d7017605a4a688e652c1608ca071c02f2dbe117421698cf002602ce3048083014b31f487340838e6e193c51d81db2eb25514bc0953d2a761a7484881cd0e121002034c7a50cca305202ecc3d19d2334c5a0404f805e020a009c013009e07d440a805d103201a40528d9d173a494464040a58166013a02ec0a5009e004c19788150fa6017427a842d069613748ae91950a6a394c155824901b208b417680858fe20e3202ec04f01c60294042881900d2320402e8b9c816720640348df8814b01a40278815019602160278819183201a6042863b002607d403480a5016604348bd8c66821b02cc0528069010a03de94b946916e102ce0528799002601a40fa8085122a240c8bc94cb08560296009804f102a07d464480a5010a013c40a80b2814b004c02781f5102a322420f804f102a3694034c0a502ee013c07b842d024e013c0348815014a245448180e31aa231348bc94bb16ad03de09480a502ee013c3c398b10ca24bd40b4810d01c619ac59091cf120e471407b412980d2029408680e30bde1b2458b8c45137226dc3fe410d809e038c40a80a502ee19440348d510f0e62c497a81691912245448391c5120642c40de872501ef293c03940a5809e0434052842d01ee049e1a587871c420792086c5ef009e205400980bd0c6a02948228905210e03dc3578535131903de0348be081c707d4009406980d2038c042810d00e203dc6248c6681ef18ec03880bf163501a60428177009e038c3fc86510c7601c400987990bde245448388f501ee10b44c3978d0a6a043403481270ef605c4a3a95e3031e1da407a904d20d5049e37d87bb07ae57c2034c98700260cbc21687990fa60d9c2fd809d0ed21fc4a1087b307ae0f5437380691625043604281bd122a240c071842b132e2e6a034c069048641b207bc085122a241c8e280e300e219ac5908edb00e5038e0278085102a01c406a8c8881bf0e8406ad81f174502ce9398ba2810b004c0fa8085161a62b45da40a5802607d404280a380e6528c5da409d8ca21f4c22d8356812754eca9e81a107690216434804f802607d40274075a10e217c38684f7014501ae0de93b529c5019e03386391839019e03385f100ee19ba033cb0515f63acc588405f87964932027c01303f6206c02f881700ce013c0428df700be205c033804f00260cbc042806b00ea088c323809318ca070c04e40938c8e088c009832f037a024c04ec7c305461c5c3f48945129e2294432948f258202ec0b482e32c820e2a049c06b010a205c6ce407580ea017c027881700ce0214640806b010a205c6ce8cdb07ba063203ac05f009e205c0338817010a2e72035c013065e10d4c678d23203239a492f9195069645dcb6f806b04465b2c0e685dd048a5fac96f8699001e01d40c34085886a633c009832f005e05dc6918e6924be46548bb96df00d6244411196cb0bba091496f80758a1241542b78e4a809f013c02f881700ce1f5c640805da73a01ca027c05f102e019c0428013065e0fa40278915120e471447a802f0fb210c4009832f18e601cc03a8c30809f0134009832f07d2245448391c5120642c401787d9086218ec0bb85ef00260cbc1408c7324da013c0b4806f00ba097495f8caa810b017c40b8067122a240c8588b21102e06f419984c480cf30640338c1c80d7004c1978d231cd20d2c8bb890926c6410c11185dd22a65fac09b813f0092135482a40678bde18e4033972312062414858908700d6020eb918077920642c45da8bfb083e31c2035c435319e017c009832f1a464064734925f232a45dcb6f876304465b2c1a781bb0c5a063c2ee8245212e02f43c0899903c21424075936080cf017cb91890700e62c345da842513ed017e02f81fb0025017e02f806713e2) (q (ReplayFast.packedGroup 6 0x1e649084077979e01dc095816702561f840da8d1282cf14340958bcf00aa342440b8d1282572f3c0388c41179e0154684804f00e647cc5e7407780ee344c5e7812b00e247cc620412b979e01c448a890322f20154684812b167630e40b38815297633ea0b3c0551a12013468b412b979e0154684804f1a2601de5e7805500ee2d0a086c6070c0a0f9203bc10d03f601da086c10d157904a620797472f3e0be448b410d821a31040fc8076821b03dc6848817179e06f408680f71a1206d409489df13ba2d240c98cd319e203bc0f0886d21624714c2091491a0261346454129979e06f46f781b4821b04345e781b500e645b468c410da3aa03de08881df0811037e15f8fc51f961ec47dd40d3902a204c49d40c1944a01544d740bf8ab236aa052c211293d02760a98cb0812701c406540779a1201545e7404f80ee029404e8093009e205405f80c108560652060cc89083e369205fc0bf01ee03048e78903114a12e463340c19e962c6a05fcba324e63222052c077102a307c0278bfb013a1e6405f86071e8d02760098093013a2ea40278bcd00ee20545e8925115fd0276049801300ee20540278e1d013a310c9398b48813b024c03b863b002620540278e1d22f630ec9398b3c8127004c0388bcf03ea024c21981a500e2013c5fd8a9500260a94210831d0b6611747d8409380ee01c443440838ca21624a6890e71c0a035c3f887ef0a26180cc494077809e00bc0c1404f81265b7c009804f102a345c900818d085a19a404e83310182020c2e685fb2c5e04ac39b80a525c201dc40491ef1a9e0f5c5d040c18126205402780d2813b024c0099201102a013c0d0845d009e024c40a80132402059cb6f818d03ea10b404e89311f0e451c03b89db04b9027640a80131a2e307406f8d4e812706342168013260e1f4c049809d0696465463590831fba29e429a923920d638b405e8769031d02760c68093260e10b419887d303ea004c04e92e1021a194406097f90b621da40df8bcf0c7627e45a3410d82ee02f458697bb17c1030697087d30ca23d14bfc962f0b6201743f890011cc902760c68093260e10b419887d303ea004c223964b013a2d0c3288535037e0304086816f0252241c48a8bce82df0dc402e83568253471447a8297301e0a8437389870ca2592cbc687d30ed2415489a82ad02520fec870972902d217bc9ba87b30f322d22094d42f0fa60d541d783f300461dbc3b38e231065043614b82450542261c328978d0fa60fdc1fe8355075e18b408687f72a7617ecb51410d8fe2415489a876f02510306328978d0fa6022c048814f028614048708d7907f60ff43f8805d285e3dac97f409d8126063498380c1013a05dc5f0409d8662592c216978d0026068c29a942f021a0a5c1508245013904363e9808b0286438456840c1831a024c983842d066219a40d3829705420914373809d02ee02f40c494bf208a35e4483876911ea50dc0b7409d885a1f4c0098651034650bc04e936900ba58ba049c42d260e004c060810d22ee465492f9083012649e43c288b904690436060842d260e004cac193d320d620bca9c40c1a60e03041a5838b071a05a43b48787128602f2060c0c102ee02f40c48be11af21da44a1817516190306983818d03ea10b400981ad191604340df845d036e1da45e78915120e23d406041b78026322c08687d3036d06fe6788c3717964c9459c41ada60e19442c487d3031a07d421680130cd211740d1942f013a1be40df81a7035a22445e241bf8df219c445f8c6104ae2ef48c891171dad06b60d181a70359027622e86510fa6004c2fd809d0fe23bcc701814931924a520d6c63b285e194437c81ad11221fc47798149026644742a48ce3198a125466741b7813a35e42fd85010df234345de8ece835b1be431d83712a7a35e4c5b83550bc606143378041120a567c42f84e50df5069e3e981430a023bcc3f88d78834719441fb94d121ce0d543f890eb3125037e06f82171efe0f4c5d041a182ee02f40c4878f17dd059e0b38bc6831f602c1c5418d831a004c9aa81be831b10b40c687d309f2004c334954103fe0ff43339243016250bc15987670f222e520c6c4f90307013c60e416780e2325c06fcc33303e2cd2060c5ef2842037a027c04f017a17940bb80c10ee2059a060c7190fc2013c00992010f1e03020b7cb112f1e250a0b6c433034a1e94bce80131d99059eaf78bfa82c7024c0e0962e82bb02c4a1790950c6101de1fb953906aa058a02ec3f3285e1592027c013009e01c45e78013009e01749aa81a50fc201dc0fa8719205a12140ae873701ca14e4732415d80ba013c38c939503ea004c9aa80710c9e5f6c4c88907238a2334482915f0c722fec8c9874b161901de009804f00ba4d5403887e10e3211749ca81f500ee1cdc07284851cc901de32797db038201da02ec04f00e2004c5e7804f08661f84009805d02ba1c643d2817d272a432cc15848508ba07d40098433034a03d4333816702da1cdc0728e6482db193c19a85d50ea5059e0e481c706c642dc0ed8359014a010c732415d809e10ccc6780131d9a1c6202ec04f08661f8402e871902fa60ac0d28433002640b422e9395206a415c1b1868503b608cc059405d809e0b4c38c404f80ba1f84334804f00cf004c0334127870a0eea059d30f21cd024e498838880ef) (ReplayFast.packedGroup 6 0x116ca9c439fa54a0e7c009893100ee117422d83a10fa648e470b83a986fe02f21d0c01308ba384c0d6439f80264f4c7ff839f103e11740d6439f802608c4005800904661a1434193d3254a1f4c1cf8361085a39721cfc7d3002638421c4ce75135629a415e8f410b263f020cac195208d075e3e981d687032cc4027807116522c4c40a94a3166d0dfe4d58a6905963d6c813859320650df68158f8905923f9a1a4ccb3043d0bc63878280830710ac85894e3173905ae92881bd032617dc3cc865d079610a4178935923fe50a4654860d0f8e1f14499816b11921edc3dd86a30691003e0078182814b003c0524377801e11ea1adc00f06b50dce007844086d3003c425435d801e33da1acc00f0a210d3e0078596869b003c2994341801e0dfa19ac00f0db10cce0079136865f003c995432b801e294a193c00f1a510c660078748862b003ca9040fb801e03ea185c00f26350c260079042833f003c0cf42eb801e38b2174c00f30990b96007985485bf003c50542db801e591a16bc00f22690b56007939e859b003c8a942c5801e4dda161c00f21c10ace007941c8553003ca0642a5801e4912151c00f24090a6600791ba8527003c848428d801e4212142c00f20a10a06007869c8047003c01141678f321f040b3427f83f6206a131c6892ed1095e1cc807284a3003c497424f9f16224c7f4424d901a3932059c013016601da124c1850312012498e424586ce032a121c73b031d08f6bdb8dbc8477415c92195b6841f3cf410782368473193caa285b0841f0de41b9820e846f3cfc3de422f8dbe3a1a10bd00b1b1d08560098d88841f3bec7e841e583ca2b3c2aa855b1bb107966f287cf0ac237520e0c5cb0bb6136428b84da837f1e941078213087e06941dc401b803603020dbc7f106dd06d617290e700ed006e009807702fe06fc108821303821a5c1068689003606d40db8f7d05861ccc99a401b801e084410983f70d361a5c106801f001a006c107868903ca0ddc12489f507320e7a0e0c1bf02fe004c03b869b04220834109845921ce55141b841bf838205fc22c801300ee084410690e7041a084c0df41c18382084410983f7142507961088213041e3e720e0c17f002601dc108820d042606d40db8f7d05864cd40dfc7f106e106de0da817f0422084c1fb820d07c60dda0dac17f042208341098fb71ede0da47dd417f82fe2f820d1c0a11a962f8402a88171a690686c58807682ff015469a80a11a962064149412d8d02553a050cbe100e231340508d35009e01cc5f0945b16ad0356007821128d5028602a8be0804313cc064871b0e6e0394787401d883a065c3cd83cb229e25648e583a5067e52545f094930ed205a41c74017832e0f2c0bf400f936200740388017009e003c0508467004205a47a1876901aa26f4a88897a81ab035400780a108ce00840b48f430f0e005c00e804f0bde463c4c0981f13c1035600780a108ce00840b48f430f0e00740388017102a273406a8d508043003c00b8815025a0084536412d803a01c400b804f137a16dc4bd4021802e007402785ef002601dc007812d08ce4fd48c780bb018a03344b48df313f50076050800f002e205440c846714c200744e18021141e06843c38a4113163d0c2f1917702d2418c4ff41a1801e1f9400b4021801e005c40c801d13862054530925113150076050800f0ca2005c40a881914c21e640098077273263c4507400f801e005e0d08a28801f003c00b801300ee1a5434387392b26007452f89ad093e28f200ec0a108ce4f7c0da400f802602840968467001e1a5400e86870c9e06dc0df80e0802f17bc0078021003a005c02781a31366282403891f11391068e0d189b0836f028434a8687036d068e00980a1025a119c0078695003a1a1c0d1959301c2193c0dfc73323bd068e00980a10d2a1a1c0d181b78c9e06da0d1c071002601dc00786950d0e1ce40d18239009a127c4df41a3802606d2050c0a1034301544d840a18142299c0d088cf27fe06860f281a10346070450d41a3837e04b434a84690d1e1d446f641a1837e1a6434380a10f161a5410a896f0c7a068c39981a105be3fba10ac1e5274606fa0f2c4f31452070634380a10d2a1cc434c878b0026395481941bf814220940e089b08143028402a8a29014206fc0e0c17714b902860df80a1042a003c010801d002e26d44158999135a070402794a3133d07066e5896513461d1c39e91fd027e295a0dfc215145e0284162412b88ba439a050c215025602f40df80a10b7607040388a5c8383004c007801d01c21a544d6804f133e25940e08cb5120645e48a789a10fa607920e0c46708d6153c2b0880f134d06fe40c812b936208540958a21045e07dc0df800f0042015450f8187042e0702117c12d0ada0ffa10bc17300aa003c00b8a19012a01e4755412b842a003c010801d002e01c44da882b0c6a01c42f789a3208a4c5c48389a111ea04ac4cd8e9920ed08564d888151061079615981d7885e32ba0e0c98300aa25e20dfc96500aa25aa0dbc7332fe906d634a801d0566063a0d6ce65034f0ba403b41a3825a119c2358844834329bc0098077063a25d20cac5831fad063e17593cf00ed063627490cd0a45060e33296aa821b10141a0810d089d05be202989f0682043645788b5114a4684086866e82cf0f5c3b990f48257))) (q (ReplayFast.packedGroup 6 0x123c7fd86e7095236ac2fe857309a500160de81df0f3219045138a230b0e19746c2835f0f924b9c9d38e3d23ce57ac0cd819910ba03b44ab80c3241a234c41680051112119433e8701068e0faa03ac021158e05b40ad80e101e21cac0bc8dad03521e6460280c707ce01d46c2816318de3a6403988f3189e065c428908122f218549a540758f3219740e187c900ea585a0d4c15b004203c439580cb02f305e41f3419180aa1db20bcc0e102f20154088886f2e4105e602a8bb507ce05e40c18bfb1d3202da0c1c3db00aa044443792ac82f301545c240f18fc203c20b8c1a525b905ae1e6932700ed056e010844b01e200840b681f707ce056c02a8c1f22ce2ed20adc3e703ee19346378dc3180a49443cc8d850fa605c40b5894b08560f742fb8cdd02b632a20b5c64d03ee31bc3cc83e7180a49446c287d302e2288c1b3816b00e60d2c27a8193037a197c51285f702c6563c215847729c6417c6d888730c1a15c44af85c31006123c39e87950a8a152c6d6862b09da30ac09e80cd0502184c03b417187ce064c60285f702fe309c9ab81712f2a48c456384030ed217e41ab41638f32064c0de842b26b6417c42e86050e1a07540add333158d037606e80768197032c60240f180422072070cdc300aa307a010c16d004207e40fd8c1f10322ed460e87c1152a48cc586402182da091401080e102fe07ec00988191bfa2e8453180f103f2321c0b58073069606c44ce80ab26da0e2a078cdfd0f32298c0bf81fb01e207e464381bd02d601cc216834b24be06c491d9713213211dc6f340f182b607ec6ee80f103f2321a078c64514c637f40098077018a05fc0ef81bd02d601cc216834b24be06c4315923b2e26603c2a68de701e24dec77087fb1dc9056e0fd881915e90386070801300ee20647a58dfc81c320646d14021848a05fc0b6817903f600845408ad901c22a84009935500e610bc0fd83cb1a6e401a070c1fb15ee1f0454081df032645b4039842d0696497c0d8862b24765c4cc07854d128e2bba010c01300ee191c3f081fb02b607e401081bd12ce06448b6885d10ce01cc858917912a21ab4792840301c2085c5b893232c224d4c07584831b2103863b4801306120d2c92f9083036223bc1c686bb02c642f406882791d7d0086633801300ee1f840108c77164227140628661163a02f42c485f904be47a40c190fd13b24fbc28380e1052602ac0d8807303520f2c371891d041106c621691948307004c63f807682b72e8c6d2815b03f232220adc1fb002601dc3f080211bbe29ac06281df0326259c42e88612162471499180eb26e241d46e9815b2292538405e8ce305d201ca0bcc01300ee1f840b681fb0f8605e40c1802103622e8c9628c888363004c03b80c50386191c4658b2118ee11c481c88610ed223348e293e30bee02f468390fb1ca231d40b4846d00f206cc95d85bf0f6212f20c1c1fb15022bdc0d88aa082f307e40b6c93b00d6039413f893b1832004c035809301ca37e46ce80771bee191c57981d308e10396072807302da30640498d9d038601ac6fb87c31276004c03b8647272a0cfc0fa8af308e2577442e416d9276024c6ce806b1bee1f0c60c801300ee339c5ce409392763064072807302f2004c0b69355012505e618e8af3183201ac6fb893b002601dc640817912ce37e40c1885c863b24ec035827f02f30394039806b1276004c900848881cb2e7449d80e51902109420540e59276004c03b81f507962bcc22e97de80d724ec035840318320ea46fc831d1bb2004c03b80e500e610b40bc8d9c81cb24ec009807718320394640831d1bb2191406681bd075237e4a048e9710d503960358c19075237e449d801300ee10bc2198d9d0d5201ca035c31d1276004c03583a103ea03921d0c93b002601dc18e8dd91832033478383a1075237e42108d9c874324ec03583a100260ea46fc9355107501ae64083a1063a376460c86451276004c03b80cd173a0ebc035816902e65e2c6f543afa8b20ea640a893a863b2e741d0893b14b2306418e8d9d102a37e41d480730762320421783ae87630d9c0b543af927620546fc8073084e0f2c80343a992760c746ce88151bf2194c1d087990fa6004c52d842d26aa225c8ca915d190206ec0e781ff037211dc1ae8de4863b24ec18e8815084237e218ec93b1832004c03b8b9d063a3204a71886b102a483425c8df8863b24ec5cd893b002601dc18e81f515e50e8649d87e518310e7e00980770b5e0ea21c0c9d901c20b0c05583fc857721bc22942b5981e4cc460542779cc239cc15d8e48832b5f2c596417b96620f2c6534025802601dc22381951d2a1b14ac18787215208d46638cd906ce009440c87f108ba47bc15a83810596400c7ad8ed908b606bc13b817b20390e06009807723de24c42238b9b1fa63d247f28ec5073206bc1c088bb118209044518f9507be0dec13c43819fd61a842398eb91fd10ad60ca80130d8a3364ac1878721523bf40ca87f100261b1466c807708ba47bc40c8235004a560c1b38cc71d2a111c77c8eed1d3e116c0d782771e0e05ee1cc83df114221341c0817a832b11740098931032a1b0411a80471e8600241708077017a06e41c4419588ba004c03b839f19b21a0c340868507420ad46b780df832a411c06f83ada01e1ec481743a1841a1f4c83583691f56) (q (ReplayFast.packedGroup 6 0x69e11a86c101e21fc417081b30ca61cfc0238389158d0646106803d033e0c640a6814303661b040d64159833e270401140f9803a03740c88223045a069c113880d041a02e40cf816702b102e607c80b8834f0644062822d01ba43540a98526804f20fc013419183da5bc40c8880d00390686b7a8b0717ae0ef45f4419181462d4c0c880ed003a1f3432980dd041a069c0d181d6832303b400e843d0342202c0c8423ba4864d3c82b85dd06c22d345a941ed803a034c08341df8e1e0b8c93083d883af199c3ab964f002200240e486310ba60a320d1c4ff02cd064636280dd003a083433381cb15760d041c290a90dba08ec2c481ed027e17842cf852682cf04cc09e81ac820f07dc41240a389ce15aca87801d0ca61f341c881c9014503c6360844081cb1a2c27482c481c30bcc7e340b981ae072405c40cb9fc63c1c15e8fbe8147199c7d180a1841a008c193804b0a4901360268b2101422e8c1f38817020d01361f380a11746205c58680cb00e6028c5d080a1174603940268d870345032e0508ba3009e205c07240a381422e8c40a83e681431fe400e408f8f2222b200ec0750042013c03980cb161a065c00e80bd0c6a307c1e580a3084e023c481956a811f013c039879d241645e41d29341267e0cfc5fd87bf2a2d00760658c1f00ea0084027807300260074050808f176a199c5868197292a059c5fd8c1d085e072c3e9876707420ff2047c0750042013c03980cb0cd2023a00ec0cb00ea008402780730cd200740478bb4803b0074066c0cb00ea008460e8c1f161a17c40278d46803b01d401080cb161a17c40278073032e307c1e580cd17f60074a4d40cd8f0e194433385890026075c210906a819701d4010804f00e6032ca51945b1745032e03a802100e22c8403a8021009e01cc0388c890f3a473c481890522f2217c065816922464d2a065c0750042473c038804f00e632243ce863b0196109c40240cb80ea00848e78907238a23d4038804f00e6240c0bb86590026033463b952918ea0f2c73e916a80eb4fcc002c07501964fcc03a84fb180a03840b6815b000a16242fc8649032231bc40e8787263a2e0423680f103961f4c74c906b0ece435c039871709be36b43d580c70c8a235c28540f1af321e1c2fc81690c921e646c281c3054e01cc0d2923f31e2255c4ac885f238a48dca3f8dad198247a468383331b565014078419182b6077c682407580ea4fcc0ad407580ea060e02a83db161901d603a80e1082a044402a94c1057501d6070816d00ea207402a8183032201cc4458b0c832301540c18bfb130e1f4c06087990c9217e42c48661161a06448b38bb50872072c0d2924306ae1d9c1fe80eb0ed21e0c26f8713308a0a04499940525ba221c15a419180aa3a640c88442830701540c1407580aa03841e7807300ea11120c1c18316190f3e02a80e1079e1116586805503062fea1e7c055190a3074070819100aa2c341e78e9908875c845da43cf80aa2c34609817f079e17ac3bb8799082a5b521c0c05510dd0ae615c838080ef5fac03b42438572090a220c2b921c5098e15c826282bb0ae40ae4435857235a2085c10b00ed017615c805c814b029403b437786ee01da034c2b900d10d6e1ad8076811b0ae40464013802601da219d77b00ed10ae15c975888530ae453d4425857224aa211c2b913b1108615c8a78883f0ae466c42c785720b1a0edc2b903b5107615c97fe88370ae42834341868201da199c33300ed105e15c90d283730ae40dc440f85725f02205c2b90ffd102615c924a88030ae48c643ff857256021f5c2b920010fa615c919087cb0ae44b143e385723d121efc2b921f90f7615c874487b30ae489f43d5857242d21e9c2b9234d0f3615c8d8887930ae476443c785724c621e0c2b921f1052e15c814a87770ae497043b78572121a1dac2b92b390ec615c9422875f0ae452a43a9857260d21d0c2b9285d0d7e15c97f8868f0ae4a62433785724cb2196c2b90b510c7615c927086130ae4aff42ed85725992174c2b912250b8e15c957885bb0ae489342d185721cea167c2b927dd0abe15c8e9485570ae47664293857246e213fc2b9222909e615c8900848b0ae488e4235857224c2119c2b9219108c615c9094845b0b7403b4225844a01da113c22d00ed088e1678076842f0b4403b4209855601da0eac22300ed074e15c823283670ae411a41a9857208c20cdc2b9066d066615c82ae82f30ae439c40e78572039a0b9c2ed00ed058e113807682130b8c03b40d985721cca062c32d00ed030e06c807680eb0f8444583e6800b008440e8021158e05b403a864b02b6038432e83e7018605e46d580c51b0a00142b480f18a6e36c2062cc050f32190480d817f0fa63a64637917502c61da4062860100ed00160708799180a190480d817f09ea0e5c0b984f30cba03046c2800503861f2463780f1034a51fc4a5810910ce11c4386807701761cbc1118f6b2c9e063a0bcc0e10cba30141f380c30f32190480d817f09ea05cc32580c1022215cc0fe8e99034a36140e187c901e251fc4a5810910ce11c4386807701761cbc6a4837709361bc43aa938e82131f240e186410cba257c47881092682111414240f183861904429883510be421c084847101db1cbc03b40c387ce01cc0cb8c050b0e23cc6278851106a30fc0d5893f08da) (ReplayFast.packedGroup 6 0x4c0208319008a01f429098930a3e1b0405e88990362199400e4061858a116c020806101ca013c01040e5802603e407887053055018602080e508ba004c073823500960c6428b850f0a3a0e0c022821301f203c40ed892d0e0a386c73a82bd020e06ec0b28365039e0b0c0e58061102e4fac2e587972362213c05e8089173207fc373815501d6032ca5f8771054e5d6c0f0886b10da217c47a8829066a1eea065c0bd0ee20a9cbad8b0f30d22e7a030c01308ba206c0fd8b6700c2032a073c0410632039407383830026011422e80bd125a0e22030c11500c1039e32788e481cb0c640208013008a0c2457382ed0776117419480b38372004a022c2af0ec20e143f89805077608e2020c45d00260104022810902e6016638487f1066d0116009805908ba0c640da80ab01ce011447c81430266069c70183c70812116c020876102b21adc0bc80e505ae415438896910166238c1f9840106961fcc3c640e5acd622b202cc0410ec2084c22e801300b206d470181a7015607e41fa83f301ca22b20acc01308ba093c1be814303425f5c26b84b702b23312072c4e901c907e622e8059042a06d2072c6830c620394327878a80b301043b0845d00261fc435e852100b24434702806d04ee07d41ef8365082e443403681f900260f243f8845b0c5e60ac40d4059802601641ea81cb00d9016602087f108b6004cc1f83368083109c18c845d002601642c4864f08b60c7433381f505d2042428f989300820ffc8d182cf0c5e4cba174c31d08b6109c18c80590c9e004c1ea82e9234617341e0431d80b2109c036831d05d3004c1ea83190c9e162422e851f0a1e333431883f505d10c7603680130752016421383190c9e468c2e3801300da1c242c483e880b3109c22e8013063a1c247068059058a0f4a215cbbb07962bf21e0c3c103e50c7622e801300da04240fa831d07be5dfc21543a987ea0ea21eac62f0c4618a430f83f307a9109e22e81b5084e0fcc1fa81730156004c0d38e03085e010413f91970c9e0642217cd7908570e540bf442788ba02ca134c02904d10a6e15b875729b1041e86b8106844b089414d442190165bfa086c5f10219107e22e824a883b347c88093c6877f0f441df8be88757490c1d543eb86862faa13ed82b309d056613e815887730c04798418787d606b200fc2cd07710036109800d003e061a208cfd706da3f4a207c20d042206d2200d6d10c610fe628d894c87cf0154941922b18a502fe05f8db087bb4f8c02640c9882203221e7cf351e5a164c78c40c99522032460043bd91ee5a1a1dac70f0e0606d21d1c05b00450dae0a3833886c7117419c435783fa539410043419c323bbc739433380260cea15ece611c320af473942e985d2004a11bc3791dd9083e1078f3d046e0ccc15e8fd506d63f82199c20f06663c1219acbf107962c3a199c20f0f7a0dac77f405980263e3cacf87b100b23c02194c38901790c6600982c512990a8621883f684fb09f4757406d88ba042418c806d0fe2004c4a68e0504ee1af40d880a90a3e0cdc382833307920074b1283b508b620442e585ab30ee0e1c1fb406d80da0afc0ff41b18666433420b988d0fde43ba041c771074501b6194839508ba0424020919700263ef40a1816903f609dc702831900da06c404182f1054106c6199894d0fde103a036c0130632117408483330082465c1948437071a08ec7de8133028605a40fd80bb04ee38141a981b105421fbc200851f1a0e0c9c1b491a30bc601b436d824706690a86009831908ba042419981fb01762534215851f1a0e468cb5185e305420cd6ad086fb066a16540bd4335a7ea4bf2194c32902fd0cce3fa852112990ca622e8109063b0d9c1b890ed1af10c6622e81b481f7012407d42f3971e2c7a178c04f02d90b263e982b8805b12d4839802d14090b1640a801c857f19a440b802083bf174c2e7858f03bd01b62e485cd00d90a0613e900e81d30e841d480e90331074e21596a283531c24140400b8352074c005859c85771074342903e837306e40049824802f065c02a845308c222bc45988b5241623d48e291a1074a1eecb8786a3002d0ad63a092428557192465f40e58d06039202ec3f500b9094e1b38252854f239c305426784ce1cd2146c1bf055505e61088178850322b40094109a9a2042211dc329003508b648c801a844f163c1ee41739de605ca0f6cda900f22dea0c3c1870725077e036802280fb0e0c176407b80fa01ea0d3ce491d1a0b247394097a0e2025c73b41a380aa5e920d0ced91d8a0b247584139852a04e419d4191874218c20bcc6d505e105c618e834b00ed00ce25880330d4a13f41fc41678cce05c20accbbd02b209d47b9415984f62ef2083d0cd0d7e05e207cc6c101b1028e08380f9003a20340ac8167319a07b403880a316a606840d18309001606420d0c0a316a6007407c880d02b2059cc6681ed00e2415c0c8c363319a4e540d086ab200d059e16e82e304762aea0acc01d101a03e40f6866902b20b740ef86531049056600e880d01f2083405c8191034e08a40b3870301e2028c3a986d50dba1b7c0ac9057027a0a7a0b3c20d003a20340d382290172067cc66880b01f207b40388167051a432c3559591028e075e80e8fbf057e3f8a0d3c0f9003a203405c8191041a40140d38167035a415c20f83350259)))) (q (q (ReplayFast.packedGroup 6 0x1fac7ad400f84223cc4787873d000240ac08b852f001e3b64014902f0066409c01f900f04e60c4c7d48289012e2ab2014c00f1db23cc42ec8026801f3cc4815852f1e1e1cf4007902f00523cc4787902b022e00048138527140213f48388aea80531ae47988313220a3ea2007c6a70d9609d425b87ca80030004798800f00c63c3c0148f8d018640bc35380e1021e3b640a9902b096e616441e88fb016a16b481840b5821e3b6400780e1018640bc0148f8d00023cc4028811102a640ac0788063031e0e8478780310d4e074c81384b706923a34747824305c6109400480b50fb218c40748fa925be396494786c30b46122a074c0e1018640bc0148f8d00023cc40878ed900a204440078153205603c4031818f01fe1092070c0c3205e00a47c6800f04ea03a2061c0291f1a06a476c80c304e2403a061c0e1001e0004031802903523b6435c90270d3e3c3c7c680311e62030c0e9c4b309fa56f4c2c41a980023cc400785d91f52084c0008f31001e17647d480e1061e093480e40e180c600a40c7800f00023cc48828fa901c240c446e80ff901a0c3c80e40e180020c4c798402980521aec51f80ff1f5100a60148f5b001e40bc07080ff1f520a0cb3481a881c30004798810f1db203840318f0f001e1b1c81384b530b220e445e8a03018503fe00780ff00523d6c023800f03660abc14881a9875a40ca014c0e1001e00a4141819b129500a67d4800f005203fe06280fe80533ea40878ed9000205a40708f310222403c0d78029060a0c4c1878fc7206240741f682e2821f053400740ff8336003c0008f31200a088c49440e1801e0384074c14d1db1038600780e11f8e42f47d48265201d0386140902f00023cc412a837b060a3ea2061c1532055018e0a3800e804f0c4c7d4400f80023cc47f581f9004e003c7d48feb00023cc403181ad301e203417e901c80c70004798880901c1009e7f58f8d036a05cc1228027205e09bc0008f310222050c0a48ed9205601440784027801e3ea40da8173048a030c06e92df301e0ed47c68feb081e0004798811110923b64028826d029240ac438986f204e1ae424685190546431448d8359140d003e0008f3105f23faa000c13f02663c3c00781370a4e066c09e81731fd640ac81384fd1db212cc0888dc71b5a135c02a831b063e28fc00080271f51003e09b8133027a06b40b98feb1d1e018c007903105f63ea451f82ff203a07bc741856709324b642e680e8801f04f409981730d8e012c00781ad0162103c16e84ff0026043c07f90c106b61d34411410f827a04cc0d6810f1fd5018e09e8133035a05cc7f588c500c640c4087d89125be06a480e4063827a04cc0d681732186254c30e88c51fd61cf417d8fa91d0607bc13e801c801f04f409981ad026e3b640b98feb1d1a3a3c0fb8677001e074c4628e831f52080c058810f0eaa018c21041d39e1e40ac8138527096613f41188c06801f19dc0fb8137026604f40d68feb001e1354b62849b1d06425c0e9400f827a04cc0d680b1026e3b640b9804b08da07ec207801d009a204c39585f704822b1c23c824f0ed21dcc87d817f054a403c00783db189d093e819908b1eb606bc80742418ee218fc8fd423180aa066c6d340e9a1864f240748e70842b0c347e34213862640c2101c2fb206107e6180903083c3098413d8fa9311e40ba0e9d031039b0bec7d4419b88ba3fac22d901d0336116c80e845d1fd606a400e881708b64074807845d002605b4027807304f20e640da9003147e08cc06f41a985ee3ea20d0c2ff2039066e17f90308193015406488f9129a113202fc05f206506664098202832308143ec866503fa072cc668675032210f42e985d1075e4d3a049ca9503fe01c404940ad80aa2a5202cc2af015a0164084418d9c0a09dc1ff40a9815602a4702827721dd02b63f882af0d7a38344a68263066e11041fc8e0504ee147c2908705031a0ffc056819900da20920ccc15f055e07ecbbf830b03ee3ef440e987702865b7c82a88fe80db07d4036418b83360cca00cc19905620064bb841778aa64ad4a5541658ca61f4c00d8df30092062c1a640a78072029c1d14159828a0cf2083c16d00e2301207cc2a925bd03c6015850281d3172c9f440d98d7a0362073c019074203a411881cd0c61039600981a906fd036638480d880ff01fc07285790ae20eda072c07f2146042432485f92f02162433080051c8607dc0a6841704c6253418581d3149601340728bb5180a302c25b8aec81cb01546d58083896e0b02002c6691026001203fc5f90cc2106c03ec339021101861a183eb08c630442568c0280bf3fbc1658f1280a7029c16780fd004500a68078f5b20063ea476c82410052014c03f40458cce148428f85893126468c1ff85c91699008607281650082018402182130152008c00983d50c5e06ec18c804500fa1484c49851b0a3e52e417080bb017a108c20581fb062a039c0fa81d107de04cc1e7805f004202f40bb9045120642c404180f1175a50945f940f1817a41142f2841e81072c4457d8abf1605017e22e80bd0026205407894bf1022172c2ed879709aa017c0bb804d208a092c0418bf080bf52fc179805f0cbe064c07c8bed18361ebc60440f98e1a217443091c511da12ac51987711ba1017e1538c5900be2eca073c165069607d40e840e580c2) (q (ReplayFast.packedGroup 6 0xa8c014802b005a1fc40bf80db0cca43bc00d803103a206141a6836f07de555c1b04031844e057c1b7402d80520662015c0290332009c084800f036a1f3405480db00521c8c39482770cca43bc015843b05b60fda015c1b530ee470c0154029804e04240da800f04ee19943e690ef0a36006c32981c7005210fc9c3817f0fe200b406d90eb00a6249c1b78b53075500b60bf8109031a35e2015c1b702fd00a601398cd005a06d2013c029005663340138147031e00b60bf87f104a500ae0078339001e051c0a98e430052204c0bf818f0eea1c8c3e683bf07a21fc46bc825302ca08f4637832d037a48bc0304029804e00a44098147027a063c100843f20ae05fc3f882491af100a60138029028e063a014c5c9004e006c014828510261fc4100917f087e2d343b240298b9a003c80280f5087e204c10040278672003e00780130009003e076818f01ba004c1024003856e0a8c8da40018002066c0144001801e40c4000800303360054013901d005620744058e8d1d1e015433a867710de3fac2038413081a2b5454f8a8d039663340d292430dd2215c33d853a8057204c5728055082a2a62013c0010336000c00a800f080600ac4098ae500aa2a64b4c895f116e114400080030336009a015c19b001e17148184029800600e2013c38115c9000e00a8063002a000c7f5902b02463c3c08e8f31024a3b64ab2801d146a003c8188e8d03d2201c29f8130802b066c013400388ba00a479880151db204e4001902e802b00b4007903100523cc404080351e1e00ac0008e8d1d1e0484815853d08ae634c00a80310efa02c42a190a71f1a19e440580071d5205041a784a709e6132401b9026806340747d483031f8d000e0148f31006a003c818800302760544147818e800700a4798805b00563ea4367802d001e40c404080351e1e40ac22b901d00a23e340c7803125ee13fc43a887d07c221fc44288fb201e0e7405382670066000c8138345007e400c06a835102fd014600080508053020401a8f0f00563ea4000805702263b640148051851e0cea014c00f20623c3c0008f8d031e00c4016833b052a40bc807802910ea21fc13392e5203a0e5c1cd900307da248201ac00f2062215c7e3802b1f520c0c80e8457060a3cc2019c6a709621bba016c00121ed00ae22e802b0002018c102402b88ba003c81887591db21b7c0008e8d1d1e40ac090811b1e1e3cc44918e4500ca44040ee80af034a009ca1386770cea1084bf8402780020812007c02b1fd607340168ed900563fac00781191e62000401a81a0801f066c01380010066066c007803980022b92007c02b1fd6003c01c8287039900e60158feb201e112480e802d00020a7c1dc803593da27ac0d6403395560154544402d80563fac01682f51f8d00b6019802d1f5100ce007800101a100b60158feb05ee0c4c80e8a451e6100ae007802b005a088a015c00f1f8e00d414180b4804f009c00780330056088c7e3403384aa000404e402b80560c3479840278056009c798402b84aa00ac76c803903c23faa015c00f0002095401e961e801f003c0158fea801f00b4007803300a240ba019c013012e018c01940978dce027c0c78033001e1cf404b882510461f3405880011d1a5cb43ee8d11075a256c81987f303e1027e019800f0e7a0004746802d0026085c7e383071f5244044918e45075a40cc031882510461fcc3f68d1103e2256a031c54f268900e612a803588ba018a019c00f1f1a403c019826b04e609647f5902f22023ea2019c039006a00cc76c800f10863ea41888878806b3e3404f8f5b006a003c0198ed9201e029c02d902b000240bc35386cb311221f447d86ef094e12c49c6902680733e3404f8f5b006a003c0198ed9201e029c000818f0072030c81786a70d96622443e88fb0dde129c9c0409f813e40bc0198ed9001e210c7d4803b001e000417d961f052a3faa061c00f1f8e06d488080b5860e3ea204fc00f00663b6480780a720563e3437386a70d9602d443e88fb0dde0eb404f9032816b3e3410d821f00620f9478740a780b63e341b3849306ea006c7ad803b02c20354053818e813f129c25887eb204d00a68078f8d043a4bdc10c9027205e39641ba84d1005100ce0078f8d00563fac019809f00a344047d48051001d027e815902f0d4e396a04ec19b0679025e7d4805188ae0c4480e403380563fac016c45d010100ae18b8173001e073417f89ed2039003e798800f004f0c047f5400f804e3cc404b800e804f00ac76c800f1e62066c0ac8289004d00ae0078f311f1a0004028802b08ba025c19e88f904aa13cc04e8033029640bc813802d20e6230c43d988907ae403a04ecf310e7a000481586cd023614bc57180551525025e10b82148103000419c40338516009a007cf311f1a05cc0c7800f00661174000980d004d00ce0b98001006609540c540338066409c8178f8d1e1e05cc00080811db2044c02884b506c661ba040c1730002009c144818a80c7000419d40339f1a40bc7878031013e05cc000900f04e600cc76c811300a225cc04b8f5b013a020425380630fd640ca04ecf8d201e09cc7878031040e20dc41c882710ee055cc44836721ca396204bc27300620dd40d784973111018e089900f0062027c00086b110f6210422e809d067243ca019c001007e1334aec80268053) (ReplayFast.packedGroup 6 0x3c14382ee801f037c009400b857e117422d800b0022003c00c800b00221f4c8ae817324725dfc020838a8023000400881730292004c0d381b5001602ac00c82d900260104912862b071609fc29195c501ce5dfa008c00b0026004406c80410719004603680008017116c00c817f0002004c02092250c56009c1b883bd02e606242d3929305250006005881900320004020845b2a8253ca005c2bf0002010400c800b1035003622d83f68003116c00082bf0031000615f80130002010c10682c910360004021820d00261f6415c4001803a205440b80010032002e55d81fe8013001c00c800108ba0094114822b07061f4c1c280210059000600c845d004206b41fa8013000e0d041c1834b06a6083440d866500021c3c13c82dd05a20fa4004800b0c9e00c411a86c70916145400681150125002e22e8021035a004c000881b05a2002400883410cca1c3c00c83f507d2001c1a5827923de0d4c1068655001600540d9817905523ad414f40158a9e0e141c180190696004c11586bb19ca023404c85850bc609740fa817b032a19cc48190b10856138c65592bf1865002e22e8021035a004c168800907420b740038019069609e4387838507060d4c106801500160aa42a3822b0b920232005c20d002604b40f28551001a06ca000c45b0032117401081ad07ea206c40885cb0026001c8f7838507060d2c1a8820d073e08d402586c705460ab40118029024e46c4044802b0036256c009800100160b2c6b1402b8026000477689351d3d00a600c800706a2008422d845d035a0fd440d88110b960e0c1c28665073e012c10686c705460ab40118013046a0fcc1a083a10c62177c8f7834b0caa122c28a8089093a28fc4d480eb023e024c0fa801b0026017c7768e9f035e032a00dc013005631e4039400b80263fb41658f10800f11740178007001602f400983bb0f265ebc1c480b306fd002e009802f02fe001c05e83bb0016004c0cd878f0051002e176830900121e3c00980e5041d001e019802f002600648f780070336002c027835502fe45bc163801b15ce0612005c00700260aec005401b80be0de400d82cb1e91002e00c8033035a001c1fa845b005e004c1dd8233001616c41cf861b0c9e17242e585cd0bf6206c408827901c60b7414f934f03fe053c00a85470aa1001e009845b005e00649128007008e61e41d9400780d258bc2fd8435077616c41a393fb000e00f444f4033805e004c1dd831905da076c11c402f8032004c017845b004206e41fb402f804a006400981ad005e073c952808f254a0d1c01e80070c3e1f4c1af81ad07e20fcc311834107c64374b1783e90d16227a017c1ad00321f4c00983bb005e10b41fd80332f5e00c2019c65100ba0f8a018c013017a42a41bf402f80321f4c00983bb08b60fec119906b0ca202f4bd7837e80570b2c000401b846e017a00ac015121e3c2a00cc2f100e60b1400c802f02d90066009845d0036006422d81d708322fea00cc013079a006422d845d0036004c8f7819b0056095c77e82cb1fa5006600c8012805b004c91c87f7017a55dc1bf402b8026066c5cd82cb1e0d00a68f7805f08220db41658efc804f0ef402c837080370b1438b816d005e2fec3368c1c801b0acc8364005800a006c006800f80420212006c027000b00ac394801b001e00b43f887ef0066001428d851f01b6035c01880291a0e135c043800d004500a6007801b00561ca43f887ef000a00a40168033006900c616c858f006206c201ac0db0a3e146c16c81470266050c13b8fc3036208040f58035047a015448f8c0a806b146c022800d124d00a601681110cd2204c0ad4005800a003c0168033149600d408490050052022c100810902da01c40a98c0b0106390a014c00f0212401401a803314a200ac3f8802d0e521c8c00d82d9005200342458df300ea204c10082a30bfe02e40cf84a5029a0a72014c03700aa003c0849005006a00cc01587f1005a006c32980391ca216c41008181017200a42a780c118160c5448f4039806e01540078109200a00d40198a4b14a200ac3f7802d00360b6428b90d700fe390c10080b9038e03046058315010500de01a800f14a200ac3f7802d00360b6401c80370a1e145c86b807f1c8608f4100950f0172071c0608022806f00d4007810900561fc40168df31ca200da01cc00f021200d4015802d0e52122c6f98075102600de11e8028806b003c016857500662944084802b0fde006c16c90050122135c0e090d7006a01d44098acb0e8500d6015802d0aea00cc0078109200a024426b850f006a08bc14e4035893246cc1ab403380561fc4016801b001e00d401986d52d463a1c214843704760e5427384992b3203ec6f94033806a00ac3f787f1005a1c8c00d800f006e5a8c11d82df00661dd40d18c4e8067441c39482d901b6035c0a281350066077c0d8403780561fc400d8035071a10dc03a80370dae1a3420e91b506c900de0028200806b00ac3f787f1005a006c16c800f021209dc05490ef047600c419380330df25a8c18a8247052d00ce3f887ef0062341cbbf8f1680630b640af8227072500b6007807d00561fbc3f8801b001e194c19c818d31263c5a015c1b5031e0dac007401b80360072014c1531c85009e095800e803720543e6801b001e194c0138109036a02a413b87230e52))) (q (ReplayFast.packedGroup 6 0x140fb803f009a204c02d801f004700cc5ad802c803f0154b97401b800a192c2bb801d0cca01843ec801b158e16242fc832f24c6008c12f804900e61e9421d834b00720b34252801e8093006c5638005009a007432581f70fb20184197800b0bf200fc3d5886d03cd00fe4b680248047001400e881300b607dc026817f05ce1154019401b803a00140268591003605fc0c48175102605fc3bb85910f1e3d7200dc05f003a0014030806700e65b7c21d919500364b7c92f401badbe10ec8ca870f2032073c31686290fb245741a5864b0aee1994a87874d00360d7406783d9064e0284b518863007e012403b815500460042033c01d000a07dc02683cb0f36019c858920b1026019402d893f249a22dc01981291769019e002804d12660192005c00b0085019600e879b079651ec031c81300b5017e2c38005009a00742fb81f70aee01842fe881300b61dc44c7817f007201cc82483cb0f3650d449e86b300de11b4b6284d5032e018c607848f0cb6231a01cc7a52dbe10ec80c834b232a18b40e7832b08fa007cae192de800b001400cc00f0095001602a803917f601645da801902da018400e85ef00ca304c0028073080a41140b7804d120e27dc0bf40058f4a10fc028805f00ce072414d8005000d019e0d2843f03e613fc09e81330211019633285890c9e17ec23c830b009a413c10580730f4a01440d2853a8073015402c8bb5003215d4030801d1576072c19f8039158e16243278d072a5217ec3b08f83070e43b4146816706ed00e60b6804d003a4114bdd890302fe482c80c80388033007400c8f99003a006402c8024808b303402a804480030004064406380020f9a030c0010181017e00080a280bb000459f405b80021caa02cc0010af9015e0008c2680a70004225405180023442027c0011a61012e0008200808f00040fe4045800236b2021c0011b6101060008db4807b00045bf403780022d7a019c001180900be0008d32804b0004637402384aa249412d401b8c560fecb5682c2802f1e940d292ca801b00040128c050002005c0128dc1001a006c1ee83428037000400c8025006600bc0008023003200340e18025004201346d685f5003601cc0cb871d0065006e0008019004a1e9400d803383ee2b9200dc0210222157c155801a8047000400c86490bf216240068665009a0304173817f04be47a401a8073034a1e9468f80330dc6008c84d40358c8e070c36992ab19f900ce33281a50f4a452a017c02f00410096026802500e610fc006802b87b63db2012c021001a00640fb80ad0786013200cc001104a005e409800f102605b40068407002e2b1c0c19184802f005c0068021009a0f6c2f98019078a4274c4f401790260034010806b009a0f6c00b801980e610fc7b64017809a0f6c3e6879b080a04340cb817f0f0e48e400b833f074a22748d08859149a4b5a00bc04d07b604340bf84050be61e6c00b831b009a0154076838f181a05a496391c7299d003600c800d01a5006600080190e5500360008669104a00d4334803300560154010800d0aba00946064035800200cc01a802b0cd22aec19f98cd004256b4481920b006e00e4921828d05a60ad41aa810101fa04f406a955125be089201cc1a30dfe013201bc0012b5a241c47a8903110e19a421e978d0fb217cc02a8d1127d6327c0d187970f3e1e8c0758101027e04dc3db87bb181e3b543b484af25f60da46064035800219a410240339a4e00ae00c8001185a003a00cc001003200ac6c2402d80023612015cd27003300ac00c802d015a006401987e10cca06943d292431a8a5b7c33b90d102fe108484d87730f1e3a4a019c02b003200b4018c0b7009900b60008c05009a00040c88021005a2b9421e81cb0fb201e4173817f1a8a613c6278073108e444c0188b090dce0754155829c8063000400888ff01364b3a016c0010f4a2b94016801100f623fc04d832106763b0a016c001087a177c9a787a515ca19e4018810500e600043ec81cb15ca172c2e887970f4a1e8c21e85df269e19d433c86650c62137c016879f319a057405281631ebe0a74037809523922c24a1a804c8063000401095a9017e3b54017c079009900b600080210be603ac3739369161218fc3b887b3242624cc49e846f110e2164998802d0a7e56a405f81ed1da900b60008c0104422de2015c7e1005307dc00340278002237a012c00103961f641c8820480432b74010402385320dca010c0011b55006e33c8ed480330004c7740159a8a263c0bf401380020812008c0011295003e0008106801b000411e80551816303c2ab816c8017015460740098002208a003c8250003116c15f800b001a002416280190002004c91283f70c5600440038331046a24b42954007857e0064005800d00120fdc162892d057e0064005800d0012489400980110c56001c295823505d6003a008c00b057e006400682c5000e019c009845d001a0c64007d1ef00e60f2c026400d8016004c0068dff015622b434183b1058a0004198800b057e0064175816d009a01cc2f7824b2e1e473c60e400d801a004415f800f1035004600582bf0032000400980250662116c1fb953920d60e140c3400d857e0064010800c801f0afc00c82a10042004c15f80190862002c021820d04a210243ec83fd00022054150916f08ba0524099897d046a) (q (ReplayFast.packedGroup 5 0xa000c021000a007c02a801d0002006e00d800c805f0084007c055001d008602a80390082012400c80ef004200dc56f805c804300640778055033a4afcc34886d007a471401794e10041012602a80248083008c01cc05500b60064039804d007e067495f946101de61a44368049161100be02a85f7149e4eb48aa816900823da401740298976015a00fc005003d009e006801c8047204c00e401f803a204c009401b800a016c026804705ce05fc00d83251611006ea948d0704160e1c9ca80728033014c002c01b0096007400887cd003e008cc15873d0f4a006c002804502da18dc2f7866f120e4714482908711aa240c44380190cca00340d2804d07b6350400584e10aa64f14a7b848f0b7e03ac73881f3158e187c2828e2f0b2605da011c01b000a01140b68637003a17bc3378907238a23d4481920b003201540118bfb022201cc25684052d4e0f1401f86a3001a129c02692091fee09a448b4023803605b400e85ef0032001402286370222009c01f800d1576129c026833f07b619bc4818907241623d48e2802900e61e6c7fd819724125a9c7fb8023074d00a600d816d004e00fc00e8005008a0144921873d01d604042da800a804f006c02c401f8032006c0b6801d003e10f421d803f095a01ca00fc01908060014022801b02da18dc00e8111003e00fc006843f094e01cc02681970be219bc4818907241623d48e289171ff638bc89096a700471a8c134401f803201545fd8403000a011400d816d0c6e07148e6804c8033006400dc01d102600460088029007d0046026805b0022006cb86817e803700442098011003e0f6c02a8193003a006c03990190376274c90d816902e2009a00dc01100b60f6c02c865f0f36006c563858700ca50d444186b3126601bc010846d035615e45b1401b800a011402d80110f36007400f83db032647043ec80590bee015432f86650b1219242fc86790f5621b445981e32dce522cba381bb0c1e002c18b802705f218c48678433122e13bc08589d7113a482c42c88c712665fa42de88da8023016c019801119a605fa008c023158e162400d8061003a004402c8649131200e4b6f90190c5a017c3c4812d2d5a0b9202fd1952dbe13c407c925e8073008c563803300720162008c023158e006c01981bd000a011402d8643003a100c21d94e300e621ac858885f12060764ba680bb00b6001444d9723002205b406281d50c9217e40b5404995e205b201cc0730c9217e495f87ab10d9008e01981bd243e016a00dc05900360124563401b8046016a002c01b003a00140fb803f009a00e456388130093016c3b8801f20fa00ca01cc01b003a) (ReplayFast.packedGroup 4 0xc8005009a000400c80550006001c00e8ac71026016c3b8863f064646b45fd80150061001e00e881300b60034003802902fe17e42c480010032000c21f8009001605f4c15873d064603cc097400d8002015400180071a8a10fc0158bfa800f01cc32485f910420002002c1110025000e0018001800200ca001c03f01ee0062000c005008e000c005801f0002001c00785890bf20334004c0170019001e000800f000e00740d287a5037e00342fe8499284e5b1400b86210d7216341549386800f0024003800100224c0400781f7034a08b400d80cd0f4a003421f8d1f0bfa12640f980d10c42040c75282d513c5006e011800e8023000401d8cf9272a0072004c00f004e18b411f4007801e0004003801d034a01543d28813001a246c2fe8343009e06243c780171bea38fa003c00300aa010a001c0030012000c0b680070f9a00043d28055003201c431d93bf0049001e00380038046033401180030002004402680190aaa031c02d805505ce05fc6a2802d20724f8c3b493831611004600180191ab600fa001c01d008a0154409801b102600440234001804200bc000801d00e60134031801d001a17f4030805505ce51840bf8b090b121924105847f006a00b421e98cd2dca13c44c482090552)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39630 : (runProg 6 (evenMask 217) (s39630,get4 s39630 0) p39630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h76 h78 h80 h87 h92 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39630 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3235 u64 64),(R (R Z7697 u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4497 u56 56) u120 120),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1518,(R Z5149 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2298 45),Z5956,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z164,Z3510,Z164,Z164⟩,⟨Z1012,(R (R (R Z4747 u56 56) u76 76) u120 120),Z1012,Z1012⟩,⟨Z1772,(R (R Z5303 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R (R (R Z6536 u30 30) u92 92) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨(R u23 Z1158 23),(R (R Z4908 u76 76) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1959,Z5463,Z1959,Z1959⟩,⟨(R u49 Z2700 49),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z495,(R Z4076 u76 76),Z495,Z495⟩,⟨(R Z1333 u30 30),(R (R (R Z5017 u56 56) u76 76) u120 120),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R Z2099 u120 120),(R (R Z5704 u56 56) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2982,(R Z7445 u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R Z3314 u120 120) 128),(R (R Z7774 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z908,Z4572,Z908,Z908⟩,⟨(R u23 Z1587 23),Z5195,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2320 109),Z6076,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3582,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1041 u92 92),(R (R Z4780 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1828 107),Z5355,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6725,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3813,Z366,Z366⟩,⟨(R u23 Z1207 23),(R (R (R Z4933 u56 56) u76 76) u120 120),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1989,Z5593,Z1989,Z1989⟩,⟨(R Z2760 u56 56),(R Z7108 u92 92),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4148 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1381,(R (R (R Z5052 u56 56) u76 76) u120 120),Z1381,Z1381⟩,⟨Z2197,Z5746,Z2197,Z2197⟩,⟨(R u107 Z3041 107),(R Z7523 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,Z4644,Z960,Z960⟩,⟨(R Z1620 u87 87),(R (R Z5218 u56 56) u120 120),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2336 45),Z6296,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z256,Z3637,Z256,Z256⟩,⟨Z1101,Z4833,Z1101,Z1101⟩,⟨Z1863,(R (R Z5378 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z389,Z3866,Z389,Z389⟩,⟨Z1255,(R Z4958 u76 76),Z1255,Z1255⟩,⟨Z2038,Z5632,Z2038,Z2038⟩,⟨(R u23 Z2802 23),(R (R Z7218 u30 30) u94 94),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u45 Z627 45),Z4232,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1418,(R Z5081 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2224 43),(R (R Z5784 u56 56) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3108 45),(R (R Z7598 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,Z4708,Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5258,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6414 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3683,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,Z4860,Z1140,Z1140⟩,⟨(R u45 Z1892 45),(R (R Z5413 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z6893,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3942,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R Z4994 u76 76),Z1304,Z1304⟩,⟨Z2064,Z5664,Z2064,Z2064⟩,⟨(R u113 Z2928 113),Z7281,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4424,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1466,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R (R Z5839 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3158,(R Z7650 u92 92),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3241 128),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4508,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,(R Z5160 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2304 45),(R (R Z5996 u30 30) u94 94),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z177,Z3560,Z177,Z177⟩,⟨Z1021,(R Z4752 u78 78),Z1021,Z1021⟩,⟨Z1780,(R (R Z5309 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3761,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1162 23),(R (R Z4915 u76 76) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1967,(R (R Z5469 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4100 u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1353,(R Z5028 u76 76),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5716,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2992,(R (R Z7455 u30 30) u94 94),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3322,(R (R Z7782 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z923,(R (R Z4576 u56 56) u120 120),Z923,Z923⟩,⟨Z1591,Z5200,Z1591,Z1591⟩,⟨(R u109 Z2324 109),Z6112,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,Z4788,Z1076,Z1076⟩,⟨Z1840,(R (R Z5359 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2527 49),Z6740,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3830,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1227 u56 56),(R Z4940 u76 76),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1993,Z5602,Z1993,Z1993⟩,⟨Z2777,(R Z7131 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R Z559 u76 76),(R Z4166 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1385,(R Z5058 u78 78),Z1385,Z1385⟩,⟨Z2202,Z5754,Z2202,Z2202⟩,⟨(R Z3047 u124 124),(R (R Z7535 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z4676,Z982,Z982⟩,⟨Z1630,Z5241,Z1630,Z1630⟩,⟨(R u109 Z2356 109),(R (R Z6314 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z263,Z3651,Z263,Z263⟩,⟨Z1108,Z4838,Z1108,Z1108⟩,⟨Z1874,(R (R Z5393 u56 56) u120 120),Z1874,Z1874⟩,⟨Z2574,Z6824,Z2574,Z2574⟩⟩,⟨⟨(R u80 Z394 80),Z3875,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1279,(R Z4965 u76 76),Z1279,Z1279⟩,⟨Z2046,Z5642,Z2046,Z2046⟩,⟨(R u23 Z2807 23),(R (R Z7229 u30 30) u94 94),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u109 Z659 109),Z4246,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u60 Z1422 60),(R Z5087 u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2228 107),(R (R Z5798 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3121 45),(R (R Z7602 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R (R Z4717 u56 56) u120 120),Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5266,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,Z6436,Z2435,Z2435⟩⟩,⟨⟨(R Z299 u78 78),Z3707,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1145 u94 94),(R (R Z4872 u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1924 109),Z5435,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2636 60),Z6906,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,⟨Z1309,(R Z5000 u76 76),Z1309,Z1309⟩,⟨Z2077,(R (R Z5676 u56 56) u120 120),Z2077,Z2077⟩,⟨Z2946,Z7403,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z752 80),Z4452,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1491 u30 30),(R Z5128 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5849 u56 56) u120 120),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7655 u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3263,(R (R (R Z7738 u30 30) u92 92) u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4537 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,(R Z5178 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2309 45),Z6044,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z186,Z3566,Z186,Z186⟩,⟨Z1028,(R Z4758 u78 78),Z1028,Z1028⟩,⟨(R u43 Z1789 43),Z5342,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R (R Z6592 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨(R u23 Z1166 23),(R (R Z4920 u76 76) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1976,(R (R Z5495 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2725 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4107 u56 56) u76 76) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1357 u92 92),(R (R (R Z5038 u56 56) u76 76) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2155,(R (R Z5734 u56 56) u120 120),Z2155,Z2155⟩,⟨(R Z2996 u124 124),(R (R Z7492 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R (R Z7791 u30 30) u94 94),(R u1 Z41 1)⟩,⟨Z930,Z4596,Z930,Z930⟩,⟨Z1602,(R (R Z5204 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u109 Z2328 109),Z6140,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1090 u87 87),(R (R Z4795 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1849,Z5365,Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R (R Z6784 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨Z1244,(R Z4947 u76 76),Z1244,Z1244⟩,⟨Z2017,Z5611,Z2017,Z2017⟩,⟨(R Z2781 u120 120),(R (R Z7141 u30 30) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1407 u92 92),(R Z5067 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2206,(R (R Z5770 u56 56) u120 120),Z2206,Z2206⟩,⟨(R u60 Z3067 60),Z7570,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,Z4685,Z986,Z986⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5247,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),Z6340,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z271,Z3660,Z271,Z271⟩,⟨Z1124,Z4847,Z1124,Z1124⟩,⟨Z1879,Z5401,Z1879,Z1879⟩,⟨(R u49 Z2587 49),(R (R Z6848 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z398,Z3879,Z398,Z398⟩,⟨Z1286,(R Z4983 u76 76),Z1286,Z1286⟩,⟨Z2050,(R (R Z5649 u56 56) u120 120),Z2050,Z2050⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7255 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z665 u78 78),Z4280,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u60 Z1426 60),(R Z5101 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2233 107),Z5809,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3139 109),(R Z7633 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z146,Z3465,Z146,Z146⟩,⟨Z1003,(R (R Z4733 u76 76) u78 78),Z1003,Z1003⟩,⟨Z1746,Z5275,Z1746,Z1746⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6456 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z309,Z3715,Z309,Z309⟩,⟨(R u23 Z1150 23),(R (R Z4890 u56 56) u120 120),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1939,Z5442,Z1939,Z1939⟩,⟨Z2664,Z6915,Z2664,Z2664⟩⟩,⟨⟨Z471,(R (R Z4034 u56 56) u120 120),Z471,Z471⟩,⟨Z1316,(R (R (R Z5008 u56 56) u76 76) u120 120),Z1316,Z1316⟩,⟨Z2084,Z5693,Z2084,Z2084⟩,⟨(R u60 Z2958 60),Z7417,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z764,Z4464,Z764,Z764⟩,⟨Z1506,(R Z5136 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2249 43),(R (R Z5858 u56 56) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3195 128),Z7660,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3306 128),(R Z7754 u92 92),(R u65 Z28 65)⟩,⟨Z904,Z4556,Z904,Z904⟩,⟨(R u23 Z1583 23),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2313 109),(R (R Z6066 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3574,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1037 u92 92),(R Z4767 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1815 107),Z5351,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z359,Z3794,Z359,Z359⟩,⟨(R u23 Z1202 23),(R Z4925 u76 76),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1982,(R (R Z5505 u56 56) u120 120),Z1982,Z1982⟩,⟨Z2742,(R (R Z7044 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u43 Z525 43),(R Z4124 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1361,(R Z5045 u76 76),Z1361,Z1361⟩,⟨Z2178,Z5741,Z2178,Z2178⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7507,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7821,(R u65 Z62 65)⟩,⟨Z934,Z4624,Z934,Z934⟩,⟨Z1610,Z5210,Z1610,Z1610⟩,⟨(R u45 Z2332 45),Z6160,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z244,Z3620,Z244,Z244⟩,⟨Z1095,Z4801,Z1095,Z1095⟩,⟨Z1858,(R (R Z5369 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z6801,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z385,Z3861,Z385,Z385⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z4953 u76 76),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2022,Z5616,Z2022,Z2022⟩,⟨Z2785,(R (R Z7193 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z591 u16 16),Z4203,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1412,(R Z5075 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2216 43),Z5777,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u60 Z3076 60),Z7586,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z991,(R (R Z4693 u56 56) u120 120),Z991,Z991⟩,⟨(R u128 Z1660 128),Z5253,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6368 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z285,Z3675,Z285,Z285⟩,⟨Z1131,(R (R Z4855 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1887,Z5407,Z1887,Z1887⟩,⟨(R u113 Z2604 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,(R Z4989 u76 76),Z1296,Z1296⟩,⟨Z2056,Z5658,Z2056,Z2056⟩,⟨(R Z2839 u87 87),(R (R Z7260 u30 30) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4351,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u60 Z1431 60),(R Z5118 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2237 107),(R (R Z5828 u56 56) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3147 109),(R Z7644 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z159,Z3491,Z159,Z159⟩,⟨Z1007,(R Z4738 u76 76),Z1007,Z1007⟩,⟨Z1768,Z5298,Z1768,Z1768⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6476,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z328,Z3724,Z328,Z328⟩,⟨(R u23 Z1154 23),Z4903,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1953,(R (R Z5450 u56 56) u120 120),Z1953,Z1953⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6973 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z478,(R (R Z4052 u76 76) u78 78),Z478,Z478⟩,⟨Z1323,(R Z5013 u76 76),Z1323,Z1323⟩,⟨Z2093,(R (R Z5698 u56 56) u120 120),Z2093,Z2093⟩,⟨Z2965,Z7429,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z813 80),Z4480,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1514 u94 94),(R Z5143 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z5865 u56 56) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,Z7680,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3236 u64 64),(R (R Z7701 u30 30) u94 94),(R u1 Z9 1)⟩,⟨(R u80 (R Z827 u78 78) 80),(R (R Z4498 u56 56) u120 120),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1572,(R Z5151 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2299 45),Z5972,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z165,Z3546,Z165,Z165⟩,⟨Z1016,(R Z4749 u76 76),Z1016,Z1016⟩,⟨Z1774,Z5305,Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z6552 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z341,Z3758,Z341,Z341⟩,⟨(R u23 Z1159 23),(R (R Z4909 u76 76) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1962,Z5464,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6995 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,(R Z4084 u76 76),Z505,Z505⟩,⟨Z1341,(R Z5020 u76 76),Z1341,Z1341⟩,⟨(R Z2100 u120 120),Z5707,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2989,(R Z7447 u92 92),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R (R Z7776 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z920,(R (R Z4573 u56 56) u120 120),Z920,Z920⟩,⟨Z1588,Z5196,Z1588,Z1588⟩,⟨(R u109 Z2321 109),Z6084,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z205 1),Z3585,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1042,Z4782,Z1042,Z1042⟩,⟨(R u107 Z1830 107),Z5356,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),Z6735,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z369,Z3816,Z369,Z369⟩,⟨(R u23 Z1209 23),(R Z4935 u76 76),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1990,(R (R Z5594 u56 56) u120 120),Z1990,Z1990⟩,⟨Z2768,(R (R Z7109 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z556 107),(R Z4152 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1382,(R (R (R Z5053 u56 56) u76 76) u120 120),Z1382,Z1382⟩,⟨Z2198,(R (R Z5748 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u107 Z3042 107),(R Z7525 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,Z4648,Z970,Z970⟩,⟨(R Z1622 u87 87),Z5221,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2337 45),Z6300,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z258,Z3639,Z258,Z258⟩,⟨Z1102,(R (R Z4834 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1866,Z5385,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z6819 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3868,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1267,(R Z4960 u76 76),Z1267,Z1267⟩,⟨Z2041,Z5638,Z2041,Z2041⟩,⟨(R u23 Z2803 23),Z7225,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u45 Z628 45),Z4236,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1419,(R Z5083 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R (R Z5785 u56 56) u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3115 45),(R (R Z7599 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z996,(R (R Z4713 u56 56) u120 120),Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5262,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6416 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3684,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1142 u94 94),Z4861,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1905 45),(R (R Z5414 u56 56) u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2617 113),Z6895,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3976 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,(R Z4996 u76 76),Z1305,Z1305⟩,⟨Z2067,Z5667,Z2067,Z2067⟩,⟨(R u113 Z2934 113),Z7285,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4432,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1477,(R Z5125 u78 78),Z1477,Z1477⟩,⟨Z2242,Z5842,Z2242,Z2242⟩,⟨(R Z3179 u64 64),(R (R Z7652 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3242 128),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4512,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2306 45),Z6016,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z179,Z3561,Z179,Z179⟩,⟨Z1022,(R Z4755 u78 78),Z1022,Z1022⟩,⟨Z1781,(R (R Z5323 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R (R Z6584 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3762,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1163 23),(R (R Z4916 u76 76) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1968,Z5472,Z1968,Z1968⟩,⟨(R u113 Z2718 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4104 u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z5032 u56 56) u76 76) u120 120),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5721 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2993 u124 124),(R (R Z7456 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,(R (R Z7783 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z924,Z4584,Z924,Z924⟩,⟨(R u23 Z1592 23),Z5201,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1077,Z4789,Z1077,Z1077⟩,⟨Z1841,Z5361,Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R (R Z6755 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3842,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1238,(R Z4942 u76 76),Z1238,Z1238⟩,⟨Z1994,Z5603,Z1994,Z1994⟩,⟨Z2778,(R (R Z7137 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z567,(R Z4168 u78 78),Z567,Z567⟩,⟨Z1386,(R Z5060 u78 78),Z1386,Z1386⟩,⟨Z2203,(R (R Z5757 u56 56) u120 120),Z2203,Z2203⟩,⟨(R u60 Z3054 60),Z7552,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z983 u87 87),(R (R Z4677 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5242,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2357 109),(R (R Z6316 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z264,Z3653,Z264,Z264⟩,⟨Z1111,Z4839,Z1111,Z1111⟩,⟨Z1875,Z5396,Z1875,Z1875⟩,⟨(R u49 Z2576 49),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z395,Z3876,Z395,Z395⟩,⟨Z1281,(R Z4979 u76 76),Z1281,Z1281⟩,⟨Z2047,(R (R Z5643 u56 56) u120 120),Z2047,Z2047⟩,⟨Z2827,Z7236,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z660 109),Z4248,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u60 Z1423 60),(R Z5089 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2229 107),Z5802,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3125 45),(R (R Z7603 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,(R (R Z4718 u56 56) u120 120),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5267,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),Z6440,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨(R Z1146 u94 94),Z4876,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1925 109),Z5436,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2637 60),(R Z6907 u92 92),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,⟨Z1310,(R Z5001 u76 76),Z1310,Z1310⟩,⟨Z2079,(R (R Z5683 u56 56) u120 120),Z2079,Z2079⟩,⟨(R u60 Z2947 60),Z7405,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4453 u56 56) u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1492,(R Z5132 u78 78),Z1492,Z1492⟩,⟨(R u43 Z2246 43),(R (R Z5853 u56 56) u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7656 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3293 128),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4538 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1580 23),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2310 45),Z6048,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3569,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1031,(R Z4761 u78 78),Z1031,Z1031⟩,⟨(R u43 Z1801 43),Z5347,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),(R (R Z6594 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z354,Z3771,Z354,Z354⟩,⟨(R u23 Z1167 23),(R Z4921 u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1979,(R (R Z5499 u56 56) u120 120),Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4108 u56 56) u76 76) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1358 u94 94),(R Z5041 u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2175,Z5736,Z2175,Z2175⟩,⟨Z2997,(R Z7502 u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R (R Z7792 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z931,Z4600,Z931,Z931⟩,⟨Z1604,Z5206,Z1604,Z1604⟩,⟨Z2329,Z6144,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u87 87),Z4797,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1850,Z5366,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6788,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3858,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1248 u87 87),(R (R (R Z4948 u56 56) u76 76) u120 120),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2018,Z5612,Z2018,Z2018⟩,⟨(R Z2782 u120 120),(R (R Z7142 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4184 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1408 u92 92),(R Z5068 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2212 43),Z5773,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7576,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u87 87),Z4687,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5248,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6352,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z273,Z3670,Z273,Z273⟩,⟨Z1125,Z4848,Z1125,Z1125⟩,⟨Z1884,Z5402,Z1884,Z1884⟩,⟨(R u49 Z2591 49),(R (R Z6849 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 Z399 80),Z3880,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1287,(R Z4985 u76 76),Z1287,Z1287⟩,⟨Z2051,Z5653,Z2051,Z2051⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7257 u30 30) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4292,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1427,(R Z5115 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2234 107),(R (R Z5813 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3141 109),(R (R Z7634 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z150,Z3467,Z150,Z150⟩,⟨Z1004,(R Z4734 u76 76),Z1004,Z1004⟩,⟨Z1754,Z5276,Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6458 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u23 Z310 23),Z3716,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1151 23),(R (R Z4894 u56 56) u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1943,Z5444,Z1943,Z1943⟩,⟨Z2670,(R (R Z6937 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z472,(R (R Z4035 u56 56) u120 120),Z472,Z472⟩,⟨Z1317,(R Z5010 u76 76),Z1317,Z1317⟩,⟨Z2086,(R (R Z5694 u56 56) u120 120),Z2086,Z2086⟩,⟨(R u60 Z2959 60),(R Z7424 u92 92),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z776,Z4468,Z776,Z776⟩,⟨Z1509,(R Z5137 u78 78),Z1509,Z1509⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5859 u56 56) u120 120),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u128 Z3196 128),Z7661,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R Z7770 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z905,Z4560,Z905,Z905⟩,⟨Z1584,(R Z5185 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2315 109),(R (R Z6068 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3575,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1038,Z4768,Z1038,Z1038⟩,⟨(R u107 Z1818 107),Z5352,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),Z6696,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z360,Z3799,Z360,Z360⟩,⟨(R u23 Z1203 23),(R Z4926 u76 76),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1985,Z5587,Z1985,Z1985⟩,⟨Z2754,Z7076,Z2754,Z2754⟩⟩,⟨⟨(R u43 Z530 43),(R Z4140 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1362,(R Z5046 u76 76),Z1362,Z1362⟩,⟨Z2193,Z5742,Z2193,Z2193⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7510,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z4628,Z936,Z936⟩,⟨Z1611,Z5211,Z1611,Z1611⟩,⟨(R u45 Z2333 45),(R (R Z6198 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z247,Z3632,Z247,Z247⟩,⟨Z1096,Z4808,Z1096,Z1096⟩,⟨Z1859,Z5371,Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z6806,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z386,Z3862,Z386,Z386⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z4954 u76 76),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2026,Z5620,Z2026,Z2026⟩,⟨(R Z2786 u120 120),(R (R Z7206 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z618,Z4204,Z618,Z618⟩,⟨Z1414,(R Z5076 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2221 43),Z5778,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7588 u30 30) u92 92) u94 94),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R (R Z4694 u56 56) u120 120),Z992,Z992⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z5254 u56 56) u120 120),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6372,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z286,Z3677,Z286,Z286⟩,⟨Z1133,Z4857,Z1133,Z1133⟩,⟨Z1888,(R (R Z5408 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1299,(R Z4990 u76 76),Z1299,Z1299⟩,⟨Z2058,(R (R Z5659 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u49 Z2902 49),(R (R Z7261 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4356 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u60 Z1432 60),(R Z5120 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2238 107),Z5831,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3150 109),(R Z7646 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z160,Z3495,Z160,Z160⟩,⟨Z1008,(R Z4739 u76 76),Z1008,Z1008⟩,⟨Z1769,(R (R Z5299 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u49 Z2496 49),Z6484,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z330,Z3733,Z330,Z330⟩,⟨(R u23 Z1155 23),(R (R Z4904 u76 76) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1955,Z5453,Z1955,Z1955⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6982 u92 92),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z480,(R Z4056 u76 76),Z480,Z480⟩,⟨Z1327,(R Z5014 u76 76),Z1327,Z1327⟩,⟨(R Z2096 u120 120),Z5700,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2971,(R Z7434 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u80 Z823 80),Z4484,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1515 u94 94),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2270 107),Z5868,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3226,Z7685,Z3226,Z3226⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3237,(R (R Z7703 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4499 u56 56) u120 120),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1573,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1573,Z1573⟩,⟨(R u45 Z2300 45),Z5984,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z173,Z3553,Z173,Z173⟩,⟨Z1018,(R Z4750 u76 76),Z1018,Z1018⟩,⟨Z1775,Z5306,Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R (R Z6572 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z344,Z3759,Z344,Z344⟩,⟨(R u23 Z1160 23),(R (R Z4910 u76 76) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1964,Z5467,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z6999 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4088 u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1342,(R Z5024 u76 76),Z1342,Z1342⟩,⟨(R Z2101 u120 120),(R (R Z5713 u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2990,(R Z7448 u92 92),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z7777 u30 30) u94 94),Z35⟩,⟨Z921,(R (R Z4574 u56 56) u120 120),Z921,Z921⟩,⟨(R u23 Z1589 23),Z5197,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2322 109),Z6092,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3589,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1044 23),Z4783,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1833,Z5357,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z6736,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z372,Z3817,Z372,Z372⟩,⟨Z1215,(R Z4936 u76 76),Z1215,Z1215⟩,⟨Z1991,Z5596,Z1991,Z1991⟩,⟨Z2769,Z7112,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z557 107),(R Z4156 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1383,(R Z5056 u76 76),Z1383,Z1383⟩,⟨Z2199,(R (R Z5749 u56 56) u120 120),Z2199,Z2199⟩,⟨(R u107 Z3044 107),(R Z7526 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R (R Z4660 u56 56) u120 120),Z971,Z971⟩,⟨(R Z1623 u87 87),Z5235,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2338 45),Z6304,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z261,Z3641,Z261,Z261⟩,⟨Z1105,Z4836,Z1105,Z1105⟩,⟨Z1869,(R (R Z5386 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R (R Z6820 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z391,Z3873,Z391,Z391⟩,⟨Z1275,(R Z4961 u76 76),Z1275,Z1275⟩,⟨Z2043,(R (R Z5639 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u23 Z2805 23),Z7227,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4238 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1420 60),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2226 107),Z5788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3117 45),(R (R Z7600 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,(R (R Z4714 u56 56) u120 120),Z997,Z997⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5263,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6420,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3688,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1143 u94 94),(R (R Z4864 u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1913,Z5431,Z1913,Z1913⟩,⟨Z2626,Z6898,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z449 65),(R Z3980 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1306,(R Z4997 u76 76),Z1306,Z1306⟩,⟨(R Z2072 u56 56),(R (R Z5668 u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2937 113),Z7399,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4440,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1489 u30 30),(R Z5126 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2243 43),(R (R Z5843 u56 56) u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7653 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3246 128),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4520,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1577 23),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2307 45),Z6032,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z180,Z3563,Z180,Z180⟩,⟨Z1025,(R Z4756 u78 78),Z1025,Z1025⟩,⟨Z1782,Z5340,Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R (R Z6586 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3763,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1164 23),(R (R (R (R Z4917 u56 56) u76 76) u78 78) u120 120),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1970,(R (R Z5477 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4105 u56 56) u76 76) u120 120),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5035 u76 76),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5723,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2994 u124 124),(R (R Z7457 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R (R Z7785 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z926,Z4588,Z926,Z926⟩,⟨Z1599,Z5202,Z1599,Z1599⟩,⟨(R u109 Z2326 109),Z6124,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1088,Z4792,Z1088,Z1088⟩,⟨Z1843,Z5362,Z1843,Z1843⟩,⟨(R u49 Z2529 49),Z6779,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3843,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1239,(R Z4944 u76 76),Z1239,Z1239⟩,⟨Z1995,(R (R Z5604 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2779,(R (R Z7138 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z573,(R Z4172 u78 78),Z573,Z573⟩,⟨Z1400,(R Z5061 u78 78),Z1400,Z1400⟩,⟨Z2204,(R (R Z5764 u56 56) u120 120),Z2204,Z2204⟩,⟨(R u60 Z3056 60),(R Z7568 u92 92),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z87,Z3413,Z87,Z87⟩,⟨(R Z984 u87 87),(R (R Z4679 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5243 u56 56) u120 120),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2358 109),Z6320,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z267,Z3654,Z267,Z267⟩,⟨Z1114,Z4844,Z1114,Z1114⟩,⟨Z1876,Z5398,Z1876,Z1876⟩,⟨(R u49 Z2578 49),(R Z6840 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3877,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1283,(R Z4980 u76 76),Z1283,Z1283⟩,⟨Z2048,Z5645,Z2048,Z2048⟩,⟨Z2830,(R (R Z7239 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u109 Z663 109),Z4252,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1424,(R Z5091 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2230 107),(R (R Z5803 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3134 109),Z7610,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z139,Z3463,Z139,Z139⟩,⟨Z1001,(R (R Z4720 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1731,Z5271,Z1731,Z1731⟩,⟨(R Z2457 u16 16),(R Z6453 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z302,Z3710,Z302,Z302⟩,⟨(R Z1147 u94 94),(R (R Z4879 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1930 109),Z5438,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 Z2648 60),(R (R Z6908 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,⟨Z1311,(R Z5006 u76 76),Z1311,Z1311⟩,⟨Z2080,(R (R Z5689 u56 56) u120 120),Z2080,Z2080⟩,⟨(R u60 Z2949 60),Z7406,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4454 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1503,(R Z5133 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z5855,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3185 128),(R (R Z7657 u30 30) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3294 128),(R Z7746 u92 92),(R u65 Z26 65)⟩,⟨Z883,(R (R Z4539 u56 56) u120 120),Z883,Z883⟩,⟨(R u23 Z1581 23),(R Z5181 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2311 45),Z6052,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3570,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1034,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1034,Z1034⟩,⟨(R u43 Z1802 43),(R (R Z5348 u56 56) u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2516 113),Z6620,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z356,Z3773,Z356,Z356⟩,⟨(R u23 Z1168 23),(R Z4922 u76 76),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1980,Z5502,Z1980,Z1980⟩,⟨Z2731,Z7010,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z521 43),(R Z4116 u76 76),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5042 u76 76),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2176,Z5737,Z2176,Z2176⟩,⟨(R Z2998 u124 124),(R (R Z7503 u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,Z7815,(R u1 Z43 1)⟩,⟨Z932,(R (R Z4608 u56 56) u120 120),Z932,Z932⟩,⟨Z1605,Z5207,Z1605,Z1605⟩,⟨(R u45 Z2330 45),Z6148,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1093,Z4798,Z1093,Z1093⟩,⟨Z1853,Z5367,Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z6794,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z382,Z3859,Z382,Z382⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z4950 u76 76),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2020,(R (R Z5613 u56 56) u120 120),Z2020,Z2020⟩,⟨(R Z2783 u120 120),(R (R Z7143 u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4188 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1409 u92 92),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2213 43),Z5774,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7578 u92 92),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z4688,Z989,Z989⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5251,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),Z6356,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z276,Z3672,Z276,Z276⟩,⟨Z1127,Z4849,Z1127,Z1127⟩,⟨Z1885,(R (R Z5404 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2602 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,⟨Z1292,(R Z4986 u76 76),Z1292,Z1292⟩,⟨Z2053,Z5654,Z2053,Z2053⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7258 u30 30) u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z693 u16 16),Z4348,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1428 60),(R Z5116 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2235 107),(R (R Z5819 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3143 109),Z7641,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z152,Z3488,Z152,Z152⟩,⟨Z1005,(R Z4735 u76 76),Z1005,Z1005⟩,⟨Z1755,(R (R Z5281 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6460 u30 30) u94 94),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u23 Z314 23),Z3719,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1152 23),(R (R Z4899 u56 56) u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1946,Z5447,Z1946,Z1946⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6962 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z475,(R (R Z4036 u56 56) u120 120),Z475,Z475⟩,⟨Z1321,(R Z5011 u76 76),Z1321,Z1321⟩,⟨Z2088,Z5696,Z2088,Z2088⟩,⟨(R u60 Z2960 60),(R (R Z7425 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u80 Z811 80),Z4470,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1510,(R Z5138 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2251 43),Z5862,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3198 128),Z7665,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R (R Z7772 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z906,Z4566,Z906,Z906⟩,⟨Z1585,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2316 109),Z6070,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3578,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1039 u92 92),Z4772,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1819 107),Z5353,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z6719,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z363,Z3800,Z363,Z363⟩,⟨(R u23 Z1204 23),(R Z4931 u76 76),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1986,Z5588,Z1986,Z1986⟩,⟨(R Z2756 u56 56),(R (R Z7086 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4142 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1365,(R (R (R Z5047 u56 56) u76 76) u120 120),Z1365,Z1365⟩,⟨Z2194,(R (R Z5743 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u43 Z3018 43),(R (R Z7513 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z941 23),Z4632,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1614,Z5214,Z1614,Z1614⟩,⟨(R u45 Z2334 45),Z6220,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z249,Z3633,Z249,Z249⟩,⟨Z1098,(R (R Z4809 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1861,Z5372,Z1861,Z1861⟩,⟨(R u113 Z2553 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3863,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1253 u120 120),(R Z4955 u76 76),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2032,(R (R Z5621 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2787,Z7216,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z622 45),Z4208,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1416,(R Z5077 u78 78),Z1416,Z1416⟩,⟨(R u43 Z2222 43),(R (R Z5779 u56 56) u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7595 u92 92),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R (R Z4696 u56 56) u120 120),Z993,Z993⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5256,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6404,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z289,Z3679,Z289,Z289⟩,⟨Z1134,Z4858,Z1134,Z1134⟩,⟨Z1889,Z5410,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z6872,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1301,(R Z4991 u76 76),Z1301,Z1301⟩,⟨Z2060,Z5661,Z2060,Z2060⟩,⟨(R u113 Z2921 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4366,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u60 Z1433 60),(R Z5121 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2239 107),(R (R Z5833 u56 56) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3151 109),(R Z7647 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z161,Z3496,Z161,Z161⟩,⟨Z1009,(R Z4740 u76 76),Z1009,Z1009⟩,⟨Z1770,Z5301,Z1770,Z1770⟩,⟨(R u49 Z2499 49),(R (R (R Z6533 u30 30) u92 92) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z331,Z3735,Z331,Z331⟩,⟨(R u23 Z1156 23),(R (R Z4905 u76 76) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1956,Z5459,Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R (R Z6983 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z483,(R Z4060 u76 76),Z483,Z483⟩,⟨(R Z1328 u30 30),(R Z5015 u76 76),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2097,Z5701,Z2097,Z2097⟩,⟨Z2978,(R (R Z7435 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4492,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R Z1516 u94 94),(R Z5146 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z5871 u56 56) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3232 u64 64),(R (R (R Z7688 u30 30) u92 92) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3239 128),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4500 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1574 23),(R Z5157 u78 78),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2301 45),(R Z5992 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z174,Z3559,Z174,Z174⟩,⟨Z1019,(R Z4751 u78 78),Z1019,Z1019⟩,⟨Z1778,(R (R Z5308 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R (R Z6573 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3760,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1161 23),(R (R Z4911 u76 76) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1965,Z5468,Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4092 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1343,(R (R (R Z5025 u56 56) u76 76) u120 120),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5715,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2991,(R (R Z7453 u30 30) u94 94),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R (R Z7778 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z922,(R (R Z4575 u56 56) u120 120),Z922,Z922⟩,⟨(R u23 Z1590 23),Z5198,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2323 109),Z6096,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1057 23),Z4787,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1837,Z5358,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R (R Z6739 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3823,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1218,(R Z4939 u76 76),Z1218,Z1218⟩,⟨Z1992,Z5597,Z1992,Z1992⟩,⟨Z2770,(R (R (R Z7128 u30 30) u92 92) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z558 107),(R Z4160 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1384,(R Z5057 u78 78),Z1384,Z1384⟩,⟨Z2201,Z5753,Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R (R Z7531 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3394,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,Z4674,Z972,Z972⟩,⟨Z1625,Z5236,Z1625,Z1625⟩,⟨(R u45 Z2339 45),(R Z6312 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,⟨Z1107,Z4837,Z1107,Z1107⟩,⟨Z1873,Z5392,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6821,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3874,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1278,(R (R (R Z4962 u56 56) u76 76) u120 120),Z1278,Z1278⟩,⟨Z2044,Z5641,Z2044,Z2044⟩,⟨(R u23 Z2806 23),(R Z7228 u92 92),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4240 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1421,(R Z5086 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2227 107),(R (R Z5792 u56 56) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3119 45),(R (R Z7601 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,(R (R Z4716 u56 56) u120 120),Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5264 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6432,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3690,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1144,Z4868,Z1144,Z1144⟩,⟨(R u109 Z1918 109),Z5433,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,Z6905,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3988,Z455,Z455⟩,⟨Z1307,(R (R (R Z4998 u56 56) u76 76) u120 120),Z1307,Z1307⟩,⟨Z2076,Z5671,Z2076,Z2076⟩,⟨Z2942,(R Z7401 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z749 u16 16),Z4448,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1490 u30 30),(R Z5127 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2244 43),(R (R Z5848 u56 56) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7654 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3252,(R (R (R Z7737 u30 30) u92 92) u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4536,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1578,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2308 45),Z6036,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z183,Z3564,Z183,Z183⟩,⟨Z1027,(R Z4757 u78 78),Z1027,Z1027⟩,⟨Z1784,Z5341,Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R (R Z6588 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3764,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1165 23),(R (R Z4919 u76 76) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1975,Z5494,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,(R (R (R Z4106 u56 56) u76 76) u120 120),Z512,Z512⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5037 u76 76),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5728 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2995 u124 124),(R (R Z7459 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R (R Z7787 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z927,Z4592,Z927,Z927⟩,⟨Z1601,Z5203,Z1601,Z1601⟩,⟨(R u109 Z2327 109),(R (R Z6136 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3614,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1089 u87 87),Z4794,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1847,Z5363,Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6781,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3848,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1241,(R Z4945 u76 76),Z1241,Z1241⟩,⟨Z2006,Z5607,Z2006,Z2006⟩,⟨Z2780,(R (R Z7139 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z579,(R (R (R Z4174 u56 56) u78 78) u120 120),Z579,Z579⟩,⟨Z1401,(R Z5062 u78 78),Z1401,Z1401⟩,⟨Z2205,Z5767,Z2205,Z2205⟩,⟨(R u60 Z3061 60),(R (R Z7569 u30 30) u94 94),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z88,Z88⟩,⟨(R Z985 u87 87),(R (R Z4680 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5246,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z6332,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z270,Z3656,Z270,Z270⟩,⟨Z1122,(R (R Z4845 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1877,(R (R Z5399 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u49 Z2579 49),(R Z6843 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3878,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1284,(R Z4981 u76 76),Z1284,Z1284⟩,⟨Z2049,(R (R Z5648 u56 56) u120 120),Z2049,Z2049⟩,⟨(R Z2834 u120 120),(R (R (R Z7248 u30 30) u92 92) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4268,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1425,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1425,Z1425⟩,⟨(R u107 Z2232 107),(R (R Z5807 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3137 109),Z7630,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z141,Z3464,Z141,Z141⟩,⟨Z1002,Z4732,Z1002,Z1002⟩,⟨Z1742,(R (R Z5273 u56 56) u120 120),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6454 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u23 Z308 23),Z3713,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1149 23),(R (R Z4885 u56 56) u120 120),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1931 109),(R (R Z5439 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u56 56),Z6911,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z470,Z4020,Z470,Z470⟩,⟨Z1315,(R Z5007 u76 76),Z1315,Z1315⟩,⟨Z2082,Z5692,Z2082,Z2082⟩,⟨(R u60 Z2957 60),(R (R Z7414 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4456 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1504,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1504,Z1504⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5856,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u128 Z3186 128),(R (R Z7658 u30 30) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3300 128),(R Z7748 u92 92),(R u65 Z27 65)⟩,⟨Z894,(R (R Z4540 u56 56) u120 120),Z894,Z894⟩,⟨Z1582,(R Z5182 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z6056,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z190,Z3572,Z190,Z190⟩,⟨(R Z1036 u92 92),(R Z4766 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1807,Z5350,Z1807,Z1807⟩,⟨(R u113 Z2517 113),Z6640,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z357,Z3774,Z357,Z357⟩,⟨Z1201,(R Z4924 u76 76),Z1201,Z1201⟩,⟨Z1981,(R (R Z5504 u56 56) u120 120),Z1981,Z1981⟩,⟨Z2734,Z7025,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),(R Z4120 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,(R (R (R Z5043 u56 56) u76 76) u120 120),Z1360,Z1360⟩,⟨Z2177,(R (R Z5739 u56 56) u120 120),Z2177,Z2177⟩,⟨Z2999,Z7506,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,Z7818,(R u1 Z45 1)⟩,⟨Z933,Z4616,Z933,Z933⟩,⟨Z1608,Z5209,Z1608,Z1608⟩,⟨(R u45 Z2331 45),Z6156,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1094 u87 87),Z4800,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1856,Z5368,Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R Z6796 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3860,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z4951 u76 76),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2021,Z5615,Z2021,Z2021⟩,⟨(R Z2784 u120 120),Z7149,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4201,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1411 u92 92),(R Z5071 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2214 43),(R (R Z5775 u56 56) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7579 u30 30) u94 94),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,Z4692,Z990,Z990⟩,⟨(R u80 Z1659 80),Z5252,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2382,(R Z6364 u92 92),Z2382,Z2382⟩⟩,⟨⟨Z277,Z3674,Z277,Z277⟩,⟨Z1128,Z4854,Z1128,Z1128⟩,⟨Z1886,Z5406,Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨Z1293,(R (R (R Z4987 u56 56) u76 76) u120 120),Z1293,Z1293⟩,⟨Z2054,Z5655,Z2054,Z2054⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7259 u30 30) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4349,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u60 Z1429 60),(R Z5117 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2236 107),(R (R Z5824 u56 56) u120 120),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3145 109),(R (R (R Z7643 u30 30) u92 92) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z158,Z3489,Z158,Z158⟩,⟨Z1006,(R Z4736 u76 76),Z1006,Z1006⟩,⟨Z1756,(R (R Z5288 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6464,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u23 Z320 23),Z3722,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1153 23),(R (R Z4900 u56 56) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1950,Z5449,Z1950,Z1950⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6972 u92 92),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z477,Z4044,Z477,Z477⟩,⟨Z1322,(R Z5012 u76 76),Z1322,Z1322⟩,⟨Z2090,Z5697,Z2090,Z2090⟩,⟨(R u60 Z2962 60),Z7428,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z812 80),Z4476,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1513 u94 94),(R Z5142 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z5864 u56 56) u120 120),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3209 u94 94),Z7673,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R Z3313 u124 124) 128),(R (R Z7773 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z907,Z4568,Z907,Z907⟩,⟨(R u23 Z1586 23),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2317 109),Z6072,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1040 u92 92),Z4774,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1827 107),Z5354,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R (R Z6722 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z365,Z3810,Z365,Z365⟩,⟨(R u23 Z1206 23),(R Z4932 u76 76),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1988,Z5592,Z1988,Z1988⟩,⟨(R Z2757 u56 56),(R (R Z7098 u30 30) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4144 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1371,(R Z5049 u76 76),Z1371,Z1371⟩,⟨Z2195,Z5745,Z2195,Z2195⟩,⟨(R u107 Z3037 107),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z954 23),(R (R Z4636 u56 56) u120 120),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1617,Z5217,Z1617,Z1617⟩,⟨(R u45 Z2335 45),Z6226,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z255,Z3635,Z255,Z255⟩,⟨Z1099,Z4812,Z1099,Z1099⟩,⟨Z1862,Z5373,Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z6810,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3864,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1254,(R Z4956 u76 76),Z1254,Z1254⟩,⟨Z2035,(R (R Z5628 u56 56) u120 120),Z2035,Z2035⟩,⟨Z2801,(R Z7217 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u45 Z625 45),Z4224,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u60 Z1417 60),(R Z5079 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2223 43),Z5782,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,(R (R Z7597 u30 30) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z994,Z4704,Z994,Z994⟩,⟨Z1678,Z5257,Z1678,Z1678⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6413 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z292,Z3680,Z292,Z292⟩,⟨Z1137,Z4859,Z1137,Z1137⟩,⟨Z1890,Z5411,Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,(R Z4992 u76 76),Z1302,Z1302⟩,⟨Z2062,Z5662,Z2062,Z2062⟩,⟨(R u113 Z2924 113),Z7276,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,Z4368,Z724,Z724⟩,⟨Z1434,(R Z5122 u78 78),Z1434,Z1434⟩,⟨(R u107 Z2240 107),(R (R Z5834 u56 56) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3153,(R Z7649 u92 92),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z162,Z3498,Z162,Z162⟩,⟨Z1010,(R Z4741 u76 76),Z1010,Z1010⟩,⟨Z1771,Z5302,Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R (R (R Z6535 u30 30) u92 92) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,Z3741,Z333,Z333⟩,⟨(R u23 Z1157 23),(R (R Z4906 u76 76) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1957,(R (R Z5460 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u49 Z2688 49),Z6990,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z484,(R Z4064 u76 76),Z484,Z484⟩,⟨(R Z1330 u30 30),(R Z5016 u76 76),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2098 u120 120),(R (R Z5703 u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2979,(R (R (R Z7444 u30 30) u92 92) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4496,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R Z1517 u94 94),(R Z5147 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5882,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3234 u64 64),(R Z7693 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39630 ok39630)
