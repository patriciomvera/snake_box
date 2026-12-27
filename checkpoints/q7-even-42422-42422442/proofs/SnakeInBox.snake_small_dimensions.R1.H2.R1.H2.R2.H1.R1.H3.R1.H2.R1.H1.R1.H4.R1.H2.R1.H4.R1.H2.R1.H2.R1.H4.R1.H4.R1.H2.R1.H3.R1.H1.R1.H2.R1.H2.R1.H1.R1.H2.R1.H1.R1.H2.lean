import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s28050 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 6862963493724590800912) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727112224777) (lf 140752455188542) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117051) (lf 828755799856988180) (lf 140200686117051) (lf 140200686117051)) (node (lf 8855486620552901755048) (lf 8707718984583891894322) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261243017) (lf 6863008537417445982238) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059301) (lf 6936768480020026228744) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595131529) (lf 103366038880306) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107185)) (node (node (lf 97316511015053) (lf 139650191573046) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607917) (lf 828752500785184780) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573265) (lf 936849888569327652) (lf 123709085573265) (lf 123709085573265)) (lf 9445881518900173848766)) (node (node (lf 1269899) (lf 1062965519932293132) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 127552879132686) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956932425629850) (lf 8560090984400371990570) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 8855364976076177129488) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 7231754255613330292744) (lf 128105521160357) (lf 128105521160357)) (node (lf 1441187619047702576) (lf 8560226080294565445652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15772246187) (lf 1062963873617641552) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 131951999451166) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 8707709954294892953608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436383245) (lf 114361826410556) (lf 5436383245) (lf 5436383245)) (lf 141303419117745)) (node (node (lf 10403094675) (lf 113262583201856) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 828755799320117260) (lf 133602945163411) (lf 133602945163411)) (node (lf 680007) (lf 8560172045895129923620) (lf 680007) (lf 680007)) (lf 3293449)) (node (node (lf 120958896783508) (lf 14966718512) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001394393259) (lf 6494019603950962294798) (lf 138001394393259) (lf 138001394393259)) (node (lf 9445746397716005191888) (lf 7674728333653995716650) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473761))) (node (node (node (lf 2617319431) (lf 9371702677753190219800) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 103363220307976) (lf 129205167038635) (lf 129205167038635)) (node (lf 1153027620231151800) (lf 93469628776486) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69826572574799) (lf 8781587031169715273788) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080514063) (lf 105564391079976) (lf 2080514063) (lf 2080514063)) (node (lf 7449436199) (lf 6051171644292049518604) (lf 7449436199) (lf 7449436199)) (node (lf 131405666967695) (lf 130857453863016) (lf 131405666967695) (lf 131405666967695)) (lf 17114783927)) (node (node (lf 12282175639) (lf 8855446074954330406990) (lf 12282175639) (lf 12282175639)) (node (lf 11437260579116744491030) (lf 846777894411141132) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826967) (lf 7674638259462424887334) (lf 1826967) (lf 1826967)) (lf 3490079)) (node (node (lf 8191210140077751713934) (lf 1004406082002976804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 8560136005003482988558) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 846777896827060272) (lf 15906676933) (lf 15906676933)) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 8855446045267516456984) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964941) (lf 8781388844198808289288) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 114360618450986) (lf 13893165191) (lf 13893165191)) (node (lf 1144045712696983758) (lf 1153035866970128452) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394254614662) (lf 8855364991469339918380) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7583834161) (lf 90169349013516) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412305) (lf 7010528450110397169700) (lf 53331750412305) (lf 53331750412305)) (lf 14093884496544902529118)) (node (node (lf 101715094462601) (lf 1044957718224109576) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 1153029266142167052) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844098957338) (lf 1153025969352065062) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3506487)) (node (node (lf 127004935774343) (lf 1071972721602969648) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823350956087) (lf 97866467393556) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870068535266164902) (lf 1153025970023153712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 100065222246416) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 1062965524495695952) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015911309471) (lf 1153018271562596372) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925227) (lf 1153052358436831282) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793297612932) (lf 102265185058846) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884139) (lf 8707655911099364409352) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668906121) (lf 129754318340146) (lf 128107668906121) (lf 128107668906121)) (lf 141303419363537)) (node (node (lf 114910844559503) (lf 109963645616186) (lf 114910844559503) (lf 114910844559503)) (node (lf 132503030800529) (lf 8560027917512914272268) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178546321) (lf 140749837729828) (lf 132505178546321) (lf 132505178546321)) (lf 141304358772929)) (node (node (lf 12550660251) (lf 140751649488910) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399019) (lf 6125057700878335901710) (lf 34638710399019) (lf 34638710399019)) (node (lf 1040479) (lf 1044936280029069354) (lf 1040479) (lf 1040479)) (lf 3359055))) (node (node (node (lf 10000343173) (lf 123154966773776) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160329) (lf 6051171642093026263048) (lf 128105521160329) (lf 128105521160329)) (node (lf 175926223011888) (lf 93469494558756) (lf 175926223011888) (lf 175926223011888)) (node (lf 7584194605) (lf 140753059119208) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 131951999451166) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 8560145008904202862600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 17181409340) (lf 1695823) (lf 1695823)) (lf 9445818464107209818288)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133053390676114) (lf 8560054939110678544396) (lf 133053390676114) (lf 133053390676114)) (node (lf 581655) (lf 8707908128071660404772) (lf 581655) (lf 581655)) (lf 3326221)) (node (node (lf 1302559) (lf 1827000) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 8560054940210190172174) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564909264) (lf 8781587021274110623786) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 102264782405656) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204810) (lf 127552476479496) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 178125716103172) (lf 103365233573926) (lf 178125716103172) (lf 178125716103172)) (node (lf 110621361578709332567834702) (lf 1153049060572987452) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 87420906365067) (lf 123156577386536) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228177935) (lf 7674485122781442850828) (lf 4228177935) (lf 4228177935)) (node (lf 8191291231262545068174) (lf 17181818990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1040507)) (node (node (lf 12282224791) (lf 1835104) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 1044936278015803404) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002143725928598) (lf 8707664934791293583398) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3227941)) (node (node (lf 95119098552453) (lf 1071972720797663268) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557187757) (lf 1153025967741452302) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 1062950678941237296) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 139648178307096) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538393350157) (lf 6936723444023752441864) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120437257) (lf 17181261866) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856946225) (lf 1153052359644790852) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44531361898509) (lf 1409068) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695672361) (lf 97865930522636) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436416017) (lf 8781415881189735350308) (lf 5436416017) (lf 5436416017)) (lf 115457101795695841518534718)) (node (node (lf 119309428007049) (lf 950340894631034892) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 8707908114877520871436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 1153051258119880742) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 126455112851590) (lf 950367285460631602) (lf 126455112851590) (lf 126455112851590)) (node (lf 4228341815) (lf 114359142055956) (lf 4228341815) (lf 4228341815)) (node (lf 13282160193960348811304) (lf 8560226095687728234544) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 8855121781696298680336)))) (node (node (node (node (lf 1089541) (lf 8265006115321614434320) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 140753059438696) (lf 97318121824393) (lf 97318121824393)) (node (lf 864796144299327646) (lf 855785094202769428) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040960235) (lf 1062952878501363772) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 105563719991326) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 936849886690279432) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 13154844740) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057856721)) (node (node (lf 114910844559497) (lf 131953878499386) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080961228892078224) (lf 6494001588452941152268) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823360086160) (lf 8707709969688055742500) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141304291655872)) (node (node (lf 12684845205) (lf 950367283447365652) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 6936714440123032567822) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2089183) (lf 7231970447087142141994) (lf 2089183) (lf 2089183)) (lf 3490127))) (node (node (node (lf 11074117765) (lf 6715326495137909162008) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 6936615357632695353352) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691389105) (lf 103365099356196) (lf 106115691389105) (lf 106115691389105)) (node (lf 132507057823917) (lf 8707718990081450033212) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743115) (lf 100066832859176) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288686607) (lf 8707800026287440527368) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929465358) (lf 127556503011396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699)) (node (node (lf 83572884127876) (lf 8855365006862502707272) (lf 83572884127876) (lf 83572884127876)) (node (lf 3422855189) (lf 828759097855049740) (lf 3422855189) (lf 3422855189)) (node (lf 1777863) (lf 1153051257985663012) (lf 1777863) (lf 1777863)) (lf 3375385)) (node (node (lf 10551960982613777367054) (lf 14161674320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150619963546) (lf 8781451897892126474254) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 8781713122063677227050) (lf 1990885) (lf 1990885)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350187) (lf 6125057697579801018376) (lf 33538393350187) (lf 33538393350187)) (node (lf 125357748953220) (lf 130853024677926) (lf 125357748953220) (lf 125357748953220)) (node (lf 132507192058063) (lf 7674728344649111994430) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124972175) (lf 139649252048936) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567661928462) (lf 1152999579327774732) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1712209) (lf 6936723459416915230756) (lf 1712209) (lf 1712209)) (lf 17114816747)) (node (node (lf 1261021641035644936) (lf 139653010145376) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091751) (lf 7010609501709550452748) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 936849888703545382) (lf 5973286937) (lf 5973286937)) (lf 3326247)) (node (node (lf 1026915284316102788) (lf 1062965521677123622) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 105565801365676) (lf 8707908115977032499214) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040927463) (lf 7674692308155511570480) (lf 16040927463) (lf 16040927463)) (lf 3391869))) (node (node (node (lf 110512261111943) (lf 92369580261406) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477723173) (lf 6494019600652427411464) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 104465416306736) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722695761) (lf 8781713142954398154832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 7084387493895012302902) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 107761535320076) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 7674638258362913259556) (lf 53331750363153) (lf 53331750363153)) (lf 141304358953199)) (node (node (lf 972878684850667656) (lf 1004393985764278284) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719529) (lf 1153052355886694412) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 6936768498711723900970) (lf 2056415) (lf 2056415)) (lf 3473729)) (node (node (lf 26940786663461) (lf 127558315606120) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341883) (lf 6493992585651732906004) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404841) (lf 8781695110963702595632) (lf 132506789404841) (lf 132506789404841)) (lf 86871082516496)))) (node (node (node (node (lf 4630585349) (lf 8855337954478412857360) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222821) (lf 6124949611188743929864) (lf 101716705222821) (lf 101716705222821)) (node (lf 1144019871287656606) (lf 140749837598740) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16846282987) (lf 1062957276547874884) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476770955) (lf 9371846796239801221150) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 140749837500424) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772278987) (lf 15973417070) (lf 15772278987) (lf 15772278987)) (lf 132507057660081)) (node (node (lf 936845489248256140) (lf 8265042170506912530496) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3959873587) (lf 8560036924712169029644) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 8707718976887310499876) (lf 1728659) (lf 1728659)) (lf 3514795)) (node (node (lf 14832607381) (lf 14966620196) (lf 14832607381) (lf 14832607381)) (node (lf 105016045559979) (lf 8707601871202370748430) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457315920) (lf 8781496949281563050026) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 8264852997332330070040) (lf 13221798021) (lf 13221798021)) (node (lf 3959791659) (lf 93467615510536) (lf 3959791659) (lf 3959791659)) (node (lf 141300197728441) (lf 127554355527716) (lf 141300197728441) (lf 141300197728441)) (node (lf 131957302050988) (lf 8781532987974186729532) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 11611021453) (lf 7379562412976084877352) (lf 11611021453) (lf 11611021453)) (node (lf 7449485351) (lf 1153049057083326472) (lf 7449485351) (lf 7449485351)) (node (lf 131405666967755) (lf 129756331606096) (lf 131405666967755) (lf 131405666967755)) (lf 8523800631)) (node (node (lf 3691241495) (lf 131954818023496) (lf 3691241495) (lf 3691241495)) (node (lf 499749) (lf 8707655913298387664908) (lf 499749) (lf 499749)) (node (lf 2023635) (lf 8707628905994274553894) (lf 2023635) (lf 2023635)) (lf 3359007)) (node (node (lf 999886538786652302) (lf 950356289404665892) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575931) (lf 140749837549582) (lf 4362575931) (lf 4362575931)) (node (lf 133056612319460) (lf 8560090987698906873904) (lf 133056612319460) (lf 133056612319460)) (lf 3162479))) (node (node (node (lf 1122313) (lf 9371846792941266337816) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 6936714436824497684488) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893181639) (lf 12349423658) (lf 13893181639) (lf 13893181639)) (node (lf 1144046262788374758) (lf 1153035866567475262) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7600770206283894702214) (lf 102266124582956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 7231790286609372577804) (lf 4362477609) (lf 4362477609)) (node (lf 5436465169) (lf 1153012775078117412) (lf 5436465169) (lf 5436465169)) (lf 1144052310303654074)) (node (node (lf 1261056275853262856) (lf 950356287525617672) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 135802102669479) (lf 8707709956493916209164) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866572952) (lf 7231970444888118886438) (lf 123159866572952) (lf 123159866572952)) (lf 3457327)) (node (node (lf 6912663591) (lf 1044951123838697520) (lf 6912663591) (lf 6912663591)) (node (lf 35738356244511) (lf 90169885884436) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040911047) (lf 1153024870511509552) (lf 16040911047) (lf 16040911047)) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 7600833264370896437278) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292645) (lf 7674611221371986198536) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013061) (lf 129754184122416) (lf 119311039013061) (lf 119311039013061)) (node (lf 13577312605488510795824) (lf 1153052362060709992) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035389073414974177288) (lf 113261912113206) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751766697) (lf 130851279847436) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573321) (lf 1153018272636338212) (lf 123709085573321) (lf 123709085573321)) (lf 140204310388927)) (node (node (lf 2080595979) (lf 950363984375562252) (lf 2080595979) (lf 2080595979)) (node (lf 864792845495894168) (lf 103363622961166) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728667) (lf 8707655929791062081578) (lf 1728667) (lf 1728667)) (lf 3178821)) (node (node (lf 57727649128487) (lf 17181696184) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216672799) (lf 7231862348601457147924) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474212521) (lf 1153052358302613552) (lf 128108474212521) (lf 128108474212521)) (lf 8264898028930557345808))))) (node (node (node (node (node (lf 1106053) (lf 8855211853688846254096) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 950373883738456132) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 1153014973027663892) (lf 106115691372703) (lf 106115691372703)) (node (lf 1049465172316979368) (lf 8781695112063214223410) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6198790635083801870468) (lf 7084369466302363254814) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119232770189) (lf 7231916385199915925512) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 104465550524466) (lf 128107668971721) (lf 128107668971721)) (lf 141303419363561)) (node (node (lf 114908697059469) (lf 105565599039546) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030833297) (lf 6936714439023520940044) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595473) (lf 1044936279626416164) (lf 132505178595473) (lf 132505178595473)) (lf 9408965512754617893054)) (node (node (lf 1532059) (lf 140751649472524) (lf 1532059) (lf 1532059)) (node (lf 105565532782744) (lf 129751902421006) (lf 105565532782744) (lf 105565532782744)) (node (lf 1843421) (lf 1153019372550635562) (lf 1843421) (lf 1843421)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 113259361976336) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 8559919828922833928200) (lf 128104447385737) (lf 128104447385737)) (node (lf 175926223028284) (lf 1153035863748902932) (lf 175926223028284) (lf 175926223028284)) (node (lf 9224444023324234301610) (lf 1071971072872398928) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 1294366) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 8781496930589865377800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7315529741) (lf 127555966140476) (lf 7315529741) (lf 7315529741)) (lf 9445818464107210014928)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (node (lf 102266796662930) (lf 6936741460621285212172) (lf 102266796662930) (lf 102266796662930)) (node (lf 679959) (lf 8560226089090658467876) (lf 679959) (lf 679959)) (lf 3178765)) (node (node (lf 120958896783500) (lf 14161428530) (lf 120958896783500) (lf 120958896783500)) (node (lf 105015911276715) (lf 828755799454334990) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764496) (lf 8560172049193664806954) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 94568200896536) (lf 2617368583) (lf 2617368583)) (node (lf 102266125508746) (lf 104462731952136) (lf 102266125508746) (lf 102266125508746)) (node (lf 1153027620231151792) (lf 96768163708966) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8523751535) (lf 1153035866433257532) (lf 8523751535) (lf 8523751535))) (node (node (lf 43432789811215) (lf 109962437656616) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228210703) (lf 6272532573176966791180) (lf 4228210703) (lf 4228210703)) (node (lf 131405532717199) (lf 17181769832) (lf 131405532717199) (lf 131405532717199)) (lf 16577781943)) (node (node (lf 10671546515) (lf 123159127523406) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578662) (lf 855785093665898508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023623) (lf 8560081975002093977638) (lf 2023623) (lf 2023623)) (lf 3522847)) (node (node (lf 1351717) (lf 1044951123033391140) (lf 1351717) (lf 1351717)) (node (lf 532541) (lf 8707709957593427836942) (lf 532541) (lf 532541)) (node (lf 15906676901) (lf 882806693846089776) (lf 15906676901) (lf 15906676901)) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 123155503644696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538393350181) (lf 1153011673687425032) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035941177416278150) (lf 127554758180906) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1974385) (lf 8707908145663846449220) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 113261241024556) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 91268860657676) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 7674611236765148987428) (lf 62127843434513) (lf 62127843434513)) (lf 14093884496544902398014)) (node (node (lf 101715094446217) (lf 1062965519663857672) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322663) (lf 8707800028486463782924) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 8560226090190170095654) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 127005875298439) (lf 140751649767472) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592287) (lf 12349243412) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 7674728336952530599984) (lf 1908841) (lf 1908841)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 7379535378184181071888) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 140751650029648) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866551) (lf 828760197903564820) (lf 140200551866551) (lf 140200551866551)) (node (lf 7449976939) (lf 882808893406216252) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399558) (lf 102265185058846) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125901) (lf 1153018270757289992) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 17181327410) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141303419363505)) (node (node (lf 97316510998665) (lf 113262180548666) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607889) (lf 8707601870102859120652) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 7010609514903689986084) (lf 132506252353681) (lf 132506252353681)) (lf 141303419248833)) (node (node (lf 12550627475) (lf 140752454795278) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 6272631653468280750094) (lf 33539064487979) (lf 33539064487979)) (node (lf 778271) (lf 1062950678538584106) (lf 778271) (lf 778271)) (lf 3408207))) (node (node (node (lf 11074084997) (lf 131951059927056) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 6272532570977943535624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421881) (lf 96768029491236) (lf 106115691421881) (lf 106115691421881)) (node (lf 7584194605) (lf 1071986466035187820) (lf 7584194605) (lf 7584194605))) (node (node (lf 3020038157) (lf 139648580960286) (lf 3020038157) (lf 3020038157)) (node (lf 8707709976289488437388) (lf 1153025967338799112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028331806735) (lf 127556100358206) (lf 61028331806735) (lf 61028331806735)) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (node (lf 1089973376620322962) (lf 8707628891700623392780) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 974871) (lf 8781695104366632828964) (lf 974871) (lf 974871)) (lf 3375377)) (node (node (lf 10551960965571011592206) (lf 14161510460) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7010609527555859234970) (lf 8707628892800135020558) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 23757406310) (lf 8707908131370195288106) (lf 23757406310) (lf 23757406310)) (lf 3195235))) (node (node (node (lf 13355786375) (lf 7379562404179991855128) (lf 13355786375) (lf 13355786375)) (node (lf 128655344099466) (lf 129751499767816) (lf 128655344099466) (lf 128655344099466)) (node (lf 125907571875973) (lf 114360350015526) (lf 125907571875973) (lf 125907571875973)) (node (lf 140203907735787) (lf 8781713131959281877052) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431691) (lf 1376296) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600039) (lf 8559928838321111941132) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125297806) (lf 6272640672762163413028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1007675)) (node (node (lf 12282159239) (lf 1966192) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 1062950676525318156) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 8781451911086266007590) (lf 1777753) (lf 1777753)) (lf 3309861)) (node (node (lf 125905692598437) (lf 140751649669156) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559227) (lf 8560172033800502018062) (lf 12953559227) (lf 12953559227)) (node (lf 7449944167) (lf 140749837828144) (lf 7449944167) (lf 7449944167)) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 6715371534432717832222) (lf 110510650499207) (lf 110510650499207)) (node (lf 59927477755949) (lf 8560036922513145774088) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259970569) (lf 97868346441776) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913489) (lf 8707908152260916215888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 26939175854089) (lf 131952938975276) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 12349177868) (lf 35737416605713) (lf 35737416605713)) (node (lf 7584096337) (lf 1153014974101405732) (lf 7584096337) (lf 7584096337)) (lf 141304358985975)) (node (node (lf 828746454143238280) (lf 14161117196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 8781695091172493295628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 1153052357631524902) (lf 1810587) (lf 1810587)) (lf 3375425)) (node (node (lf 1035927981128999046) (lf 1062965522482430002) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 34638576148511) (lf 127553281785876) (lf 34638576148511) (lf 34638576148511)) (node (lf 1621353597059530792) (lf 8707800048277673082928) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 83572547584016)))) (node (node (node (node (lf 872488965) (lf 8855301925681393827856) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 140753327775852) (lf 128104984289447) (lf 128104984289447)) (node (lf 1144019871287689398) (lf 882806691967041556) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16846266603) (lf 140750106329148) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 105563719991326) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511117) (lf 1044936277747367944) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443769480) (lf 13960151120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057856689)) (node (node (lf 792713258540826760) (lf 139650460008506) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080969475564863632) (lf 828753600296828940) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1080987069898670224) (lf 8781496945983028166692) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1157564758318907584)) (node (node (lf 12684845197) (lf 1062965520469164052) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 7010501416418004992014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826975) (lf 7674692304856976687146) (lf 1826975) (lf 1826975)) (lf 3539279))) (node (node (node (lf 13221601413) (lf 7084261376612771282968) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 7674485120582419595272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744825) (lf 104464611000356) (lf 141300197744825) (lf 141300197744825)) (node (lf 131957302051044) (lf 1153025970828460092) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11610988683) (lf 9371765736944066543656) (lf 11610988683) (lf 11610988683)) (node (lf 7449485355) (lf 1153035862943596552) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644900102929432590) (lf 129755526299716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1126035163082014898)) (node (node (lf 1237015) (lf 113263120072776) (lf 1237015) (lf 1237015)) (node (lf 417829) (lf 6936768482219049484300) (lf 417829) (lf 417829)) (node (lf 2023641) (lf 6494019617145101828134) (lf 2023641) (lf 2023641)) (lf 3424537)) (node (node (lf 86441664369572064459407374) (lf 15839420524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 1153019370671587342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925351) (lf 1153051258388316202) (lf 1925351) (lf 1925351)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 9371810764144247308312) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131661) (lf 6272631650169745866760) (lf 26941055131661) (lf 26941055131661)) (node (lf 125357748953220) (lf 17181229094) (lf 125357748953220) (lf 125357748953220)) (node (lf 140203907735759) (lf 8560172060188781084734) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955787) (lf 100067101294636) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 6051198665889813790732) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 7674593222366639472676) (lf 5436465225) (lf 5436465225)) (lf 17114816699)) (node (node (lf 10330573011789929414664) (lf 139654083887216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091735) (lf 7231970430594467725324) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 1044936279760633894) (lf 15101272265) (lf 15101272265)) (lf 3424553)) (node (node (lf 125355601207428) (lf 116010826203184) (lf 125355601207428) (lf 125355601207428)) (node (lf 1564735) (lf 8781695092272004923406) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 8560136023695180660784) (lf 16577798375) (lf 16577798375)) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 8264898036627138740254) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 828755799051681800) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 107763951239216) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722695729) (lf 1153051260938453072) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 102266795671606) (lf 44531361882121) (lf 44531361882121)) (node (lf 62126769446953) (lf 114358605185036) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843385361) (lf 8560081973902582349860) (lf 62127843385361) (lf 62127843385361)) (lf 141304358953151)) (node (node (lf 972878684850651272) (lf 950357387305697292) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719513) (lf 90169483231246) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 7010555475006696325162) (lf 1826971) (lf 1826971)) (lf 3506497)) (node (node (lf 22542605918217) (lf 129756533555308) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705567) (lf 6567779561946705330196) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108608430249) (lf 1153049059767681072) (lf 128108608430249) (lf 128108608430249)) (lf 7084306408210998558736)))) (node (node (node (node (lf 1409392645) (lf 109960827043856) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 6493884492663606050824) (lf 97318121808009) (lf 97318121808009)) (node (lf 1144019321196298398) (lf 8707718968091217477652) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16040943819) (lf 1071964475802632260) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 113260301500446) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 7231970428395444469768) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 2097336) (lf 13893197963) (lf 13893197963)) (lf 141303419314385)) (node (node (lf 936845489248256136) (lf 109964048269376) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691405331) (lf 1153012773467504652) (lf 3691405331) (lf 3691405331)) (node (lf 729171) (lf 8781505953182282924068) (lf 729171) (lf 729171)) (lf 3547567)) (node (node (lf 14832607373) (lf 14161362986) (lf 14832607373) (lf 14832607373)) (node (lf 103916399648939) (lf 8781388847497343172622) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556818520) (lf 1153024870108856362) (lf 193520556818520) (lf 193520556818520)) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 86871619387416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251147) (lf 96766150443016) (lf 3020251147) (lf 3020251147)) (node (lf 141300197728433) (lf 129753378816036) (lf 141300197728433) (lf 141300197728433)) (node (lf 130307833233580) (lf 1153029269363392572) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11610988677) (lf 105564391079976) (lf 11610988677) (lf 11610988677)) (node (lf 7449485327) (lf 1153051256106614792) (lf 7449485327) (lf 7449485327)) (node (lf 114912858300559) (lf 130855843250256) (lf 114912858300559) (lf 114912858300559)) (lf 17114783987)) (node (node (lf 10268893331) (lf 139651399532616) (lf 10268893331) (lf 10268893331)) (node (lf 499733) (lf 1153018271025725452) (lf 499733) (lf 499733)) (node (lf 1728663) (lf 6567833615037838524454) (lf 1728663) (lf 1728663)) (lf 3408159)) (node (node (lf 999903581552459926) (lf 1004399484933111844) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575931) (lf 7010609502809062080526) (lf 4362575931) (lf 4362575931)) (node (lf 15906709733) (lf 8707664940288851722288) (lf 15906709733) (lf 15906709733)) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 113259898847256) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 7231862342004387381256) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 103365502009386) (lf 15503794375) (lf 15503794375)) (node (lf 1080995317913796814) (lf 1153049060707205182) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927820697673220230) (lf 9371783753541599313964) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288670225) (lf 7674512144379207122956) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412361) (lf 6494019616045590200356) (lf 53331750412361) (lf 53331750412361)) (lf 892989)) (node (node (lf 1261056275853246472) (lf 1004399483054063624) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015642841255) (lf 8781496932788888633356) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 7674692302657953431590) (lf 1007691) (lf 1007691)) (lf 3359031)) (node (node (lf 10847144912192706764806) (lf 1044957720908464176) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 69823350956091) (lf 91269397528596) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911015) (lf 8560145030894435418160) (lf 16040911015) (lf 16040911015)) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 8855211861385427648542) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915728511147) (lf 8560054936911655288840) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107132035269) (lf 130853695766576) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192107241) (lf 1153052362329145452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605750796) (lf 1490998) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318390276241) (lf 17181016076) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178595529) (lf 828760198977306660) (lf 132505178595529) (lf 132505178595529)) (lf 9445881521099734106334)) (node (node (lf 3959676955) (lf 1004407179904008204) (lf 3959676955) (lf 3959676955)) (node (lf 105565532897448) (lf 104463134605326) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056395) (lf 1153018273038991402) (lf 2056395) (lf 2056395)) (lf 3195205)) (node (node (lf 57727112241161) (lf 1062972120223285308) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341855) (lf 1153011674492731412) (lf 8523341855) (lf 8523341855)) (node (lf 132506789159081) (lf 882806693980307506) (lf 132506789159081) (lf 132506789159081)) (lf 8855193839290336739344))))) (node (node (node (node (node (lf 1138821) (lf 94567664025616) (lf 1138821) (lf 1138821)) (node (lf 10920688686960707141640) (lf 1062965523690389572) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 140200686117047) (lf 828759098391920660) (lf 140200686117047) (lf 140200686117047)) (node (lf 1080992019110232232) (lf 1153049059901898802) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7379382255801213173892) (lf 9371765731446508404766) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 7674638242969750470664) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 114361155321906) (lf 119311039013001) (lf 119311039013001)) (lf 132507192074449)) (node (node (lf 97316511015049) (lf 105565599039546) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751733905) (lf 7231862344203410636812) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353737) (lf 1062950678135930916) (lf 132506252353737) (lf 132506252353737)) (lf 141304358904033)) (node (node (lf 10671579283) (lf 950349690858405902) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 130851414065166) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 846777896424407082) (lf 794719) (lf 794719)) (lf 3490125))) (node (node (node (lf 4630814725) (lf 1179664) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222793) (lf 1152998479547695112) (lf 101716705222793) (lf 101716705222793)) (node (lf 1441187619047702576) (lf 1153051256911921172) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1941613) (lf 1062977067757174888) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 139648580960286) (lf 13624500363) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 1153024867827154952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7315431437) (lf 129754989428796) (lf 7315431437) (lf 7315431437)) (lf 9445818464107210014896)) (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (node (lf 133053390700723) (lf 7231889365801174908940) (lf 133053390700723) (lf 133053390700723)) (node (lf 778263) (lf 8707800041680603316260) (lf 778263) (lf 778263)) (lf 3244301)) (node (node (lf 990895282450497676) (lf 14966734898) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911211163) (lf 6936741461720796839950) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564942040) (lf 8560226092389193351210) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 7084369463003828371480) (lf 9597689991) (lf 9597689991)) (node (lf 128655344107691) (lf 107761266884616) (lf 128655344107691) (lf 128655344107691)) (node (lf 1153027620231119024) (lf 97867675353126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584211023) (lf 8707908141265799938108) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 109962437656616) (lf 5301739535) (lf 5301739535)) (node (lf 7449600043) (lf 828740406157099020) (lf 7449600043) (lf 7449600043)) (node (lf 131405532684431) (lf 130857722298476) (lf 131405532684431) (lf 131405532684431)) (lf 1144050111280365750)) (node (node (lf 12282159251) (lf 131955220676686) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 882806691430170636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630359) (lf 1153018272770555942) (lf 1630359) (lf 1630359)) (lf 3178789)) (node (node (lf 3020234789) (lf 1044957720103157796) (lf 3020234789) (lf 3020234789)) (node (lf 4362575917) (lf 8781496933888400261134) (lf 4362575917) (lf 4362575917)) (node (lf 15369543845) (lf 936849889374634032) (lf 15369543845) (lf 15369543845)) (lf 3506545))) (node (node (node (lf 79791760605864921497911300) (lf 131951596797976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 6494001586253917896712) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 129753781469226) (lf 1646665) (lf 1646665)) (node (lf 62129856946281) (lf 1153049061109858372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 9371873825534146887724) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605737) (lf 93467883945996) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 8560054952304818077732) (lf 6510223433) (lf 6510223433)) (lf 14093884496544365527102)) (node (node (lf 119307280490633) (lf 140751649439752) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 8781587004781436207116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 8781695105466144456742) (lf 1810643) (lf 1810643)) (lf 3391803)) (node (node (lf 100066833784966) (lf 116010826219570) (lf 100066833784966) (lf 100066833784966)) (node (lf 8523358271) (lf 103364025614356) (lf 8523358271) (lf 8523358271)) (node (lf 62129453998121) (lf 8560172052492199690288) (lf 62129453998121) (lf 62129453998121)) (lf 7084234350616960499728)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 1062977069569114216) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866527) (lf 6936777493816350752788) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315742763) (lf 936852088934760508) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793767399556) (lf 9371783745845017919518) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915728511141) (lf 1153019370268934152) (lf 103915728511141) (lf 103915728511141)) (node (lf 7969930299079227113608) (lf 12617973820) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507191877809)) (node (node (lf 114908697043081) (lf 1523770) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446778294416) (lf 8781388846397831544844) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1080987069898670280) (lf 7674692301558441803812) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141304291786976)) (node (node (lf 12550627467) (lf 14966489108) (lf 12550627467) (lf 12550627467)) (node (lf 34638576115755) (lf 6493992582353198022670) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 140749837778986) (lf 1843423) (lf 1843423)) (lf 3440975))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 6493893499862860808200) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691421873) (lf 97867541135396) (lf 106115691421873) (lf 106115691421873)) (node (lf 892973) (lf 140753327554668) (lf 892973) (lf 892973))) (node (node (lf 9887652990688889487364) (lf 94569274638376) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288686631) (lf 8707745983091911983112) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465414) (lf 129755123646526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9445818463007429755056)) (node (node (lf 10268876947) (lf 113263120072776) (lf 10268876947) (lf 10268876947)) (node (lf 4094058533) (lf 8781415867995595816972) (lf 4094058533) (lf 4094058533)) (node (lf 1777875) (lf 1153049058962374692) (lf 1777875) (lf 1777875)) (lf 3457297)) (node (node (lf 10551960982613777399830) (lf 14966816828) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029098) (lf 828759097989267470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 8781695107665167712298) (lf 1892581) (lf 1892581)) (lf 3309923))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 130851011411976) (lf 1417261) (lf 1417261)) (node (lf 15302459589) (lf 127554489745446) (lf 15302459589) (lf 15302459589)) (node (lf 132507192090831) (lf 1153051259596275772) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 87420906365063) (lf 123156577386536) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449403407) (lf 8707502790911056789516) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125265038) (lf 6494001601647080685604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523833403)) (node (node (lf 6715326495144419672198) (lf 2080894) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 1071957875780075532) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 1153019372282200102) (lf 6510288969) (lf 6510288969)) (lf 3326245)) (node (node (lf 94569275629700) (lf 140752454975524) (lf 94569275629700) (lf 94569275629700)) (node (lf 12685107373) (lf 8560226076996030562318) (lf 12685107373) (lf 12685107373)) (node (lf 7047274535) (lf 7010609521500759752752) (lf 7047274535) (lf 7047274535)) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 6862945487022662680606) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 8781397851398063046664) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 12349472816) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913457) (lf 8781695128555888640080) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361898505) (lf 9372026947921477763116) (lf 44531361898505) (lf 44531361898505)) (node (lf 62126769446957) (lf 103363488743436) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510223377) (lf 828759099465662500) (lf 6510223377) (lf 6510223377)) (lf 141304358985967)) (node (node (lf 972861642219094152) (lf 14966423564) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651826838) (lf 1153049057351761932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 6567833617236861780010) (lf 1827027) (lf 1827027)) (lf 3408193)) (node (node (lf 126456052375686) (lf 140751649783858) (lf 126456052375686) (lf 126456052375686)) (node (lf 69823216705591) (lf 129752305074196) (lf 69823216705591) (lf 69823216705591)) (node (lf 1621357445551554600) (lf 8781587024572645507120) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 6198817656675055681552)))) (node (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 140753327874156) (lf 101716168335497) (lf 101716168335497)) (node (lf 9371810785588751548574) (lf 936849887495585812) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15906726091) (lf 140750240546878) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 9371810767442782191646) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 1062950676256882696) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443753096) (lf 15570763880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419347153)) (node (node (lf 936828446616682632) (lf 7600959383852160712768) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1080969475564830864) (lf 6936723446222775697420) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1080987069898621072) (lf 1153024869706203172) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 141303352131776)) (node (node (lf 12684796045) (lf 140752454844436) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550600218) (lf 7674584203072756809742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 8560136020396645777450) (lf 1843297) (lf 1843297)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 7600770210677578252312) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 90169080578056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197744817) (lf 107763145932836) (lf 141300197744817) (lf 141300197744817)) (node (lf 1080994218402152620) (lf 7674728343549600366652) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731940485) (lf 102265856147496) (lf 9731940485) (lf 9731940485)) (node (lf 4228259879) (lf 8707908112678497615880) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644899552838074382) (lf 17181474884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023543)) (node (node (lf 2080579607) (lf 1638472) (lf 2080579607) (lf 2080579607)) (node (lf 417813) (lf 7231916387398939181068) (lf 417813) (lf 417813)) (node (lf 1777815) (lf 6567806593440074252326) (lf 1777815) (lf 1777815)) (lf 3490073)) (node (node (lf 87421577519247) (lf 15839518828) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 846777894545358862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1153052357899960362) (lf 1990887) (lf 1990887)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416811) (lf 6493992579054663139336) (lf 59926672416811) (lf 59926672416811)) (node (lf 15302434948) (lf 96768432144426) (lf 15302434948) (lf 15302434948)) (node (lf 140203773485263) (lf 8560226103384309628990) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124955783) (lf 7600896322462261133356) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477613) (lf 6493920523659648335884) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 8560036937906308562980) (lf 6510223439) (lf 6510223439)) (lf 16846315707)) (node (node (lf 1261056275853262868) (lf 950349690455752712) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 135802505339063) (lf 7674692288364302270476) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272217) (lf 1062950678270148646) (lf 15101272217) (lf 15101272217)) (lf 3162411)) (node (node (lf 125355869642884) (lf 122607895969840) (lf 125355869642884) (lf 125355869642884)) (node (lf 35738356244535) (lf 1153049057485979662) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638257863) (lf 8707709976285125509168) (lf 15638257863) (lf 15638257863)) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723149) (lf 6936741458422261956616) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455614601) (lf 114361021104176) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722499121) (lf 8781713156148537688168) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398541) (lf 105565330604086) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695639569) (lf 127552744914956) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 8707655926492527198244) (lf 62128917192721) (lf 62128917192721)) (lf 141304358887615)) (node (node (lf 1269787) (lf 116010825908236) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 96766553096206) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728715) (lf 7674638261661448142890) (lf 1728715) (lf 1728715)) (lf 3522881)) (node (node (lf 57727112241189) (lf 129757338861676) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309023) (lf 828752501322055700) (lf 4228309023) (lf 4228309023)) (node (lf 132506789388489) (lf 8781713125362212110384) (lf 132506789388489) (lf 132506789388489)) (lf 7379454313390888255504)))) (node (node (node (node (lf 2483134469) (lf 9371846788543219826704) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 828739306377019400) (lf 128104984289445) (lf 128104984289445)) (node (lf 1581121) (lf 1153025968144105492) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 140750643200068) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403045515) (lf 113260301500446) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 7674692286165279014920) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656686538890) (lf 104466221613116) (lf 128656686538890) (lf 128656686538890)) (lf 141303419314353)) (node (node (lf 936845489248239752) (lf 113262583201856) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 102816619585683) (lf 6494019602851450667020) (lf 102816619585683) (lf 102816619585683)) (node (lf 974937) (lf 1153025969217847332) (lf 974937) (lf 974937)) (lf 3178761)) (node (node (lf 103364428988556) (lf 14966669354) (lf 103364428988556) (lf 103364428988556)) (node (lf 138001394393267) (lf 1153011674090078222) (lf 138001394393267) (lf 138001394393267)) (node (lf 193520556818512) (lf 8707718980185845383210) (lf 193520556818512) (lf 193520556818512)) (lf 3408225))) (node (node (node (lf 1105927) (lf 7084306412609045069848) (lf 1105927) (lf 1105927)) (node (lf 10994736881380184383498) (lf 97865662087176) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 141300197695665) (lf 130852890460196) (lf 141300197695665) (lf 141300197695665)) (node (lf 131957302001836) (lf 8560226102284798001212) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 774698310208405636) (lf 8265006128515753967656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228210727) (lf 1153052355618258952) (lf 4228210727) (lf 4228210727)) (node (lf 131405666967751) (lf 17181573200) (lf 131405666967751) (lf 131405666967751)) (lf 16577880247)) (node (node (lf 10671562903) (lf 123159127523406) (lf 10671562903) (lf 10671562903)) (node (lf 303125) (lf 828760197366693900) (lf 303125) (lf 303125)) (node (lf 1827015) (lf 828759099599880230) (lf 1827015) (lf 1827015)) (lf 3440927)) (node (node (lf 999903581552459918) (lf 116010826104868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094124077) (lf 7231970431693979353102) (lf 4094124077) (lf 4094124077)) (node (lf 15638241477) (lf 8781451916583824146480) (lf 15638241477) (lf 15638241477)) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 9371873814539030609944) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124898317) (lf 8560027915313891016712) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512007) (lf 104465013653546) (lf 13490512007) (lf 13490512007)) (node (lf 1144046262788374734) (lf 1153052359242137662) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927828394321764490) (lf 105564659515436) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7583703081) (lf 8707529812508821061644) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434569) (lf 828755800930730020) (lf 62127843434569) (lf 62127843434569)) (lf 208915397443644)) (node (node (lf 84122774184073) (lf 122607895642120) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 1153024868095590412) (lf 105015642841239) (lf 105015642841239)) (node (lf 614427) (lf 8781496947082539794470) (lf 614427) (lf 614427)) (lf 3408183)) (node (node (lf 100616656707719) (lf 1062965522348212272) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592311) (lf 93468420816916) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 8707718983484380266544) (lf 16577781927) (lf 16577781927)) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 94568603549726) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292621) (lf 8707628889501600137224) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 17181311024) (lf 114912455598217) (lf 114912455598217)) (lf 141303419363565)) (node (node (lf 10035389090457605750792) (lf 123157516910646) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132503030833321) (lf 6272631652368769122316) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858284177) (lf 6936777502612443775012) (lf 114912858284177) (lf 114912858284177)) (lf 9445881521099733975230)) (node (node (lf 1302683) (lf 950367282910494732) (lf 1302683) (lf 1302683)) (node (lf 105565532897432) (lf 107761669537806) (lf 105565532897432) (lf 105565532897432)) (node (lf 1663131) (lf 828760199379959850) (lf 1663131) (lf 1663131)) (lf 3227973)) (node (node (lf 26940786647049) (lf 140751649865788) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405495) (lf 7674593213570546450452) (lf 106115691405495) (lf 106115691405495)) (node (lf 1080992019110461640) (lf 1062950679075455026) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 92368640737296))))) (node (node (node (node (node (lf 1204357) (lf 9371720687753653223440) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 140751649931332) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117023) (lf 8707655917696434176020) (lf 140200686117023) (lf 140200686117023)) (node (lf 1080992018976014504) (lf 1153051258925187122) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7379454313395251101828) (lf 7084387480700872769566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460059277) (lf 8560081958509419560968) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035209) (lf 127555295051826) (lf 128107132035209) (lf 128107132035209)) (lf 132507192074417)) (node (node (lf 114908697059465) (lf 9371810782835944980538) (lf 114908697059465) (lf 114908697059465)) (node (lf 132504104607913) (lf 7674584201973245181964) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085524113) (lf 1071957877390688292) (lf 123709085524113) (lf 123709085524113)) (lf 141304358904001)) (node (node (lf 10671579275) (lf 950362884998135822) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399027) (lf 17181032462) (lf 34638710399027) (lf 34638710399027)) (node (lf 778319) (lf 882806693443436586) (lf 778319) (lf 778319)) (lf 3539277))) (node (node (node (lf 9463472261) (lf 8855446040869469945872) (lf 9463472261) (lf 9463472261)) (node (lf 128105521225897) (lf 78074452492296) (lf 128105521225897) (lf 128105521225897)) (node (lf 175926223028272) (lf 91270471270436) (lf 175926223028272) (lf 175926223028272)) (node (lf 925805) (lf 1071984267011932264) (lf 925805) (lf 925805))) (node (node (lf 7453250302387237781643) (lf 123155906297886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 7231979435594699227144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495254455284219916) (lf 130854501072956) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 8892402629997261095088)) (node (node (lf 12013756563) (lf 1572928) (lf 12013756563) (lf 12013756563)) (node (lf 133053122240658) (lf 7674611223571009454092) (lf 133053122240658) (lf 133053122240658)) (node (lf 974919) (lf 8781587017975575740452) (lf 974919) (lf 974919)) (lf 3293453)) (node (node (lf 120958896734348) (lf 1728696) (lf 120958896734348) (lf 120958896734348)) (node (lf 138001528610987) (lf 7674611224670521081870) (lf 138001528610987) (lf 138001528610987)) (node (lf 1153045214564942032) (lf 8707800044979138199594) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 100065759117336) (lf 10134560903) (lf 10134560903)) (node (lf 128654404575370) (lf 114358336749576) (lf 128654404575370) (lf 128654404575370)) (node (lf 1153027620096901296) (lf 12349390886) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8523735119) (lf 8781695117560772362300) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301854223) (lf 9371846801737359360040) (lf 5301854223) (lf 5301854223)) (node (lf 7449436175) (lf 6936615359831718608908) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125297862) (lf 17181802604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056315)) (node (node (lf 10671546503) (lf 139651802185806) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544503480342) (lf 936849886958714892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023575) (lf 8560090982201348735014) (lf 2023575) (lf 2023575)) (lf 3195173)) (node (node (lf 1315075283132653572) (lf 1062972118612672548) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 499757) (lf 1153024868229808142) (lf 499757) (lf 499757)) (node (lf 1062977070777794724) (lf 1044936280431722544) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 9372026936926361485336) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 828753600028393480) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 130853293113386) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856946257) (lf 1153051260133146692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 26939175854093) (lf 131952938975276) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 96766418878476) (lf 26941055115281) (lf 26941055115281)) (node (lf 7583965257) (lf 8707628904894762926116) (lf 7583965257) (lf 7583965257)) (lf 14093884494345342271550)) (node (node (lf 119309428007061) (lf 140752454746120) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 1153035863212032012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 1153049059096592422) (lf 1810635) (lf 1810635)) (lf 3440955)) (node (node (lf 126456052383911) (lf 122607895986226) (lf 126456052383911) (lf 126456052383911)) (node (lf 69823350956063) (lf 104463537258516) (lf 69823350956063) (lf 69823350956063)) (node (lf 1621357445551800360) (lf 1153029268558086192) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 8264825971336519286800)))) (node (node (node (node (lf 80273610948740) (lf 7379562399781945344016) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716705222823) (lf 140753059340392) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551833759) (lf 846777894948012052) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449960491) (lf 1044938479991849020) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 7600923336363444011038) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 855785093397463048) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 12752191550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141303419347177)) (node (node (lf 114910844559501) (lf 123157785346106) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080969475564863656) (lf 1153011673955860492) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1008921229322158224) (lf 8560136017098110894116) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 141304291786944)) (node (node (lf 10403094669) (lf 122607895740436) (lf 10403094669) (lf 10403094669)) (node (lf 94902964506261946789871642) (lf 828752500919402510) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 7010609518202224869418) (lf 1827023) (lf 1827023)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 6198817661073102192664) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 828740405888663560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744829) (lf 12349374500) (lf 141300197744829) (lf 141300197744829)) (node (lf 132507057873069) (lf 7231979464182001549372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731940491) (lf 6863008542915004121128) (lf 9731940491) (lf 9731940491)) (node (lf 4228259883) (lf 8560226073697495678984) (lf 4228259883) (lf 4228259883)) (node (lf 100948774286038799349235726) (lf 17181425726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243)) (node (node (lf 10268876933) (lf 8265069196502723313736) (lf 10268876933) (lf 10268876933)) (node (lf 499763) (lf 1153014972490792972) (lf 499763) (lf 499763)) (node (lf 1827033) (lf 8781713118765142343716) (lf 1827033) (lf 1827033)) (lf 3522833)) (node (node (lf 10551960982613777399822) (lf 14161576004) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150620029082) (lf 6936768483318561112078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1153049059365027882) (lf 1925349) (lf 1925349)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 8265006119719660945432) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 17180983304) (lf 26941055131685) (lf 26941055131685)) (node (lf 13423386756) (lf 129753513033766) (lf 13423386756) (lf 13423386756)) (node (lf 140203907735783) (lf 1153052359107919932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113809185431687) (lf 131952670539816) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600015) (lf 8781289767206029213708) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092016033906830) (lf 828753601907441700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114816755)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 140749837533196) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 882806693175001126) (lf 6510288921) (lf 6510288921)) (lf 3162407)) (node (node (lf 125355869667493) (lf 122607895887910) (lf 125355869667493) (lf 125355869667493)) (node (lf 12953559213) (lf 8781587005880947834894) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 7231970450385677025328) (lf 7449927719) (lf 7449927719)) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 7600815249972386922526) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538124849165) (lf 1153012773199069192) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614661) (lf 103365904662576) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856716849) (lf 1153049061915164752) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398543) (lf 139649520484396) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695672337) (lf 104463000387596) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583965201) (lf 6936768495413189017636) (lf 7583965201) (lf 7583965201)) (lf 141304358985919)) (node (node (lf 972878684850667668) (lf 950350790235832332) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653868811560468630) (lf 1153051256375050252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 828759099868315690) (lf 1827019) (lf 1827019)) (lf 3440961)) (node (node (lf 1384489) (lf 140752455090226) (lf 1384489) (lf 1384489)) (node (lf 4228341791) (lf 17181081620) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404873) (lf 8707908134668730171440) (lf 132506789404873) (lf 132506789404873)) (lf 6346391609265000529936)))) (node (node (node (node (lf 2483101701) (lf 8265042144118633463824) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 76974940848136) (lf 128105521160359) (lf 128105521160359)) (node (lf 1144019871287689374) (lf 1062950677062189076) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15906726059) (lf 1044942878038360132) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 109961766567966) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577741) (lf 1071957875511640072) (lf 130304007577741) (lf 130304007577741)) (node (lf 647243) (lf 15839199340) (lf 647243) (lf 647243)) (lf 141303419347121)) (node (node (lf 7674638247921714299016) (lf 109964048269376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 7231871351402665394188) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 7674701308757696561188) (lf 1990867) (lf 1990867)) (lf 3293443)) (node (node (lf 14832279693) (lf 14161313828) (lf 14832279693) (lf 14832279693)) (node (lf 105016045559987) (lf 8560027918612425900046) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457315920) (lf 8707709972986590625834) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 86871619387416) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 91268592222216) (lf 1400875) (lf 1400875)) (node (lf 106115557171377) (lf 114360215797796) (lf 106115557171377) (lf 106115557171377)) (node (lf 1080994218402152620) (lf 8560172059089269456956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743109) (lf 9371783751342576058408) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288653839) (lf 8781695088973470040072) (lf 3288653839) (lf 3288653839)) (node (lf 114912858300615) (lf 127557308317776) (lf 114912858300615) (lf 114912858300615)) (lf 8523800679)) (node (node (lf 3691192343) (lf 8855446071655795523656) (lf 3691192343) (lf 3691192343)) (node (lf 4093943829) (lf 8560081960708442816524) (lf 4093943829) (lf 4093943829)) (node (lf 1728711) (lf 6936741474914936373286) (lf 1728711) (lf 1728711)) (lf 3522841)) (node (node (lf 105014032031887) (lf 2097363) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 936849887092932622) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 828760199782613040) (lf 1990891) (lf 1990891)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 109961363914776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 828752500516749320) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302198343) (lf 97867943788586) (lf 5302198343) (lf 5302198343)) (node (lf 140203773452495) (lf 8707800055974254477374) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 711647915559436422) (lf 8855274919476792344620) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7583703085) (lf 828743704692031500) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 8781397866791225835556) (lf 7583965263) (lf 7583965263)) (lf 16846250171)) (node (node (lf 10330573011789929414664) (lf 1004392885984198664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 8560136003903971360780) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 140749837746214) (lf 14564270233) (lf 14564270233)) (lf 3391789)) (node (node (lf 3691323431) (lf 1004406082808283184) (lf 3691323431) (lf 3691323431)) (node (lf 4362592315) (lf 1153051256509267982) (lf 4362592315) (lf 4362592315)) (node (lf 15638257831) (lf 8781496952580097933360) (lf 15638257831) (lf 15638257831)) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 9371702681051725103134) (lf 92919001325701) (lf 92919001325701)) (node (lf 90671650296583557193433100) (lf 7231889363602151653384) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 127555160834096) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454063665) (lf 1153051262549065832) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398537) (lf 109963377180726) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446929) (lf 129751768203276) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 8781442902787499622436) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140204578824383)) (node (node (lf 2080595987) (lf 122607895674892) (lf 2080595987) (lf 2080595987)) (node (lf 106115288604825) (lf 97866064740366) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 8560081977201117233194) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 26940786663433) (lf 17181597880) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341879) (lf 6936714443421567451156) (lf 8523341879) (lf 8523341879)) (node (lf 132506789388457) (lf 1153051258790969392) (lf 132506789388457) (lf 132506789388457)) (lf 7600815242275805528080)))) (node (node (node (node (lf 4630618117) (lf 8265069165716397735952) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 6936606350433440595976) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356260913) (lf 1153029266679037972) (lf 35738356260913) (lf 35738356260913)) (node (lf 16846250155) (lf 1044949475108126800) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 123155906297886) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 8560136001704948105224) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315529797) (lf 107764756545596) (lf 7315529797) (lf 7315529797)) (lf 132506789224625)) (node (node (lf 10134659219) (lf 8265069192104676802624) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 6567806579146423091212) (lf 133603213631667) (lf 133603213631667)) (node (lf 729111) (lf 7674728330355460833316) (lf 729111) (lf 729111)) (lf 3227913)) (node (node (lf 120956615032972) (lf 14161412144) (lf 120956615032972) (lf 120956615032972)) (node (lf 103916399583387) (lf 6936723447322287325198) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345441489) (lf 1153025969620500522) (lf 141302345441489) (lf 141302345441489)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 92369177608216) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 12349145096) (lf 102815948431499) (lf 102815948431499)) (node (lf 869299194305118384) (lf 17181212708) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1957999) (lf 8707800054874742849596) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 8855301938875533361192) (lf 1171471) (lf 1171471)) (node (lf 2886000655) (lf 78074720927756) (lf 2886000655) (lf 2886000655)) (node (lf 114912858267791) (lf 129757942218856) (lf 114912858267791) (lf 114912858267791)) (lf 17114783975)) (node (node (lf 10268893319) (lf 1687630) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 1153019370537369612) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 6936768496512700645414) (lf 2023647) (lf 2023647)) (lf 3473695)) (node (node (lf 999903581552427150) (lf 122607895871524) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 499771) (lf 7674692289463813898254) (lf 499771) (lf 499771)) (node (lf 15638241445) (lf 1153019372953288752) (lf 15638241445) (lf 15638241445)) (lf 3408241))) (node (node (node (lf 40134926016521) (lf 1245208) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723179) (lf 8707601867903835865096) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503843527) (lf 107763548586026) (lf 15503843527) (lf 15503843527)) (node (lf 1144046262788341966) (lf 8707800059272789360708) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 927828394321764486) (lf 109962706092076) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477585) (lf 1153002877862707212) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 6936741473815424745508) (lf 44535523123217) (lf 44535523123217)) (lf 2089087)) (node (node (lf 101715094462613) (lf 1044951121154342920) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968418983) (lf 1153025967607234572) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007643) (lf 1153024869840420902) (lf 1007643) (lf 1007643)) (lf 3424567)) (node (node (lf 127005875314855) (lf 1062972119417978928) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356211743) (lf 96766955749396) (lf 35738356211743) (lf 35738356211743)) (node (lf 15503777959) (lf 8781505959779352690736) (lf 15503777959) (lf 15503777959)) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 9371720695450234617886) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577771) (lf 828759097586614280) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 12349489202) (lf 119310502109321) (lf 119310502109321)) (lf 132507192107217)) (node (node (lf 79724190736521) (lf 131953610063926) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 6493992581253686394892) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353743) (lf 846777896021753892) (lf 132506252353743) (lf 132506252353743)) (lf 9445881521099197104318)) (node (node (lf 1269907) (lf 950373879980359692) (lf 1269907) (lf 1269907)) (node (lf 101717040758936) (lf 114358739402766) (lf 101717040758936) (lf 101717040758936)) (node (lf 2056347) (lf 7010564482205951082538) (lf 2056347) (lf 2056347)) (lf 3293509)) (node (node (lf 57727649128485) (lf 140752455172156) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691405471) (lf 8707610881700160389140) (lf 106115691405471) (lf 106115691405471)) (node (lf 1080992019110461608) (lf 140749837844530) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 9371702673355143708688))))))
set_option maxRecDepth 524288 in
private def p28050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ec75047598fbe1f0c3ac4f4f8b163d3a7a6c3d9026a108c7a68f569f2b162c16f80c11f2a10927f4cf590ed93a462c48e909ed316247b44fe78b2605240c481c09eef16143648f7686cf0efc654436586ca151c1b34e919d2206b27f2c5690ad60eba7b6c5931ed93d062058f409fc73d342134fe1898203727efcf4b08493e0e2b585631f053f7603e8eac9fb716343858fc89fb33abc0cf4fd780e6019c0074fd58b2605f40dc8ebf0192041c7b0816c8ebb0e4c3ae87658fa61d927e9c02701791d6e3ec875a9f0f160c0be8593027a15547438ebd0b4a10bc21981a31f0e06827cbc6bb0d7e16e239cc3df0e723e5a7e8c55f1edd3d962c685050aa6168239cc73907763d927e7c32d185d1dd63bb87749f9b1f7c3c7c7c30f1d3f2e02e81589f63162c1fc8fb09eef1b8c7bb859a9f93142c2d34fc78b2610347444f898b120fec7c44fc587fa0f2c21f440382fa100a7e1c5170b013f0604b800e9f7f00a40338eaf1ec202bc0d14fbd80ba28ea7ddc50309993ee63648f6e9f6f01740a94f8b8b263e2a7d8c6c91f623a127c5c3ff1d111e8e3b587730fb21e9439c87a31f1606b27b5cf6b026a1e9c0d687438eee1d0a7dac3450ebf1f243af4fb38f3e1cce3e487329eab108c366817b0ed61f647aa4fb19d1e3dba7a7cf4f03591f463e987d10db93d9e3b987a50f46166a1f0c3e11ece3dca7a5cf4b0fad3ebe3b584209f5b194c2634fab8b22101c37e857f03751cc609b83eb0e613ea62c884071d0d3e167c287388e63153c2c2817b0e6206b27d3c4c10cb53e9636886cf0b713de628b86cf0d651d063a08f7908493e8e1638dd69f431644369840d0e053e7e06884c89f3b1b6c63c4f9b98f63e6662a82c118853e5e09c8f569f2b1dcc7a881ae9f271e943d14f918c2219ec79a4f8f82460c8a398c73102a9023609a8f568117022c001808c9f1b1b4c1e84f8b8a3e166a327c64b0c9e16e27c4c6430dc93e1e0b88095008a3d827c0c5891f013e163ec879a9eab16247aa44038b26100c7c1c14903753e062cd879b0fb23d5639c87d71ea93afe0a38ebe9eff061c06481b89efb160c0d04f7b88461e8c7bcc7a50ee53dde3cd8f758fb21f5a7b9c5890d720f843714f718312164c74483af028605241934f6f8b121ae41fc86e29edb10240a48e889ed7153c2cd4f698dc63d9e3eb8f658fb21dac2114f6382f61b2c2c5813906320fac1c987650fa61cec0d64f61825e04b40074f5f82923a1a7aec58d0b0616927adc45909253d663e987d09eaf162c1ec817b03593d560d6852b0dc53d4e09e816e9d533aa43e84f518f4a1d027a7c4231e9b1ce47a5c7d90ed53d260a086c106d13d1e01281c69e8b126c74f474f81323b5a38ec0650e9e1f2c38e45dd8bbe17742a44f438c3a19627a0c6d31e7f1b0437e4f3d86f60d6479dc5490bbe3c8a093c5b7024e0ca279cc04903d11cd63d287349e6f16ec2ff4f358b7618da799c61701320a2c1244f318bae3c2a797c0a30b013cb630b82449e57175c1098efa9e5301342a44f278ba21962792c35b03cd3c8e02a81e89e43027c1234f1f8d620c9a3bfc7990efd3c7607180ac9e373be43a24f198b620c9a78bc27d1e2b02641214f1388ba003a788c00b064d1ece3e387b29e1f184431a4f0d831a062c0074f0b809e07b2784c5bf03a93c1e02782470b6607b2782c5cb1e0719b42f347378c3e160238dc1590e361cda780c5bf03a53bfe2e181d29dfb00c414c81cc9df7013c0f44ef98f961d3a77bc0390b8a074a262c051098a17642314ef58c2618542c04ef383321602778c00d047e0ca2777c2071dde0744771c5ad0b5e3b8a777c003000a07a4776c5b3048d3bae30b82469dd300140ea4ee783060eba229c0390b8a114a772c5bf039d1d563e587549dc707a400482469dc314d41b64edf9d5e0692393c7990e4d1df639287c70ef93b7610c81cc9db700e42e281d08e931f1c3a44ed98c4202941244ed78c3a091a76ac39706460c9400385b103a918f614f86398c7216bc31e4ed38e56037e3ec873881bb037400480de9da305fc0c183289d9f08cc11585bf0bf93b36297852d03023b2e05285809d9314bc296809d01421602763c09f1d8b185c1254ec3860602e408c4ec18b1a154c28385a29d7f033475e46078d36181630385ad0c0929760fc81f114b93af60be81b89d43163c7504ebb8c3a196a4bcc97912f6152275cc61f048d3ade75b86770cea389275bcdc70ce2372275ac3b31d671b5c36a85b8892b061c007448f892a14c42474eb18b8a075241ac0c11069186630d86190b0120d606288349d5f05fc0c0800e9d5b155c0b84eab830e029a754c7d30f393a9e24d84ce9d4b30d410c8c728f232b8410c8ae68dd716442a486eb0b011c6638c87909d47154c27c84591d3e3a8c24984990ba217ec32c45258a5614943714ea38b1a13e4750c45909993a7e22c858d09f2132274ec6d30dfd3a6e1bb88749d331b4c74bc6b10651197e30e824a8cbb197c2d9865c9d2b0564398c7390fb21cc2749c6c1082d3a463718e8f8e821e943f04e8d8486091c0c1861f02e718842c0416b82e614d40b543ad873e028c12443ab875a15fc1d54e8b8772108a744c18903753a1e0be81ba9d0b04e40d64e838b0a13d42cbc54f0b2d025e04b809b0b013a062d78e7f806a075273ec123064d) (ReplayFast.packedGroup 6 0x43be27f85a6a1cf0ccc6184fb585163baa35ac37706e2439c871894d06ee217c364837111f604dc35c90ef049a1ad418b83f71f6a162235ac8fb026e0f2c0c190f10d6943be47483c70d9243bc87bc62d0db943be09b90ef0fa91ad61d983af07a6162435a86b90d66234c87ac2410b7143ce0178130a1e31f743998154a1df1cd40aa50ed8aa61692875c5a5085614d40dd50e988d632d2871c90d21c6217a873cfa51d6643961bb885f06e22434871c8fb129a3ff67fe83ed026e0c6435c8fb59f6a1f72870cabf144e03c45ba50df87be43763db8422a1b702041ba81411d5943660c190b0a1af14c42d050c7a18e122a3ebc7d70f35435602d8150a1a7175c0f650d19eb21cea867c0050109433604f800e9e0f027c78350cba0a612ca864c099048d431e0168454a18b1e9c39780fca1770fec85d50c38a62131a860c2e3217f030407e505187e2414285ec3f5217703040d850b99f4a1bea85bc621014a091a85ac3ef035d3a163b0875f1ea21f747424f8182f60fcc3668f80a167170c2fcc03103a917ce2f985f90b7142c636983aea0f3030c83c84b081f3030c07c50af818606aa836c17b20d942b60e8800303d11e060fe8dca8b2f04d42cb46578f021d3232ac6570caa16e2855c4630a913a4609c8e908f0b1e143f050a980a2118a853c13f010d42963698702a14705040b850a188b2131a84fc06d027e05b284ec55b094d426e03e816aa13314cc2a3816ca12f171c84ac033089d424e2a3816ea123030c0d7508f88ae1f4a846c0cf001d422e03d816aa11304f47bf8ebf1ec1421e18f86b2a10b1ae480c50838bf61424184848f046a00dc840c5c508a941fe09e8ebca0fb151c0b8502787d605ec813507b827e407a83cc55d035541de36486410dc2149c2594fd5827a3f5283ac049045941ce20781baa0e300cc825506f8ba2196a836c3f3201141ae0198450a0d31ac473e5067826a030c0a985878e66161a832c0950179418e2c181a2a0c3151c0dd505f806e067a82ec1df0d86178282dc6c1081e1c0a748c17b1d2141660228084a0af103482ac6d30df9414e3c7873ea0a3190c372504f8ab61b82826c55f0b11412e04b80bc9fa3037c7ba8e859fa23a12824c4990c9a131a823c0c107f606c47478588a08b06240e05043805202123c6c09f1dad161e39e878d0b0d40ce1fc90331edd410601380bd00120212261c6190986127281fc459099140f609b8158a077115c25750398bce1e5e3cb87b0a06f00b422750358b063b020a2c14b028940ce3f090319ea206c2816cebf020602bc05a902ca05f12cc7e686e48f8b1c643e24fd98b063f62816cebd2057050c00750198d921622807c1b90312104a7ddc6270cf13d9e29a8ebc9d63160c2d14e918d9a0fac7484a6d8aba12ba3d5c1430251000600087aa94bb16f422847d980723ac23e9c49709591f3601b84508f97190c1fb86e68f93190425647c78d923e223e1c14b0f73012c2a44145828a003a2c3c58720311ede2c28f668f4716143d143478d720d1a3d6c33b201d0b9627d8a6c82b70b940ad47998b1e3eea371c1f714b906be2c581ae895f161c257459d8b0a16722c4c5890dc506ce2c581b28357162c0d541b18b1606c2372c5890dc91b862c486e08dd3162437444b58b0e12d2259c587096512b62c384ac8963161c258471f8f8e1c7a3cbc7cd0f2d1dee3e6877a8e8f1f343a3472d8f861cb23a9c7c90ea515863e985608f071f4c3c147578fa61d5a3b1c7d90ec51da63b487b68f2b1da43ca47818ed21e02390c7990e4116ae3e585aa8f531f2c3dc45ab8f5216aa3d5c7ad0b551e5e3d585aa8ac31e5c2b050298b9a076a813c139035b162c0d645998b0a1662812c00d0651408e0be813d03751b9e2c486e6a003155c8004ebf8b263afa75ec5931d793a762c88e9c9d4f163c75346b38a2e1aca094c5190251169e2c685a68b4b16342d245a38b1a168a2d0c58d0b4113262c784c88b5316342d444cb8b1e132a263c58f098d13362c784cc899f163c26747038b221c0a37dc5910df51bfe2c886fe837f164c0df41b98b2606e2744c5931d1106ee2c981ba837b164c0de46fd8b221bf2380c5910e013f9e2048fe69ef31aec7bc4eef84f23bba810c0b5015e407e0078f61027605b27e4c5830b1a3f2280ec5830b1a154c28285a28383164c0e04e878b263a1a80dc45b0a9140660d5855d095d405e0148089202b002c09845978a9e16140ac8fb30b2d1c6e38d87a69ebf16442078f5ea02716d42ff5011815e003a807c33d19fd1d963b2873a9eff164c7bf47a58faa1e163d28784a01b16fc30040cd81920334007500b827a3f1a2cdc5850b3540262c581350359401e0958150a00b1ccc0ac50038a3a3da2800c13d00fa05b23ebc7d90b121f5c3714fff8e6605427fec6cd0b120fb435c86e29f033e0428f851d1d213fee28c85489f3f164c22c84fd1f3d3cfe16d81d718851c5e2c9840f1e7d000600087990e2d3dae2c58f6a9ff304d40aa4ff783e231b27fac07d0a12046a742c58b07f23a127a0c5911e813fce0b58fad82da05041bd4a6d88b23eb23bbc54502d91cbe3bb872e94c32adc53081f514d91e263ec878882b70bcc178880282a3056c28f8150868f0fdc1a34ff19eea1ef27f7c1551fdb1ccc3b747c18f861f027f5c76b084d0d1e0eb83469eaf)) (q (ReplayFast.packedGroup 6 0x176c0f451c58b22164c8e1c3e507c60f5c44651c18082076a8dfc0e301b946f602280e0a37719b48dcc5cb0bd146de3319192a36b025406c51b38d1219728d8c09f0cbd46be2ed8efaa35b027c02780e093e327c44ea81ff137d46ae2aa85a486870e5c1ad832486830d0c2958340a35307fc1008a7ea34f005c0e351a58b860a1431d51a38c2e09fc79051a18b9644b48cf4fa78c22176c33f8fa6a33f00740e3519d88fa114a8cdc0b90339466632386e4a32f115c26d84aea32b15540b743618a8e1bec37e85db06c207b2498c4d509ca24c28c9c6110c654646328845f098d3aae0698eaa81f3136407c454d8a9a136c2cc409d82420274007518f8a9a1662828c6cd20a1453e027914ea31b2ccc67782731ba9462e122824b01320aaa240c02d0b7a12042284e219c4237143398e1ea313185c2e182850c6d33066628c7b0ce633028aec30b0885299623285fc94a329940ff81f904062942532d15d040207d45325187a30e46246ec515da2ba29528c4ccf904de2cea8c3d1871a2a09945ae518784c609a45875185a30a3654687824f1ba546168c2825104c633928c2ccf304ae35da8c1d1831a1e2d5c1328dd2a307460c59b82631611460e137826919e54606329850f0d5945fe0eb88faa2fb00a4044517b95f609bc61f516ba2f645ac591825b160545ae130916aa2f72d6468882591b2d45e68bc825d04de339a8bccb2b04ae2c2a8bbc2611c7d45d6080810f099145ce6d782571a5945c633d8f3695b3170c0e840218042009400e8ad8a2df1cbc3d3516d95ca095c570516b84e6337a8b4c0310399459e0aa837ea2cb093c12a825319f637f40d38b3ca2c733e4587826d1a6145861c68c68a2bf1874122515d83f633328adc21b039945662e18e7e9817302c19e8cfaa2af170c0e746c58ba61b123f4c4ed09d61fa28aac037001d454e06a80d3001d45462d7865aa29f07b435f85db0e0545360c181a28f0b125c32084a70f0a1b828a5c3250d621abc37e51498ad215ac1d851478bba07b28a2c545028e13248a1c49b001d450630a849c8d53091c30e86170d5144fe0be81a2819b449c0665069876241a41d5513d8b7608ba066c0cd092b449c0df81bd028e125289dcf970e0144e60c0817f220f01d4034800e834f00c4883419d833a15ac0d35137812a036a89ac7d9045d44ce2a7859aa25b17a4894c7690e99446e0c481bc97cf14d42a28490819f118406784c88ec301fc88d415586e2055447d876117ce24341df831922520f4c2159104a253449c1918c810872322a5f3c17d079643947c583ff225206742b48147075e06f41d88327013e16c42db800f017623a431d83c70c5a32923b0c37106ee05543b0910911f644b44518f63121a0f2c1fa8be708022534898c6b91eed2f9e5f3833b19393d8e1df8f62a02302d4808512f865e0d12896c761129144ae284811c8f5706143d5512982863e2a893c1431d0d44960be81a0a24709941398c06a24317a488fc06521f31c843da50618982144a258c497096140ae0a3902a8f93139c24b84570f913eae38490610b4a14cc29a8faaa1d7154c2838492a0c315ac2b4840720c2101c37e50e3892e158281ec6270d961b72813c5530a0a16a2804c17f093a16023b0d11f02aa43ac2c190e506ee0dc4486885f1146438c87685a5126a152c3b08825204e017439e873320791d861bb81550b0643ac88f90e5121a1d844a6837121c6169429990ed126a169c26888a307d60c6488685951fb6140487c893f08ae402421583cf0dfa18e43678627064a3802804d0e5121a05ec0d0857f0df618fc06390ca8ec3228c1f5817b0632217c88686b9068a1d847a89008a1c71c2487150cba19606ca88fc37111f543ae2c1817d034210e487550e583060f2c0d0506781720aaa6bfc45720cd1d9e070850101ad1cc636887028d6b090c88a415586e223ec35a890d06321b2c8728377025635fc88683bf10be228c0bd83eb0e620e4c4a487670e121ccc2c1885f0b4a152c0aa4d7fa1ca0ddc35a840702fa3ea40de8143026200bc01a8d7f05f20f3c88ec2a11d8e0aaa6bfc8e906ee4394203911306e21ad47c7824307d208e46bf50e58d6a439288dc5fb0a12123a88ad115223a446c6b8826f16394476127826504c62c8a88dc25704b22cca88ad11519de2bfc12e8cdaa22b445457e826919bd4466127826704c6365a88bc25704b6375288ac25304a22c0a0a6c11f029940560019014a22700140068130a22300dc22a510f8d72211a833c05d20cd443609c8137107511ce24184730a91442e2ea85d30a91442642f854f129143c612b82631af51f5e3eb8598a1cf439c19790f0a20f170c14e81d4a2070cb461f5101824604c235ac37106ee440488183cb03061ad40d1802f0262048c88591072211442e47d894d07f2228a884d105065e320a883c3cb220d1ad62b486b50796060c1d7910787a610cc882832f19151ad62c183710d6a39f2881c3770796060c1ff81bb028604c401781a30ad2160c7b886b5a20616c42da910102561ad2882cc9d086632a235ac9490a9e1ad2881c37710bd44061bb83cb03060dc420086d321b20ec473e81230d5e16c42db81310dfa00140178035087a1c1c31982ab048d43fe3578e7ca1fb0ebc75c83aaa1f7001412350f992923f6c4a550f1867230b2873d0e71901) (ReplayFast.packedGroup 6 0x18c412582a4a5cb01840ac52e386060a9434a811ca5c307b422f85db099d4b7e2ee81eaa53f16b494f52dd89363d82798c22b1e6208d296dc4cf0d12132296cc09525af011406b52d586da0d9435e8328a25701f4895508181ba2dd201cc03921014b4e2279095006e0672968c67f0df54b3e02e8a4ea59b16bc2d985fe9d0b00d40e943459d0a0fe41a252cb890e1812964c17f06554b1e1978dcca58b16bc2d886d8a587048c19452c188c21522823c135208d4afe0f281e700a61772362c6c508e54af60c78580a5770bbc0558b38a57310c465752b7814a092a95aced90b014ace1318d30a563185c12452af879e18e2956c1a70349498e384840124c61692955c447087e10043864a5d88f62972954c1830da60ec2953c0c105c603ea952c4bb0b014a8e30b8632a54316ec2fe929f8b6618ca94ec03502614a6e3858301088d4a6636d8e7691db18b447652978a6614d41b452778a6a14cc93b836aa52b011404152939c4a34141008a94a5230a4431c525b845a496c11a528fa2924392946c27d21194a2e0198454a15f04d48575289852e18e2943c52f0b014a162d885b70c65420e03f9082a507170c0ea515d87961c1c200915ca11b026405e40cb81964232940c30b0e0e111293fc23f076149f66cd8d7b04c633aa93dc30b087d49e62028707088549de0ee800ea4eb100474e5075a0ea08d2939c3cf233533ce1e78cf2a4e31c1c7a0526f8c5e16e2770c5331dc141d683a8084a3034604352526d8e0e1004220526b88024152253c62d0156129a934d08920013ade0be8eb71d0d499e0688ebc9d6f06f404a8eb69f5b436c7d652658d921f5a931c53320a949862e09110a4bf132c26784590a2949762c886d31d960ec292dc04903d9496691190209033139440c5257818206ba1cac45d245d08e61de8239072949561b883051f89494e7fc8fb39f6644ca928c18301720f340d14f9582f60eec7ca47c589de191425887c5072112c632284b09fd33fa4212524f8006001406b4f5b8aa613e47ad4fe381820f8c7f181b0a49b056c17588aca497125c06181ab20a612ba179c2f305da22b2924c3b91e99491e1e082eb085149161f38f4f0abe3da23dfc7bd0f7e3dd43c1909d0b11490e2f885f71f4943ce0d090f3034549065e18b9904ae2eaa91fc1810166068a804c00d0a32402291ec0b1016e003a91dcf370b76271283dc53520f548e6110847b007548de1998b3ea46b387471684a5169d48ce2d785b30c0548c609d8128a12714cc849509b827e015a7d6c55700fa3eb484d4add8ad215fc0cf4ad595ba2b4c1338ad48eef14c43bb522f892612342de8454a45b01140138086a457155c0b6816f01020dea40fc4ef09d6135c40f52298c821b9c7e684b0a44f050403d922586ea05c2911c13f00de05b281fc4fd207d488636086bb064d487e2a984f90b4548760df81bd0a6a15ac2d1521b8a62168a90cc5010b4614c429a84c9242f15f40dc4eb7828e047c0074e219d6e3882261c567098540ce09c90329f2b0f8c7ca51f58c2e47d2498c4eb12611f2e35c87caa34b185c8d25117849e445a85ec13921793eee2c18fba9ee71b247b951718ba245c21b0c05306c13aae24d8eaaa2b700ac8ad5215813e090a839c14920e50b962c882e4a42709fc7964f8b827a3e2a908c373028246528a1c4cd099611848a1520f8d7e1aec7d2864f0dfd136e26d8457095948362c084c38142130a905c1890371481e17f9206a4130eec81e441f991e107c6365207879e419e05c82a69acb384419c8d0499e70bfc8334cd78d36047266ac07b0c0129861e58183080242c23c2c4d70f0929465288a6103f6080466b4ab79cd637a43348e6c94d7086c0e84a51956e35940f98d2a8dc7294467986e319aa07f4535520587e616240d6c52b0359480e0e1916b04e245e21d2c3a50b0148068ff8d8b04ce35ba8ffc24f04b637228fed18b054547de36091f6a1230fcc84851fb96622d2c12a8b209a8714240414cf394a22a1c67981f31a8547e610e91e6a3ef05042a451f584fe18da5f0cbe106662f628f9c0cb093613227ddc5010b4d0e462778fba871f0e442af838ea3e318a433c49df8b0646aa4e3c7e30dc927060018009017926ee4e089bb04c609c44ef49bb937609ac4e351ef806647b62e08454902320442748918a3d7238c32388eea15b175c10385bf215928561218245000a47a24ffca1513fe09c44e64fb5935a26d4138899893f702647da495b8092020a4abc95712b5275e2b985710b22164c8f183ae938327ec4eb826713812b660188ad8a3d316bc0e851e78b7e479601881d093eb012408a49d593aa09b44fa51e386a210628f0c5d703cd477e2eb835103cd47762df822300560742031c74b0e42018a8edc06523b31c843a549c58b6618da4b0c5910b1a1c424abc95712c207f44e2495783fe255a4edc68f1e6d256e4dd895b0402276a4e7c9d5139e07c44df51c5809207aa483c593238a241c1fd83f1110d241e2c88593112a0fbc48349578406255a8ebc5db03cd475602781e4a3a70fec48349f18052021a4aec9f1137e27540f781f103fa273c8e7895ca3a301240f251cf809247362eb81e8a3970394056486b90d621dc1fa88b290d70fec1fb886a90df163c2c980c5018221ba748c6b91d2147263a58727015908461088049238f))) (q (q (ReplayFast.packedGroup 6 0x44c93983cf025e4f5c80f451b8d9616140bd81b30e76037c3cd85990a36438c49f445b80fa155c0b6812f00fa0bfc2ab845b263247b4248845d01720f3c80f811327af027c9cb531980fa155c0b682ff017233cc903812d02264f5404f8f1288b7116c2df85bb19e5116e03e855702da44440e9931908b612442f7929f19e54c6603e82ff0aae05b488880b9079e04b498e8113272e17fc04f9318a3b347647a353d59dee074c2df8490a5d305ec97453d387924aaa8b7d3b522de03ea9ddd3bb185d396e77f82a70399358609e8fa8955737846b081f903ee07c472d8aab160a34721f5c13d1efe06e408d81851fad06ce0bd813907d606ca9e8c5cd08da19c42f453cf9862093c62d53cda23a00d477f81d3054e16bc8c6c09f04952c0e8c68b02a797017c9e4c4e9148d4f1e30f8248a6f305ac0b8812f0a76150409f9378a78b4e1c4f65317825e4c5a9e1c17d227e41940dc42d183ae0b429e0c4c70996118406b4bf99dae00240f44b0580563c0200dc01b01592b4e0ff919e804301241058088803f008400f8ad300462c1200fc01b003e2fe29dfcced1a0607e46674bf5866a2fd29dec17d037946369de918d04c609945ac518da77a2ce4137918ca77b09c4139826716652c0e9de8b0315fe09d48c64b0384d62c0a9deccf5161609a468853bb98da07fc64a53b98c3e09129dbc13d1d594ed6276859ca01f04f480793b4a4331b0438146e981a248642b3856b0992157e2a281b88a530dcc7ee44b5836206bc294852b0aba157c25a8fcd0dd14ed609e81bea7671b4c37d53ad86a24eb29d8c007000a0e6c14082490b6e0ca29d7c28525054eb610481e4a757013402885492753059c1be53a786460c9400585b503d94e9664d8c6d08763232607cc0f06722fd2745c3d51d15401e803819e9fb7160c7ed53a387860f9c21153a18c2e3c829cfc70908814dd60bd83d9035d147e0d8851f0b3129b606180df0f1229b41e987010c7e4dd29ced16706f912c626b84b0898715f426150878d7a421a916c0ff2459488e2ab9222a56f188495b514582864512902c17b1eea037c3669204a72b1b249ca44e1813e4ce2259c0c309c24e6c2ce83d30f361c0c06f87890c7e12ca9c9c3c308493f467e89392a73713842ce8a6d0f354e660609032835b037c7ba86e50dce157c0d643e18d920f0c1f05397854e3bfc15053959eea037c1fd852521752c0e1368b02a7271e6c2ce5391a17a3e167c2859ca71f048c94e538d8b7e39fa9c5c6c90db94e263fe805d11894e1e28c8517064d40c68cc87e1018e40c2929c54f24a529b63c480df018606c40d7852914d94e1609a81b0a70748cc35345238182148a9bec5f526f94ca60189328a703039455548f187de23c29bfc6d3030616441d88ecb0e9e14e4852537d8bde16e29bdc25d1af54de67578580922b138448a52d18d2a4b429bbc6530e294c960c181a4a0f3060c99244b3896641e23bdc77b0f6141e627090788cab19542675375a0f212ce29484b2a6e70fbc7b550b582f642d29b8c58f23223f0a8cbc789232d3f0e2dc8eb31f8542d606090b4a6df117c3cc536d8bde123a557caaf1a4607cc6b1536b8afa067a7e0c53b027e3f029b4cf790c9d41f6299907ca41f483c37e536784b6316a9b2cc3f03e2314a9b1c1dd00ad4d861398c78a6bf1dcc7c9918ea6bb27ec353535b8a6213229acc37d191d4d5e01a81cca6ab0e0c6475353949e30fc0f98c52a6a3044c08e84fd01c14d3e09c83df036112be089811d017e1344257534d8cde324a9a5c5690df94d262aa850b1d6119163888c9a89bb137422b80c70c894d1e7908118a5031014940534580f60c2408e50cb8afa068a322c3ef0c8a432a9a1c62523f609841368d6e9e53014479453418d3a1c5299fc6970c714cf620c8c8ea49b01ec17d8171046a08ac09f90d29d3f159c74f51e98062026414191e9048d23b616f80fc85e7189c476415b82b6493417987faa12305ec848533b80fe047299cc04f01ad4bde97b865309fe159c2b484c70a861bea847c4d3211d4cde10a836ea66b405482150bf85be42fa991cf4126461c52999c5810c3212728f8c63f05da47c2998c4bd0a91427631680ab213a43da997cc7d149e07f461f47198e321dca996c65326414c4e22b9312a4bb49742c0532b8eea0f0c214501b8d86406a989c0c3092e4c4a994c28321194c9e126904aa64b0f340d253238e221a24990c6c10816429298fc5c108994c76181912aa637116427e922ea6333c4c24850f7878a43da988c49701864c4298bc0b503394c562a984f90b411e1e3ba8786a62706c48299310a4bb1b4c92e83b10b17188424e456185ee10a2291c2df01f506ae06184970b1605ec1ec86cb035e06ac39d85230ac14c4626c84aea61f0f340d0530d9b8209f46c2530b8b064942984c55308b213e4246530785da0f042145305863a43ca981c31318f14c063828f40a18f13e422c8553218e3d6a97fc5c10b76122a97ec76f084d4bee39680fca5f302cc0a252f78e0a43ba0d5c58b0355148636086fa8357125c06184d9249606ac29085610e754bd61278d14a5e71c147e44ecb9d963a323e8c3c50c5a108c7a7876d0abe1f42978c6bf0e054bbe05c874e9fc70b7c7f150678606419a976c78909694bae26b80c709614ba626b80c70366414c25852e78b5e) (ReplayFast.packedGroup 6 0x12bc38c8420807700ec3e18b74813b2b74381403b8aaa267c9f0888113be1c1428884bf0e8a1c242c889271bb6407c2de85bf007604fc2a488a30de60f8c638403b8aaa277c38489270e0a22049f08511133e12fc8fb84bb0e8a160c01d812f013a3c4c375403b80763f6280fc0790aaa277c38489270e0a22049f08511133e12fc8fb84bb0e8a160c2c8844d0bfa442c09f8f1302d63f64110803a9e27057c9bc8ddf8dde1b4c2d54ddb91024f844ef87050a22130403c855518f61c24493894b133e12fc8fb84bb0e8a160c2c88c770cca31e431c929f1bb6170c14d8fa5033a068c9bc815f0306152437985aa9bb73c2c1174881a06a4f8427c874521021f0e30788248e8b277c38487050aaa160c9f0859102fa408c09e81b9033e41cc37986ef02e21d1481a84f9133e4eac2c080a101b51d1609e817d0372408c7ea899f22321442307cae701ca28ea2d5cc71098b0f8c1ee83d7110111ce2c886ed012e18642c043319bb6377c3328ddc80f3277c384807906f631b203cc9df0e12155403c8ff3025e0cc40e6812d08e64f5478980b31dfe3bdc5738c73094a31e2239c9df0e12155403c8ff3025e0cc40e6812d0e0a160c9f084c5247e003c2d580b90a22118423945ab839a48fc0e985af0346396c0c1824a898b277c384855500f23fcc097833103a616b49f08195032241cc262899f0b5647da262c07927c215542808113215211ca198c555066211ce4cf91f6866315544ef870900f23fcc382833108e606540c89073025e4f842d5850102260144262846326424a7c1e8901f013e0a922d5c82515ce28ec0728b75097e0372239cc6f067230aa198c55513be1c2403c8ff3025e1c142c193e1066216ac4cf86c1028216448fb901b08e611bc22e901f247e025c31c85c71f4916ae4cf81a323ee060422e901e8663155403c89df0e123fcc81a8195133e47dc22e93e108de0504360859108e6064483984f90b0620945738c7718e630ac51d820101ca2dd406c809f014231542c082590dda3d1c63d87450b96183c2d5407993be1c242aa858327c2502409587c3206a11d403c940b033e3df477e833123ee0cf44dc43319dfa04ac915837b0a7604ec198859106463a641e6904aa8171f0c03c806f1d5d0cc60958c0b06622fd28fbc59123ed241609f87b88f87502409585830f86067c0bf8183120a31b44a190a7866a31aa482c9df0e12502409587c30b06067c0c1817d120a31c23e1c02727c2043404394090256155485389df0e120dec4cf87c2a8132f7ca03c16318d950164cf86eaa8035004615540384c2336a4e2c5ad1389500662a825915cd241648283e307ae222a482c89307de24129ffd3fd1d7a10429fec141027a10427e0c13b1f81186630c84b909394fee040806d25ba14429fcc6a106254a96321864711c144660db92a4a22f3d049dc915f0df534466889119222e35c2688ccef1a22095466f4c0f80b6022c51f47ad8f5a303a9fbc21d1dc94fd60918e7d07fa0ca29f9c00f24ff3c3493f53ed8c9a42823bdc01508d611243bd85eaa383058c9f64f1b802e470478d81c6a7e3060c1d08eca923f086448f53ef851a456a9f6c029044a041494a4c5d98ba4afa9f5c39b06514fa6139919e89c7190427186c907221ef43e9c7891eea1f4c29386e091cf18b431388e6a7cf160c89f81a11d6f00bc75b51cd84264732813c70b204d4f967548598a6e705ec9b942398d9608e29f1c54f21b93a2e38b857f20e51ede3db8e8aa7c31554758504d8ed61edc3d18f750a3a41329efc13f00de3ab29eece4d1a2a096c6cd53dba226405406d53d99fd2482220fc41f19194f5e37a865ca7a7175c77d53b7991a0cec5f153978aaa16a279ec34b03cd33f65b98c33058630a21c6c38b193a0e1c1c68c5a98bb0d5c79e491f851a073a1c5c3870716317248cc91909be247a606c009000a021a5fbcc6f03e231225f9cbf3067230325f9cbf306760cd467e4bf397e60cbc5fb4c0d867a0ccc606531b81d22b9a8bcc009000a020a8b5d16b22f209d412f8afc8907120c30251d9803247640325319995232bc2168c7ca5d315fc0e04fcb8aa23f2a926c70b21dd3f367e6919887d7034428183eaa453011489b5223830a06e28b0cbe31f1e31fa374c5010dd1429e0b790a702d51f0e2c886c10f853fae1f3939505be3faa1a2c6b90689438e26b9228a00332bc8b08c8a885710ac1be494386920c8a47cc1f303fa35123bbcbef0662322a39dcaa508d638ea2c2c499099d146e005800d01b5116e33686731cf504ce03e855705fe04cc1bb845b1f160f2405c931d022616149a8800300a204fc98c851b23da12422c2c00527ad116e05c807d05fe04742838113263a04cc1bb837308b6155c2c2900124461ddc0b6813b119a1cec9ea800526a11cee39d81e50dc51cee23d851b00764334152458582660ddc0af82ff00fa044c1e7812f26323b1c9cb451ba53e3cda099c07d1d5a04ec09f8133247a155c2c2413380fa05ac75681410a8a04cc9db845b05fe155c841924d03924c6c9178507079e10fc9e983d3114e250c4a792e9121d116e05c845b00fa0bfc0aa816b21063ab49db8557023a13f40aa9227114604cc17f859527a604742688113017e0f3c21f83d312961cec485851b11f11cee974890c88b701f42ab845b027604fc91e858585fe)) (q (ReplayFast.packedGroup 6 0x4d9e2df85f8a6bf07bc10482211882318c2e6846b0ce617a2784c015049a407c61486251fda3e24018844908d63c24631530fa03e30a497e821f18b14bf612692f180560732975c24d22b54b76112830ca58f011c0b08082a03f096c139901ea4af040405e5227985e096c62c46558caa2bb4572825f15ed47de6148c3b04be30c286cd0d904e24d9a86ccc6504ae3292854c22502c60e0a80fcae50672407a853c19517b929ae0158a6aa13f4b0c768819ea09f413c614826f18b5413e12e82591861410e21b830ca05f086462c46558caa319412e8ca48cab09d41308c5a873b19548179081209e00ac1ce8253147203c4412439d8caa40bc840904f0056285c126839d22ae209417582ef01ee2bcc821892502aa2baa840d08115ca093c570508184ca094c614507784a6316a829caed04a22b92827c24d25060e72821c69515f540be32a8ae7015620924cec5b70c7519561ce899d205e410c32a8251279d410e0ca904317be093c5ec5043a0860cf4615504b88ca0212821c24d0c72093c4129043146a009c825504381ee410a825c24d049e209431c80bd012a2dcc0779043986e1a5461f502f933a31546148263203f316c0ca8e97867a2f724cec1a7073b09347f68f89203e26744da89b318ca09441278ca5187606540cd803117da412c05e800d073a0cd4644499d849a09ac13382551852267462d899b006206540cd80bd209600341ce902f18ad0e761ce8e96a05f0cd45ee501f849a3fb47c48c5518f226844cf825b04be30ac6378031033602f4825800d032a2f7c80f85f90b620ca4853501f832a2f7c1ce90a69fdb3fb4136826118a93fb6632825318f13e265738af704aa2b92747cebf202106b61f381ac8e7f1d0c3f1873f0f1e030c83b41af835e3a3c7c446578892195c7a34fd9833a2b7421c86fc9fab14740ac4fc1a0860214013819e9f5f40ac2a44f1387ce48141dd8fae9bbf0c1403d81129a3f191c81744a7892e129a557c2df0849136e35c84da8a9b4d7c21344db8a9a191c3cd87891eea413c26d4a7985fe10fa4f8cfed02a106be06083fb035d2786015816a93bb0f8c92b4945878632a249cc76d0c373d6487b449d8c361272494c73325f91d964ef803b0e1d08e63b28238917f05f41e583ff27cd21de83d817090db21b41f783f110ed21b643683fb116d22068a4914c88ef152423b817090574884935481383121b4c20683b08f871f0c66981fb155d1f0e0e18201155d1ef655e8e7908d639a23c5cda108d629e23a2c46b1a3d1c660f391d725e1195662a8c6f04ae30aa31ec5bb0c6512de9c38e7d0d621602173c0811d5906ce76c86171e5e092201dc9df0e0a252c173803b13be1c2425b8705030606cc1e186270c7a0f34189463d8b06068c9448ca485cf12dc2aa882513be1c144a5803b05a6160c9f0863d114604f475e80bf05ce1f1449f463d836624341dc89df0e0a252c01d82d30c330f649ec45ab8772243225dc517065112de4ef870527c2134401d81b30a02042483f894b0c4e0b4c451893f07864bac3c587930f123d643ba87bd2412108433c890d07be18fc99088fa895f05041b6817102de01244f84331827a06e2174c81505c624a2173c59102fa408c09e81b901a61bbc88c80d50a323d84007819f004e05b201dc03b0367277c384892680f302e4152403b807601e4170803b13be1c140adc2df105501e603c803b13be1c142aa858327c240d42808fd502b6489c03d82e70172494417088a9022602fc4888945127223fc0d9849708ae414c25742e785c223aa0adc2e105b2233a03cc2d5007501de0ad88dd00ee22fc17787f280ef0b9c1748812807700ec03b833100f2026c7b04079807601dc0c7859113be1c2403c85830e8a065449386ef0da6408c20f83750b56249a198c4bb007601dc0ca818f025a04bc2aa859113be1c244938705129601e42c193e1027e01b40b883750662186475e899f0b0212dc3698e9918d61314963461980a25012198c06d027e05c41ba80090b2215d42bd8619093a162c25b86150762408c38185430662040c06e433180ae085c2628330897700ec03b8195031e04b409785550b22277c384892700f2160c9f084bb027e01b4230817106ea267c2a484b72442408c86c85aa8977155401d93e10a02209403b819513be1c24493870500f2160c25d8f6125ba02545ba863d02be3af43e1463da6f21bbc20f44bb832a16440b193fb083e3d8437a86ef012a133c29b809680ef15542c8803b13be1c2438280790b064f8438c816d02de01dc040807b043e08a425d90650c7a40dc31c80bd0b8e060404d81a11f1a025c29b85170ca918f638285108977155438c816f00f205b4114807b0102427c01d89df0e0a252c2c193e1016614446ed88810976130425f863d02fa035a31ec1a10dd618f44ec89e10cca27726edc183261d220638c8ebd00f215544ef816f06ea1c2449384110b551c664ef8709124e04f40a08ddf027a14ec2aa8079213e164401d858327c2025c38c80b5104a1f0c3b38b748f87030445147198b063f0225bc5910de61bbc2a480970b0212dc24e858b0b5e16cc2db800f064e014475a93fe80771c64a03803a8e8b267c2c0471980f200ec03b806d1fb100ee03c93e113be1c242aa8745110200ec2809227124e228c1e1893f126a23ec24b845707be) (ReplayFast.packedGroup 6 0xae46535205995a319415e8c4ea407332465e8667198d404e2d89012a3ef3f1c2a38fa0a0630fec8184d7f89be35fa8d9c5531eb91b9e32383e50dcd45ae1618c78a2630b7c1ee8426a1d31a5c65e50e386e64a026bacd931aea098c67150db84423a1286cc70d1935434e1298afaa15f366c6ec82551c9913760bd84dc990705ec09a924a8e2f103c38b814925d10e2e64e838b1905302e0bd90ae97eb302c1998bf4a123104c743508fa40645aa779c1911de51e8e3d18422a03743a46614b0584462c127f1d0d923ed3f0e1fb91309e2715dc2b885489d9f2c04590825b16953ab61e583aa8a7f14fc29c862104860e7c2c04d1187c60f5c4558fe7122524a6318926e91cb11ac01148e181ce285a46dc5351eb923662c185a691af2cc4580824f164123561e7929a90ff4254821819e90f70f1c6884879a1fa091c2db8326900f08ac8698234900707b476747df85c23eda3c7c7df0f1e423a400c05d0aa224a40ac47ef826a3f8a3e9c70525ed1e1617884288e7f0dcc85144b58aaa1c2c7ae43ed8a663d7204dc8df07da00ec2c19035243e026c39f88dd096a201c47288db035600ec81a8583260621fa25ac3ed11be1cfc46e809b0b06487c81a901d096a1e14981887a8f0b23742c1921f206a4c0c3f7887905ee138a25ad3e109a212d446b88030356238225ac4b5100248143e79208896b0bdc25a8f1311a91cfe04d93e109a2160c90f903513be1e1440287d310fa4fec471873f212223623e9c13d204610bc578409ba06a20143c281830b06487c81a901d27c200ec4ef85550b1a4fec3e988dd21ca0f2c31c812f034602f4846809b1d5a41a421a91b305c64a9463d4ead86e6050486d83fd1d5a07341d8847d090e15dc36b85c720363f0a3e9c41d21c512d61f384b48c83135c31386c9271619043e987cea7f700ec4775303827a05f475e83d1224a068c0979064a1c740743b244b58c821cfc06184b487db237c3c283ed206a198c31c88dd05c2189c33193029f6f3f7c3724785a03a23aa1f6c8df1f6e160c80e9035243e23ac2018fab0c4e23bc40288d311c61b2427188bf0d7223643c283ed01ce438a7dbc87d1086154c2c19035203a3d7490f85a30e1223bc40288eb11c6134436480c30e7e138c819906d05a60bd446988d9115a0dc47e245878aa23eda1dac0c309be115c09a85871f9505ce0b983b4a7cf15a431153d98616111a7e7cc7f1f9e32321b4c5b50d860ca41b453cf87fa11028aac07d1fba4f7c0b5813b22a94f0e35d8324a757192c31153679aa607fc69e535f823a044c26080e0a61f34fc5d782bf1ae14b7661381ff1899489e0fe8c26a14f14642bc90f2a14300a40985043806e113a817d1d502351d763ae8340a03f059c0af85489e1313ec8504ea58b6a180a578c17d227e4f0c01781a08f230e5c19246378c221a0431b4449a7820372161c4490586489a3bfc4c90cc116f62de906a8587112416187d919211126161877f04c2095412f901f0c4a093422491f7193e31bc10c8eda889311247528af10f223b6a752c5f91dfa171475244499856112457047978a920d6496f44499e1210dc2248b73205e309c1608c3d0f2e0c4a817c20f2085112605f84489e1304045b9844988922dcc15f8c27041e10dc18787978d1630fa224c2c718790b0e3bf826104aa407c126844905863c243cb902f15ce4d9c63b502f84324fdc77e8af48f2f30ac61c8437044e1e5c1874f09a44e0b0c64a877f04c2189412689f527ee3e224fac24d26cd1e5e34e8c3e858711243bf826104aa407c12682c308d6119c4fa87971e123bf40e6802b142d3c2610c821f14751e5e6158ae1146a10dc3cb92dc93eb407c3bf89f505861124233846b04c22b8461b824d04aa30ac3cb90a7187d33f6350871493eb0b0c23584490efe095463693ef147d1e5e085810f148d0b0e224877f04c2095480f8f09058630ac77e8ae685873c24224877f19fa0984306824d1dfa0b0c577842d061a0c3c4fa8ae30b9a0afc55f81050f2e285a4fac2c315de40bc55f82c715f2176c34689f503d140be8ea835115d50b0e15e82c505862b8c57c91af157d33f6784877f04c2407c1268ae1205e309c8218b73058e33f461e91d706a2489a92bc6a1187d410e04a810126720c3420191d4a05f1dfc306901f0b9a40bc51a879783f61e5a817d01f0efe09845708f09089209340859043185d3c263bf8255203e3c242e692571e121734817901f1e121734613820f244d495e6158c43041231b2853c43b27f140be10c8207188d3c260f7877f0c1a1e5e3cb85ea88931dfc12a825f203e189412691f70caa31bc0188449040e312415f8b79012a495a224c625203e11248fb4edd80622f7612681cc8eff407c312824d185231643bf865518b600c41358edd18a91dfe62c902f18be3c2480f8c290c4a09345ee821f043228e47f6877f214e3e225eec465039a073c0038035005616c42df8bdd1472318c01187791df24c3a224c24d22d21952011c023089140be80f8c290fb309343ec4f09a03e30a4784902f203e30a41268edb18be45a42528ae4a61f0cd462b8327067e0d2c62081db808217340fd81da9e13407c6148625049a3fb47c48031039a18947f68f8918aa09ac62d8195203e30a49878a3917ba1dfc2298c5e8eff407c6148c551e121dfc3da935f18b1)))) (q (q (q (ReplayFast.packedGroup 6 0x325a8ffd1ff19d9424e96a836d0246424aa1ec1cd26ae50f2667c2c326c2333c63c54558d4a1424919536185863192667c24f18752c2e5858ccf1876099457b4b0b98564d845734aff96162bfaa29c243242a513605181b8a807094c6024c0198020cd46be4ee9848a090c2d78ee8a3f74a0c6735025a04a4ec40ea4ce7a3f6339a793c24f04ca2cba59cd44d19f12c76308867b1e4d2bfe59c8aff04e6500a57fcaff04b62c72900d20119ba09546825451a216180aa27d3c70b0151366bd82591675512e6fb8273167551265878cf904a633aa4e9c26d13a5299e5338ceca88f09b46824c1998320cf468450258b5e16c48128248a3ff47fc6b7544584a6095456f81a71849510e169916304ce09945b75441997e32cc2338cb8a573100495c8c9d195e10e464752b988024ae436d8caca87f0da421f52b988024ae41e4943f18660a1414e8880a87f100495c83c90672327295cc401195e1c1c31c514b8132091c2d785f8a207060c1d850c5988e32540fa8c2e9d0713d48628e8290db09f48a4436986d221b42168ff185f23c7e9db88b727ea16c474288ae9d4f190c7f84c8185f20e32633c9df02610e36457838d116f32341978c7e9167034c75343e987563c7c1d8436987d20da421d886d115e0a3c13c8880915f323419c8c2e8ff713b427587fa871b4edc01a92c30b62074a1c5c38b071a32041c48c5687d322bc43682f9116a0fa41f788b1037e21d2457c86d191d0da643683cf088106fe8938149037e319c1b48efa90db4ae4218843d086e0bfc17c886d06e632a44578f8b10d61b4c38c8c53057a0b246348b8704f23c6c61f882b287d22be457914b19160e1c45a486d85f20dfc17c92b9288210dc21e8431116621b436086fd195215a42bf86cf0342068c961828f2206322a459c8b311a20fec43a48b39e820dfa457c8af07e20fa445948af915e0fdc45b544185f2100c1bf543f865a322a7f8cff107214ae621e92b8a87b01cc0b5543b8af61bdc267542d9b8e07f468152b5a85a50aa6bcc0d1023133d63cd93b496732c2c67a8d7904b22ce28b0c6670cde31e27f6d1611f130ccc61748f1848e42dc122818d0b010eb61d692b491073fb47c444c5898a220c1f483f5110d220e4788882a8733b3c130827319b950de67683331b6d50d60bd83d90f4550ce21c8c7ca16310348585431813e036aa17d42d148e2dfc0758c74a85b50b407780f7144d50b651d80ed16e950ae63a8a4701e22bca44cc3e507c62262a14c7030d161bf282fc201038d26c62a489b10af215940808109020a417c917844e936304242a489b10a9250a425089aea85304044b55427820244daa12c2c315ee319412c8c3a86a70d4c2a454238b860a6c73f50c38af615a486185a2a2771eb49618fce99030e34640475d8d9e1b44327913a83af0c641f481d70eb94f9627593e52079508600380868a530504294541f9fae05b2a0ec04f228d506e01a8f00a27b170c89e533f8ec61daa25dc5190975280e99f8a03141150662bc8565033d505e1448f2ca82b145c28c83a306920caa4e1c47d206d257e2d98efa8c0f121c303495592aa07fc0fe895e92ab255410189c2a67f128499f541389821a249eb541184163ce2a07c5790aca068aa06c53b0a5a05c2a05c2211e01256e10a895aa81300b48f6540783ea17342f4540588ca022aa00c5650a5a043c2d153fb8a324fb60b190a0a77f0d448e853ab8d42131a9d3c03f01d601929a1c6950a294a1e296928682530654007819302512d661288b589bab37549a18b1d04be2cca9a1c27504c235c26eacb391af209746ea51fba68647ec1298d8a99cf4d0c6e44b0b96160994136825319cd2c2e9d38b0b049e2caa9d3c25504ce2bf2896d1a708da44b2501c4a514054d9e2d685af0cb14cfe2518a04a673025499c50c19da64302981c7ad072e2fd297bc89700ba20ea974c7ef10d120a627484e510514b6627784eb102d39ce2b384c696cf0a5c14785c696c32d9c5b08e610946399a5b3cb671ce612845b74b67893e12945b352a5813e035a7a5c4271e961b92290c4110a42105a78dc00b001a035a749c5cf1e350e9e7498410874b0e9c1d2529b86b64e9a91ccc7518e6128457348d791ae48e4676825319b948e613282591add42068409400a16306248584ab188d62ac2826c3e720991f1617187c49aff0a0450a45518aa235fa32bc6d1275500960128656a22f1b0488b4ad384ca2b4a8fcc295267d1e461a48790a3bf03fc96c508789324fb2010c02b0041358e10b91de898715d42614ad9851e47e22c5c29d15b10296052858a9aa73bec2d98f208f8b03143e24d41845248e21a2c139068908e60bd90b507de08e228fc72b0e5a037c3d0851e9a7b1b548434cd39cee34c41008aba999f099c1368ae094ff29fc6678cf103f2348a667c1f503e237a253fcd631a8207fc6694a679a0a09b4580486190c2299c69e82031aa5218643081f703f22a4a430ca7f03f6371a410c86110424efa430d367199d20860f881f51b8d1fa654c81f31a1106ee2c985810a7606ea26ac4d510411f9e3f487e709de218224ac005013e12520c3d215030d4a063a491a6894f13642534cc199824a04334866d197d4a0663c866518ed061e0de81870485319e0a492d49883319c62882b31881319e15c82ad18cd49be6248c6f2497) (ReplayFast.packedGroup 6 0x5176a2e82b305622f123cbc049004e04343cb451188ca1442a5fcc3104ce3292a5ec46508a143e623590f8977f03dc0758bbea977038c06b54b98c3a52de13e90c8a01b0a0c3a74487890e4032a5ac16322f9472600b91c920bd4036342900ca967013ca1851bb8cfe3c3a87cc019274e43e48dd54b186b21522963c74d0ed246e23cbd2c7010e11d42428796903313b440c54af8b5a07a2a56c0b9048d46e633291b8a7d307d4a03912927d152ae13c809f1d1952a62e1829114d5529e1269282a01b1744111900c903313ac40c50cb8ace432aa52c1630339528e0888514a943093431c549f8b8241aa92ec1ef27a5472e04791ca8f0f1b4c92e44a7a48e1e1c253513580fe1d842fd9134a93b130475d549b8b5e3a1205ec24d0179526601392948e771cec724492f8c3e4632425c4d709ce24ba3f2c7e51096017c41e54978a120e54895549584b22d72a49c61724134adc797824aa1a3049c2c0408da41243440464737a56e1cda902c2c32409524630f86d8a91f0b0c662548d85862fb2a45c2c3194952261328c30955f32945578c30a90f09341895485804e41d2a41c11d0d2a2c0aa40c1f719b1511e1329446a8ff4bc40e6803502d526762d8899ca8673c5469b5105a20a32329f8c3c907fa10fa976d2ed0fe6018440752ed80ba016c45c475f9d664bb21a3c7dd0ebe0d1a03ac003039201d29e8c43d19513fbe1ff8a789f9b1b24365891285a30b7416840c5818a3fba258cfcd09614eb66e0826519fd496e0e5925aa1672a040728bae8ff309341278253186242cc57642d985be0b643fc436186c208c2976d0f5076114fe02e805f10810ba675c853e82b7056c1745119886e50ca853c565214d43860fd93d0a0bf005c82f5087809e4eb22b7c4fb210d130e2b784c29fc304247f044778aae11da29fc53f048d34461f28d109f6f0f349f84fad8b1e4462555c1ef1555320e2948fac91c3136464147c380b21f0a307d0e10c1e03ac47046e78182031444e4527818a149a2adc95309e624ea293c64707ca0b7c40386e71f6e1dac293855b25d951f63d5941e8933193412084989fdf125c7f7541f827a3dfca0f41dd829607741b5519998d60ccc615503b872e3e3a7f7c4d320753dee7bd93b4819f47cc067451d9ed2108c295851d1fdd1e3e323878f233119e63138678a8f721f43d2889c9fbf488c06743db87b60f9c445436d9e760db2557c27315d9201e1f28aae8dcf3f7c373407580ea201aa3cc13f00ce05c274fce9f26293c8e2ee8f228fbf190c1f286c90fbd476601f91d8a8ef194c7ab52fba5f61dc20adc2e102b5496e2d685f724b551d616f82d90ff951ce36086d3081650a2a38c6ff0da24632822d0451f413e8e38a87009ae32ebc7d18d70a0af415c822c40d0a8e4112a37cc4318ee07ec51d544d8cbe46c4a26546d8546463c15350ab801604ec855465b8b6a16dc32d467989d619e207ec05d09be03f2802c76f0a56401224cc4990c451efe09f817087231efc1c8546b85c6190c1fb87bf0cf151a63398cb6a4bf497c289520f823a1a54155475d8eba483a1c9c3d507720c641c98420a72313d49c8533f87ae2aba1c9d33f0725518e79c816a99ab01f466a543981e231b29d1d1871ff327ec69b4f4f81162a622c3c12b0b0d1ade7e3854720ad06b66f3846b151505e620686d302fa164c2c18e8723ee4ef429d920c82ef04d41f386c927461dac3b6876f1ed23d3c06f81ad1eb21ccc28e86b702ee05e49c2938b02b23fe4305803f002a00029b7cf9322651e9625387a521ed2c269b794391a1e09d4584543984e209cc5ab536f96d234a41378e44a42f02941d2512f9e2a2c0a0dfcf6d037d3dbe36486b902720fe47b787db0fba3d643af912f0db9347e1fd80c71a3d4806328936ea31f00c478051458e9e132a878c4e5231d37565ae8e4d04c2366a2afc02f00520452067c0d11d7a04f40688dd50a06033c75e8545240215f42b3855f228a0e0c05a819f005243c28a2c309220e046a878c11b0d16326a54ac2611529301660283351b6d3b3ea1c8d8b1d9e09646824dd581a2140c185811b0232009c067455f81a2140c26587990afa157a067c0d1001e451490b80ce8ad715ac1d94bf186762fc26bacd7521e2095c6ea50f1a1e234326ffd4631bfd3a9619285b11d49519e1bb908a872b02d403e8557072a4082a32c33d17dd518e1998d08a8c347548e88112a24301042e6912094e32a0412b8a70a8bf14c429985e0a8bb366415d8ba4a6f73c341d94b2b965637649bd8b3aa5eb159c2b580a69aef35dc59b825d1ba549f612982691b292cae5958d9b04d22cba3c0cd090f022a62878cd7504a233c26eacd93049e37426cbcd971baa095c1318c549bab30ac1288c289b2f30c462d824f18dd34de93e8d3725ea376269bd0f104a233e2699c099049133362638ccb8f1a42dc2644b59a1f6074258ccb1919fe36141278dc096332c646b7826319b92c6612b825119d92c466658ccd04a23342511ca231a6e093c69f4a2384c6095c6994a19943207e40fb8a22943328641018b189437286c58881fb166d2cae129825116b92c8e6ea8b231656094c5ac4b2b9646365c1348b2a964709ac13682551645516e15b8d36a8b31af400783210d654d969b28c7ca403140c26451ffa40247fa67dcdb719f6099c6fe54578586)) (q (ReplayFast.packedGroup 6 0x6c2292ca9514e506c641d83e7084a1dac06f8f750a4a06c23e1c5831d0e14d42d1408f8d421c14385808f06121f0c9f08899102a24ac44988510d9204d4060903112423a8c48d864700ba28ca44cc5831ece168a403d3950ed6201a3e1c08f06121a84169870527c2160c3e1901d0b4614d475e87f525ee1fde3a492e88feb0edc3f5882d02ee1fc23e1c08f0d16293451382cd146e083c51f4729876e1ca43a4886901821d061f1874127091d261db83e5084a4e543b54729876e1fac3a4882c811f1a84385808f0e511e56274893a8e9304d41f384250ede1ccc3a4475789d2215a3a4cfd524891ca69f08383147d12ae25584cc8c8f2054274891a8b2b0b0c52544ab899614c413bc5670b45023e350870b011e09dc255830c89ef13dc02d805f10ad13de40d80610fd512ae77e811484ef023c3858277061909ee7318d2104b6368a13bc2770d421a74345870b04f6389c9f0838284f740d413b808f0d421a7434b858d0b063ac408a852d016a02bc2278e8d095609ec5e644ab8b1a160c0578e8d09561ca45e58469013512ae16384f684f70b1c6d24277811e1a8434b870b04ee09ec1864357a71220fa167c53f118d09ee456858d022a50042c180af1d1a3b0408a80b5118a11b42358c37089e368412d8e5e84ef023c385830d040209ec350869d0d161c14385827714a2341c4e48d2706ae11b416784ab1a350b3e1a891e3201e0e0213bc201011e1a8434e82770f862e5468082c7059e338c68b83511dd90d5e2c6855321d615147914277840207ec13d808f0d4211b413b87050e1616341ab8b89171e154c2aa838106a212ac5c942778d420b4c38283b7058e40d404d8115015209dc3ab876d08420f4c255d21d113109ee04786a10d3a1c2c13d8edb091e4d5c25588c089ef36ac24f8da28957245c03088510aaa3fca13dc27b011e1c2c46e86a10d3a1a5c25584f7280223042ca8729058e0b3c3238da51caa0e6478a4729972e2f4412d87291751191e16386471b56127c81a90951b45191ea0087288b2b08042ca8b950e520b1c6714357930a2e245c792bf06b20d5c79d427b811e1c2c46e86a10d2e1a2c255827b022a47942d794b7291d09ee255808f0d421a7434b868b0e1613dca0088c10c8e09ec394c58d1e2a42dc1d0839f0b061602323c8dd0c8e39d412d8d2a8c8f0804693859588da40d448b44f789561a8408a44ab811e1c2c186427b9b5a08046744093a58e417a047c28d04f60a4c181824d0d421a7434b868b011e2cb425580931b5213dc6938e6d23922d9227bc03f09ee2c345b58017040211b48ed905e89ef024c27b84a31ce913de8e484a31a5d12ae5e98bcf159e2e6c04880f32391023e350869d0d2e1a2c2ca808f058e1a8434e86970d161c1425584f70e522b04565820108da1ffc32387f48e53004c04880ad0e4a1d2439484a317a11ca682f84a3173113de5648b95179a02448e444ab8d3a198c25580f315822b2c10085cb225912ae3508b7e811f198c3fb8ac3011e12ac27b8afd1652080423687f489ef004c8e587290f2a13dc23684a31b55023e6718da5011e2c9a561cbab174e128c5614da981da03945b24b2d9b622cb42518da88fef1fdc59380ed15851fde07280f3174d1fd63fa8f570fed2a6e30b827f1dc618d2425ca9b1095541e2d69506a9630d5ca58550b8b860a7431d550989aa209a414c8291035541e2d9863aaa0b02e431c408f811e4722914c0ff245124c61458fd289a724c449b84d3128138d60d3811c824b0494191484b9c7a2a742358e3489d713ac42555038056074a025c04b0915488e0a19222a19f00248674fd381323f4aa67d4cf15022ccc0798dd0a9a3413c57654c1805253425fbcbf718614b7e1398b5c82d301240b0837302d24b7aa2ec2831e2935c6a2e8d70977f2efca608a80a9970aec51847b98f7229025fcc5db17f1516e12682468d0b1a14a2d50b3a99642caa6fd1a70082476aa60d4df1ba145dea608c6e96ab364c8bb8b54a1c3469c89490e0a93b119428a545b8ba25272031c01700c6469a3dccaed01ca2de2023c0470f714c3ea2d930eaa03010403254ff94822bb40798ca0a1f7073c0e685af21f553ee8a694faa9fb3f948a654fba47e197aa7cd4b924ea3c5aa7bcd851c22096c67f52d989e64b62a57c30f01720c52722cd1304b6366254fc003295d2a6e54f8e3708da2a6a54fc46708d22a7a687cd0f1c8953d61a48412a9e72964550825b14e95386a708e3ea9e3363c685825b1c6153be9ab819ca9db17342f39129233d51c674e947097872f0c563827317213bb60f281e700123bb2a75c5af08a953a637d93b32771343e687825b1b29539e5c8825b1749539691684fb2451538e71f8d0d04e62d52a70cd9304b63432837c61d20dd42ce8598b32a9bf03b45d74f438ba23d0aa6bc009000a0222a67d4d7299d537612682449f5f164c7d754dba0563af20e0d02b0381536623a84850a91516ea2d8ba5055a2e7aa2dc2b128b5535e07b80f116a953562e885bf0c051dfe8d8861d256e1dfa5dfcbbf153a03bc51854c1a9822de2a42d4850469534e0a2836aa9a3405404140658026019285cc5310a66178485c54cf943e533607a8a46a997532c50f80e71461532e07580f1158d53260bf8130a98f277c8d9808aa98b013406c54c381ee3282a60c0eb1481) (ReplayFast.packedGroup 6 0x1b241e688e911460f9c75885350a6614b481a858300c216341b58fb707c203fc255863f0dca186c3ed43e1879a23a40c18119033e0114014910122fa0084840436b87ce01641db87890a49055e1ed806102ae4f84083907e82af1b7c03083db11be0f4c3748ebf02fa40d42c182ef00b20edc1f083cd01721c3c0cf850b060604ac0149101026245f47588899028614cc2a59091121a1b342928157271618940108079014a24bc9434021843e00841b541578f9e1f547ba8735203214ac0ab43e18dbe0f6c374806111be05f42c182ef0e1e0f442858f6d073222641be9229020a067c01488d711d10f6e36f82ef0e1e0f841ed93e109fe1d243ca480582820dd40b74795904a228c48681ab127d1d261f083db27c213fc36486a1079a2094a3d83e70f2a23a21f0c6df05de1c3c1f083db27c2408c83f941300c2011405f83d309a20bbc02c83b7203a1a8427f869507a250c406d9137181a0a94105882518824bec21243e187b64f8481182ef079a3db41cc93f907c20e7446943db900a1d2403083b707b6245c4248f551075245e36483db00b21e22402c58300c223dc17786df122d1d2640283cd104a23a41758749114520162c1806111ee40744024917a03a1c3a46bd1fb11ad23de0be8fc1219e000c02294da8f13400c3c447c982563ffa3c4c423200a3da2177c70b12960bbc384894c85df018421782ef11be40d41e783cb0e160edc4748629255e4e2c3e787890f91237e9de81070f851f263148935121a228c27387c907e624fc2808e5687f300a488042ef885e10ec38583f9079e0f2c957885f121a0bbc7fe840311f50bbe48688e9114618a41f982ee87f30f3c95788e920460f2c31482ef11460fe41f988f3101a48440ca92ba85df3774177882482f31554851406182f2018449348ada0563a1a43ec335067a30b23abc5af258a40222feca3b18ee080461544d7947e50e4575409b9f6e3b3a030c061085e10ec21c8709129617f41e783cb0136135c3e193bd030e040c9578ce711d1135e1e588a3121a135c4a6409b879e0edc412809b10bd17f62aa83cb0e7e408c45188fb129a3a44486409ba74a026c51f44d787e6323a256c78d2235026e177809a88430654441409b80ba026a1ead03d07aa3fa20bcc41d00c222b43ab81790e1e0e4e0be90730dd240d42c183b705e20e4c26b84e712590e4e47d890d127e24d417086cb072505e620e80610eae1c3c3b2817d20e605e41e8837d115a160c210921f095a15760be9073033e02cc05d829917ea0c8c28d94da8843107403087570e1e1d940be907302f20f441be88ad0b061084256cf8f104a189c17b8c9723f20a6ca1b442182fa41cc0cf829f05260a645fa9387064604941929127037216c42da86cf0a3617f47d68e2087270f5418c8457072610842ae876b0eb61d8c3c48341071e0b042564757883a01843b288ad083a01843ab870f10be1fd63fa87298e52228a3fac3cd0c7240d4474893509ce1dc23abc8ad076e10a43f582f70eae20ec30cc61910911d5e03088ad083a1c3c21483cd108618e42c187f50b46154c3ab87708feb0184456841d0e1e10a41e688430c7213443b84429876e21f43fa82f708521db47ac8729207a222a43ec3b7079a21f44124771883a18a49838c970ee20df43e091f1264121f617b842909de1db47ac878311be427443e48df8ede1ccc3b68f590f0604d47e5909d013523760a48412915b01844a54805883a200636f870e8fef3da429588008feb20347a687f08e8309341e84589a22603821a9c35506a50bc60be86d3081a47dc0dd84c327790186030870b124d06c605f938480c31c144a680610e161b2480e82f127c2142c27f869b0362408c1e989350f1e24fa0d8c5550b061d041e688250f4a162443f9095208606040d8860e8b130b7c2c447a5912e24240d589328e831b242c188250f4a0f443a0818310fd1d062c482eb11d1162651d8c7308d631da178c0610e161d042c482f08a4b215c3c7885a85e31d040be901d0d92018442f87f509fe1a2434a869b104a160c43f8525049a24d402e8a3b148a29345258a4905e2172c78187b10e8e3d1c2528a350532285a292c7a50a4a23a23d2c09b0f4a24ca3fad01d104a24d402e93c88f2b0bac1ce839918e11d0642f88a3076e05da394d249121916262858ebf1d62047408d87c30a6a025405c80b507a20e5c094452585d63ef228ec141244906c6a62816c80c31c2c0308926811f149450e4061811e1a2c350869d0d2e1c14385858d27c2160c0d8901d02fa168c296851d0612040418186e90192067c74693570706162476788ad11be47ac0308a968b133b3c421451da03a4f8428e882d10d224ec02e8795148d14760d887c307a605f480e8583076e1ca436485890526067c095851c8b131f0c39483b70d920f4c16984210ed61dbc7ba87331ee6162429587411f960f4420488f68e831db47ac86c921ee2012394d3e110bd06c69f080bf05a60edc0d88309060640d4758854b0e5221a43a088aa8e5302fc16983b707ca1ca436484250ed61dbc06f8f750e664e142c48875112e14ac972472987ca0edc42184210d9224e20d8c0bf05a603747ad81b1105a21a4455893b00ba1ca20d8c2d3076e0f940d886c911ba0bf43fa87f7084a24e443e48dd861a0f341c18417151e13dc9c441b18d92))) (q (q (ReplayFast.packedGroup 6 0x1e6c06f8345104a42ec4684345868a1c6a33cc2dd040a0ff40aa92710d8244cc38d92530f4e04ac39792731fb202a41a287fb0ffa4a9c467434580b6209216ec20506e620ec1e4820507fa0dcc16e83450fd60d1e17f80b924e6494422188811fca1c3411f9015063a003c0148035241d0d169da879b272a21a216ec3c9040a0ff41b981550da629849388f41264221e418e843d05ba0c5e05c92730262000c014935e85bb18fc41f87e70b3a1e843e082dc84834e5467a420582aa08140a7837e840b081418b884706d20c0421e8431030605541e4852b20d2058c096824104fe09e4a5b8ca9229a3f9419390130db6334a18bc20502aa0dfc21e843103060f241a3894d0a5641a412094b7229a3f9418b8345114514ae1e4819d10da43921a3c18307921b4c530882b076204b412094b7033908160aa820506fe49cc1e480b902aa4c5c0998163025a047408984d10a5623ec1a388751fa223421a3c347129914ae8ae83f581961432102c2050dbe05541fa886b116242143f08f5110ea42f43fe43f591f60d1e1a388a2840b055410283f511a108164a684010da61c6447d8f3f104905662a7859b0f3e1ccc3a9879b1eea1b2416d805b21aa1e240ac83370a56081437082cb1eed0d1e09c83471f710b7643282dd0cf1224e0fc8a3690f30024002927e87eb21d41fa88b0908717f40ff81fd1491206e43286271edd0fd61fa92b8902b04ac9294813864e3f3a406ca410db6292a38dc54f026a1c6c899408d811a1fc23e5c00b28411f2649484990f910b4616887ca830b0614a0f480985ea200688c878889b723cc484891309b6242a3facc411f3515863328dec830b04f42c981850f5606e419280d10b6a1abc2b047dfa79a044a3ead2b70b011f3e5278c7d01e22bea3e4c1cb0b711e9602d82f51d05033e28187a50a8a050c06747a581a23dfc7ef479d90f20fa23cbc63123f91e568eb91e10d491e269e88c6e895b47dc2568812847314bc11c478383ea53b20b4c37702d11dc608694e48edf08543cb4759861244d23a4c061194913ae0308c8c89a713ac269473581c64b62395c20321f1052e0a5936289331b5c24c472980c21c52366c0ff29311906030919a8c4b01847be461b81fe02d405794da8c330f0c0bb45618a3242aa2aec1fb224105ce36b81728a4f018464e452580c231ba26fca19143513765118b10894f07cc74942d18eb20b421b5c3e706d510b62818d7888533f0c47943e1849a42049588b0a87a309341c98f2d2886512c8b1439396723c9ca24436ba09a1092189cebd11ba4ef2178c40f204506ae9da8ea9276a13b43ce87832139056e634843b18a903f61618cc6811b20347b1880880c302341e788e9011a06ac07e80610796056c7d589df104a252c451890d10be46cc49a8fbb127e04d426e42398a5a3a349dc8ecc835702341e788e901fa4bcc412815b81fa02347d583cb114608e4486409b91da3b4c9c2408d924e01844ef885f00c202347e4809b129603f44ef87291e820f341be86390c4e38b204dc927011a01847e480fd0726252a046c927013606ac03089df01fa0edc0468f41079a0df4189815b1b95023604682f110c90236451894b011a2432178c7eb10760bdc30c41ab80c246cc2c189df11ee217c21489348137160c03089df01fa1f4c7b282f1013606ac40a89211236224c1da8850835706ac3f5883b108e215c42d910d07be4c4a0d5c8a3104a24d41da893e81371f4c3608f4107c2026c40a892111260dac428409b81361fac0d5883a8137228c412893f05be026a178c0fd0fa6160c03089df1eba0bc4745853507a20df475e93db0ab910a6967882485df2cec1778df6835721240d5885a87c3206c3d2891a87b704748ee8afe87ab281c50984a513050dae22b88e112050bbe2528de682af07d453740fd80c20edc07e8fbb1f9225344a58641127d03f6412806113be03f403091b31eba0f2c1e7854b11d2217c4a68935121a055c02e88a3026a3a54836415780c23d7429a83cf0796038c7438ebd085a48541ce40fd80c2277c493885f01fa01848d987290b06038c47b8a4f00ba24d207ec92700c20f341db80fd0cc618e43ef815681fb160c07e806105de251c877895285df0f34364836b07aa0bbc47543d580c20bca1b5c2ef11c50bce27f88d885df24e4923415785e6331a07ec3cd076e149c25388ee8137030c26f8a6d0e5603f2030c06105de249a030c06102ae0bbc3b2885e80c30bbc0ab870f00c20dac0a787f507a901861ea858305de018402c83b702fa237c1e9809b081a0f4421180b90ede1f240cf43d5813600ec1ea83db0fd50f561b583d5013600ec0ab83b705ee0f6c41d84ef0c320f3431c877110850f6e1ea842906d50f5604d836b104a0bbc2c182f107a200ec7af837d02fa0edc17b83db10920f5442343db85ee160c0308059076e15843b78c6d0e660a4c803436b9296055e382809b929a026c17788008137055c1ed86df05de142c9f088a307ce026c1b5841526b10dae1ed850b27c2055c17786df11460f9c03090350b06026c1e880b91d86011475884170a6a14cc1b58029220245f499b929686d7067c89c93548137055c1ed850b27c20bbc36f88a307ce3ac4296858300c216341e688e901360dac1be933c81370f3434b915b0612042c1c1809a86d70f6c0ab850b27c2) (ReplayFast.packedGroup 6 0x179402f8ab90e1210d443483fb15510b462c191b3243e1c2416886c90182216c1fd84b082f30be41e781370b0648fc046815111aa48440a0855513be4f840bc812d086a270c9658f6127be012425792d50d861af40c1914d16ce1d7a0d7c825011a04dc0a888d5079e10fc20293f11f9a253448681af12950e462aa86791ec104de04681370806228a1b8c73509d224da1b3c0bb25f10c062fe9050826f25241b38137060225347c0890c86030c0404681511f890d9e1e7808d080a054421f82f9071a0f3c046840502a210fc9548279115d04de386808d07d20f3c214408d91f60f3c0468583026e44fc0548fab02a22354412894d1296189c27783f705c6190c35c839085a3219c3e2885c826f023441282d10b060f3c1b38709096e156c2cb8371026e3ee47d887dd1d2205d439989090b0e06822cbc6b902a223542c183cf229a02a42cb8897115213cc313946a8b2f1b2435c90468ab7054446a893b12a622ac2ad805d218242f225bc08d104a0b441b3870902a223542c1921f096e1b24373903311521f1444e44b7928e1f144a94367829e0f3c0a891b306cd0dc67fe888a86cf12dc1b842d1811a1cdc0a888d505a221a440d883a85a302341e78583247e05441b3855505a2165c09683cf06ce054400786790719165e8ca813f1d5e1892168c08d02a215541b388250e6e0f3c2c1923f11aa4394096800f0cf225341688f1f0b2d0b464a582d111451cde01d885e8bfb0b8c753459782a250fa25bc1ef00b63d3a214c1511902111a1b8c15106d2111a046c151011a0dc418090d886e3023425b83cf02a210fc1b883ff0852254447e890f1ffa218a214d109129a10a442f852b9ffa23ea1b8c737011b0f3c0a8837108823fc4046437186e20f3c04682f90ecd0dc6046843505f212dc1e78371033a40540f2836906020544530873d25510dc604683cf02a214ac220840106e114ae046827d051e0f3c0a8843525521c621b8c28f0e31023625b83cf02a210fc2238371080e1c1c884808d121e165c4a744b78a561d4c25b894902a20f3c17c843f07a617f409e82e7129a1e2484288fa8f131f847c990f1126917f62fe890c896f25246b08151079e1d4c17c84470e0e14ac046c08d11f612dc445939112211d9e0a8838c8ea705441e7838d0a573e2c29582f906e21cde4a48825114609044a6452b82a20f3c39b83010a561c3478f84408a570da4180815103060f3c53086d308020c5c1d8852b0e7b09e473e901321891cde0a883cf1e3e10fa38dc73704951c667e78f8f0f5919e603687be85a3030416844b5a64246bc7f343f39f0a42d21f4c15107924f3a0d7c17b035d0ebe030939e86e305441e4926d25550b461fb864305a10d9e1e780bb025e06720a8c155079e0d9c20181510e310d9e1f9836706e20fa4939437186020ddc93980b9079e0eba1b3c3670cf20dc443a83f306ce19e41b88301079e054425a8583249a1c2ca6380dd116a1ff41df9176896b05441b3867906e20fcc25a88cd0d8b22d47c088d0896b0c041e7927886ff16bc0e5879686cf0d9c93983f306fe0dcc1f4c8a31fb62524095925310bd0dfe1b383f303de0dfc18083cf017249cc0f783af82a21b121b3c3e907e60c041e78367096a0dcc93c83bf114607bc1d790270e16531c38d43af875e254238dc4f7154912d61b386cb03de0dfc25a88fd114e05ec1df81d686cf0d9c1b992790e7a1d4c02d871b11451d4e3f88f8110591cf641d8f8110d10d9e1b388a31f023d8c48043678e0e0d9a1f9c3cf07e6054439e8403273a0ddc465473d880607bc38cc37f204610cc65484f5877e24321f9c67906e2232c27a867906e20dcc1e7815107e60f3c2c1923f05fe02e493990350e790fce3a9891111521c6465491050e120fcc4a94753921a0efc404882489eb19e41b884f511951c661df891089eb19e41b9815109ea49cc095871906e644244a58597877e4f944a444f590be252c41289491146016c27a85968e7b4054a5a81130ece047238cc719121d138e2c191b3243e1c2444e84e311551c66424925311151b160b187de8cf30fa42fec8fb096f3d8c45143e982a224321d7c3f322090b6e2fe8843146a080c61c420597b607e45f541598cf212dc47c948082a3056445f815902aa0f2498582db040a160c0c181a10256498c1d788d110ea04d43fe90bb0e7a1d0c39987e302a21f1c9c4901d119d0ebe2c1926311a20ebc74d882e875f1b2441f837311624e643fe42db8792160c0c181a301760684218843d04fa3ab40918c66840b05649858155040a228c0a782db104908160ac820506e6217a16dc05b05b508162c19263079248fc0c181a3034216340aa837f27c212d44ef8555025a057c0b1843307d20a0c7b08205075e15dc36a92bf0dc61b1430246e18aa648ba1a2c4010e12110a16dc2db018228ec1a28b748cf312dc53181f114dd12de54588f919f10d1e7cb905482b305644a44345a2f24b5a18bc1e703ca16d4788420582ce057c9c38e7d096e1abc96080a482b308140ac42dd8db62dba102c4031f16459a0acc2dd079208141fe8373068a0c5c1a3815510ea0f2445581590fe10c5e1a282dd040a0dcc1fe815507921b4c53092711e824c8443c831d069610f418b887511521fc417192b90f4a0b24621434585ba055433c8345102a49ca1a2c1352266)) (q (ReplayFast.packedGroup 6 0x40243cc8f9123fd10be02f88e9085e22c444683fd1e2a2c62446c8b1115222c4217805f116a180404c82470b6622fc34d888c917f017c12386210c3a046c353921524663e2c78493df01c122d63478695205e2082458c42f00be23a488a88ab9606185c34a9346915301f4033842f00be0434454800d11561804123861d270522ae34781e5104122a60338fd701320a8c347950703d6208244ac27104ea2c02300c05f1fc623a21f8c4650c010fbe1f883ef1129229e5f188a5867a30ba436c9bd066627923f1cc010fc621b244bc061129122360f38820910f0f2ca0b488186662cf21e4c3c918f909664cd89e304a6260a0ddc43b1bfe30641e592c282b710ec169805f11d22bec61f825902b506d688d81bb036a3a223f1c3350fc521b6a018ad690d712ec8684867866635f242ec28f040e479242bc01703e6537a3f4c7e91aad215602f908111d10dc61e9805f06e223a2421c84304ae5252421cd1504ba2c3a415c82b1a2a2c3c13a8d30905720ac96f8e4c905709c4415482f905e0f3a1b8c371107f30fc12b8c68905f484c0a8482b84de2dba413cd2504de2d8a1e7c3cf155d207e650827515e5206e02f8ee8902f1cf402f83cb1dd2017c47482c3255e205c6634819982e0cd46fe481788724abc64b48019e42377a39ec3cb10021cf421b92af00be515c474480180be23a439e92af199d1cf6400873c902b448c56a480993aa25da39ed2af0e79200602f8f148fff065458547f997ea50dc0ca87f88ff750dc3fcccfb288e0ccc58047e7a846278494147e3a2ca36da3f0ced90132064c0cd944e89ab207c26a84d9103e542226ac94109da13523efc0fd11d11f761618cb88faf31a461f825915f51f1e1278bfa8f8305041b747bf987e0ccc64547a58ebe0404087889885470a8c43d88e88f3f48fc47447978b06018489240b9817223a23c4c5ad22a107368ab81cd00620a9a3b3c06700e63abc3b3819e879b0f34474477780be541a115c233271a08aa3b3d23120211cf602f88e90e7a10ec0a6475f82fa19e23a9c3d30dfa1b04262473d80be2c2c474473788ce2aa239ad32b0f4d1cce1dd933e8d7b09c467c43af875e522a33cc06120c50a9e59182a711d111fe23f90af1af6097c6fb46718586329462d87f918dd0aa6154908f11d119ae33583e323a519ae44683e5110d108e3d3877507c6108a333c55700fa4962321c777187d17f62c18061227e1f0c08193bc868b01841a24597877650d22c3d3770e21158647b83c3148112b620684ac8ab70ee486e442985a610a4257447fa15e09441358db288e311c423f85488a574f742958d3104be33aa295c25704e236ca277c0552961138e55c81f31acd137e7b6832889b72734508820112cd12de14390c8896312c46f48def0cce37c2258c4b10ce219ac6fa44b18ac237aa257cab70cde19d473a44298cda19dc7384407880e039c0778b46880f2edc07a8ac487ef2894587820116d90fd612f8b8a87d30fa4560827517310fa6138826f15990f3e1e7827104de2bda1e7cae104ea30ea1e4d0d318d10ebe8b5825126c10dc661f9319049e31a2180d2f1039a455c77280310601075e21e81d706d30da4131827118f10da6615826b18750c0659181131aa651bc26f826904da32920d8d15703610bfe5738aed04c62b8217cc9c50b763352168cc6d040628fa167c09f216e3ae42c042738d2a38d20ebd4bf100106c677e888282f344bc43d4153a3063c548c24151a09e45b4a68414d987e331c1398afa826f50cc1e84121859e1ffa02fc05f02f2252202fc3cf0242017c0a8927305fe111c38381b102a6053409b80cf0806420c0eb885f0a56136a0ebc15100be04841e782ff088e1c1c4a64137914605441e7805f05fe04840d8927324f60f4c09580b9026e217a0a6c3cf0242017c0a8927b07a649cc09582ff088e1c1c05c81b102a605e492a814d2212420c4a688a30d9204dc88787d709ca21520d8c1530242017c17f815128ce01ec1e7844701724d146ef869b0d2a08cc903804f013e3d820d7c14121260d920bcc12102a223520a6c3c90299054e02f812102a20f3c78f927a829b017c0a88fee82430f3c02f82ff02a2048453c8407088e05f405c81a30b061c3209bc54f1f6644cc09a81530f36016406f81b1022504ce003812329a50486090805f05fe054421f8133026e0f4c4518949121a05ec7b5885e826704cc02f82ff02a210fc223870d080a04dc05c9273262e04b40bc890d029a05ec451414d8d960efc46581d711f504ce02f82ff02a210fc223870d0de610142c8813724e602e4099814d202a444c168414d8172429c80a814d035d04860a8805f24e60bfc05c8583034615f42bf82f9024240d409b8131006a00a467987df254208d217cc5830aaa3efc9bc42d180fe4d420d7d3cd0fbe0464a6c917c82f301ec6ef83f5023904de02f82ff02a24c2c955408d811a206440b84e7104d0236276837080bf0544046813711aa100c02f8179029e06bc16982f906d21fc445484e3181d05e602f808d080606bc0bc883a835f017c0a8813711aa023420182d127e206bc452888b060222a20d7c08d08061fc202fc151026e02341e7805f035e053c17c838d079e160c1fe8183229a09f49828eac85a310141d7405f82a204dc46a8825035e0be41b4817910ca0b4430288570116) (ReplayFast.packedGroup 6 0x75c0c78197026e09cc77a863b0b6244ea09bc22b03ba05bc0bc81c3031a08ac09781dd03ae05bc02f8e7f026e06c4a3f418d8456077400481c3025e05bc02f88e904860be443d818d054d0be602f88e92506541435a41dd83ba08ae17c830100ce00240e1819502de017c47481130486013c115935706862bfa180c1c305f206540b783010687017c3f388e91e5a4202180c81705f2070c7b08195025e05bc02f88e90602377c04f8aff036239fa180c1c305f20654096816f00be23a49ab8aff048a16dc19487f885f30c2c40b41c380be519ca3f88a682df017c1e5816f28ce51fc3d6416f8796060c0b781c303bb017c182947f061618e4474862d1ac905be0b7867883af10fc223805f11624a0c740947f10020a9a0e2cb03054e51fc8668dde83870f2c21f840107a6111c7e2812d262e017c95594970386152ca3c901111624a0ca3f82a700f608ac7838dde8387070c4a484e51269070e4a4894d24ca1ae447d41b18b6216b403d907d211604b418592c30362438c85181dd24ee4b148088ddf054e066476441b1a11601ec185805f045606c47858dde8363422c844819527b249ec383841a831b017c2fc85c311d2205c09b947f060a06344a586291c21063602f88e9031a37241288d8a831b017c474826b04be35ba0b7c5551d6251e40869020826f017c8a54129825234a412b8daa825309c412f8ce480e704dc039812927a204a409b81ef00be23a4a3f81c519fd04a60f7805f038645a403981c3021e0e5403981c3031a06c4094805f11d207141de82f902de10f461f416f80e6043c9f0816f026e04a402f816b02a6065c21a937f0e19070e0c681b102de04dc039812900be23a40eb81c3087a18e444a8d6485f324242f2891083af07bc02f94ee838707bc1fb8843105609bc5318ceb03f62a6c66c418d826e01cc09481ef00be23a49fb81c3031a48ec415418d825207bc3028529206a4b34809807300be4fdc0b7813711d210f421a816b1fba39f429d854103ae423c79090b7048a091c81f818d1fca1e1c38641d780be04a479a41c3825207bc3028073021e0e520d8c07303de017c47481b103ae070c8b48d2c8387070c13891731cee185ca5b41d782de01cc0f7805f11d210f4a3f81d704ae09c494989fb1b11075e039843d00be07bca3f8c38836307bc02f88e9036210f4a3f8b4904de340a0d8c05f11d22db413a826f1cee455c696416f826e01cc08594a500e604a40f7805f036252a40eb89c502dd075e0d8812900be0be20d8c05f11d204dc039810b03620f3a0b4c16929c506c603981af80be456a0b7cf39218905a6413827104ea2c1a0a9ce291a12080454c407380e604de094881680e704a40f7805f00e648ec02f815303de01cc77288e91606026409492cd048d01ce0a981ef00be43ec0a98137025207bc02f88e9035e02640b789bb05b6019c03e807302c604349168fd70a3205a453f93e11d5e134c0d08567228906be0a9813703de017ca5286e31aa6044a0b7c1292a09054e09b8373025207bc02f81cd0546054c4e281e682b30944529415380be23a40f781cd02520a8c91d918509ba07e40f7813700be073447484dd230a1b8c0fa816307a104de0f7805f28fe04dc21f812903de017c474815305462c0c04c82470b5e16cc2ff882103ce0ff40bc41538252017c31c413783de017ca1e873d025307bc02f830b026e0dcc7e2947f02b204a40d7844502de175c34d8153032a518a0b7c05f026e0dcc0f7830b28fe4eea0a9c13706e60c2c0f7805f28fe04a47e281af11d2047408c80731aa6235a09bc153061607bc02f88e902de04dc0d883db1a6d06c609b816f02a60c2c02f88e91a6e0a8c88a84dd03de1a3c33e91850dc607e40fa807d245a10ba0b7c153061607bc02f88e9036207320a9c30b03de017c4748137060204dc0ac830b00be23a40a98443115607bc02f8eed026e0c2c0ac81530886017c474816f06861a3c0eb43d197e233ba1a1c74f26b905be34d810d0dc5054e18581ef00be10cc0b789fb01321d3c0a9824682df0c2c02f918711d1056618581ef00be51fc1a14137879604da0a9d4550d5104de185805f11d205bc09b843902a6056478a83d082b3054c0b781370872017c18581ef11d20e4c0cd819508ee10140ac44778cce04343b383250b6216d42db86030c761ab2202c1e72a0e1e520a9c13700be0c2c0f788e9142a06c209bc30b03de017c09b8a15039904de0a9830b00be04dc4744153861607bc02f88e907b6101403e81790d1e3cb433e8153222a13740fc922d03ea10be66d8b8d058e33da0bcc05f02f223a2202c30b00be23a4a4186e31e2a1a3c15143dba3aa4744776811b0d2a0a8a0b7c30b03de017ca3f816f06874f64217843e82df0d0c02f81ef28fe0c2c0b794608687017c0f7947f061620841a1855707b50d0e02f81ef28fe0d0c185882107b614248958ff500fa123404a915487b7017c0f7947f246609141ed85bb0eee180a1edc30b00be23a4151816f15fd0d0e1858821139e07bc02f88e90a6215142a185370baa51e423b94512466118c2dd8503048a0f6c151816f83de066c0ca949702d647443b38ea5104104a6217805f11d20ff43c083d1085e111c033805f07fa01cc294895d028210144748f152022066c0ca80af025248b4190816f068614c441092330db2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec3478940917b0a5445e83331b7122f645e83331a8d22f614482ad066636022f6c1c70e9a1da42f385ed0b9a119c58b42d985b222f249ec82509da136449e498581e202b23f9c055228d1fb63f987ec92ef0a6c43e49678cd60f5c1f74907920e280226fc791224e137c193495d86960c5a4a9c29b0eed21f643e8be0927324e49e2495199f20ccc6df494192820ccc6c182c11a9925061998e0885c3017c39482e08fe704e43f942e180be0a541708c7c927712ec4f689398666272a3e8c22d10421f423d1d42d0f46080467649059f1231fa43bc12f1ec2241443b42e192960b8449349378b1e4cc2499c9ef06662732496c33d17d122ee680833d182921ce0148d4322f920f66718cf10566349a3e8c871027222ea1ecc3d910e204e4929883c8f47080ca1647839a3a0cf460e4777a8ca30fa25bc33d17fa2b6c3c18c20881730dc1998c8481cf31d457980e716fd0f660308873027222f20b9c29302e60b0c174c3cb108505ce14982c305d20a4c1ec817317ea0f7e2fc85af096d0ba61cc8f1682e7089410c80992972064c0cd829300c20f7c17494b710860fdca148711136e05ca1efc06107be1ddc90c8fa321320df21efc06107bd05ce0b9898d066a26921efc7130c850f661cd8f1686df36247128261169109961998d8282f726644d0826512d904e644b813902f60f641db87a28273225c48683cd05aa04e21b5d08105db06544534139876e0dac176890d079a04e41ef841d00c224b43e8871108164c8436094730cfa45ac1cd836e8fa3243409c83b706d61f42496c41d06023d044a942ed921a0f3409c83df083a0edc33182ed06d60c043e8cf41129904e609c88fa87bf225c1ef885e8e733bd42e083bc87bf0f8c1db93e282731ce409c83cd121904e609c83df0fa124a61ec8f54923702e4181811c922f142499d4773a6de1dca1b7c1411e920dbc1ba88e2911b17340fd85e884ab16fc3c685f9054d075e12a81d71bba09446ce41d784d6075a12ace311b1e09546e644b182e62232257d02b037110a625884290ce612ba489c0310056045a488c5bf0d4d243e235855c92172cfc19a8ade9213302419a8dbe92030f2c220439186ea0e42126c24d1a6506c612681b08fc309343f048fd849a4092473c24d11cd12b612684ac91f3093478748e9849a2672167c24d059d0d9e1b388e880eb01d447448f7a1ea23a21bfc37f11d123ce92d88e891e3447447447c98f9223a243cc87911d123be9f988e891db0934a3f405f80be23a2475c24d20c91e76126879c8473093411c48e3849a2fe2470c24d21f5237e12689c091bb0934a7448d7849a3f4a46ac24d23c9234ea7d88e88eb309343ac48d1849a46ea24cc49911d1233e1268eea917f09345ac48b5a8da23a2458c24d199522ae1268ccc915309349c64895849a3ba2446c24d11e121d61269452875b09341d64187849a061a0d9c24d0365219e1268f349087093478a4077849a01da174c24d05d1209e49488e8900709349ab4801849a3b923f3c24d274118de12686368fbf09345354799849a41c23cac24d15e11e3612693f68bf309342fc4787849a445a3c0cddb11d101e603c88e88eef09347c64767849a4fe23a7c24d278d1cf612693b88e1b4f344744707849a42da36cc24d21f91b1683c88e88d734c7447446b5a61a23a2354d2e711d1199e83388e88c831904474463ba61623a231cd2e311d118d61268eca8c6309348ac462f849a3cb22fec24d2119179692888e88b6748f44744541849a42b2297c24d23b914a612691e68a07093450a44f7849a457a273c24d0f19134e1268ed688ef09348ab4445849a4852221c24d208110ce1268e7e885f0934790441b849a1d3a202cec311d1100e1268eda88033bc447443ff849a3b621fec24d1da90fde1268eb887b70934740429b853623a214ec29d11d10a4614888e88393072447441d5849a075214ac29511d10a3614688e8853f0a7c4744299853223a2141c28311d10a1e14388e8851f0a3c4744293852623a214bc29711d10a2e14588e8817702ec4744289851223a2142c28511d10a0614088e884f309e4474427f84fe23a213ec27d11d102ce05988e8839f09340e741d1849a0742186c24d06190c3e126830e862309341884243849a090a1e8c62f11d10c0e18188e885fb0bf447443bd849a18ea124c24d04910aae15588e8854b0a9447441cb839623a21bbc63111d10a8615088e886d3093431a4343849a3a3217dc2fb11d102c605888e8816f02dc474423f847e23a217cc8a105f20c063b2871485f304f47d48f870e19091e46686c510e909160b782ff18de30ac799825718a908ae573826b15ed077627b835683af097c6b941cda076229a0e2c05f0fbd070e4338cdc836343ec0e6418d832e4af20b7c369194a30c41338c6e826f1c1c02f92750c96091a039c07302de139c02f88e90c5604dc7ed8061129a228c31c86c9031a24fc28083c71c7d063627384571a3d05be81a8934826f1d7c2fe83ff0f4a1e5c75f8403206a3f6c030806700be18e40bc861b22d239fc9ce85ad100501ce7ed894a80cf01cc1bb806680e701cc465406780be05bc0e1812d025e08ac0339011026e18e40c6830528fe0aa412285b72275063602f81c511d104de18581d680cf08ac0e1812f02de017ca3c80670a5a14bc0ee8447031a) (ReplayFast.packedGroup 6 0xa5605d81c905550a2627f84cd051219f434585530c7e1f4c030840525a60a5414d82df10590a6e63a8c79093e31ca14ac3e5052a0b7c412428981aa1f4c030828905360f8c1f283dd1a22221214dc3c31c650a2627f84cd0fa60f4c2aa8fbb0c7e0a2443487eb05be0a52144c0d51f760a2214ac6c91e950a2645187ef1049035620e84ff00c216349f0858311321d7c3cb87c30b46027c06a802f0a5a14c41a190cd20920a0c091824b08120df47e7424785120a541238a54852b099c1358a5885132a2452f82631541099627488b8848f09c45404217842e0bfc1349488842f0bfc637826f1855079651b8a3b03e228d20f1c5c31221078604a804f001d070e136897b056a25c20dfcafb198e09b463e416792ea274c4f9415d843e4bf2050c4b9093902761cf84b080ab0ccc4df401f8e820e84779401d803e0074170837707a20a6c14f805f00aa02841e6815d013a4b0c7c786b106ea059c3ae867d2431059e030864482bb0f340508055003e057400e82e106ee0f4414d829f052a017c04e816707f208d20b3cf8f06960fe4117409d82ce1d7433e8f970139059e03089670e221e0a0afd2d701ba126c78490ce8143007c00e83cd02bd01561e6801f003a0b841bb83d1053e015433e80a11f2e1c0c2b486b1213d057e74381490249028602a806100be1c4202ac05f052a0a6c170801d003e0ddc3ae805500c2070c0df838303ca408c12340559f1e0dec60c401f803a017c02a834906f6007402a829f05c20e5c4a180070f2247b4050837707a23e5c35892d1052a48e414a829f05360a24170866302ba00741cb80a1253601543c883492076250c1bb83d11f2e1ac4968800723da007c0f781670cfa07840f180f502be17b457a41e3852a0a7c14d828905c2198c0ae801d072e028494d80550f220d2481d837707a23e5c35892d102ce19f4215822f00f6078404080611051078625b883c82cf007402a83492076254a02ac01d072e4a6c0ae829b052a08b400e815d05360a540b3882100aa326a0b3c35b062d015602f815d05360a543e88061052a0a7c14d828905c205740508055003a0e5c02f816727fa1bbc33e86950cc6416c81d88bb02d648ac81b898d133a232445e84e5280d059e05086ef05c219f434a801d072e0574331828905360a7c14a805f00aa059c82d83230016001c8f6898d133a22f44db940708ca02220b3c8a507b1028602f80610e22057414d801d00be0e5c2098349052a0d6c11682e1082e05f42c9835d0976070c60c86b103323bcc0dc80a1241a45047d686aa82bb007402f815d03c6059c1cb94f482cf078c17081e1104e0574347867b003a0a2414a805f04ca085c1be829505120b8433d868f00be057413283cd02cd085e1a6831f042d09966f08e5d0566367a10bce8712cd07961a5831f02ce2aaa0dfc1bf12ce38520f1c2e10d1e326a0f0c15d05c21a3c00e829b00be16d42f883cd03874b0c1928c1907060d243c18167a046259a0aec2e10d1e19ec00e837707a20a6c7cb875d02ba1bec35892c30f2230620afcc29056630f20aecf9727650076170829b052a0074144815d0cfa30a461e82b31855057614d801d187d015666e8d0919da19f41598d06803b0a6c14a805f042e178c0ae81c300aa08bc1bd829b05c2018402f85890536085c2f1829503860154117806100be0b84371801d05120a7c361815f0bb2117c4a087111ebe1fb406e860e82bf178433e87be80ab05744bb829b00c2017c132815f02ce078402a81e5238e07a41ac83510bbe3c4c90c82d880ab07840ae897704ca059c0af82e100aa18e41ac81e31e261acc413463980be0dea0f0c2e10536018402f863903c2162231cc26502ba0dd44bb816702be0a6c030805f0c721c444998939228d18e62c891470666268a132c15d05c20a6c030805f04ca0df40ef8589904e3de416cc7110f7d09960ae805f0705070e00e815d12ee00a40b1895b02ba25dc0b18029003a085c170866305120a7c0e1833304ca0b642c482ad163d16262e681ff15a60adc3a687690bd2119415c905917610b666a582b31a690996170867d1a9a0b8433e81c305120ab413241c385120a540e183331a7636f41608d6c83870b8414d82950cfa254200ec01d05360a548cc401d803a0a7c91b806100be1c4414d897705120a7c1708639052a1a5408c804502ba058c33e82170bc6017c7bc882707060df482e8f5f08be162200ec21703fe038c144801d233e1d2c39380ad01220ccc62b415d842e0a2414d829f052a50dc44081c303fe00748cf80910e961c9c78e829b05c2018402f815d0b92209c7bc87111bfd05764bb829b052a085c2f182d9046a00a4116829f05c250dc44081ff233e1d343b486630bd2119483a815d02ca326c14d886d05c2018402f89610e2217747bc882685b30a5414f829b05c2085ca1b88810512070c0ff919f05661d343b4866300c2017c16c8dff0d2a19f43888f79104e17242f484e51c4526de45e899d280e26dc70d82c11b0d26de2358467152126766a88d4f09422c4a45ec7b10e8e3d1c8cf88bd162e0ab459248bd9e8e467c59a4217866622f410b82e105120a546dc8d810566380c33e8e04931b371c70b8b491b12128470f867f0566389a10bc2e10bae209c28b868f12ee0a6c02f8dff1266085c62e8167070522f61708289117a)) (q (ReplayFast.packedGroup 6 0x23699484d5033a1c1c9c794fd09ee111492f808d103e1354222870709ee023492f8cb889ab160c26a867886cb0d94770873f271d1f867448495205513568a681810485023626884d51d4202323edc7c303a11f4664b8c8d04ea2baa3e1c035006206723d2cd2304e239aa3cacc37197209c4650439f8a7614dc28c839e80af14c429a80568bb31764a7843f5a482539c13883f48f1f53843c7825f04e2338a3c7cda704ae34923aeca5304be297a1fac3f524811d5e1618cbe8e7b2d8c12e8da68e4f00a4757470b8b8600d40e847018e022ca413a8daa8e03097c12e8b688dff16a42d3853326951b9e38086ff0a6615a42d246e580be018415594a102f11b666d88e4b04ae34ba36aceb70f2d1b1e38383a50c7104a60948d0e8d87170c1de46b384a22cda330c25f16dd18e6383873d1e5e090a312c57f036705440d983ce8c33185c11243e987d22f0a2f6c00d000e02f22f3c1a70c6206722f0c3af0bc209a413182511852069c57245e198aa097412b8ae7034e30aa2efcbdd039e001c78c447f88fe34da2ecc5d904be095c68c45d999c209c46ce45ab919e00149d742459fc6413c1228697107e32a22c4c69f0d2203822b5c1451ff6003a23fc47f034e2caa2aac2011395149e75781a08a3732a46638271187d137604c945a814b02948a082a28973465c3cd44b7881a446a24cc9f1084d10763f0828682670034099407585f601d21bfc2fd06fd0f9e17e88f287b3396c0f14391a3160a8a1acc019121d0d5e1848916868b1ac41ab42d587a21262167c8fd05010aae1a2807284732bfc1524225a8b6017a0f1d115054106161a790fe82ef49a48448f53027a3a1ca3e83491d7a05b407f819d072e0612021d31f00724254070402180423f2424d89df02ee010c3f841778d9200842c18f651f92126c4ef89351fd620ec1f282df07861fda021c6190fd5008602180d50042107436f8239059e160c030858d078605dc1f380dd018e261c90b8bba82ef107436f8239059e228a070cb030555010e010841d0dbe08e4167818300c2010c88183b307a610641a480e10fe21b2425883c30f1e13a444e84ff1c19038620e86df04720b3c0308043220610640c183b3069200842c183c3100e05dc3f5855527c2428c34484ff0d4245349148d7080870384010841d0dbe08e4167818300c2010c9f086250d2a078c25c40c78dce208c06387f083c7160c030839d0f3e0e44a3a8f9d18dd010e07086c70042107436f8239059e078c27f80dd00861b9c16f8b7483c7107436f8239059e008407086c700c2078c02182df01ba1b9c1e18bae83c7107436f8239059e00841f280e10daa1b5c2bd86c70306160c0309191044a132c31f86e50fb63d649b890f703c508968c8924f26e2078c47582a70b8644520f1c8270546072c0f194750c7e3d2a070c57b0d8e008420e86df04720b3c0c185830d2e1a2c35093e101c214c42a984c710fe037402186e716fe2df424f8b8281c31a8475840438fd6208c1ec87f0804301842c18239229a02d42858eb10a62060c0d085e5269204c4091802101aa0ecc2bd90c322ea19f41d740218b0608e40c180610342142c8a69349015e3ac429685e5083a16341a1802106121a5c1c1880306b10086030841d0dbe08e41678583030606848a680af0bca16342858eb10a5a0d0c25c833f016a4d2409881230db2405407085350a6640d4331811b096e01648be85f7004246140f786df083a018458c91e309ba17342f387af1df240a402182d504490b3e0c1858300c216343cb875f08561ba47b680b90a164d243d28eb1113214b4167837d096e2c642d685af0cc2078a11cc5830dbe163428d87970ebe05f421586e90172142c3d28eb1047214b47478757096d146e28d85270ad61864424456b8a4e0ee4494452787ca1b7c20e888b0776105c293451ba69210ac28d456180c20e3228dc8a3121a16ac49443f987f20a82272c5690ad512e620c9068896f01842c6843310f63bd41de44b1a03a24d2215d01d085624d224ec17d0662444ca6d442b904a126c382842b10be4f8481184ff129a0f4c49f86c90f1d10ae21589270b064074030814f00ba158224dc42b124e01844a2442b8b06018402f870b11b61e52209ca7114a90c7618e837c880f44541fcc69705510f76153863122290f6609a9030844b0f641128a2d175a2e8410f8257171908961128ba3145e095c10d8b8e844b08641128a2904ae28aa1eccbaf146208945da439f80ae003a0f0c51b03c10d7697687e486b353dc1ac8cdd04e2362a1acc25704be34121abc3a929210c5e55286db15750b862038b31175a03a46e242d98ace4d6a073c0e705b22afc07a8b7485b303bc98d42898e0e134c9e040d58512027c06a84ff00c216349f0858305b20b842be92b70c763c6c87942e18b1a13fc144809f0b060b649f080d500c20bfc8d882e1030618ec13e81a5202a035a17fc29b098d0b8617f858d09fe0a2404f858305b24f8406a91b10c760b8406b42ff8b1a13fc144809f0b060b6406a91df01724ca427093c121de13fc341822f0dc63d6c9f080b90ffa0d5c84a82df150a2314543846715050b8680a86c485b31c1c1a1853711550a2627f806105121c1c26484cb08c2134c20d800527c2160c8898ede85130a2414fc4ff053714c4758428989fe132414484ff04ed) (ReplayFast.packedGroup 6 0x3b3c046826104ea361c12c8d84811b339c7678b451642096412f808c82f31d443b4846b0c562232081cce71d9e362c5a5825d1c224fbc081808e80030c6c000410384ba384412c8e190206200c0e78bdd182e20642d6800311ca177c3bc833f1df2076c0f48d54820711ac0f782071aaa17342f580ab88d61ed439080ab2a01015e02f805702aa040c21886e7048e1a340bc810f062105e602b805f020610c437381bb00c20aac0bc861d0ca90aae02b805f02aa040c21886e7048e1a34188417980ae05e402f8155048e040c21886e7061614043c488bf037601841b2424780ae040c21886fe8207015c02f817902aa200c081805700be05e40aa8803037600c41f685af03ba018402f82ab07b9077602f806111be160c29341798376015c02f8061060a038421e8027048e05540ee82ab02f107764ef91b303b90c160dd805700be018421886e702aa10d415483050a661afc2d4868d1d761404188443d8376017c03080e1054617f497986e4886b06ec02f806129f23f8a1f6c03108790f7612683ae80af0fb402b43d598ce05fc33c405780ae06ec2d781c524d6537402f409784ba31a202bc061088e015c0dd8061060a180202bcf5d012e015a182d26b00be13dc46e40978a5a017c030859110ba2b6401888d521720c1405e8583012e1bdc194405780ae1bec2bf867880af017c3ef8f5d1f5601842c185a70cf21f6c3e18fe11d5e081c02b439f8722187430882a286b31b543af43298882019c21f4307808a003a173c579008e3aba0cfc3d70ab505c63a1863f138d040e030819c80df14ec29682e7020605c403782e70af2159485383cb097606bc0cf8329034e20620d7c5192539040e0d7806f80de0a3c975806f00620b9c28c940d02620b9c0378103060e0ca44f9406f80de15e433c406f820615d40378453073e14dc1ac850d0a5a14e429d856d0a2a26c4267858700de114c1ea439f86b21a841ea4359940625f44c0849f12fd040e08185790aca0d649564373843a0c3a081c2e702061ca44fb410385ae01842ba85370d021a5c34c8309098e040a1acc63105210ca60b98efc85cf0b9c14782190aca3bf42bc880303410b9e10c82d7281e0a349f7880310020b9c1ac83290a2e146429b85390a7614b41b993eb072e0c9c1a5899b12f20af44b7435980de114c28b8519140a0d644b18a0d064e0d2c23589d103f6230a194d40f04320a345ee8005123e16bc130945b13350b9e40185170a320ca46bf835906e609844cd42d788ee0a42037c03900dd09663ec828c82cf02cc0074103927a282a037c06f0206096401582e7294e05740b342598a5a14dc24885bf091a0b5c081806f0af215940d282e703aa20046a085fb02ce205c8c4872904b10b9e2b2806f0af20b5c0d285170a321b1400e832905ce0d64252837392d20cd44b9435993260cd44f542e793220cd44f442d78aee15d428c85370aca14b401a813105ae1244a05937885af146401a813102c6269a081c06f0af2159408193ef0345040e08180350a6e14b4248821d27a9040e03785370a5a040c248878d052225ac4d984a5135d040e03785790aca4fbc0d2406f8a6e14b4037810315b20a3c975849080df00c428c85370a7614b4098806f01020b9c110849080df14640188131032a14dc2b2852d1dba4f543cf806f1ec1040e0d380310aee15d428b85370a5a0b5c248848d27aa17ec2df85f3041a17e4141862306b2040c058839e86b30d6483084c10f2e03721acc0b3073d0b5e29b852d160a122c08682d705320c1e2bc856503410b5e994839c848b03c416b8358837706ec02f83070c5e0f2c122837311d219621b9c3dd00ce06ec122805f120218ba122c1bb00be233c00680050c5e0f2c1ee824508620674a7e88e91cfa0dcc09843dd8376017c1ee83cb0c5d0f7602f8245042e0c1e0dd86170d86017a0ddc05f0376091418383dd048a0674183c1bb048a017c1e588e9060e170ca11847703aa001c0aa83290fc50c1e1228855037710d402f8817060e11dc4748437037510d602f84350b861f6c18394a0886b091421a46b396521acc5ab473f939627342c0426f8e7e4eb4137826919d91cfe5988b4104c62c02338c7ad02463f3a199cae106662ba221ec1d500bd091602f8671048a0c2ca504371a3de123a122c24506e219c421b843d195200bc94681a7107e017a122c3710ce210dc21889fb251e0dc4338843700be52844fd82d3034e0912338c73f13f619c239fc73f032a069c7fc805e882700bc02f8c670bda3f6c37241598826098c0ac473f93f61cfa3f2c34b23891cfe1b8873f034e10e43bb473f86e2017c0aa858b1b2d05660ac8a5486e327ec1b846598cb21eb21b8c3710ce3069c338437193f6069c39f837108811cfe0d382ec8ce3019c1b585e100bd19669fa8fce8bc31784338436b8872019c1b5805e88771324265845f0d161962033c067087a10ec45745039366265c13889aa886b054402f41b58e0e061c24a83f70369019e21d8067060e1a5c21a805f1dba0d9221ac05f060e2382046ce1104c22d02033c43b00ce1f0ca53805e80cf10d4033805f011a081c90243658caa017a046c43b00be1f0c5ee4067886a10ec02f808d00ce0c148f48503033a4e3ca7e408da34a3bbc21a843d0876017c1889329043606741b2808d025a22542198f1929f9))) (q (q (ReplayFast.packedGroup 6 0x30e419e8bea800305cc00081770e520bf41c14293925a30da0b9c72900020a4c00e86a115d6325c2518c92800305ac394869702e60edc1ff874112c210141768000880b0e841cd870717ea21b4779400182d600021ffcedd11c200021f5c17707050d0653b8261144105ce394869702ee0d040b9837d0e521d0403094730e210ede394874102ee0184388947306f905ce3a08173284a0e6c482438fa226516a0b9c19502e6325a1a0c7290d2e08643168c96863305dc18c837d00c23d7c38843198a720c64206872902d63f1c88d91f7224e051c329867d0d161a241a083cd09ce40440004341a26e20945758c6d01ea324a18cc17702fa41cc0309109124e225c47d87b7121908e605d81c904710bc65c08b850cca2e0a0ecc4611e1905de493816b00c21c5438885df204604f41788fc70dea1d0444b890d003a408c1e983b702ee23ec365866306324e4c3b5876d0eb61d8c7ac8341071e1b748bf860d11960764160903905fa37c20bbc2d30d4e1344169907f017e0b7c412817707d649a42a5893f126a166424b84b886eb1a248d88404866b2a4c8d48a56866752cc11742cf8432200a155cc7f066a2f8a122c39b059d076e00c846b00821c740ed410387360ffc081420d9d7e05f4a6d922320224bd40d140578e12015a0e6c193033602cc999416b80c205ac12281cd06ea083405c83330e2a1a6c08e8b0517ea0dd40e6820d0172091403087150d3604745828119008a1c4419982ab081e05ac20585ef0be245f2205cf7900aa2fd47d2853d0b710cce15581cd041a02e41ba824500c20e0c38a822919ad0aae0e6820d01720dd400e83cd048a018438a869b0d724d1408e85770231083610682ab048a177c12280610e2205ac7af837b044221f40ca833285570914030820d0e2205ac15585df10fa3d7c110837a85570914207820d00c21c540b5837521b61a6c8cc882501ea102a106c40f048a05ac030841d1ef21c54155820d0b7217c4a0d8904841b06541228061039a1c5428a86830b220dd4207801d02d61b44919853d041a0a043e6848d16262d341608b20891b12342528dc91c560acc6c5448d9b86361c1598e1a85570914030871502d610747bc840f091a0aac2dc448d82d607345fa8299091a007440c85f11dee13da155c1cd02d62fd4140824500c21c54341801d0532107432b82ab26d514560b58f790b22073400e937d0bf61b4429f8bf510320a6477b85148a7f0dd40e6816b283614f60ca801d10da0a943108ef28a2b123427bc4a50a2910761228538881f16fc0b58905081e064412280610e221c542fb837b20e6177a207c5bf02d621f20e6c24503990dd61228061268109160b5805f0872019c12283750ff60dd412280670872017c0b588a909ed0dd602f89f5048a019c21c805f0ff205ae0b5805f08720f2c033824509760dd416783ff081e065429f841c881f12ec20792c30d622024779440f8a7a299a1bac16b048a019c21c805f23fe16fc2fc888282d705ac0e6c5390e521a0c3a091f70bbd05ae29c83cd0ac20dd42ef9023081e3e3c0b581cc8aef48cc582918d054905ae582816a86eb018438a86830d360f3429c837506f608a4921852707a6246c41283b7124e3dec44b43758ac2018438a86830d364d041e6853906920dd429390230d9e1b4474c92c326fa15da2efc8a30272249a2bbc00d00162b7405c87cb01ae50bc412456180c21c5434183cd0a7215841c1837d0692490c29345618a720f3400e806126821c543418561079a229c167856c8ac34b0c0ca85610b6208e486d856d98da32641598c588ac312ec2c881230322066474c87d48ab70184491453f937e0cf44c7453d867a205229cc0610e2114ce0c29098824f049c125417985d605e2296c7f30a91149e38192192785145660983351bf51406009898489ef2064246826d180912362468ad6848b1a3c40b405580aa279a047c26d04d2094c7268db3048a00d49d8808e848b09b43ec8e6703aa2f742df8e771c5a05741048abb048a35a2246c3351679111e22388190412123460d82b517fd123619a8d49056a3802223cc07066a36ea220c09f012a08e221fcc9f194e29046518c6f0e562de204ec399073602721fec19502e50d762c180610b1a02e42f281a30af215fc1ae82a10f8601842c180b9034605fc320803b02610a86150949301c10d7617d835d0b06179417d856086bb0e0c01dc7650076249c010894c868b0d142c042498b064c92090c5af0491016e1ae802102420ff440e805b10b110f601888ea886b1b64188825f04e233a2218c557091e124c29e879884af53cc3ae827104ae29f21fec53f104905a6350869702d10fb627488c681d32e1c0748afa87bb0dec1d6404b8056022c04185050aa6012a1d6c67110250dbe4fe89cb04e2284a1b2c37b0e310c6e68686a11a290c4672286d8860b2c541668b5a8557159c9f342598da60ea4388852a847713b440841cf9a5a33640fd8a6282f324642788914820721ac1d6408f9c0e0cd4612408d86f61f041c140019d9e0dbc67381030002023c9f7808d1642097c5a0408d84c209d46c24001820602346738ecf000212945898207039e2a7c5ee40018206023400c8ecf0b9a01040bc81db067e0964590825f0c1a0af411d8b4116860ff40008b3c84b3040c252808c848f019c3b3408d99ce) (ReplayFast.packedGroup 6 0x3bf40d383fd184908b61308c250942308c34c94a084570f340468001284603f20efc3cd03be08ac0ca9423011d08ae0ef81dd079a02340008c03288a30220efc1dd079a0234000801d032a300c3e38c0883bb077c1e6808d00020f240ee812b00021ddc112c0010b86247c64d41df825600040ee81a70eed07761e68001011a03f20dfc05f011a000407e81a7037e326a0e6c1a701f907160468001038906fe21b808d000231a461f824f18f9067e0138095060d0666085830c8323000457d401d811a00041c9801d0549028e10f9502811b02341e680a2824f073473c8e770cd237ca051c08d050200040c880a30332077460c40a3814600040468281127606fc4fc819e8147028c09341dd800215a40cc81dd0b6e1abc125800d0646250c37e8f8303bd0776046828100be0004192879109be0d3c37e81dc837f0004046828112764adc02f8225033e15c40df419fa56e067c38d85810d9e1002112c0011f1e4b0c1a486b104490646000808d050224ec02f8643126606440cc871b000a027c24e85de844b241c2c041df811a0a0402f8001082e07764b38782837f000439f833d132902360df8741011a537412185b7001a4faa046c08d086e206c482408d83ba02343a041dd910e0ba41e58895161506fe1e5808d87360234155808d03ba0a042d5819505021f640009234811b077414085ab011a0654167808f800206fa046c1dd050216ac1cd8001011a0f7c485408d83ba0a040ae839b0732000404789091dde08641c1909901190776000839b0f7d073622d8df70cca19cc6fc41c3806a502a0c5c3730521007e2c1801e80af015c01d41559f9217b2030c19d2992068a02bc15500be015c2fc80550376018428d415580c201544ef90a70b06015c02f858d033a068c8a684330c4904e600687070c720fdc0c5858080e7185c1b4405780aa017c09c8155006a015c0398c670bda0f520aac13900ae01cc03087c303ba067209cc1bb00aa05542c185b100c246ac00f90a70b4e171c09c85890d3e104c5f941558b0643b403092d282730154876805f00c216343028155065204e47f141af96aa1cf413a825f164d05ee3a28a4682f3000464d41779cce19cc732416b82d6291c728846b1ca905ae0b58aa708da394a0b5c4690e6d04e6363805e813b16bc46a40678d6649f46bb4055813a04e404c806700be000430c816f00620154112413980ce017c00085e08207040c09c826904ba315209cd07718dd040e8298ae6813b000402f8067037601e603c8ca518f209a457b407980f209d4115407998de09b457640558b5e075200fced10342048c87940158da61d3a000c00107960054000843900ce017c0ca801f28460f6ca6e8ce6803f007c000843900ce017c0dd87f8803f00540ca81990002019c02f92c309761ac41b5817b02050056000843900ce005440b867d114e0aac122856c802b000421c805f114e0aac12294568003000403c801f002a04e4155824500aa069ca2b40559106015401594a680ab0274441401580f2015410f8001002a00742d5809da94209cc1ce401580f2015410f8209003e07bc000816b002a1d0404e8245073218b4223409d8fb2523416187570b2a313c65985cd0ef50056030871500f20a0400a80550412027200ac17706fa01e402a821f0412007c000831902d6018438a87110cc61a9c32981af1a7a193c0e585c5002a106c273811d03350056247948d05861f748b587570b2a313ca208179002a15720d7c21f0e820a6448d80dd0337183c412401f803e01e40bb938e813b000434487f4803f01e40bb81af28460154000801f041231b464b819b013a0a020cdc05500f2007c104942300020c6421081cb0386066c0ef81cd082e1bd42b641cd8632066c0308c8f12ce3de47d292190c9e1c520e1c0790002508c0e1401f80f205dc0d794230002073400f81c388420f3200fd42305021c1c1cc8195003e26840e189b4839b018438880790e820a0402a81cb0002018438a93690fe904ce0998130833713142088c8e813b1d040ca888304da06641d0896d013901e603c812b068a066c0e683cd1fd9073603c816b000201540cd8235005208b403087110e2a0d140bb81df039a0a1c1e68131001a048c354840a839b00740ca82a483370d141e6817706fa0184388859100f20d1400e8055000205ac0ca82a503360d4437792b7045e4fec779419b868a00740008079032a0a94030871102ee0df436091130327092c32f873080f30d140bb8061079a21f403c8287114e2b7438a871106fa0d2490c83750d12161c49e829280f30d1443e88a700c21c442c8801d00020a940c9819b016601e402a8239079a12ec0bb816b06fa0d341a5834f069208bc190800b1d3248642c381cc8643018438885910e2a12ec000817702d6003c042832108e2171c32785270d4e15ec23a84850dd50e3e08e91bd02310d161a2887d076e0e3c3a08397073630cc1578c28876f0d1443e838f049e0d143a0839b1d2d0e3e1a2800118560cf45ef43458002065484087ff0c2e05dc1c7419f89760d1202ac05502730c640bb83cd027101561f580010e82067c02a88e108ee339a02ad08107360154202419f832a3b744534139833e20dc09c884c833f01840cf855b0272227a0cfc54f076e22440cf8888876f04e49b9890285db158c2b28c5c82e7)) (q (ReplayFast.packedGroup 6 0x6740d18565203d01c6000930e80db0d441ad890480c700046ad84a3162900f60008d131c82391c8708aa2802f000403880170ca60e7c80580dc802f0004151803d0882038400a80170dbe198c0ee806300da024c06e84a9194e000430585cf0572192454092810f75024e8fb80010546024c82d8017002a017c1b240938da624ba01ec00100e2053c07080150546005c01e812880c71dc491492d7245a1a9c2b785f5026d00f60008653235e48a489b8d5f1a7e3344534803d0d12018c07b8d5a80e300041518017012601c4094c0c723aa138425a892f20b5031e0008c488127000407080170d9a005402f82a3046e01b403880931bae2a04253833f07021ad2049c001249501c600080e10546194c1cf80dd226e103400187e080db000468a8cef0572344c37a82b51a15005e000822d00da04a41518099002a005c1cf8071052a060c0498001018e2de20c9c0011951024e20681c080e3192c06e81e1081a1a0c2fb8346802f0004116806d02520a8c0c981e10d4e08ac00a809903de077414a850f08ca005c038847d012608ec15d8b908477000411d82bb178108ee00091b90f621d1c8d394ca812700046778dd301262a02038c00108ca07740388cef1b9e374c9638f4680e30aec000807117210786914833280e300040128bbc802f00042328dd7002e48a40388bc5001e19c410a82b71ab9005e0008d131bae07bc1178aa303c2469c00b8bc50e961c849d34193845601b42fd850f000208b42fd85bd03ba327c0c6c001093e328209bc24b1f2e3e82036c06d0253005417e406d800204a4a3b8653045a0a8c04c806d031a04dc8528e9d0a861afc35d84cd0b0a16e434d9096826f0004115822d025201b415194770ca604dc2a186bf0d761bcc2c285b90bee460209bc099031a04dc996865328ee16449d98193099a4b6c34d85670aea1c1c11782350476014c2a493a90f0108ee00081ed0b5a41ac21f41938ca602640c693b307464cb482285910a62151429b845f0a5a08bc2fb869b05123de447b418d8ca6092c95b861f0b0a132c2a184610df6064c34d822f046a0d44970406d80020a8c04c94770ca6164401388d700be01b412592b70c3e161429885430a6e11840c9818d010a20149ff406d8002017c1518653265a0b5411d82290d4a09142d8806d074639f485287810a86159c96d406d83064cb4a3b806c848b060c369932d0ca651dc7cb8703074601b6122800f00da0df2122c00b010a090e7b0923084770b54369932d0ca60f9c7cb870307462412094c0010ca608b404a812905fa0a8c11d824323ee4b5a121d32d048a0bf4121822e848b1b4c8a7840d09c1090e16a86d30ca617c42fb8f970b721c0c1d18f788477000409482fd0546017c11680950ca624bc95b823b23be4ce4224822f0d361484a38423b800204a417e82a3231a4adc49780010ca6416c2db82fd045a164414a91530a3206341928bf28253000411680950ca612a40f786df0cc6077411d844506220a8c295860b0d421a743c781290b9619243dd87b3237211b412b8027017908ee04a8239249e02f211cc001095908b600080e1032a0bf2115c7d30e0a10ac00080dd018e2f1a112c0550e1d06de04f81b7074a1c6a107c529050507760008ca4837f000405c8637020254141de86970c2e07720c8c001015e043c184830b017207542fc836f0a5606440df945b0e0e0fdc35185b7031a1eb41ee8383190648ca0eac001017216bc0ea94b706123b747f18001020216bca5b80b90d0207761e38d9b178e0b1c72741d583aa16bc05794ac83ab000423f80b8839b000418e8670837f0004295841b105506ee0008ca282df000401881d50b5e13742f040ed80020eba06bc0011b2d0056000819502b600549468fe2802b00040ca88df0bda06fc0ad830d03de06ec350869d0d1605bc3318033005e009c2478bf30f5a083c00a8843086a04a43c7825708da172c2f487af0f52250c2ec80d70476073407684a9284e0fd20e6c3e505960b14324860b1a71035e40583d7101d005600081bf02b60c340ca802f0f5a083c5f980270022001446f81bb0d421a74345816f0cc609643888591039a103406b81dd282a00520eec001086a04a43c7825708da0fd407682c70aba18b469c41cd8bda073200ac0010306026400a83a30c6a065c5f94191800227fa0b7c1950b0605bc2c6862d03220264509834282df06540ee80010c5a0894350816e844b00042c1858d0f1e282404c834283bb06fc0ee88250b061364490921f0c8d07761e2862d0e9107369109428838b0c7c9ce41bf80aa06ee000851a832b00041e74191800214aa0bcc0011fc5056e000816e811b02346d98275165d023e0008654811b0974330401d8f460cd2000c08d02f20074054815b003a02a40bc805f000210dc0474001800208940e28178800300740bc805f000206541298dca803b05e402f801d039a0642047c1bb011d00760bc8001037e007421b8b4e837f06fc0bc415b82b600720cac08d000236320bcc179011a00040ee8195051a31a463e82b1055a0abc5c38c53210e32ba0efc0910a0106560ca808d00021ddc63487bf1f1e0d2c1a48c53057a32ba0eec1950e8107360468001039906560468001079a077c0ee81950fad077600081dd17dd077e0ef81dd079a023400087d90456300c60f822d15be) (ReplayFast.packedGroup 6 0x13fc34b867d09560a6c2e187e703c50a6e27f829a85b313fc16c85c3092a0a6e1de829b20910b6602a8fbb0d2e19f427f81e306ba185ca2d87e7000a00348a140dd8d0203720e2c4ff038a03fc2d482d90b4d071602a84ff218e24c412683d1052e00ec27f86ab0ca2209401390c701164164a42849b0b720d1c0e283ca868f01543e9841712ce13fc6f08bc901de3962126d3e10885025e04b8afa83671f640f1413780aa1c42040c4b90fb20cf409b81a306e21f640d984b904560cf409b81a3049a0d1c04041b393320ce41a2408189721f6419e8137034606cc3cc8509010109363ec92c30b6e09348f78178826f15e42b9857f026d06ce3ec833d006e06cc2d8845083671f6419e822b09723b4496181a3293e05e427b83dd075218d2040c7d9067a103c11584b901023b449618e7d03460d240d98371a3de13da0d9c1b30ae20d1e1d4873902f106ce0d184ad0c6a27ec1ee40818fb20cf411584b90a2e1ac40408573026f060c0c781b2810301543ec822b0d6216dc28b833d081e12e40d180811a7a09340f081790d2642a41b8408180aa12e40d1813706fa17ec040839508610cf6272834d067a0d1a272c33906762f6225cc4b90b8e13940cb83f709ca12e42e78179013214e22e7c2191db9139625c8129032a200c10c84e48b9b12e42e3d4a10d2e17161e38192897312e40b7c15b02de01e225cc1e1097216f64fd821680b7015402d45b388be1a5452340a7801e3c342d9823f014d01f603e89348b570154186827882b305642ccc48f126916566618cbd08ce32d22c4c4b50d2a00022c3c5c30c6514dea5083c50a6d161631d842a8aef02cc456456f85be15ba29ec0bf0a7915d633183c50c5252840ee456f8e6a44ca2b6c0551e824cb438a41678176059a2b0c055290d0ffe1e182ce84db1a3c348826c87af009c01580e082b30ffc1eb846d02b200022adc183259115361a6830701c20c74347867d03760d940ff8ad322523c121adc33906b507ae1a58f1103d509b61cf825908d209b22a1c4dd1e0114fe19d8c108a7b05f40e0435b86b60cec5fd405f80be16ac06e43cb83060f2a253c0551245125602a835c861f0154187437b80aa0dea1bcc3c3032506d602a83788313447c8dc4187a24e061c0da8f83092a06242534539919e0f1c29bc62d03b914b616f83e30a99104602a84108a5715a42bf81a28477200c0a6423781ba14ac11b823b06b508de11b92b28a57092c11b8df68a4f162c076452196de2f5c0728aba8a37132c20940018002212a00fc001003d040e000810280f3000403c406180020182106c0010419019e00080668543000415043ad80020eb20acc00102b105a6000816884df000413741af800206ba182c00106090c6e000831a84930004124451580023b9a0d9c0010365143e0008794842f000410b45038002162214ac0010529140600094a489ef000428142578002095a18bc001062d0fa600083e889cb00043e840a580020292021c001008513860008bbe89bf00043c744d58002135226ec0010f85132e00084e4898b0004a7e44bb80024dea25cc0010bcd101e000840687f300041fc42558002095225ac0010e7512b60009102895300043cf41d78002075a253c0010f3906c600081b08943000440f4497800220ba246c00121951216000871886ff00041bf447f800223c2238c00117ed117e000880c88b7000443c4447800223ba220c001299d10fe00090b2887300044694437800253fa21ac00122ed10ce00087b888430004a61441f8002522a20ec0011169106e0008b08882700048a6440f800222ba205c001116d0e36000838c87b300041ec42a780020a9a202c00121611006000926e87ff00046ba438b80020e2a1fec001214d0fde00093b687eb000438640e1800203821f5c001083d0f9e00092d287cb000433343df800243ca1eec0011f690f6e00089d687af00048c2439180020e421eac00120d10f3e000914883c700040f143cd80023dc21e5c0011d690ede0008b14876700045ab43b180022d421d7c00116a50eae0008bbc874b000470543a1800238ba1cfc0011c750e760008d90873700046e743998002327a1cbc0011c6d0e4e0008d588703000471c4375800239021b9c00115450dbe0008b5a86d70004727436980022f121b2c001194d0d6e0008d1486a3000466f42a980020aa21a6c00118610a8e00082a2868f00045f24345800226b20d1c0010345069600081a4834300040d0434380020ec219ac0011c790cce0008dd286530004707432580023742191c0011ab50c860008a1e863b0004576431980022a72188c001173d0c2e0008a68860f000463742e98002290216ac0011c190b3e0008c8c8597000459942c380022a0215ec001158d0aee00083b2856b00041d542b180023662157c0011b250aae0008ba4854b000462d429980023652149c0011b350a360008a74850f0004518428180022de213ac0011b8109ce0008b5c84db0004721426780023922130c0011abd09760008e1284b30004552424f80022f1a125c0011bb109160008e328477099c0ee405f800211fa02ac0550002017c1e38ca8813b0274126423784d61af2046c001011a3752116c001194108ae00090e683c300042f04151800205420cec68b27ad04de000837b115d04a6000819c81bb00049d140938002)))) (q (q (q (ReplayFast.packedGroup 6 0x40b481580b900e2069c46780d680e3029401c89f5091e01c2052c5190b26029415181b710ea0e8c0cb87aa81ff142449a40dda4ce3e7c0a18e8f0919035606a830d08062bd4087810b091e24d406e80ff08d232c207fc0d5061a2bd40878cb681bb03541868af50216292206ac28f15e9032e5bd80e515dd025607092a303c50216013812880df0f0c14e81928097154c49a403b826e064a004c0030012013c0e0401f89fe012c00f803b010a209404a8eb100de12542988707098d0256151810b0551021625880e308ca025406a803b00961f4c27f80570856022c867831f046a09dc144813507f60bf414a90bb010a1b240b840958076007c02584ff05460aa412682fd034900ee01d80d506b901be24a92ef09a900ee00f804b055213fc01d909500661164370403b803e012c151803b05fa0c0c179868b0d3a4c2449a82a90fa613fc02b80b3017610ac9e081550af615f425682bb039a0a7c098930280774c2449a801f0096095c00f804b05520a8c27f801509be0404236846909561a1c13d401f8b06012c3e984ff012a007c03780cb01ba0a3c35380570856193426191df26723d6c01c893502aa060c9b881cb053e218401d40dd80960254065801f00ae10ac07f81391eb601140af92a501b904e6065801f0856493c02b905908a624d4065842b012a13fc3e9841302a903fe065842b00ae007c04a84ff0fa64c5401c8f1b249e24d482c81550262092206ec68b054d032e24a806f803e025427f806f019603fc80e83e700e324d40388000819701bc00f8095009613fc02d8309020a100c7ad85a3126a14c40659049085d01be00f8095009613fc21e805b061a086c7ad84ff0096025400f843d00b60c3410d806f0b1a24d422994ab019700040d7870108ce11b41a08aac80b71a9c27382a6803f13fc09c8199003e209402d803127c202f47a290cf09c201c61e0835c80b7007c4128199012a012c27f81390d4e193415392b51162516c22c8057219d007e02d8095009613fc09c86a700e21f4c08c8913201a046c374807b00d23c342d18531099215ec25d80dd003d016e0cc84ff0272016c4898bdc80b7025427f80cb00b5066603885850389015602a8198839b01540e642ed80aa0bb20c5c05503150fbe02a8cfc86030154180407780aa01da1f6c05507dd0f9602a875287bb015433543db80aa1912189c05506250f4602a94ae875301547d143a780aa0e9a1cac05521210e0e02a932286ff01541ed430d80aa0c3218ac05506290df602a891c86e30154447435d80aa249a1a3c0550e290d0e02a88c0863f015442842ff80aa213a170c05510890b6602a8852853f01541c1429d80aa1c4a14dc055082d09de02a889084cb0154419425580aa105211ac0551255076602a88f483af015449241c5812a012c27f81390d4e193403881c5039607240eb84c903b24dc20ebc05500e2025402584ff02721a9c32881c50f92072c75987d30afa037406a8926838b025427f80cb092a016e49a84ff104a06949e5803b80aa20943e984ff0076016c52383ed004209920d2c0550076022a09cc07109fe1f4c0d2813903ae09e402a803b0306071436241d780aa04e427f87d300e20694037858d0076060c1248635038b4e3c15d413989fe1f4c03881a500de1634018828f02724c9a0d2c57b0dae132421d90d6827313fc7e4868b095501c603884ff02721a2c2d3413989fe12aa038c09509fe012c3e986a70ca201c4153921b0efd01c602584ff0fa6517403880551132259c20b81d680e3025427f945d00e2032c2298055126a012c3e984ff00760f9444c808b02a9032e22c85531dee122a038d01d00aa114c49a8095009613fc353837f28ba19443e9803b07ca22644b38155082e504405193350a7e01c204ac4ff034a025406588250272088c10e942e827316fc30194d50baa1332065c095034a16fc27f92010c060c24111811a812b13fc04a86830b4d025627f80950b4614c424684c6812b032c27f809508563c6c224857d00aa00ec1ef40cb80aa012c2c681c50062032c09c825506b904e628c81390505071627f81c5160a04720e2c69d0b4d06967b2868309fe116426385fb231e15f42fd941b0349012e27f804b0d1e19ec2d485a70a6239ca0aac055082e259c0b540dd80aa0aec1a1831f0831012e27f88d9009619f424684ff05fd012e33e869700963d6c27f949f01ba27ec0ac950b0c2a0bfa06ec0550cfa13fc06e8095053e131c2b3857b0afa02ec05c803b085605540d081c5046a209c80a9458846b4ce4a2f41c5809602e434b829d00aa00ec7ad87d3273a08d402d8a3e82ab13fc33e829f04ee131a06ec4ff0cfa12aa025c05509fe012c01380dd0cfa05540e2803b0109071602580dd0cfa07141bb90c6838b13fc0aa8027049a23ac7ab415581fe12aa06ec04b09fe03740e290c7053a162c1268155220e47cc29885a881bb13fc1bb8155033e3a7c7dd824c809713fc16c80dd06ee0a6c863804b05c2433c04582fd0d56078c32f933504910b8627f9396809703741bb940905b252a402a84ff0056431c412803b0096416410f82e08537015406e837705b213fc33e829b005600ec8638085810a416423084cc85371a5c33e80dd05b213fc0f184ab008a3b1c2c292a481bb13fc14d85a90b4e14c42b39049098e0ef42e180dc8537) (ReplayFast.packedGroup 6 0x2ab412f8a76811302d422a405b8606043c02d8089053602341e38244821f043c09c80fd060504e6087830306120644470814c821f043c18189fb0972104a097d17b0325043e18482d706061f5c0ea81be815705ac2cc408da3860fb41ee408986060c240468787078e0222046c37b078e0972044c01502160234a5487d680b70c0c18480710252200c02d808900e204a418183090552111421790891eda16dc0da83ac80b701c40948303061211dc844805a81130c0c184808908ee02aa044c30900e204a418180890d4208ea044c30300e20c2475e811520fe3afc094855f011206542a28535080614bc24540ab80e21a6408a810502161a6434b8303061202ac29a8545027a1f5c30b88cf29ae4bfc1de40aba416125a02dc6990606016c082922300ef4284094405b822a468c0a8403f867e293c6298cc303b632d2012cde308d637a200cc30705d2080c0dd401580b6009400c801515b200040878561004a005400c805b15b200040878139061900560128019002a52e401f8687083e16ec47c403f804a006400a805b0002043c3468560802b009400c805b00ee0004087803f13f600542b04077804a02ac03b8560815700fc0128019025e27ec109810100b60d9405583ab059a0e4a097c15f032502ae0ee810f031900fe055803f004a158401f9505003102ae1a68019004a077412d82930156043c12340ab83ba096c02d8171055d006600c80ab2941006600c819481570064012803f01561a840a640ab803200fc012805b00021a740a6403f80b602ac012401980b6009400c803f01571a643498000807f00940b28019007e062c02d80250002170c2b08109062247d446882ab05820da201fc0190b86059402d803f0156000446880c7059a0afc15840ab8032062c012403fa3120066174816500b605a401281dd000202ac0c9804300320ebc1c983970ac207ec0208013126a038c08484fd03120eac1648381033a0e8200cc9350ac2038c08484fd094a006415e83b3076e00fc0fd818905920dbc0ce83b08157016c0b48001004a1a3435081dd02ca0ba40c1812f073e099c139826106d602ac8dc4169804a01dc0aa802482cb0094777841f004a081c02d830f0a821a640004155843a0c3a09cc1ef040e086410e801704b9016e040805b11ce077202dc081294100960b7802523de016a033c4911269016e0b7802500b6541402d816f004a029449a850926da019c3b0800113b608da02dc05b0271050e210830680b705bc012805b294205ba02dc69500b504e6412822d05d203dc183406780021d84294402580f200940f1813908a604e449a802502aa019c01e816508d605a209cc14302721424a504143828605560128155294105a61908253051905961d782530739055634783c8828700040d98025a942050c09c802502aa142449a823708a602920aac11709ce1aaa012c14302721a5401241438c2e04e43f381170d22219a09cc82500f210fc3f3810280c7015c432405b904a092c12c823701d610f4127404385d206ec2358398802f005c3508689080100f616181550665009608b87e700b5005e01e8017023a00040af822f08a61d6405c4017800200e401e882509c21104021822f004a005c09b4043807a0004021803d206a154c249845d104a1384220801f085646d201ec68b0d2e018c0b2830d03ba05a4232814302ca0c3441281dd0336031c079813906de0a3c01e413981e604e41d9827d05820a6209cd0e10271066e186832306ea0cd48dc82c10f620abc3a385ab234e0c6a0c1c26704b207ec130416982d2113c0004169800200cc21b882482cb000404082fc82870c2c1b9831909460b04190827d051904e621b828f04fa00f41608350825f020425a406386120c0c000840301c6198c0af868b0d2e0aa40b4841b00c610bc09485af2221018e0ee8063025e0fa4236830500261572097c30b06e60b3414340778d3a064a028c2e9065e28f2005c12f071a01dc0a18139026e060c094805100521234098800b001a047c80b94c110e63f1c172838e8287050c097812900a200a403b8165027204dc2c8835d07d61bcc17381a30aca21dc0cd823f036209ba0cdc12f0719060e03b8347027304bc64d40e78232039c412412f80a2024e280829e80a304e414f8113025204b40978143219a01440d2819b0826060c2b180930a6613141aa837a833711fca4d918c83031a5414e41398226050c09c81290302066a0d2c1b10fce03820cdc44507e906061d1840a82870f6426e81e282730fac1ae412181c23b1c0f141138226066a03bc6790af201dc0c185830b1a15fc150808b89ba015c2c1806080ef060c0c0812907c2137438581d102420a9a012c15f028620941838025086a0ba4210869500ee0a2c15282ad018e3e9c1598364804b057c0a18307104a0094347808b050203bc965822c81171a3c013830125290096012815f281224d4045813500ae4d0a012c15f28120e642c5834d02860c1c09c8465004a050c46b819882bf057c05c8199034a27ec0ad41a5817202d45ee41998a4e035a0b8c49f0739057e087810b016a02e41e886970d3a107c00094eb296d0556235839a82870c3414b4139869a07fc0dd4135845a0e6423381ba815f0e9416a84670651029613685888003123c000893480e302bc05a88ad29b63a3c08080d10c36)) (q (ReplayFast.packedGroup 6 0x816015808703de04643f28205067607d606381f9037504660b1829e805731dc08c946f188607d4615802b03de3bfc127cf9d060d0936070876f0489046608c81cd810e07bc1a581cd23a20b6a043cc6d277607bc04382478b16002a043d3bb03de325c64a81f905a2311c0248087238e09140868aeb233a12946484087a77607bc64a82d1005607e46238049134e26a40418087021e091c0f78c9503f2311c79c82d0848f17740a091d0848b10a4353806281d70e2c15a890c813b02744af918c813b03ac024800b004e02747998099001e056c0bf8083017103ae5bb8c6b147a044c075809d1e66056c05c41ff995630cc0ff8c7084870dfc1a289a5070e243211dc03f015202ec059853d22dd075e36085910ad500b601681b282eb277429181750152068a0d4c6a1041905c63478b0501c105a607f806282bf0f1c00a414f807e408c1e98f7a80df0bf4031c14f00c601bc0eb414f83ae057c0d4814f05f20de20a7c1d702d20b7c0eb814f10ca0f4c031894f0ee6109a0a7c15f1ebe018c4a7815f204621942a781d702d223fc2cd87a70eea44c2031c06302be1e5c3af802f0256160c0be81d702d2053c1ef817102460f4c115823b051e04640b482df03ad08ee17583c1002a016424c4169807e057e0eb816902be075a071c0e32095021e07180868467038c288421d81c65272041c0e3010502f607180bc8433038c28940d981c6036206dc0e301b5084e0719404841b038c18a420781c60c3208ec11d1049045608a88248237046c41241918322209207fc0ff104901fe03f882480d701ac412407d80fa209205cc0b91049042608488248203040441241fb8a162092085c10b10490436086882483bf0bec412406980d22092058c0b1104902de05b8824820b0414412403f807e209202ac0551049033606681ba8197032c11641db8ae60b9a04bc097032505fe0bf824283ab52e421c41d185ba09ca0ccc1990205073e12981de811b0f9404641cd8412257204ec09d0505071620383f8837f00fc215408788ca021a0dbc465089906ce232844e835f119430241a589f624d20cdc47b1269065623e8934832313f449a418d88ea24d20c5c46f126906262fd893480ff01fc49a4183889624d20c0c489126905ee23c893480d701ac49a417988ba24d20b8d127026105ae11492ca82bf22840af80570fde21920afc82502be05a61a3837882bf14dc24a401783de064c167821f0412088400b40af815e2aca0abc1cf09c608040ab4159a65e1a6c16d41558cc60d1a0a6c9350a0e209209cc505126901ee03d882482432d7c9c08bc88223044463d4117822e209208ccc6b065e0c1a088ca4d01e22be2083ca3b285603cc57340dd93f6056206ac78b08ce11b453b40d19b4a368c2348a7a804b123c49a80d101aa009454240d588ce11b454140d1891e24d46f48a8708d23792067c2631869033661c826318ed032e61b826318e903260658a42815f39bc2358e60814b0ea414e407589f224d2038c01f0e0a251a01fc0710252029402a9089027200fc7af9113273a02bc11c8fc700ea40aa057c07102fa19e40d180a500aa00fc7af812921124e7464d813906ae15648899043126a10b42b28ebf0b26121401a80cd093a40aca0e86f30a92118c2f88233020e02bc053c3c306b902960388129007e42247af939d00e205f433c8347193500fe1ae817d00e219e4094848d007e499c06880cf01ba151426484cf053a24d4821936723260294a5180c9014e0aa2064c03f019e01c40be8679091a499c2a280d10992037414e84cf26ce0294a518129208624d401a820d014f3d0c04740a580e204e40898c9b043e025201fc0a500e200fc08e8119014e04847b6817d0cf204dc06a8c9a814f01c409c811d02fa19e410f83da814b0154038817d0cf201ba01fc17d00e219e4094848d1d7e038c05289350a120a7401f811102120c4c75e92231fce0cc4064814d014e0bec01b81b5126a2f9c8e687e917722a6468491d91c390536a50814c819300d401c80a702aa2f9a01fc17d00e219e405289350a120a7409480e30272326c0f7807f022603240b480350072502c104902b019a05ac01f815e82d701c409480a5126a142409c807f02d200d40be8679053a326ca059089271e197428d9189024e252a0b4c071022604e475f80e103c6025494f8ec7227a3db40f640a580e204a40be867908ca1434844810702d202947b6939d07b50296038805502fa19e409484652086422401a80a5054e444c815944d026e326ca0586a4814b0f0c052416980aa01c4083817d02521194821867901c2140c0c0808e820f01c40948029020e12720b2c3c30075057e1ca825482a330ac51a80eb16e504f64fd8198827301c4005410f8aae24d206ac37b00f64e7205ac215277d023e80d8a4e811331f465e86771985016e65c8cbb0cd231d202ac30300b61a5c02a808f06060c24470830300aa016c34b819480ab016c350869d0d2e0c0c184815f00aa02d4a5b85af011102d602d869706060c2434e86a102be0154201817880db01b40f3405580aa02a424789350272043c8f480b501a904e602a848f126a02a409e91e901aa1e2c12f8138827b123c49a87a5027209c40bd41399562397a087c10f08da119c52d82711559043e0878271093e3482087cab508d2398a05ac46d08ce) (ReplayFast.packedGroup 6 0x16e02d8c2b06720c1a02dc00b009203c418e833915c10126024806500b6010451b4065949e292c1538a3b0062044c03286850d360444334806280cb292c51d803109a2292433985b300c5016e51d82e9142e09a414282ad1471012651a833905d1010610484d6806300ac0a0810701ee0472013c33d024608aa009c347001f00ac0098c7d0062003c02480f701ea293c57d8041004e0a2c63482ad18a6085464d404198fa03dc0208a4e8093004c63e800f006202e408e807f005a1654020c2291935004e035805500b6293c024807315f6045400991a318d2025c04881df052202b461f872523921c7c66185bb1e56314c9a982c10082019466485d107e101ce02a9288809301ac02a806300e6012405c40738056331c2518afa80b701ac015810b15f6016c2518cc680b7042c0828b87295204bc13f805a80d700ac0358afb025203a40798a4f2382326a035c5c503260a3c19c8c3e80b731a402d82c71991016e10882bf18a5012690194b901f9011603f811c8063006463e402b809200ac02280310fba43a49484031808a0a4401840458056318463a800f192608241568c4a806332e436d822c8057016c0248663006201ac13c828518ea011465c800f044600aa035c0310942462465c405b80622bcc031805b16fe039c02a80e5148e012413c821b040d016e116805b18ea468c36d8cb880b7016c01882d3008a003c035821f192501ae169806301c219f465e405b80620b4c022800f19760ae46258215192500c60188c7500320a0c024cc37067208b2018c049013209f48d181010a1e00c405e404996fe016c1168c75009200641418c37065a0cdc6428be91926048c9f6405b93f609f4a5c850f19763bbc1668c4a808b50ac08e402b8cea51a2013c0890d5a018a00cc01903c227ec3f380e680330064007807901da02642698027048a06240314019801e011401580d702b6185ca5083bd0bee0062015c16f008a46942e18103006252f402d82510055016e62f846708d2318c2978a38808b08b4065826b04a232e48d28c60805704d4297801480331704066813508ce033a007c01900560b7c00783428057002c01580b88033002c2c58019192e00640228543192901462c1804b0b450116022800b0b16178c122801900a20664471826b09ce031c15b828080a30a0c62c40458016162c2f1824500320ab462391af0bb6027200cc00b0b16137400c895d0a863bdc5ee8283008a031c15682a4808b1b6c0ee94410676166408c8bec8033002c2c5801903ba0cbc64440198016011400c832f1909006613580b3017203dc077805100320cbc5bb4045845a3bdc24f83988033067c366804502fd003e00781ef00e6066420e8019023607bc123402780b6458463d8675198900660078073004e0a8c5828018804f021c00781ef035e051404380270032003c03182f500fa04340f79171053e04f2013c1ef028a0064013800f0b76021c03981991342267c636816b18ea05640c085ff0ba6442c035804702c2020a035c07d00d6060488580b1036905660a2808700c607bc039819909e602e20a2c00f003201cc58281e2827b4d3464c401983de006409e82471476021c03182f502b1021e0f78019001e021c0a2813d231e05020a2c1ef00e6066400781450d1e10720acc073054e07bc0cc80b8828b00649b28b05001d021e0f780730332003c348841c80e7006400781ef010e04f4107811300e60ba451d8a1704d20a1452581410d0a293433480630d36293a0a0ca171476533408e4073810e07bc0078019027a083c08980731886031c571826901e20a1408e8c4f0d0a314433480630d36314a039c1ef001e0064043813d041e16fc0fb8107028201e434880728283021c00c813d060e0a147ce4107820e047209ec1e50237046c0f981f71855046e00c92271885021e043801908e207bc08d8141027a30ac19b829f02c62f7a09ec1ef001e04f4043811b0c0e07c461b814500c61a3c61d8481093e30d20a2c66f0cea30f48b88c3a82833fdc617413d810e00649b2411b810e00646238c2708e207bc14f8163066e2f6a05ad1b1098d021e00781ef041e002a00cc00f016a07bc0078019010e463c08940b58bae07bc79c4019803202d463640b1804e05040a28083016102d600c899f1342003c2eb81ef27a6478479c81e9009213bc0ac84828033003c2eb81ef0032021c04ecf390091021e92e800e8033003c00c82a303de175c3488f36809350bc08d401983de002c00c802b827a056a00cc01903de002c00793d30bae02e479c815103fa28fa00cc1ef001e175c79e8019001e358c0f7800b27a6175c01585151d6616ec0ad80b902a207f422f402b8032003c6b181ef00164f4c799815b0172054421a81fd013a290a00cc1ef239e003e0f780870056006416d81eb25ba06c405a81ff039a0f5c02482a301c2026400785190486471c12641b18362006416d802b03d64b7404380b5003200ac0f592dd039a03aa0f5c1f903e230e20d8c1b10516080a04ec90d070e02720d8c5bd003306c40fa81eb010e00641018283016a03aa101c1ef001500660f5802b003201441018252836307bc0d841f5805607ac0fa820504a70cbc643420583f20cbc62241eb83de002c0f78087005600c40e985ad040a07ac1298203112507ae2d885ad03d5094e62681f71491))) (q (q (ReplayFast.packedGroup 6 0x196c050819d03aa1bc437682a90a9216041b3855b01d5009e2c185a50f2e00dc01a8225003b1bcc7d74011837602740ee400da3ee2432004c057000b0044006800500220124004801d007e016c0ca817b09a223342ce879b0f4e037c397816d032e0d0c0ba8870802300e40028033067a009c098400d800a4a2c2d880b30066016c0ca817b20f605b428e8e7d002100160388039017a0384004801d007e016c0cd818b032a05ec2d680050cc60694006868d05fa1a8406591bf015e019429080ad015607a479280b703ce014c1af836c800b16c42d78039017a0aa401f8219009e163c0028add28321b1490440058b62013c01c80bd0b5e0aa40028413231900162d8804f082616c402d803f043200e405e80e1041a00249618004809f016c01f8219007202f4070820d03060aa4004818b032a15942b385690252013c267936700da032403f8347011901fe2628123088e052c73e406d807202f41548009007e016c0cd818b032a05ec03f806c809f016c01f82190b1e00240cd819502f600e404f94bb009e3ca41188185002101fe1d1801080e344440944005921a066c0c5819502f60aa495b84cf0cbe001422a936700da0d1c03f406d8b1e0e9c20886f5287602b449b835306c10046006803901490036004803f00b6065401c81a5237e003492b8150801b031c35087be801302f402d819b0072003400885af0b62002403680710722032e35080be80e3101403840bfa532099a038c1370f7d01b60b992c3006a102473e400980b6003400881830b5a02f400e803f032a00e4004806d01c201c43508efb0cc630fc57d8cc727d2314a036c03900b602f40068011030616bc05f857700da08aa05fc03900b6065401f801d017a00340088183001202a405f84d105a60bf407d872d0f421674464400982fa002405984ae80db0a8c1d18390801316b433180e100e21a3435080650a4202ac0f4806d001102ae0558b1b16e20b3456840aba7d246846b5401180b6069433180bd003a00fc0cd819500724a2c22a80e100060014008868d05fa1a8406d80ab00ca071c3a68769280e032c2f485cb1cf5032e2f491b90b9207a46b5400d807e086400680ca80cb2e7453180e5161d00360be805b0306003429d851922a606e2006c34700b6060c2d8819502fa02f401f819b031605ec01c8065019a4d9c38b9057019e003419587be819f3ebc37c81c0819b00e402d817b032a062c0cd803f017a0d1c0c1806502fa22cc25740658b6213048a980d300ca3ebc10680cd0eee39f43df40cd819e08c41b1835f0199033e1a78355019b00d43d540cba2224a2c09440c7867210d205ed26123de04a2058c2a323de078a00ec03f00b6066c0ca803903de031c01f805b0336062c0ca817b007202f401c805b02f606540c5819b016200e402d81950336255c00e81ef007e062c0bd806305ea032c05b40b183de02c4350801d12ae02dc4aa80cb93b226e41008958816307bc05840c78dc606a40ab40bd83de083435080b182a6136c05b8a0f0aaa259201fc05b0322062c0ca817b007200fc05c80b1017a077c0f191ad022502f605c800b017a0fbc64d40bd85da068c2bc8573016f52c495f40b180b602e4094819b0316065401c80b1021202f40c980b70552032c0638a3f1a12215c6ab40cba1363d8411f84f4818f016c0cd8039032a02e405881df053d02f602d80ff068d02de05c80b5a4c204a2058c22f0015016e02d80b9025200dc0d940a5868e1efa02dc05b016200e405281b706ee0382058c05b0d4200e40d980370eed02be26d886f1315016e02d821c815b260c4b280e5131102ae5b68bd501ca2ae202dc58300ae016c052c0330365016e02d8128813b19941b240998d824e72034c0690239025e0d28062812b132c4864089881a243202ac05500c5021e36d819280fb1a8403140418082166203bc3cb121901ce09c806280830354068403582fa06f4039890d00fa3adc1ac80871d0e051c0a4811f0a8a408c01f90cd0a5601dc0c38037006a0f342da81ed01121adc02080952346002c9ce8f30812b038420782fd036901062d885450a6a010404a820d044e0f6a044c347091a0224070800b0d1e08ba044c68b275501ce03e83591d6e021c74381470292047c2a28385277a43342228125006a01cc23f83ef0f7d01fe03f819280fb0224486835900f90226743814902fa0f5203ec3850112021c74381490a8e151429a803f024a3adc755902b006e00d401481c50552025c033821d00f9025e2dd80a50c22174458e8f790b710226743814902fa0f5409290011219021e7438147023e408c01f93bd01b60014098407f82420e1c5d98b3f01ca2a3203ec599015600041c4838701aa3602039d2b7016901c617e81cb01c1007e00f8062805b00b40d980b7023901ae01480e280330064183404b8096160c01080710b41016e01b8060809304fc09d81668083018c03384f3043a02ba018c03100160124020806b0222093c07882b915c500c602d80730061016e00580490062018c03581110082016c03e80791982072403f8ae718f229742528c7281073ca406c407f81e219a457b407d80c646247cc82f706b901ce34a87ce80d7016c018806b0cfe170c8c9406b8062044c260805b00160a9c03c91b1039246fc3f094130f9d0106005804100b5019609386a500c5) (ReplayFast.packedGroup 6 0xc5c078801680370a446634007810e006c019802d006e16ec30b861303260efc03b80b1069239f4193835b000e08840e9401b83ba0ce419d8d310386309200ccb3b1af630246f3809100461df400d4017854e038401c82ef16c2006401f8e67002e39a4342848702250066070803916c20bbc153804d16de006400b8b6d16e216fc2e8804900860642026c4a5198d012e2c180b9014900d629284eb044e06ea000c0350001012606a800080230044000404580c60002021c0d3000101060648000807f05dc000403b8166000201bc0a1000100ce0468000805b01fc000402780e20002012d1b7000100863368000803f0bdc00040198ce6000200bc669000100560aa800080270b8c000400f806e0002006c3c703b9002e2ba8000800b000427984d100a2004a000c35d006600042b7800a8003029c00086df003e00ea000c35d00660004002800d019a0eec0a7400d803e0592002c005001a2104019800b035601bc16f800e801b00cc00593b5002a003400040158f4e1dd4399800a801f0f0c00740058066002c9da87a70eea0012007c03300164ed43d3877509da0004212824b064a0f4c004804d004e08ec01281dc800b0f0c00c4001801e00cc451802d0b2e00b41e1800b0002043c278854b005a437c00f8193005604dc01088fa800300b4000800b002a0cf41fb8129015e0124141809500da05b41a480788003001400b803f0786000201fc163081d0006005800103260ba4029804f0285000600084d10846167200bc12d000a007c1ff93ed03860f0c00b81930002017c1bd401585d60f0400a803f02c60c1c207821b11d900fe00a833d02ba4bac13a40058102007c002800b09da00aa019c01f129100b600f84a7001609dc01693b50f36037c85e81d8805b09dc005801f276a1e6c06f90b5005a1b04063806509660df2016c00b048208d2010c01f0139003e00f800b001e008417f826504820b62010c01f10c6002c27680211076002c16f803f18f9008600582d309da00ac0198097035601f402d800b00de0024109808e801f0084005801f005a003c13284ed276a00ac3cd80df217a0274170400f805a0084005801f001e13b49da82df00561e9c3ba8033018e44c44184033801646fc41a8b7500fa2e1a007c02d001600cc00784ed007f0f8c00580c10056147c03e90bf0a4601640548030801f002c00784d10a5a025a019c02d00160f8c9cd885a805b007c4314021803e002c01088391f2a0bfa010c00b09da00841f982648043002c9da87a70eea1cca00fc021003e002c26c802a803f02d400f889b005a008400f800b06fa012c274805d006500b602b801f10b5008602b801f0042216c01080b5003e2274016807300160174268803380160f8c060809a8043008405a88a2804301cc22b802d0042002c0619311076a1e4c3a19375269e015c434809f108d00b600f837d00e6002c062807300ae1e4c3a1872f00660c7c005805d181600b2019c0b504ed00b62a880f9025602a405b4027873e01f41cd40198f0a002a006c00b001a0104055808900ca02b4019400b86ba015400580cf004e006405c4025894a0b2a005c055004a02e41ae800b023a011400780d1078600b409a400b804a00140b4807b00aa02e4005835d0786064c09b80cb009e1374021803f0d82037203dc0550172002c1ae807b023a05a400283c30326013c0214019878a006203cc21f06f500fe9ce82ce804f01540678068804b015403c8027004a036a013c055046e01e406d804d007e04748f7802680f30154071810d00f1038e02a83c7003101a600581290cf20474034872680f301e408191a5042d0376094807b043e082c09940db80aa05ba022c0450015017e04e8136804f03740134025a34a017c3ec804d007e009206cc24b0db637da01ac58d0b2200d2033c17900cd00ce019890c81af0e1427a40d58cc641ba009c6630025018e33182328097012c03140d38cc62992068c17100c5005e00b8062819f07ec03140cda0162432065c54d00c5020604080628193198c2c340c78ada243205ec385054102de124890c8043008403140b5837e018a059c663060102c6256890c815f1e0448640ad88b62432055c23912190296209890c8143198c31e409f80c64c04486409d87062432046c663253d01fe331928480e3198c944406d879e2432032c6d31219016e34f806280a71a74031404f8d36018a026c69500c501063298062807f1a3c03140378cc6089201ac663053900ce7e384b7009a036a013c1170fce009600a802504a2010200ec04701c5002602d817b000a160c2d28139004e089402d800502f6160c2d28797006a00dc254800903160ff400e4027809e009c02d80050b06053403a8139033600e4019803f0f12075494582a8807f018c01f80c100c900ce0198062809f00142c184a90072014c762804f016101963e28370809f0a5c05a402780b600142c184a9029a01d40ca8039004e014c486804f052e1d7c8df83b90865014e8f78412809f3b14058402780b6001409c806300ea066c01c80270067330407087892515009e00483fd00b6001409c814d02f6160c254806300ea066c0c58039004e00cc01f8011009e0eec313890d198a104c162827d18c9013e2c1858d0776189c4868cc5195a485c1638c64807f46fc17840338b061694254858d0cba)) (q (ReplayFast.packedGroup 3 0x42006c35d0016001c05c852b000200ec00a83fd053e160c025808b03be02f2002c35d0016001c00280b90076005414f81df00d10016002802a8007057c2548003017652ec0064013808e00740358084801b10cc1df80a4800f021c00385cd0019001e0038c3f0672064a003c087000e006c00980bf1be6170c8d280251b5e0acc73c4013810e006c00b80b9034e004c06c4017800e021c00d8039002e170c8d28041004a028c3048023004237e40188d7b00320b0474282091a8900860108b7106d636d455e8091039e1c8c3aa80d70479008e0d680210f79005e0e8801b01b2008c10f80168047074406c8093002f) (q (ReplayFast.packedGroup 2 0x62c183fd001600241e18001000604a40d080bb06ce3abc0ed8549002e019a001c00b0b0612a47af83fd00120f0c00090150026000c00b8075010610cc21a802f031e11cc0084017808a005c25f8432800712a47af800303ad004e0098029031a075a008c5830022018200bc01f008a00f425e8011804e) (ReplayFast.packedGroup 1 0x6ba0f0c1678007000200ec04c800e8003001c00280010b3e0052000c00706ba0014006803b003e0f0c00a800f053e4e7400085e30069)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28050 : (runProg 6 (evenMask 217) (s28050,get4 s28050 0) p28050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h64 h78 h80 h87 h90 h102 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have u57 := (R u62 (R u58 (R u26 Z2953 26) 58) 62)
  have u60 := (R u62 (R u58 (R u26 Z2959 26) 58) 62)
  have u50 := (R u62 (R u58 (R u26 Z2964 26) 58) 62)
  have u42 := (R u62 (R u58 (R u26 Z2965 26) 58) 62)
  have u17 := (R (R (R (R Z4681 u42 42) u60 60) u106 106) u124 124)
  have u81 := (R (R (R (R Z4682 u42 42) u60 60) u106 106) u124 124)
  have u33 := (R (R (R (R Z4683 u42 42) u60 60) u106 106) u124 124)
  have u97 := (R (R (R (R Z4684 u42 42) u60 60) u106 106) u124 124)
  have u23 := (R (R (R (R (R Z5574 u42 42) u60 60) u87 87) u106 106) u124 124)
  have u38 := (R (R (R (R (R Z5825 u42 42) u60 60) u102 102) u106 106) u124 124)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s28050 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4802,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1005,(R Z6628 u64 64),Z1005,Z1005⟩,⟨Z1602,(R Z7217 u28 28),Z1602,Z1602⟩,⟨Z2677,Z7708,Z2677,Z2677⟩⟩,⟨⟨Z187,Z5247,Z187,Z187⟩,⟨Z1126,Z6820,Z1126,Z1126⟩,⟨Z1879,(R (R Z7344 u16 16) u80 80),Z1879,Z1879⟩,Z2870⟩,⟨⟨Z382,(R (R Z5706 u60 60) u124 124),Z382,Z382⟩,⟨Z1242,(R Z6936 u28 28),Z1242,Z1242⟩,⟨Z2084,(R Z7447 u28 28),Z2084,Z2084⟩,Z3262⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6086,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1464 u124 124),(R (R Z7063 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2328 109),Z7583,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z6724,Z1030,Z1030⟩,⟨(R (R Z1647 u28 28) u64 64),Z7278,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2726 113),(R Z7755 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5299 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,Z6852,Z1142,Z1142⟩,⟨(R u38 Z1956 38),(R (R Z7364 u16 16) u80 80),(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2886⟩,⟨⟨(R u65 Z437 65),(R (R Z5771 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1296,(R Z6961 u28 28),Z1296,Z1296⟩,⟨(R u43 Z2216 43),Z7469,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3357⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z6248 u16 16) u80 80),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1501,Z7095,Z1501,Z1501⟩,⟨Z2482,Z7612,Z2482,Z2482⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4951,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,(R (R Z6770 u16 16) u80 80),Z1077,Z1077⟩,⟨(R Z1674 u80 80),(R (R Z7307 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2795,Z7784,Z2795,Z2795⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z5379 u60 60) u124 124),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1161 23),Z6886,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2032,(R (R Z7389 u16 16) u80 80),Z2032,Z2032⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z548 107),Z5843,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1381 u28 28),(R Z6992 u28 28),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2237 107),Z7506,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3465⟩,⟨⟨Z776,Z6316,Z776,Z776⟩,⟨(R u26 Z1530 26),Z7140,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2554 113),(R Z7643 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3829⟩⟩,⟨⟨⟨Z161,Z5047,Z161,Z161⟩,⟨Z1105,Z6790,Z1105,Z1105⟩,⟨(R u107 Z1828 107),(R (R Z7326 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2839 u87 87),(R Z7822 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),Z5490,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1210 23),(R (R Z6917 u16 16) u80 80),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2058,Z7415,Z2058,Z2058⟩,(R Z3232 u64 64)⟩,⟨⟨Z599,Z6012,Z599,Z599⟩,⟨Z1403,(R Z7021 u64 64),Z1403,Z1403⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7545 u64 64),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3578⟩,⟨⟨Z972,Z6482,Z972,Z972⟩,⟨Z1579,(R (R Z7177 u16 16) u80 80),Z1579,Z1579⟩,⟨Z2626,(R Z7666 u64 64),Z2626,Z2626⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4846 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,Z6658,Z1017,Z1017⟩,⟨Z1610,(R Z7237 u64 64),Z1610,Z1610⟩,⟨Z2681,(R Z7731 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z191,(R (R Z5262 u42 42) u106 106),Z191,Z191⟩,⟨Z1130,Z6825,Z1130,Z1130⟩,⟨Z1883,(R (R Z7349 u16 16) u80 80),Z1883,Z1883⟩,Z2874⟩,⟨⟨Z389,(R (R Z5722 u60 60) u124 124),Z389,Z389⟩,⟨Z1246,Z6941,Z1246,Z1246⟩,⟨Z2094,(R (R Z7452 u28 28) u64 64),Z2094,Z2094⟩,Z3300⟩,⟨⟨(R u109 Z660 109),(R Z6166 u64 64),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1468,Z7068,Z1468,Z1468⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7592 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4895 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1035,Z6733,Z1035,Z1035⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z7294 u16 16) u80 80),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2749 62),(R (R Z7762 u28 28) u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z247,(R (R Z5307 u60 60) u124 124),Z247,Z247⟩,⟨Z1146,Z6858,Z1146,Z1146⟩,⟨Z1996,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1996,Z1996⟩,Z2890⟩,⟨⟨Z455,(R (R Z5783 u60 60) u124 124),Z455,Z455⟩,⟨(R (R Z1305 u81 81) u90 90),Z6966,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u43 Z2223 43),Z7479,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3380⟩,⟨⟨Z724,(R (R (R Z6256 u16 16) u28 28) u80 80),Z724,Z724⟩,⟨Z1510,Z7102,Z1510,Z1510⟩,⟨(R Z2486 u80 80),Z7620,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5009 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1093 u81 81),(R (R Z6774 u16 16) u80 80),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R (R Z1755 u33 33) u42 42) u50 50),(R (R Z7311 u16 16) u80 80),(R (R (R Z1755 u33 33) u42 42) u50 50),(R (R (R Z1755 u33 33) u42 42) u50 50)⟩,⟨Z2808,(R Z7790 u64 64),Z2808,Z2808⟩⟩,⟨⟨Z328,(R (R Z5403 u42 42) u106 106),Z328,Z328⟩,⟨(R u23 Z1165 23),Z6895,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2044,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2044,Z2044⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z5854 u42 42) u60 60) u106 106) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1387,(R Z6996 u28 28),Z1387,Z1387⟩,⟨(R u107 Z2241 107),Z7518,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3491⟩,⟨⟨Z921,Z6338,Z921,Z921⟩,⟨Z1547,(R Z7151 u64 64),Z1547,Z1547⟩,⟨Z2575,(R Z7648 u28 28),Z2575,Z2575⟩,Z3861⟩⟩,⟨⟨⟨Z173,(R (R Z5055 u60 60) u124 124),Z173,Z173⟩,⟨Z1109,Z6797,Z1109,Z1109⟩,⟨Z1850,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1850,Z1850⟩,⟨Z2844,(R Z7831 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z357,(R (R (R (R Z5496 u42 42) u60 60) u106 106) u124 124),Z357,Z357⟩,⟨Z1214,(R (R Z6921 u16 16) u80 80),Z1214,Z1214⟩,⟨(R u38 Z2062 38),Z7420,(R u38 Z2062 38),(R u38 Z2062 38)⟩,Z3237⟩,⟨⟨Z611,Z6034,Z611,Z611⟩,⟨Z1409,Z7027,Z1409,Z1409⟩,⟨(R u109 Z2316 109),(R Z7563 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3613⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z6506,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u23 Z1583 23),(R (R Z7182 u16 16) u80 80),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R Z2651 u50 50),Z7673,(R Z2651 u50 50),(R Z2651 u50 50)⟩,Z4747⟩⟩⟩,⟨⟨⟨⟨Z35,Z4863,Z35,Z35⟩,⟨Z1021,(R Z6688 u64 64),Z1021,Z1021⟩,⟨(R Z1619 u87 87),(R Z7249 u28 28),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2708 113),(R Z7737 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z5271 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,(R Z6842 u28 28),Z1134,Z1134⟩,⟨Z1887,(R (R (R Z7355 u16 16) u28 28) u80 80),Z1887,Z1887⟩,Z2878⟩,⟨⟨Z398,(R (R Z5747 u60 60) u124 124),Z398,Z398⟩,⟨(R Z1250 u87 87),Z6947,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R Z2098 u102 102),Z7457,(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u78 Z703 78),Z6206,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1488,Z7073,Z1488,Z1488⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7598,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4925,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z6739,Z1039,Z1039⟩,⟨Z1656,(R (R Z7298 u16 16) u80 80),Z1656,Z1656⟩,⟨Z2773,Z7772,Z2773,Z2773⟩⟩,⟨⟨Z276,(R (R Z5360 u60 60) u124 124),Z276,Z276⟩,⟨(R u23 Z1151 23),Z6870,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2020,(R (R Z7378 u16 16) u80 80),Z2020,Z2020⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5798,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1315 26),(R Z6972 u28 28),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2228 107),(R Z7485 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3432⟩,⟨⟨(R Z749 u16 16),(R (R Z6270 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1516,Z7125,Z1516,Z1516⟩,⟨(R u113 Z2508 113),Z7627,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5018 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1097,Z6779,Z1097,Z1097⟩,⟨(R (R Z1780 u97 97) u102 102),(R (R Z7317 u16 16) u80 80),(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,⟨Z2819,Z7797,Z2819,Z2819⟩⟩,⟨⟨Z335,(R (R Z5416 u60 60) u124 124),Z335,Z335⟩,⟨(R u23 Z1173 23),(R Z6900 u64 64),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2049,Z7402,Z2049,Z2049⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5867 u60 60) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1391,Z7001,Z1391,Z1391⟩,⟨(R u43 Z2251 43),(R Z7525 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3506⟩,⟨⟨(R Z932 u81 81),Z6386,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1567 u90 90) u126 126),Z7163,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u113 Z2602 113),Z7654,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3874⟩⟩,⟨⟨⟨Z177,(R (R Z5202 u42 42) u106 106),Z177,Z177⟩,⟨Z1113,Z6806,Z1113,Z1113⟩,⟨Z1867,(R (R Z7335 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2852,Z7837,Z2852,Z2852⟩⟩,⟨⟨Z365,Z5653,Z365,Z365⟩,⟨Z1218,(R (R Z6925 u16 16) u80 80),Z1218,Z1218⟩,⟨Z2067,Z7428,Z2067,Z2067⟩,Z3242⟩,⟨⟨(R Z616 u80 80),Z6048,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1444,(R Z7035 u64 64),Z1444,Z1444⟩,⟨(R u109 Z2320 109),Z7569,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3617⟩,⟨⟨Z990,(R Z6552 u28 28),Z990,Z990⟩,⟨(R u23 Z1587 23),Z7190,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨Z2661,Z7679,Z2661,Z2661⟩,(R (R Z4781 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4872,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,Z6717,Z1026,Z1026⟩,⟨(R Z1623 u87 87),(R (R Z7256 u28 28) u64 64),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2718 113),(R Z7750 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z226 65),Z5284,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,(R (R Z6847 u28 28) u64 64),Z1138,Z1138⟩,⟨(R u109 Z1930 109),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2882⟩,⟨⟨(R Z403 u80 80),Z5756,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u26 Z1255 26),Z6954,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7464,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3337⟩,⟨⟨(R u78 Z716 78),(R (R Z6236 u16 16) u80 80),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1494,Z7078,Z1494,Z1494⟩,⟨(R (R Z2457 u16 16) u46 46),Z7602,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4932,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1044 23),(R (R Z6766 u16 16) u80 80),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1664,(R (R Z7302 u16 16) u80 80),Z1664,Z1664⟩,⟨(R (R Z2784 u102 102) u126 126),Z7779,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z287 78),Z5373,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u23 Z1155 23),(R Z6877 u64 64),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2025,(R (R Z7384 u16 16) u80 80),Z2025,Z2025⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z531 43),(R (R Z5811 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u58 (R u26 Z1325 26) 58),Z6978,(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R u107 Z2233 107),Z7497,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3460⟩,⟨⟨(R Z772 u80 80),Z6302,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u26 Z1520 26),(R (R Z7136 u28 28) u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7638,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3818⟩⟩,⟨⟨⟨Z141,Z5028,Z141,Z141⟩,⟨Z1101,Z6784,Z1101,Z1101⟩,⟨(R u107 Z1815 107),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2835 u87 87),(R Z7807 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z348,(R (R Z5461 u60 60) u124 124),Z348,Z348⟩,⟨(R u23 Z1206 23),Z6910,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u38 Z2053 38),(R Z7410 u64 64),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5982,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1395,Z7005,Z1395,Z1395⟩,⟨(R (R Z2294 u106 106) u124 124),Z7532,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3540⟩,⟨⟨(R u23 Z954 23),Z6474,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1575,(R (R Z7173 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u113 Z2613 113),(R Z7659 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3881⟩⟩,⟨⟨⟨Z182,Z5215,Z182,Z182⟩,⟨Z1122,Z6812,Z1122,Z1122⟩,⟨Z1874,(R (R Z7339 u16 16) u80 80),Z1874,Z1874⟩,⟨(R Z2864 u64 64),(R Z7847 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z5690 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1238,(R (R Z6929 u16 16) u80 80),Z1238,Z1238⟩,⟨Z2080,(R Z7433 u64 64),Z2080,Z2080⟩,Z3255⟩,⟨⟨(R u45 Z633 45),Z6070,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1460 u90 90),(R (R Z7059 u16 16) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2324 109),Z7574,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3632⟩,⟨⟨Z996,(R (R Z6568 u28 28) u64 64),Z996,Z996⟩,⟨Z1591,Z7195,Z1591,Z1591⟩,⟨Z2670,(R Z7686 u64 64),Z2670,Z2670⟩,Z4794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z6630,Z1008,Z1008⟩,⟨Z1604,(R Z7226 u64 64),Z1604,Z1604⟩,⟨(R Z2678 u124 124),Z7724,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z188,Z5248,Z188,Z188⟩,⟨Z1127,Z6822,Z1127,Z1127⟩,⟨Z1880,(R (R Z7345 u16 16) u80 80),Z1880,Z1880⟩,Z2871⟩,⟨⟨Z383,(R (R Z5711 u42 42) u106 106),Z383,Z383⟩,⟨Z1243,Z6937,Z1243,Z1243⟩,⟨Z2085,(R Z7448 u28 28),Z2085,Z2085⟩,Z3263⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z6098 u64 64),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z7064 u16 16) u80 80),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7587 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4886 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,Z6726,Z1031,Z1031⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7282 u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2731,(R Z7756 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5300 u42 42) u60 60) u106 106) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1143,Z6853,Z1143,Z1143⟩,⟨(R u38 Z1959 38),(R (R Z7365 u16 16) u80 80),(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2887⟩,⟨⟨(R u65 Z440 65),(R (R Z5774 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1301 u81 81) u90 90),Z6962,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u43 Z2218 43),Z7474,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3372⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R (R Z6250 u16 16) u80 80),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1503,(R Z7097 u28 28),Z1503,Z1503⟩,⟨(R Z2483 u80 80),Z7613,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4963 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z6771 u16 16) u80 80),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R Z1675 u80 80),(R (R Z7308 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u23 Z2796 23),(R Z7786 u64 64),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z309,(R (R Z5384 u42 42) u106 106),Z309,Z309⟩,⟨(R u23 Z1162 23),Z6888,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2038,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2038,Z2038⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z551 107),(R (R Z5844 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1382 u28 28),(R Z6993 u28 28),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2238 107),Z7507,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3467⟩,⟨⟨Z883,Z6330,Z883,Z883⟩,⟨(R u62 (R u26 Z1532 26) 62),Z7141,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2555 113),(R Z7645 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩⟩,⟨⟨⟨Z162,(R (R Z5048 u60 60) u124 124),Z162,Z162⟩,⟨Z1106,(R Z6792 u64 64),Z1106,Z1106⟩,⟨(R Z1833 u97 97),(R (R Z7327 u16 16) u80 80),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2840,Z7823,Z2840,Z2840⟩⟩,⟨⟨Z353,(R (R Z5491 u60 60) u124 124),Z353,Z353⟩,⟨(R u23 Z1211 23),(R (R Z6918 u16 16) u80 80),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2059,Z7417,Z2059,Z2059⟩,(R Z3234 u64 64)⟩,⟨⟨Z605,Z6014,Z605,Z605⟩,⟨Z1404,Z7023,Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z7552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3589⟩,⟨⟨Z982,(R Z6490 u64 64),Z982,Z982⟩,⟨(R u23 Z1580 23),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2628,Z7667,Z2628,Z2628⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z6670 u64 64),Z1018,Z1018⟩,⟨Z1611,(R Z7238 u28 28),Z1611,Z1611⟩,⟨(R u49 Z2682 49),(R Z7734 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z192,(R (R Z5265 u60 60) u124 124),Z192,Z192⟩,⟨Z1131,(R Z6828 u64 64),Z1131,Z1131⟩,⟨Z1884,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1884,Z1884⟩,Z2875⟩,⟨⟨Z391,(R (R Z5735 u60 60) u124 124),Z391,Z391⟩,⟨Z1247,Z6942,Z1247,Z1247⟩,⟨Z2095,Z7453,Z2095,Z2095⟩,Z3310⟩,⟨⟨(R u109 Z663 109),(R Z6168 u64 64),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1471,Z7069,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7593 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4898 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z6735,Z1036,Z1036⟩,⟨Z1652,(R (R Z7295 u16 16) u80 80),Z1652,Z1652⟩,⟨(R u38 Z2750 38),(R Z7763 u28 28),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z5311 u60 60) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1147,(R Z6862 u64 64),Z1147,Z1147⟩,⟨Z2006,(R (R Z7372 u16 16) u80 80),Z2006,Z2006⟩,Z2891⟩,⟨⟨Z459,(R (R Z5787 u60 60) u124 124),Z459,Z459⟩,⟨(R Z1306 u81 81),Z6967,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u43 Z2224 43),Z7480,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3392⟩,⟨⟨(R Z746 u16 16),(R (R Z6258 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1513,Z7103,Z1513,Z1513⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u57 57),Z7623,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u57 57),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u57 57)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5012,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z6775 u16 16) u80 80),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1773,(R (R Z7314 u16 16) u80 80),Z1773,Z1773⟩,⟨Z2815,Z7791,Z2815,Z2815⟩⟩,⟨⟨Z330,(R (R (R (R Z5405 u42 42) u60 60) u106 106) u124 124),Z330,Z330⟩,⟨(R u23 Z1166 23),Z6896,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2046,Z7398,Z2046,Z2046⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5857 u42 42) u60 60) u106 106) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1388,(R Z6997 u28 28),Z1388,Z1388⟩,⟨Z2242,Z7519,Z2242,Z2242⟩,Z3495⟩,⟨⟨Z922,(R Z6346 u64 64),Z922,Z922⟩,⟨(R u78 Z1548 78),Z7153,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2576 49),(R (R Z7651 u28 28) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3866⟩⟩,⟨⟨⟨Z174,Z5196,Z174,Z174⟩,⟨Z1110,Z6801,Z1110,Z1110⟩,⟨Z1853,(R (R Z7332 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2846,Z7833,Z2846,Z2846⟩⟩,⟨⟨Z359,(R (R Z5503 u60 60) u124 124),Z359,Z359⟩,⟨Z1215,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1215,Z1215⟩,⟨(R u38 Z2063 38),(R Z7422 u64 64),(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z3238⟩,⟨⟨(R Z612 u80 80),(R (R Z6038 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1410,Z7028,Z1410,Z1410⟩,⟨(R u109 Z2317 109),(R Z7565 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3614⟩,⟨⟨(R Z986 u81 81),Z6518,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1584,(R (R Z7183 u16 16) u80 80),Z1584,Z1584⟩,⟨(R (R Z2652 u50 50) u60 60),Z7674,(R (R Z2652 u50 50) u60 60),(R (R Z2652 u50 50) u60 60)⟩,(R (R Z4748 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1022,(R Z6698 u64 64),Z1022,Z1022⟩,⟨(R Z1620 u87 87),(R Z7250 u28 28),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2712 113),(R (R Z7740 u28 28) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z5274 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1135,(R Z6843 u28 28),Z1135,Z1135⟩,⟨Z1888,(R (R (R Z7356 u16 16) u28 28) u80 80),Z1888,Z1888⟩,Z2879⟩,⟨⟨(R Z400 u80 80),(R (R Z5751 u60 60) u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1251 u87 87),(R Z6949 u28 28),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z2099 u102 102),Z7458,(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u78 Z705 78),Z6218,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1489,Z7074,Z1489,Z1489⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7599,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4927,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1040,Z6742,Z1040,Z1040⟩,⟨Z1658,(R (R Z7299 u16 16) u80 80),Z1658,Z1658⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7775 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z281 78),Z5362,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u23 Z1152 23),(R Z6873 u64 64),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2021,(R (R Z7379 u16 16) u80 80),Z2021,Z2021⟩,(R Z2942 u122 122)⟩,⟨⟨Z512,(R (R Z5799 u60 60) u124 124),Z512,Z512⟩,⟨(R u58 (R u26 Z1316 26) 58),Z6973,(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨(R u107 Z2229 107),Z7489,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3434⟩,⟨⟨Z750,(R (R Z6278 u16 16) u80 80),Z750,Z750⟩,⟨Z1517,(R Z7127 u64 64),Z1517,Z1517⟩,⟨(R u113 Z2511 113),(R Z7629 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5020,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1098,Z6780,Z1098,Z1098⟩,⟨(R (R Z1781 u97 97) u106 106),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R Z1781 u97 97) u106 106),(R (R Z1781 u97 97) u106 106)⟩,⟨Z2821,Z7798,Z2821,Z2821⟩⟩,⟨⟨Z341,(R (R Z5451 u60 60) u124 124),Z341,Z341⟩,⟨Z1201,Z6902,Z1201,Z1201⟩,⟨(R u38 Z2050 38),Z7405,(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z587 u16 16),(R (R Z5870 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1392,Z7002,Z1392,Z1392⟩,⟨(R u107 Z2273 107),(R Z7526 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3510⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z6454 u28 28),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1572,Z7164,Z1572,Z1572⟩,⟨(R u113 Z2603 113),Z7655,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩⟩,⟨⟨⟨Z178,Z5203,Z178,Z178⟩,⟨Z1114,(R Z6808 u28 28),Z1114,Z1114⟩,⟨Z1869,(R (R Z7336 u16 16) u80 80),Z1869,Z1869⟩,⟨Z2853,(R Z7839 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z366,(R (R Z5660 u60 60) u124 124),Z366,Z366⟩,⟨Z1219,(R (R Z6926 u16 16) u80 80),Z1219,Z1219⟩,⟨Z2068,Z7429,Z2068,Z2068⟩,Z3244⟩,⟨⟨(R Z617 u80 80),Z6058,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1445,(R (R Z7053 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u109 Z2321 109),Z7570,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3618⟩,⟨⟨Z992,(R Z6554 u28 28),Z992,Z992⟩,⟨Z1588,Z7191,Z1588,Z1588⟩,⟨Z2664,(R Z7681 u64 64),Z2664,Z2664⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4873 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z6719,Z1027,Z1027⟩,⟨(R Z1624 u87 87),Z7268,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2719 113),(R Z7751 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5292 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z6849,Z1139,Z1139⟩,⟨(R u109 Z1931 109),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2883⟩,⟨⟨(R Z404 u80 80),(R (R Z5758 u60 60) u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1257 26),(R Z6958 u64 64),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u43 Z2210 43),Z7465,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3339⟩,⟨⟨(R u78 Z717 78),(R (R Z6242 u16 16) u80 80),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1497,Z7079,Z1497,Z1497⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7604 u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨Z87,(R (R Z4934 u60 60) u124 124),Z87,Z87⟩,⟨(R u23 Z1045 23),(R (R Z6767 u16 16) u80 80),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1666,(R (R Z7303 u16 16) u80 80),Z1666,Z1666⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7781 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z5376 u42 42) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u23 Z1158 23),(R Z6880 u64 64),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2026,(R (R Z7385 u16 16) u80 80),Z2026,Z2026⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z542 107),(R (R Z5815 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u58 (R u26 Z1326 26) 58),(R Z6981 u64 64),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨(R u107 Z2234 107),Z7501,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3462⟩,⟨⟨(R Z773 u80 80),Z6304,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 Z1523 62),Z7137,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2549 113),Z7639,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3821⟩⟩,⟨⟨⟨Z158,(R (R Z5039 u60 60) u124 124),Z158,Z158⟩,⟨Z1102,Z6786,Z1102,Z1102⟩,⟨(R u107 Z1818 107),(R (R Z7323 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2836 u87 87),(R Z7811 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),Z5463,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1207 23),Z6911,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2054,Z7411,Z2054,Z2054⟩,(R u62 (R u58 Z3176 58) 62)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5984,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1397,Z7006,Z1397,Z1397⟩,⟨(R u45 Z2309 45),Z7533,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3572⟩,⟨⟨(R Z960 u17 17),Z6476,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1576,(R (R Z7174 u16 16) u80 80),Z1576,Z1576⟩,⟨(R u113 Z2614 113),Z7662,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3882⟩⟩,⟨⟨⟨Z184,Z5218,Z184,Z184⟩,⟨Z1123,Z6813,Z1123,Z1123⟩,⟨Z1875,(R (R Z7340 u16 16) u80 80),Z1875,Z1875⟩,⟨Z2867,(R Z7850 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z5695 u42 42) u60 60) u106 106) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1239,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1239,Z1239⟩,⟨Z2081,(R Z7434 u28 28),Z2081,Z2081⟩,Z3258⟩,⟨⟨(R u45 Z634 45),Z6072,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z7060 u16 16) u80 80),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2325 109),(R Z7577 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3633⟩,⟨⟨Z999,Z6588,Z999,Z999⟩,⟨(R u23 Z1592 23),(R Z7201 u64 64),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2673,(R Z7690 u28 28),Z2673,Z2673⟩,Z4795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4810 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1010 u28 28),Z6638,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1605,(R Z7228 u28 28),Z1605,Z1605⟩,⟨(R Z2679 u124 124),(R Z7726 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z189,Z5257,Z189,Z189⟩,⟨Z1128,Z6823,Z1128,Z1128⟩,⟨Z1881,(R (R Z7347 u16 16) u80 80),Z1881,Z1881⟩,Z2872⟩,⟨⟨Z385,(R (R Z5714 u60 60) u124 124),Z385,Z385⟩,⟨Z1244,Z6939,Z1244,Z1244⟩,⟨Z2092,(R Z7449 u28 28),Z2092,Z2092⟩,Z3298⟩,⟨⟨(R u109 Z657 109),Z6110,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,(R (R Z7065 u16 16) u80 80),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7588 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4891 u42 42) u60 60) u106 106) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z6730 u64 64),Z1032,Z1032⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7289 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2734,(R Z7759 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5302 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1144,(R Z6855 u64 64),Z1144,Z1144⟩,⟨(R u38 Z1962 38),(R (R Z7366 u16 16) u80 80),(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2888⟩,⟨⟨(R u65 Z446 65),(R (R Z5775 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1302 u81 81) u90 90),Z6964,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u43 Z2221 43),Z7475,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3375⟩,⟨⟨(R u78 Z722 78),(R (R Z6252 u16 16) u80 80),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1506,Z7098,Z1506,Z1506⟩,⟨(R Z2484 u80 80),Z7618,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z6772 u16 16) u80 80),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R Z1676 u80 80),(R (R Z7309 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u23 Z2797 23),Z7787,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z5387 u60 60) u124 124),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1163 23),(R Z6891 u28 28),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2041,(R (R Z7392 u16 16) u80 80),Z2041,Z2041⟩,(R Z3047 u124 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z5847 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1383 u28 28),(R Z6994 u28 28),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2239 107),(R Z7511 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3488⟩,⟨⟨(R u26 Z894 26),Z6332,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u62 Z1534 62),Z7142,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2558 113),(R Z7646 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3831⟩⟩,⟨⟨⟨Z164,(R (R Z5051 u60 60) u124 124),Z164,Z164⟩,⟨Z1107,Z6794,Z1107,Z1107⟩,⟨Z1837,(R (R Z7328 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2841,(R Z7826 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z354,Z5493,Z354,Z354⟩,⟨Z1212,(R (R Z6919 u16 16) u80 80),Z1212,Z1212⟩,⟨(R u38 Z2060 38),Z7418,(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R Z3235 u64 64)⟩,⟨⟨Z606,(R Z6026 u64 64),Z606,Z606⟩,⟨Z1407,Z7024,Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z7558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3591⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z6494 u28 28),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u23 Z1581 23),(R (R Z7179 u16 16) u80 80),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2647,Z7668,Z2647,Z2647⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4856 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z6674,Z1019,Z1019⟩,⟨Z1614,Z7239,Z1614,Z1614⟩,⟨(R u49 Z2688 49),(R Z7735 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z193,Z5267,Z193,Z193⟩,⟨Z1132,(R Z6838 u64 64),Z1132,Z1132⟩,⟨Z1885,(R (R (R Z7353 u16 16) u28 28) u80 80),Z1885,Z1885⟩,Z2876⟩,⟨⟨Z392,(R (R (R (R Z5740 u42 42) u60 60) u106 106) u124 124),Z392,Z392⟩,⟨(R Z1248 u87 87),Z6943,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2096 u102 102),Z7455,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u109 Z664 109),(R (R Z6172 u16 16) u80 80),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1477,Z7070,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7596 u28 28) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4902 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z6736,Z1037,Z1037⟩,⟨Z1653,(R (R Z7296 u16 16) u80 80),Z1653,Z1653⟩,⟨(R u62 (R u38 Z2754 38) 62),(R (R Z7765 u28 28) u64 64),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z5324 u60 60) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1149 23),Z6865,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2017,(R (R Z7373 u16 16) u80 80),Z2017,Z2017⟩,Z2892⟩,⟨⟨(R u78 Z486 78),(R (R Z5796 u42 42) u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1312 26),Z6968,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2226 107),(R Z7482 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3395⟩,⟨⟨(R Z747 u16 16),(R (R Z6260 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1514,(R Z7108 u28 28),Z1514,Z1514⟩,⟨(R u113 Z2506 113),Z7624,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5015 u42 42) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z6776 u16 16) u80 80),Z1095,Z1095⟩,⟨(R (R (R Z1778 u97 97) u102 102) u106 106),(R (R Z7315 u16 16) u80 80),(R (R (R Z1778 u97 97) u102 102) u106 106),(R (R (R Z1778 u97 97) u102 102) u106 106)⟩,⟨Z2816,(R Z7793 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z331,(R (R Z5409 u60 60) u124 124),Z331,Z331⟩,⟨(R u23 Z1167 23),Z6897,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2047,Z7399,Z2047,Z2047⟩,(R u45 Z3121 45)⟩,⟨⟨Z559,(R (R (R (R Z5861 u42 42) u60 60) u106 106) u124 124),Z559,Z559⟩,⟨Z1389,(R Z6998 u28 28),Z1389,Z1389⟩,⟨(R u43 Z2247 43),(R Z7521 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3496⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z6348 u64 64),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u78 Z1553 78),Z7158,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2579 49),Z7652,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3868⟩⟩,⟨⟨⟨Z175,Z5197,Z175,Z175⟩,⟨Z1111,Z6803,Z1111,Z1111⟩,⟨Z1856,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1856,Z1856⟩,⟨Z2847,Z7834,Z2847,Z2847⟩⟩,⟨⟨Z360,Z5505,Z360,Z360⟩,⟨Z1216,(R (R Z6923 u16 16) u80 80),Z1216,Z1216⟩,⟨(R u38 Z2064 38),(R Z7424 u28 28),(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z3239⟩,⟨⟨(R Z613 u80 80),(R (R Z6040 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1411,(R Z7030 u64 64),Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z7567,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3615⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z6530 u64 64),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1585,(R (R Z7184 u16 16) u80 80),Z1585,Z1585⟩,⟨(R (R Z2654 u50 50) u60 60),Z7675,(R (R Z2654 u50 50) u60 60),(R (R Z2654 u50 50) u60 60)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4865 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z6700 u64 64),Z1023,Z1023⟩,⟨Z1621,(R Z7251 u28 28),Z1621,Z1621⟩,⟨(R u113 Z2713 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z5276,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1136,(R Z6844 u28 28),Z1136,Z1136⟩,⟨Z1889,(R (R (R Z7357 u16 16) u28 28) u80 80),Z1889,Z1889⟩,Z2880⟩,⟨⟨(R Z401 u80 80),Z5754,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1252 u87 87),Z6950,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R Z2101 u102 102),(R Z7460 u64 64),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u78 Z714 78),(R Z6232 u64 64),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1490,Z7076,Z1490,Z1490⟩,⟨Z2435,Z7600,Z2435,Z2435⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4930,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,(R (R Z6764 u16 16) u80 80),Z1041,Z1041⟩,⟨Z1660,(R (R Z7300 u16 16) u80 80),Z1660,Z1660⟩,⟨(R Z2782 u126 126),Z7776,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z5370 u60 60) u124 124),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u23 Z1153 23),Z6874,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2022,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2022,Z2022⟩,Z2999⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z5804 u42 42) u60 60) u106 106) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u58 (R u26 Z1317 26) 58),Z6975,(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R u107 Z2230 107),Z7490,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3437⟩,⟨⟨Z761,(R (R Z6280 u16 16) u80 80),Z761,Z761⟩,⟨Z1518,(R Z7128 u28 28),Z1518,Z1518⟩,⟨(R u113 Z2512 113),(R Z7631 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5023 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1099,Z6781,Z1099,Z1099⟩,⟨(R (R (R Z1782 u97 97) u102 102) u106 106),(R (R Z7320 u16 16) u80 80),(R (R (R Z1782 u97 97) u102 102) u106 106),(R (R (R Z1782 u97 97) u102 102) u106 106)⟩,⟨Z2827,Z7803,Z2827,Z2827⟩⟩,⟨⟨Z344,Z5457,Z344,Z344⟩,⟨(R u23 Z1203 23),Z6905,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u38 Z2051 38),Z7406,(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5970,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1393,Z7003,Z1393,Z1393⟩,⟨(R u107 Z2275 107),(R Z7527 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3517⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z6456 u28 28),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1573,(R Z7166 u64 64),Z1573,Z1573⟩,⟨(R u113 Z2604 113),Z7656,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3878⟩⟩,⟨⟨⟨Z179,(R (R Z5205 u60 60) u124 124),Z179,Z179⟩,⟨Z1115,Z6809,Z1115,Z1115⟩,⟨Z1870,(R (R Z7337 u16 16) u80 80),Z1870,Z1870⟩,⟨Z2856,Z7843,Z2856,Z2856⟩⟩,⟨⟨Z369,(R (R Z5669 u60 60) u124 124),Z369,Z369⟩,⟨Z1220,(R (R Z6927 u16 16) u80 80),Z1220,Z1220⟩,⟨Z2069,Z7430,Z2069,Z2069⟩,Z3246⟩,⟨⟨Z618,(R Z6062 u28 28),Z618,Z618⟩,⟨Z1447,(R (R Z7056 u16 16) u80 80),Z1447,Z1447⟩,⟨(R u109 Z2322 109),Z7572,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3619⟩,⟨⟨Z993,(R Z6556 u28 28),Z993,Z993⟩,⟨(R u23 Z1589 23),(R Z7192 u28 28),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2666,Z7682,Z2666,Z2666⟩,Z4790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,(R Z6721 u28 28),Z1028,Z1028⟩,⟨Z1625,(R Z7271 u64 64),Z1625,Z1625⟩,⟨(R u113 Z2720 113),(R (R Z7753 u28 28) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z5295 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,Z6850,Z1140,Z1140⟩,⟨(R (R Z1939 u97 97) u102 102),(R (R Z7362 u16 16) u80 80),(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,Z2884⟩,⟨⟨(R Z405 u80 80),(R (R Z5768 u42 42) u106 106),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1292,Z6959,Z1292,Z1292⟩,⟨(R u43 Z2213 43),(R Z7467 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3351⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R (R Z6244 u16 16) u80 80),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1499,(R Z7081 u64 64),Z1499,Z1499⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7608,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4942,Z88,Z88⟩,⟨(R Z1067 u17 17),(R (R Z6768 u16 16) u80 80),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1669,(R (R Z7304 u16 16) u80 80),Z1669,Z1669⟩,⟨(R (R Z2786 u102 102) u126 126),Z7782,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),Z5377,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u23 Z1159 23),(R Z6882 u64 64),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2028,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2028,Z2028⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z545 107),(R (R Z5838 u42 42) u106 106),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u58 (R u26 Z1327 26) 58),(R Z6982 u28 28),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R u107 Z2235 107),(R Z7502 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3463⟩,⟨⟨(R Z774 u80 80),(R Z6310 u28 28),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1524 26),Z7138,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2551 113),Z7640,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3826⟩⟩,⟨⟨⟨Z159,Z5041,Z159,Z159⟩,⟨Z1103,Z6788,Z1103,Z1103⟩,⟨(R u107 Z1819 107),(R (R Z7324 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2837 u87 87),(R Z7816 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z5467 u42 42) u106 106),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1208 23),Z6913,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2055,(R Z7413 u28 28),Z2055,Z2055⟩,(R (R u62 (R Z3182 u46 46) 62) u64 64)⟩,⟨⟨Z593,(R Z5992 u28 28),Z593,Z593⟩,⟨Z1398,(R Z7008 u64 64),Z1398,Z1398⟩,⟨(R u45 Z2310 45),Z7536,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3574⟩,⟨⟨Z970,Z6478,Z970,Z970⟩,⟨(R u23 Z1577 23),(R (R Z7175 u16 16) u80 80),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2616 113),Z7663,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3883⟩⟩,⟨⟨⟨Z185,(R (R Z5219 u60 60) u124 124),Z185,Z185⟩,⟨Z1124,Z6814,Z1124,Z1124⟩,⟨Z1876,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1876,Z1876⟩,Z2868⟩,⟨⟨(R Z378 u16 16),(R (R Z5699 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1240,Z6933,Z1240,Z1240⟩,⟨Z2082,Z7435,Z2082,Z2082⟩,Z3260⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6074,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z7061 u16 16) u80 80),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2326 109),(R Z7578 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3635⟩,⟨⟨Z1001,(R Z6598 u64 64),Z1001,Z1001⟩,⟨Z1599,Z7209,Z1599,Z1599⟩,⟨(R Z2675 u124 124),(R Z7693 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R (R Z4796 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4812,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R Z6650 u64 64),Z1016,Z1016⟩,⟨Z1608,Z7234,Z1608,Z1608⟩,⟨(R Z2680 u124 124),(R Z7729 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z190,Z5258,Z190,Z190⟩,⟨Z1129,Z6824,Z1129,Z1129⟩,⟨Z1882,(R (R Z7348 u16 16) u80 80),Z1882,Z1882⟩,Z2873⟩,⟨⟨Z386,Z5716,Z386,Z386⟩,⟨Z1245,Z6940,Z1245,Z1245⟩,⟨Z2093,(R Z7450 u28 28),Z2093,Z2093⟩,Z3299⟩,⟨⟨(R u109 Z659 109),Z6134,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1467,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7590 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4894,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1033,(R (R Z6732 u16 16) u80 80),Z1033,Z1033⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7293 u16 16) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u38 Z2748 38) 62),(R Z7760 u28 28),(R u62 (R u38 Z2748 38) 62),(R u62 (R u38 Z2748 38) 62)⟩⟩,⟨⟨Z244,(R (R Z5304 u60 60) u124 124),Z244,Z244⟩,⟨Z1145,Z6856,Z1145,Z1145⟩,⟨(R (R u38 Z1967 38) u46 46),(R (R Z7367 u16 16) u80 80),(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,Z2889⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5776 u42 42) u60 60) u106 106) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1304 u81 81) u90 90),Z6965,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u43 Z2222 43),Z7476,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3378⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R (R (R Z6254 u16 16) u28 28) u80 80),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1507,Z7101,Z1507,Z1507⟩,⟨(R Z2485 u80 80),Z7619,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4999 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z6773 u16 16) u80 80),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1677 u80 80),(R (R (R Z7310 u16 16) u28 28) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u23 Z2807 23),Z7788,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u23 Z320 23),Z5389,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1164 23),Z6892,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2043,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2043,Z2043⟩,Z3105⟩,⟨⟨(R u107 Z556 107),(R (R Z5851 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1385 u28 28),(R Z6995 u28 28),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2240 107),Z7517,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3489⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6336,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z7144 u64 64),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R Z2574 u122 122),(R Z7647 u28 28),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3854⟩⟩,⟨⟨⟨Z172,Z5053,Z172,Z172⟩,⟨Z1108,(R Z6796 u28 28),Z1108,Z1108⟩,⟨Z1849,(R (R Z7329 u16 16) u80 80),Z1849,Z1849⟩,⟨Z2843,(R Z7829 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z356,(R (R Z5495 u42 42) u106 106),Z356,Z356⟩,⟨Z1213,(R (R Z6920 u16 16) u80 80),Z1213,Z1213⟩,⟨(R u38 Z2061 38),Z7419,(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R Z3236 u64 64)⟩,⟨⟨Z607,(R Z6028 u64 64),Z607,Z607⟩,⟨Z1408,(R Z7026 u64 64),Z1408,Z1408⟩,⟨(R u109 Z2315 109),(R Z7560 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3593⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z6496 u28 28),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1582,(R (R Z7180 u16 16) u80 80),Z1582,Z1582⟩,⟨(R (R Z2650 u50 50) u60 60),(R Z7672 u64 64),(R (R Z2650 u50 50) u60 60),(R (R Z2650 u50 50) u60 60)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4859,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1020,(R Z6686 u64 64),Z1020,Z1020⟩,⟨Z1617,(R Z7248 u28 28),Z1617,Z1617⟩,⟨(R u49 Z2694 49),(R Z7736 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),Z5270,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R Z6840 u28 28),Z1133,Z1133⟩,⟨Z1886,(R (R (R Z7354 u16 16) u28 28) u80 80),Z1886,Z1886⟩,Z2877⟩,⟨⟨Z395,(R (R Z5744 u60 60) u124 124),Z395,Z395⟩,⟨(R Z1249 u87 87),(R Z6945 u64 64),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z2097 u102 102),Z7456,(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u78 Z702 78),(R Z6196 u28 28),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1487,(R Z7072 u28 28),Z1487,Z1487⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7597,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4921,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z6738 u28 28),Z1038,Z1038⟩,⟨Z1655,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1655,Z1655⟩,⟨Z2764,Z7769,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z275 78),Z5352,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u23 Z1150 23),Z6869,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2018,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2018,Z2018⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z496 78),Z5797,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u58 (R u26 Z1314 26) 58),(R Z6970 u64 64),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨(R u107 Z2227 107),Z7483,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3399⟩,⟨⟨(R Z748 u16 16),(R (R Z6266 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1515,Z7109,Z1515,Z1515⟩,⟨(R u113 Z2507 113),(R Z7626 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5016,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1096,Z1096⟩,⟨(R (R (R Z1779 u97 97) u102 102) u106 106),(R (R Z7316 u16 16) u80 80),(R (R (R Z1779 u97 97) u102 102) u106 106),(R (R (R Z1779 u97 97) u102 102) u106 106)⟩,⟨Z2818,(R Z7795 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z333,(R (R Z5412 u60 60) u124 124),Z333,Z333⟩,⟨(R u23 Z1168 23),Z6898,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2048,(R Z7401 u28 28),Z2048,Z2048⟩,(R u109 Z3143 109)⟩,⟨⟨Z565,(R (R Z5863 u60 60) u124 124),Z565,Z565⟩,⟨Z1390,(R (R Z7000 u28 28) u64 64),Z1390,Z1390⟩,⟨(R u43 Z2249 43),(R Z7524 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3498⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z6364 u28 28),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u78 Z1559 78),Z7160,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2588 49),Z7653,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3873⟩⟩,⟨⟨⟨Z176,Z5201,Z176,Z176⟩,⟨Z1112,(R Z6805 u64 64),Z1112,Z1112⟩,⟨Z1864,(R (R Z7334 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2850,(R Z7836 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z363,(R (R Z5507 u60 60) u124 124),Z363,Z363⟩,⟨Z1217,(R (R Z6924 u16 16) u80 80),Z1217,Z1217⟩,⟨(R u38 Z2065 38),Z7425,(R u38 Z2065 38),(R u38 Z2065 38)⟩,Z3241⟩,⟨⟨(R Z614 u80 80),Z6046,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1412,(R Z7033 u64 64),Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z7568 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3616⟩,⟨⟨Z989,(R Z6532 u64 64),Z989,Z989⟩,⟨(R u23 Z1586 23),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨Z2660,Z7678,Z2660,Z2660⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4871,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,(R (R Z6715 u16 16) u80 80),Z1024,Z1024⟩,⟨(R Z1622 u87 87),(R Z7253 u28 28),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2714 113),(R Z7749 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5282 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1137,(R Z6845 u28 28),Z1137,Z1137⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2881⟩,⟨⟨Z402,(R (R Z5755 u42 42) u106 106),Z402,Z402⟩,⟨Z1254,Z6952,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7462,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3325⟩,⟨⟨(R u78 Z715 78),(R (R Z6234 u16 16) u80 80),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1493,Z7077,Z1493,Z1493⟩,⟨(R (R Z2456 u46 46) u64 64),Z7601,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4931 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R (R Z6765 u16 16) u80 80),Z1042,Z1042⟩,⟨Z1662,(R (R Z7301 u16 16) u80 80),Z1662,Z1662⟩,⟨(R Z2783 u102 102),Z7777,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z285,Z5372,Z285,Z285⟩,⟨(R u23 Z1154 23),Z6875,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2023,(R (R Z7383 u16 16) u80 80),Z2023,Z2023⟩,(R u43 Z3016 43)⟩,⟨⟨(R u43 Z522 43),Z5807,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1324 26),Z6977,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2232 107),Z7492,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3439⟩,⟨⟨Z764,(R (R (R Z6290 u16 16) u64 64) u80 80),Z764,Z764⟩,⟨Z1519,(R Z7131 u28 28),Z1519,Z1519⟩,⟨(R u113 Z2515 113),(R Z7633 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R (R Z5026 u60 60) u124 124),Z139,Z139⟩,⟨Z1100,(R Z6783 u28 28),Z1100,Z1100⟩,⟨(R u43 Z1789 43),(R (R Z7321 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2830,Z7804,Z2830,Z2830⟩⟩,⟨⟨(R Z347 u87 87),Z5460,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1205 23),(R Z6907 u28 28),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u38 Z2052 38),Z7408,(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z589 u28 28),Z5972,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1394,Z7004,Z1394,Z1394⟩,⟨(R u107 Z2277 107),(R (R Z7530 u28 28) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3528⟩,⟨⟨(R u23 Z941 23),Z6460,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1574 23),(R Z7169 u64 64),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2605 113),Z7657,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3880⟩⟩,⟨⟨⟨Z181,Z5207,Z181,Z181⟩,⟨Z1116,Z6811,Z1116,Z1116⟩,⟨Z1873,(R (R Z7338 u16 16) u80 80),Z1873,Z1873⟩,⟨Z2859,(R Z7845 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z372,(R (R Z5677 u60 60) u124 124),Z372,Z372⟩,⟨Z1221,(R (R Z6928 u16 16) u80 80),Z1221,Z1221⟩,⟨Z2074,Z7431,Z2074,Z2074⟩,Z3252⟩,⟨⟨(R u45 Z631 45),(R Z6064 u28 28),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1456,(R (R Z7057 u16 16) u80 80),Z1456,Z1456⟩,⟨(R u109 Z2323 109),Z7573,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3620⟩,⟨⟨Z995,(R (R Z6566 u28 28) u64 64),Z995,Z995⟩,⟨(R u23 Z1590 23),Z7193,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨Z2667,(R Z7684 u64 64),Z2667,Z2667⟩,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z6722,Z1029,Z1029⟩,⟨Z1627,(R Z7277 u64 64),Z1627,Z1627⟩,⟨(R u113 Z2725 113),(R Z7754 u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5298 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,Z6851,Z1141,Z1141⟩,⟨(R u38 Z1955 38),(R (R Z7363 u16 16) u80 80),(R u38 Z1955 38),(R u38 Z1955 38)⟩,Z2885⟩,⟨⟨(R u65 Z434 65),Z5769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,Z6960,Z1293,Z1293⟩,⟨(R u43 Z2214 43),Z7468,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3353⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (R Z6246 u16 16) u80 80),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1500,Z7086,Z1500,Z1500⟩,⟨Z2478,(R Z7611 u64 64),Z2478,Z2478⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4949 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1076,Z1076⟩,⟨(R Z1672 u80 80),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2787,Z7783,Z2787,Z2787⟩⟩,⟨⟨Z300,Z5378,Z300,Z300⟩,⟨(R u23 Z1160 23),(R (R Z6885 u16 16) u80 80),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2029,(R (R Z7388 u16 16) u80 80),Z2029,Z2029⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z5840 u42 42) u60 60) u106 106) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1360,(R Z6991 u64 64),Z1360,Z1360⟩,⟨(R u107 Z2236 107),Z7503,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3464⟩,⟨⟨(R Z775 u80 80),(R Z6312 u28 28),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z7139,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u113 Z2552 113),(R Z7642 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3827⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z5044 u42 42) u60 60) u106 106) u124 124),Z160,Z160⟩,⟨Z1104,Z6789,Z1104,Z1104⟩,⟨(R u107 Z1827 107),(R (R Z7325 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2838 u87 87),Z7819,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z5478 u60 60) u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1209 23),(R Z6916 u64 64),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2056,Z7414,Z2056,Z2056⟩,Z3211⟩,⟨⟨Z594,Z6010,Z594,Z594⟩,⟨Z1401,(R Z7015 u64 64),Z1401,Z1401⟩,⟨(R u45 Z2311 45),(R Z7538 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3575⟩,⟨⟨Z971,Z6480,Z971,Z971⟩,⟨Z1578,(R (R Z7176 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u113 Z2617 113),Z7664,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩⟩,⟨⟨⟨Z186,Z5221,Z186,Z186⟩,⟨Z1125,(R Z6819 u28 28),Z1125,Z1125⟩,⟨Z1878,(R (R (R Z7343 u16 16) u28 28) u80 80),Z1878,Z1878⟩,Z2869⟩,⟨⟨Z380,(R (R Z5702 u60 60) u124 124),Z380,Z380⟩,⟨Z1241,Z6934,Z1241,Z1241⟩,⟨Z2083,(R Z7444 u28 28),Z2083,Z2083⟩,Z3261⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6078,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z7062 u16 16) u80 80),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2327 109),Z7580,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3639⟩,⟨⟨Z1002,(R Z6600 u64 64),Z1002,Z1002⟩,⟨Z1601,Z7211,Z1601,Z1601⟩,⟨(R Z2676 u124 124),(R (R Z7696 u28 28) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z4798⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28050 ok28050)
