import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 8264916047727113371672) (lf 123708011454617) (lf 123708011454617)) (node (lf 67624059232299) (lf 1071979315988381704) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 855761998687174670) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454791) (lf 3244397) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 15033171996) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 950362886608748582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1621353597059760168) (lf 846770199171924010) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 927828394321764490) (lf 11275624488) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228259883) (lf 7600977385056530694184) (lf 4228259883) (lf 4228259883)) (node (lf 990904631520952460) (lf 639585917098639368) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528306159701) (lf 765703199339659302) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893331) (lf 819734300642738192) (lf 10268893331) (lf 10268893331)) (node (lf 64325524299797) (lf 113261912113206) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827015) (lf 8707601870102859120652) (lf 1827015) (lf 1827015)) (node (lf 8523620417) (lf 882808885621522488) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 9150512885654113337368) (lf 1351717) (lf 1351717)) (node (lf 33538661785629) (lf 1044957718492545036) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 846764700808478740) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3506553) (lf 5033271307) (lf 5033271307)) (node (lf 3959791659) (lf 7822230222052832739358) (lf 3959791659) (lf 3959791659)) (node (lf 14295867589) (lf 950367284923760682) (lf 14295867589) (lf 14295867589)) (node (lf 1908905) (lf 97867272749106) (lf 1908905) (lf 1908905))) (node (node (lf 10035389090457605750796) (lf 1144021519816441908) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449600015) (lf 819749694074175532) (lf 7449600015) (lf 7449600015)) (node (lf 1071978770998050958) (lf 747672310303211528) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9150688575524852891828) (lf 8560136018197622521894) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10330573028832560971784) (lf 9150341744470226436112) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1098981675319574676) (lf 14227767354) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885013) (lf 846753699786522636) (lf 16711885013) (lf 16711885013)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 864783491727163420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 1062972117136277518) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 6936777493816350752788) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 10939924496) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723179) (lf 9150449838557864919070) (lf 59927477723179) (lf 59927477723179)) (node (lf 15637979273) (lf 116011630624816) (lf 15637979273) (lf 15637979273)) (node (lf 13429720636300764741676) (lf 1044939577892864062) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 1008918479804039244) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9371765743541136310324) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 8781496930589865377800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 7010609518202224869418) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 9371810759746200797200) (lf 10671579275) (lf 10671579275)) (node (lf 135802505322663) (lf 139650862661696) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 8560136003903971360780) (lf 1810643) (lf 1810643)) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 954863182198259740) (lf 26940786663461) (lf 26940786663461)) (node (lf 105565935550622) (lf 14966587448) (lf 105565935550622) (lf 105565935550622)) (node (lf 7449944167) (lf 1044925284241702948) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 123156241842204) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 98967321215016) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 122608297836606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718415) (lf 90163711967268) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283283) (lf 16644333688) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579221) (lf 9150593965840568942644) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 747685508469276684) (lf 729111) (lf 729111)) (node (lf 17114816755) (lf 882808885621522480) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014166282391) (lf 918817891967795224) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279136281) (lf 136354475212896) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321693) (lf 738668407435853838) (lf 6510321693) (lf 6510321693)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079192) (lf 98966247473176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 94905178124558541550665754) (lf 1004392886252634124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714764448) (lf 8560136005003482988558) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (node (lf 89464347826477860678582308) (lf 756691602709479454) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115624304800) (lf 1062972118746890278) (lf 106115624304800) (lf 106115624304800)) (node (lf 16712016103) (lf 1062942981286101034) (lf 16712016103) (lf 16712016103))) (node (node (lf 9346855575561) (lf 1008900885470511148) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288653839) (lf 9371864816135868874792) (lf 3288653839) (lf 3288653839)) (node (lf 1062970472097415308) (lf 765699906710355976) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 112434528969722038816768052) (lf 846767993437683750) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671546515) (lf 1008885487810871312) (lf 10671546515) (lf 10671546515)) (node (lf 103915996995749) (lf 9371954895824997842998) (lf 103915996995749) (lf 103915996995749)) (node (lf 1630359) (lf 6936723446222775697420) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 1071960072789655608) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 116558433779736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12886450356) (lf 1004392886386851854) (lf 12886450356) (lf 12886450356)) (node (lf 1990891) (lf 6936714443421567451156) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 1053936882281627786) (lf 9371756724247253647390) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125908377247941) (lf 1044951123436044330) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742763) (lf 1098976176351641650) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520417992845) (lf 12215148598) (lf 88520417992845) (lf 88520417992845)) (node (lf 11142328850567661961230) (lf 105564659515436) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 44535523155985) (lf 765686708812726280) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523817079) (lf 93462246850602) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307817394325) (lf 7600833256674315042832) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638441930803) (lf 17046683706) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272217) (lf 1044912086343614476) (lf 15101272217) (lf 15101272217)) (lf 3408145))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 3691323431) (lf 11274616860) (lf 3691323431) (lf 3691323431)) (node (lf 69823216705591) (lf 950352989795991572) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778560549) (lf 855765297222058004) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136196747268) (lf 1008895936929988632) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 9150512888952648220702) (lf 59926672416805) (lf 59926672416805)) (node (lf 127556637982856) (lf 129757338239024) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726061) (lf 1099005863165591656) (lf 15906726061) (lf 15906726061))) (node (node (lf 46730922074131) (lf 13826023502) (lf 46730922074131) (lf 46730922074131)) (node (lf 92487031319406406334308386) (lf 8265006135112823734324) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134705007206597) (lf 1062924286098538504) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 8707709972986590625834) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164980977407000588) (lf 9150593946049359642640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1107986125593821334) (lf 123158993305676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 855760900383555596) (lf 1827019) (lf 1827019)) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 123151745237020) (lf 31339370061863) (lf 31339370061863)) (node (lf 139650796011678) (lf 1004393987374891044) (lf 139650796011678) (lf 139650796011678)) (node (lf 16040927463) (lf 765703206855852070) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080514063) (lf 774708756708950046) (lf 2080514063) (lf 2080514063)) (node (lf 130303739125901) (lf 8264961092519480180776) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 1062972120760156228) (lf 59928820162629) (lf 59928820162629)) (node (lf 15973843176) (lf 1062939679261065252) (lf 15973843176) (lf 15973843176))) (node (node (lf 117110136283269) (lf 1144050657881211000) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299827) (lf 9372062981116543303732) (lf 64325524299827) (lf 64325524299827)) (node (lf 974919) (lf 87970325921804) (lf 974919) (lf 974919)) (node (lf 115457101795695841518534718) (lf 1071960072789655600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843104918) (lf 7600770210677578252312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339638497305) (lf 1004379691844468744) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 6936723447322287325198) (lf 15101305045) (lf 15101305045)) (lf 3457325)))) (node (node (node (node (lf 1335429) (lf 3326265) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 100065759117336) (lf 303139) (lf 303139)) (node (lf 35738222026805) (lf 122604942131212) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 1062927584633421838) (lf 876645) (lf 876645))) (node (node (lf 92919001391241) (lf 3228021) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 92369580261406) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 950357389318963242) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 10737877040) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44531361898505) (lf 1144008874291871788) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449485327) (lf 9371873823335123632168) (lf 7449485327) (lf 7449485327)) (node (lf 100948774286038799349235726) (lf 6125057697579801018376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706483601589) (lf 6936777503711955402790) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282159239) (lf 6641539514444890226704) (lf 12282159239) (lf 12282159239)) (node (lf 134702322573477) (lf 1008911876090232890) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 7010528436916257636364) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 1098982770468175928) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 116008006582286) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990819) (lf 6936741465019331723284) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 100066161770526) (lf 26941055131685) (lf 26941055131685)) (node (lf 6912860231) (lf 1098994318964588586) (lf 6912860231) (lf 6912860231)) (node (lf 16846282987) (lf 130852622024760) (lf 16846282987) (lf 16846282987))) (node (node (lf 720655664502898824) (lf 1335354) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362477613) (lf 8265096202707324796972) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 1044909887320358920) (lf 1745107) (lf 1745107)) (node (lf 16712130803) (lf 93463857463338) (lf 16712130803) (lf 16712130803))) (node (node (lf 972861642219094152) (lf 98965710602256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407855638) (lf 8265069192104676802624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 846753699786588172) (lf 761931) (lf 761931)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 954857684640038940) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309023) (lf 122605479067668) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 8707709960891962720276) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 107212987154460) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538124849165) (lf 123155906297886) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 122608163455032) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 6936723459416915230756) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 1144030866671910996) (lf 46732801155093) (lf 46732801155093)) (node (lf 819754100241744018) (lf 7822338320538517733428) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9003002018649834406084) (lf 6936615359831718608908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 8707718980185845383210) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478164998020038557708) (lf 139647641436176) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 31339772813353) (lf 123159127523406) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 6936642382528994508814) (lf 1728667) (lf 1728667)) (lf 3473695))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 954868679756480540) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592317) (lf 122606552809508) (lf 4362592317) (lf 4362592317)) (node (lf 16040911047) (lf 846768000148668454) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 1008895937332641822) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884109) (lf 927833887450021928) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 1071984269629177960) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679219) (lf 7010564478907416199204) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 5829855753602429288464) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538930286629) (lf 1116992771199549494) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777875) (lf 1062937482385784844) (lf 1777875) (lf 1777875)) (node (lf 140204310388927) (lf 846774590507515954) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521357598865) (lf 7084306412609045069848) (lf 88521357598865) (lf 88521357598865)) (node (lf 66524816023593) (lf 950352988990685192) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 7010528438015769264142) (lf 794719) (lf 794719)) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 7822284261949826400280) (lf 1351843) (lf 1351843)) (node (lf 33539064504349) (lf 950363984375562252) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 765699907515662356) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 9371720695450234617886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1613893) (lf 950362886877184042) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 127554087092272) (lf 16712016101) (lf 16712016101))) (node (node (lf 44533509398541) (lf 1116999922052169780) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228210703) (lf 136350717116456) (lf 4228210703) (lf 4228210703)) (node (lf 131405532717199) (lf 8560027915313891016712) (lf 131405532717199) (lf 131405532717199)) (node (lf 134705544077493) (lf 91264834273318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330428896601853558792) (lf 7084306408210998558736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702859460757) (lf 1117004865827602490) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288921) (lf 8707628891700623392780) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 1062952873400860732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 10603446300) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 1004406080526581774) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 855765297221992468) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559947) (lf 3244417) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538124898341) (lf 1008893184392511518) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503843527) (lf 14965735472) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 1044938478381236284) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662154376) (lf 12886237248) (lf 87970662154376) (lf 87970662154376)) (node (lf 4362477585) (lf 139649520484396) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 74772159856648) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 6936777505910978658346) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080612379) (lf 1008885487811117072) (lf 2080612379) (lf 2080612379)) (node (lf 105015642841239) (lf 116561118134336) (lf 105015642841239) (lf 105015642841239)) (node (lf 614427) (lf 1062926485121597452) (lf 614427) (lf 614427)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 864790088797028380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691372703) (lf 122606687879206) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443547845) (lf 90170691289124) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 98960543219740) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90671650296583557193433100) (lf 7084360464600666636328) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 1004407183125233724) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 6936741473815424745508) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840614172431630340) (lf 15033172035) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1089971177395601554) (lf 8265069185507607035956) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 666609713886167052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708339416) (lf 103358120001584) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10551960982613777399822) (lf 810731499300290584) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558553) (lf 123159530176596) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 765699907113009166) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195173))) (node (node (node (lf 9740061028098481635332) (lf 3260777) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128485) (lf 13690830876) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738222010417) (lf 950352991003951142) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266164902) (lf 1071947981517602854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124972175) (lf 1144021518340046878) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062952877763674252) (lf 7527136365566029725736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 630578717843881992) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 1098968476816965668) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080579607) (lf 83572547584016) (lf 2080579607) (lf 2080579607)) (node (lf 64325255864357) (lf 105565330604086) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777815) (lf 738667307924226060) (lf 1777815) (lf 1777815)) (node (lf 1148553160883421374) (lf 7010609522600271380530) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123705863954577) (lf 92369177608216) (lf 123705863954577) (lf 123705863954577)) (node (lf 94300641436780481776877608) (lf 1004406080123928584) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1843423) (lf 78070694674446) (lf 1843423) (lf 1843423)) (lf 3391797))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 123708011454609) (lf 94568200896536) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638576115755) (lf 1004380791624548364) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 7010609502809062080526) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9731907719) (lf 3260781) (lf 9731907719) (lf 9731907719)) (node (lf 57728186064937) (lf 16643981340) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691421857) (lf 1004406082137194534) (lf 106115691421857) (lf 106115691421857)) (node (lf 13282196222757368004648) (lf 855777398426681386) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 927828394321764486) (lf 13087604776) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288686607) (lf 8265060171711282511912) (lf 3288686607) (lf 3288686607)) (node (lf 1062962225558880396) (lf 6936615357632695353352) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528306045013) (lf 6936741474914936373286) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671562903) (lf 79168729743376) (lf 10671562903) (lf 10671562903)) (node (lf 64324987297813) (lf 116560447045686) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023647) (lf 9002749775282748817420) (lf 2023647) (lf 2023647)) (node (lf 8120967233) (lf 103359462211640) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 113259898847256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11658630518499585720364) (lf 1071979316256817164) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1990887) (lf 1098966279941685268) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 8264952079822667284510) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15369609413) (lf 1004410480452206634) (lf 15369609413) (lf 15369609413)) (node (lf 16712016041) (lf 846774597218435122) (lf 16712016041) (lf 16712016041))) (node (node (lf 10035389090457605750792) (lf 1008906383028650038) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11142112670088564097038) (lf 9150404810258172526636) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1071978770998018190) (lf 8560036922513145774088) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1103514964915290292) (lf 8707709970787567370278) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88520954929301) (lf 92368640737296) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098977826827436180) (lf 1117015860944044090) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368537) (lf 855760899175481356) (lf 14564368537) (lf 14564368537)) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3490127) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 954855485616750620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823350956063) (lf 1071979316391034894) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 7010564470111323176980) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 13087408144) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 105563719991326) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638143113) (lf 122608700391472) (lf 15638143113) (lf 15638143113)) (node (lf 1639370194860736556) (lf 1071961175657136190) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 12013723795) (lf 13691543628) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 1116991671687921716) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007239381) (lf 855758701360300040) (lf 134705007239381) (lf 134705007239381)) (node (lf 2039929) (lf 7231970447087142141994) (lf 2039929) (lf 2039929))) (node (node (lf 86871821664394) (lf 112159850332176) (lf 86871821664394) (lf 86871821664394)) (node (lf 855784546461073558) (lf 9150512914241415659596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 8707709956493916209164) (lf 1810635) (lf 1810635)) (lf 3440925))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 1116992771199516700) (lf 31338833174565) (lf 31338833174565)) (node (lf 139650863194294) (lf 122608298491966) (lf 139650863194294) (lf 139650863194294)) (node (lf 7047274535) (lf 1062939682751217700) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 136350381572124) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739125925) (lf 9371756729744811786280) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 1062972120357503038) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983758) (lf 846766893926055972) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 99516071190661) (lf 16643981379) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864371) (lf 123157382692916) (lf 64325255864371) (lf 64325255864371)) (node (lf 680007) (lf 765699906978791436) (lf 680007) (lf 680007)) (node (lf 17114816747) (lf 103359462211632) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282383) (lf 1116976278524887064) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953542185) (lf 9372063005305799114848) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 6936714440123032567822) (lf 6241820749) (lf 6241820749)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3227961) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079184) (lf 7084369463003828371480) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 94905178124558541550600218) (lf 1004393985764278284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958095008) (lf 8781496933888400261134) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 7527028273677414498334) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304800) (lf 1071979318001647654) (lf 106115624304800) (lf 106115624304800)) (node (lf 1908967) (lf 1071950180540858410) (lf 1908967) (lf 1908967))) (node (node (lf 26939175854093) (lf 1008913530458210348) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449485351) (lf 8265069178910537269288) (lf 7449485351) (lf 7449485351)) (node (lf 44535523139599) (lf 87970057420808) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724904574675183108148) (lf 855775192826642470) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159251) (lf 1116971880478375952) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995733) (lf 136351656640566) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023575) (lf 765688905688498188) (lf 2023575) (lf 2023575)) (node (lf 3227907) (lf 1098981670956531768) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 9150593950447406153752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12886450348) (lf 1004393985898496014) (lf 12886450348) (lf 12886450348)) (node (lf 1925315) (lf 9002749779680795328532) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 1053936882281627786) (lf 819741997492781086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111747289221) (lf 1062965521945559082) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181262891) (lf 103364830920760) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417992841) (lf 13087719478) (lf 88520417992841) (lf 88520417992841)) (node (lf 11142328850567661928462) (lf 9150503889449974857772) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 53331750412305) (lf 74770549178376) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 846770192460939306) (lf 8121147447) (lf 8121147447))) (node (node (lf 720660063086346376) (lf 9150359758868735950864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339772796967) (lf 8265060184905422045248) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040025) (lf 1062926485121531916) (lf 2040025) (lf 2040025)) (lf 3457297))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 3691307015) (lf 1144006672784883740) (lf 3691307015) (lf 3691307015)) (node (lf 4228341791) (lf 1004396185324437524) (lf 4228341791) (lf 4228341791)) (node (lf 15906709733) (lf 1044916484390191124) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017453136398098436) (lf 1008913529116033048) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538393350157) (lf 113260301500446) (lf 33538393350157) (lf 33538393350157)) (node (lf 1044953874094915720) (lf 130856849883184) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 130307900154029) (lf 6272640672762163413028) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509587) (lf 1008922877850550356) (lf 46731190509587) (lf 46731190509587)) (node (lf 92487031301390908245950482) (lf 9150449850652492824628) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 1071931485487497224) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032761) (lf 8781496949281563050026) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478164998020038606868) (lf 123154966773776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1107989974220062870) (lf 136353133035596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 8707718963693170966540) (lf 2056415) (lf 2056415)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 136347495383068) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 950352990869733412) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 91270202916902) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 878296495940796446) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 100066832859176) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 127558314950736) (lf 44535388872717) (lf 44535388872717)) (node (lf 1949932) (lf 1098968476816900132) (lf 1949932) (lf 1949932))) (node (node (lf 810731505810817156) (lf 17046986878) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 29140480991253) (lf 139650057355316) (lf 29140480991253) (lf 29140480991253)) (node (lf 581655) (lf 846764700271607820) (lf 581655) (lf 581655)) (node (lf 140204578889967) (lf 1098981670956531760) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8191210140627843104910) (lf 86871619387416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 66524279119913) (lf 1004380791356112904) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 8707610878401625505806) (lf 15101305037) (lf 15101305037)) (lf 3359023)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 864774695634288664) (lf 319523) (lf 319523)) (node (lf 35738222026797) (lf 1004400582834143244) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 9003056021156922195982) (lf 942183) (lf 942183))) (node (node (lf 10268844169) (lf 3277173) (lf 10268844169) (lf 10268844169)) (node (lf 92919873962120) (lf 9371702681051725103134) (lf 92919873962120) (lf 92919873962120)) (node (lf 1614019) (lf 1004400584847409194) (lf 1614019) (lf 1614019)) (node (lf 16712016101) (lf 103364830920752) (lf 16712016101) (lf 16712016101))) (node (node (lf 44533509398543) (lf 864790095440904244) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228210727) (lf 116559507521576) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644900102929465358) (lf 6272631650169745866760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641205973) (lf 7010564480006927826982) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6715326495144419672198) (lf 9150296708473952649232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573461) (lf 1116998268757737530) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 7231889365801174908940) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 8707718990081450033212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 810734797835190300) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592315) (lf 122605076348942) (lf 4362592315) (lf 4362592315)) (node (lf 8929278100447367282850) (lf 801722100888240148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 33538393350187) (lf 9371765731446508404766) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695943) (lf 1099000916034355242) (lf 1695943) (lf 1695943)) (node (lf 16040943819) (lf 134151156957240) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724123619464) (lf 1597498) (lf 79724123619464) (lf 79724123619464)) (node (lf 3288702993) (lf 116559775957036) (lf 3288702993) (lf 3288702993)) (node (lf 1728707) (lf 801715505831755784) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 1044928579018031146) (lf 17114800375) (lf 17114800375))) (node (node (lf 972865490711134344) (lf 8264961079325340647440) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 93696104730989123407757334) (lf 9150512907644345892928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 855760899175546892) (lf 1007709) (lf 1007709)) (lf 3293461))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774343) (lf 1116987273641295900) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523341879) (lf 1004406080929234964) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 9002857866071852417044) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 92369915805724) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723173) (lf 136350046027806) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 122608297689144) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 8560036937906308562980) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509573) (lf 1117015863829921888) (lf 46731190509573) (lf 46731190509573)) (node (lf 1089971177462849698) (lf 9150503893848021368884) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8117540287063797563540) (lf 639588118269378572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708437736) (lf 9002866885365735079978) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302559) (lf 711652306021744664) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 136353267253326) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 7010429358823966933006) (lf 2056395) (lf 2056395)) (lf 3490079))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 1116998268757737500) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356228145) (lf 1004407181514620964) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911015) (lf 855775199403425830) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431691) (lf 1116982328389730334) (lf 113809185431691) (lf 113809185431691)) (node (lf 846771849111306380) (lf 1008898681950650408) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 1071986468652433516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 9002812838871671652388) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087250813060) (lf 6198790635077291409424) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538930286613) (lf 12214288438) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827033) (lf 1071944681640542220) (lf 1827033) (lf 1827033)) (node (lf 1148555360443678942) (lf 855781789896474674) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677910169) (lf 7527028270378879615000) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524816023577) (lf 1004396184519131144) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 8560054940210190172174) (lf 778319) (lf 778319)) (lf 3260721)))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 9150449835259330035736) (lf 1368227) (lf 1368227)) (node (lf 33539064438813) (lf 1004407179904008204) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 87970862727188) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 127554691580040) (lf 6715425577628246376478) (lf 127554691580040) (lf 127554691580040)) (node (lf 11953940561512599404548) (lf 1004406082405629994) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835899561) (lf 129753110380592) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44533509398537) (lf 12080021539) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449436175) (lf 139649252048936) (lf 7449436175) (lf 7449436175)) (node (lf 131405532684431) (lf 747672308155727880) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117027414004498644) (lf 1044926379994841126) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330573011789929414664) (lf 7527028265980833103888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322458773) (lf 13690830906) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901657) (lf 8781415867995595816972) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 1098981670956695612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 1144001175226662940) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356211743) (lf 1004407180038225934) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258181) (lf 1044916484390125588) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559941) (lf 774708755769425936) (lf 15944059559941) (lf 15944059559941)) (node (lf 24741897609229) (lf 1116979577060016158) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 116011093688368) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 1062952876890751036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605713) (lf 7822239241346715402292) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 1044909887320424456) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 846770192461004842) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 9664151568) (lf 3959660571) (lf 3959660571)) (node (lf 135802505322675) (lf 123158187999296) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007643) (lf 7010609501709550452748) (lf 1007643) (lf 1007643)) (lf 3473689))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 927840484519739420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117047) (lf 116009886548010) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443547813) (lf 801730904363253796) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 100066497314844) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421238059478307651596) (lf 7822230227550390878248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1044938474622967868) (lf 13758980235) (lf 13758980235)) (node (lf 16040943823) (lf 7010528450110397169700) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980840616371454885892) (lf 15033983072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 113261777895476) (lf 1482805) (lf 1482805)) (node (lf 729171) (lf 6936642381429482881036) (lf 729171) (lf 729171)) (node (lf 136905574121688) (lf 104457765847088) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10551960982613777367054) (lf 819738698689249304) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524816023607) (lf 9371954912317672259668) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 87970460073998) (lf 1810525) (lf 1810525)) (lf 3227941))) (node (node (node (lf 9740061028098951421958) (lf 3309929) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 31338833158153) (lf 13825064988) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575929) (lf 1004396186532397094) (lf 4362575929) (lf 4362575929)) (node (lf 1908841) (lf 93469226172458) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 864783498371137576) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 7600923341861002149928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 6936606350433440595976) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 8560136017098110894116) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 711647907975233552) (lf 3691192343) (lf 3691192343)) (node (lf 64325255864341) (lf 112162400469046) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728711) (lf 6936714439023520940044) (lf 1728711) (lf 1728711)) (node (lf 9408965512754617893054) (lf 8781496953679609561138) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454623) (lf 9371702677753190219800) (lf 123708011454623) (lf 123708011454623)) (node (lf 94300641405253634983526424) (lf 1004407179635572744) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827023) (lf 801718802756026382) (lf 1827023) (lf 1827023)) (lf 3506485))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 864779649745617040) (lf 7527082313574408159256) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 94902964506261946789871642) (lf 1004384090159480844) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709958095064) (lf 7231970431693979353102) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10268778631) (lf 3309933) (lf 10268778631) (lf 10268778631)) (node (lf 57727649128457) (lf 1144050653250650140) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115624304800) (lf 1004407181648838694) (lf 106115624304800) (lf 106115624304800)) (node (lf 1621361843598311464) (lf 882798996190953514) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 927828394254614662) (lf 1144006675268616232) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449485355) (lf 9150503887250951602216) (lf 7449485355) (lf 7449485355)) (node (lf 1062970472097464460) (lf 639585919246123016) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528305913909) (lf 801731996492890150) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893319) (lf 864770297587531792) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 9150593966940080570422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826967) (lf 6272640659568023879692) (lf 1826967) (lf 1826967)) (node (lf 211114689232960) (lf 1044938474622779448) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 8265096191712208519192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11658630518499183001628) (lf 1004384090293698574) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1892547) (lf 6567779561946705330196) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 94569476931722) (lf 9150395795362336374814) (lf 94569476931722) (lf 94569476931722)) (node (lf 15369674949) (lf 116009885892650) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 855781796473192498) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 1008913531129298998) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11142328850567661961254) (lf 100067101294636) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8781650092016033906830) (lf 765686706665242632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027413064843444) (lf 8781496947082539794470) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 88520954929289) (lf 9371702673355143708688) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675319459988) (lf 15033172026) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843417) (lf 882782497342357516) (lf 1843417) (lf 1843417)) (lf 3293453))) (node (node (node (lf 13221568645) (lf 3539279) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1008898681950502940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341815) (lf 1099000914155307022) (lf 4228341815) (lf 4228341815)) (node (lf 7852564549) (lf 9002812830075578630164) (lf 7852564549) (lf 7852564549))) (node (node (lf 80999653353768227677749252) (lf 774708756306296856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350181) (lf 9371810767442782191646) (lf 33538393350181) (lf 33538393350181)) (node (lf 127557845958852) (lf 14965932080) (lf 127557845958852) (lf 127557845958852)) (node (lf 1639370194458083372) (lf 1098982773421408318) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439284424723) (lf 12080070708) (lf 32439284424723) (lf 32439284424723)) (node (lf 134704738771141) (lf 882780299124572168) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131113) (lf 846770193803214890) (lf 8121131113) (lf 8121131113))) (node (node (lf 33537050976269) (lf 113259361976336) (lf 33537050976269) (lf 33537050976269)) (node (lf 1107989974220161190) (lf 113263388508236) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 8781496932788888633356) (lf 2056413) (lf 2056413)) (lf 3473693))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 12214255644) (lf 22542605918217) (lf 22542605918217)) (node (lf 139650863194270) (lf 127558315409512) (lf 139650863194270) (lf 139650863194270)) (node (lf 7449927751) (lf 1071946882005975076) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 1335324) (lf 1171471) (lf 1171471)) (node (lf 103915460059277) (lf 819747495050919976) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 1071979319612260414) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960233) (lf 855774093315014692) (lf 16040960233) (lf 16040960233))) (node (node (lf 117108257235077) (lf 16644595832) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661834789) (lf 9371954894725486215220) (lf 33538661834789) (lf 33538661834789)) (node (lf 679959) (lf 87970325856268) (lf 679959) (lf 679959)) (node (lf 2089087) (lf 1044938474622779440) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 10200776728) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953542169) (lf 139653010145376) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820701) (lf 747675606690611214) (lf 6241820701) (lf 6241820701)) (lf 3424553)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624741008) (lf 7822239225953552613400) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 94905178124557991190806554) (lf 950352989259120652) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709958062240) (lf 855761999895183374) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 9731907717) (lf 3178869) (lf 9731907717) (lf 9731907717)) (node (lf 128104447402149) (lf 7600815249972386922526) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953567392) (lf 116009885630506) (lf 12953567392) (lf 12953567392)) (node (lf 15638257833) (lf 1098971778305130538) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361898509) (lf 11544059948) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228259855) (lf 9150512894450206359592) (lf 4228259855) (lf 4228259855)) (node (lf 61028197556295) (lf 87970057486344) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641320661) (lf 1044926379994775590) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546503) (lf 9663905808) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460787) (lf 139650191573046) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002143725928598) (lf 765688906225369100) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3252619) (lf 1044939574134423608) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 123155503644696) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685050028) (lf 950352989393338382) (lf 12685050028) (lf 12685050028)) (node (lf 1925283) (lf 6936723450620822208532) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 128654337392778) (lf 7822239229252087496734) (lf 128654337392778) (lf 128654337392778)) (node (lf 8412670172895966150788) (lf 1071972721200316458) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 104464342564920) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 1144014371850010678) (lf 88520417976457) (lf 88520417976457)) (node (lf 11142328850567259275278) (lf 112161729380396) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 53331750395921) (lf 846751500763267080) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800679) (lf 855777391849898026) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969714099905612644488) (lf 94567664025616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93694038668630720082395158) (lf 9150503900445091135552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777817) (lf 1071933684510490636) (lf 1777817) (lf 1777817)) (lf 3522833))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 810742494416699420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341883) (lf 122605479002132) (lf 8523341883) (lf 8523341883)) (node (lf 16443580645) (lf 1098959680723943444) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 10939990040) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477755949) (lf 116558836432926) (lf 59927477755949) (lf 59927477755949)) (node (lf 127557845958792) (lf 134155384815664) (lf 127557845958792) (lf 127557845958792)) (node (lf 15906676941) (lf 747687701318516772) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004497941) (lf 14228414548) (lf 29139004497941) (lf 29139004497941)) (node (lf 133602945179827) (lf 105565196386356) (lf 133602945179827) (lf 133602945179827)) (node (lf 134705007206549) (lf 1098953083654373384) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643491687329514818043960) (lf 9002857878166480322602) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478164998020038606860) (lf 9371954874934276915216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653868811560468630) (lf 139651667968076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 8707745985290935238668) (lf 1728715) (lf 1728715)) (lf 3408159))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 475164) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356260921) (lf 1004396186398179364) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257863) (lf 801732003874881574) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301739535) (lf 810737553727979550) (lf 5301739535) (lf 5301739535)) (node (lf 130304812884133) (lf 9371765736944066543656) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 130856849883216) (lf 59928820162573) (lf 59928820162573)) (node (lf 1949928) (lf 801730897383931940) (lf 1949928) (lf 1949928))) (node (node (lf 954846693886673028) (lf 17047249022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412517) (lf 864791188308705334) (lf 64324987412517) (lf 64324987412517)) (node (lf 974871) (lf 882793497290637324) (lf 974871) (lf 974871)) (node (lf 140204578889919) (lf 1062957271447273520) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140627843072142) (lf 6641584554839210524696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 66524279119897) (lf 1004392885984198664) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832804045) (lf 765690005736996878) (lf 14832804045) (lf 14832804045)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 918817891968040984) (lf 352291) (lf 352291)) (node (lf 35738222026781) (lf 122604942196748) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 8781713106670514438158) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11342585993) (lf 3309941) (lf 11342585993) (lf 11342585993)) (node (lf 127554691580068) (lf 774706001218994206) (lf 127554691580068) (lf 127554691580068)) (node (lf 1630403) (lf 116009885696042) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 104464342564912) (lf 1908965) (lf 1908965))) (node (node (lf 26939175837705) (lf 1008905283517022260) (lf 26939175837705) (lf 26939175837705)) (node (lf 2886000655) (lf 123156577386536) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644900102929432590) (lf 738665108900970504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641205941) (lf 846767993437749286) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1253401) (lf 86871082516496) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 12885426234) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385241) (lf 765688907835981836) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 882808886426894396) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 819741997224149020) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244511) (lf 122605076414478) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 81367618945044) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 864777994169171998) (lf 26941055131661) (lf 26941055131661)) (node (lf 1892551) (lf 122607492284464) (lf 1892551) (lf 1892551)) (node (lf 16040943787) (lf 855787294031331388) (lf 16040943787) (lf 16040943787))) (node (node (lf 87970662170764) (lf 1116999922857476160) (lf 87970662170764) (lf 87970662170764)) (node (lf 4362477609) (lf 123156845821996) (lf 4362477609) (lf 4362477609)) (node (lf 1990867) (lf 846751500763332616) (lf 1990867) (lf 1990867)) (node (lf 16712130791) (lf 1062942977795948586) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711117960) (lf 9150404794865009737744) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 93696104730988573316399126) (lf 113262583201856) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761883) (lf 76971183112204) (lf 761883) (lf 761883)) (lf 3375385))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 819747502366670982) (lf 11543085084) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216672799) (lf 1099000914557960212) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676933) (lf 747687708834709540) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 107213658325020) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 127558314950712) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 765702099828031524) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 15033172003) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 112162266251316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 720657313635139596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 97860293378096) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10551960965571011592206) (lf 756688302966538264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524279136309) (lf 139651802185806) (lf 66524279136309) (lf 66524279136309)) (node (lf 1663131) (lf 9002677718788222386190) (lf 1663131) (lf 1663131)) (lf 3522847))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339370061861) (lf 12885426204) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592313) (lf 1044957720103157796) (lf 4362592313) (lf 4362592313)) (node (lf 16577781927) (lf 1044926383753330726) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763674276) (lf 11274764328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 5239505895649074839560) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846332147) (lf 846766893926121508) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 7526956208386795044880) (lf 1237015) (lf 1237015)) (node (lf 64325524332597) (lf 1144014369366425654) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777863) (lf 1098966279404814348) (lf 1777863) (lf 1777863)) (node (lf 1148555360443547838) (lf 1071954575231483954) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123705863954585) (lf 7822176175558769311768) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279021593) (lf 122604673695752) (lf 66524279021593) (lf 66524279021593)) (node (lf 1040479) (lf 78069084061710) (lf 1040479) (lf 1040479)) (lf 3162419)))) (node (node (node (node (lf 1204363) (lf 3309885) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 105563317338136) (lf 1400995) (lf 1400995)) (node (lf 35738221977629) (lf 1004410478438940684) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 801728704534691860) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 127554691563656) (lf 810734798238023710) (lf 127554691563656) (lf 127554691563656)) (node (lf 11953940565910645915652) (lf 950363986388828202) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2040041) (lf 130852622024752) (lf 2040041) (lf 2040041))) (node (node (lf 10035244958226898321416) (lf 12080930868) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449600039) (lf 7822230229749414133804) (lf 7449600039) (lf 7449600039)) (node (lf 1071978770998051014) (lf 747672308692598792) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1117027414004498612) (lf 7231970444888118886438) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10330573028832560988180) (lf 7600815242275805528080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 846776247694688404) (lf 1117005965339246650) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272277) (lf 9002776796880513089548) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 9003074060844199149628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 810740295393411100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956087) (lf 122605076611086) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258149) (lf 1062930883168043028) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957921293) (lf 878296495001272336) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 10603675678) (lf 59926403964965) (lf 59926403964965)) (node (lf 13356277897) (lf 122608163455024) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 1071960076145508412) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 35737416572945) (lf 8264961099116549947444) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 846751502105542664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 855777391849963562) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 9150449830861283524624) (lf 3959676955) (lf 3959676955)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 7231970430594467725324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1116991671687872540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200686117023) (lf 122606956314666) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369543845) (lf 90170691354660) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 107214597963804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 8264952085320225423400) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772278987) (lf 1044957721713770556) (lf 15772278987) (lf 15772278987)) (node (lf 17114718439) (lf 8560054952304818077732) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190675) (lf 1144037463741677664) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286643) (lf 9150539922645040398388) (lf 33538930286643) (lf 33538930286643)) (node (lf 729159) (lf 8707529812508821061644) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 127550328602672) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572064459407374) (lf 83566776254488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 136353669906516) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 846764700405825550) (lf 6510321749) (lf 6510321749)) (lf 3260709))) (node (node (node (lf 9740061028098951421956) (lf 3342697) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57728185999397) (lf 14227767324) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575921) (lf 122606686961702) (lf 4362575921) (lf 4362575921)) (node (lf 1621361843598311524) (lf 801734202898137130) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7600770206283894702214) (lf 1008898686447255592) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1062952877763625100) (lf 8265006128515753967656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 630578719991365640) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 8707709969688055742500) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 756683904920027152) (lf 3691241495) (lf 3691241495)) (node (lf 33538661720085) (lf 7822347328837284118582) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023635) (lf 7010501415318493364236) (lf 2023635) (lf 2023635)) (node (lf 8523817057) (lf 9002857882564526833714) (lf 8523817057) (lf 8523817057))) (node (node (lf 106113677861009) (lf 6715389545532692463640) (lf 106113677861009) (lf 106113677861009)) (node (lf 94300641436780481642561560) (lf 1044957718224109576) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2089183) (lf 6936777490517815869454) (lf 2089183) (lf 2089183)) (lf 3522869))))) (node (node (node (node (node (lf 155659) (lf 3178809) (lf 155659) (lf 155659)) (node (lf 1008894837821472912) (lf 8264952076524132401176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 94905178124558541550665770) (lf 122606285062156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714764448) (lf 846754800640425998) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11342520455) (lf 3342701) (lf 11342520455) (lf 11342520455)) (node (lf 57728185999369) (lf 17046683676) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953567420) (lf 1044957720237375526) (lf 12953567420) (lf 12953567420)) (node (lf 1621361843598295080) (lf 1044928582776586282) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1187857) (lf 810742501865848876) (lf 1187857) (lf 1187857)) (node (lf 4228259879) (lf 112161460944936) (lf 4228259879) (lf 4228259879)) (node (lf 8707854107422429315212) (lf 666607517010395144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724918087124272316468) (lf 91263223595046) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282175639) (lf 927820693310242832) (lf 12282175639) (lf 12282175639)) (node (lf 93091568025198314593222676) (lf 123157516910646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023623) (lf 747674507178983436) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 1062952873400696888) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138605) (lf 122606285078542) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892515) (lf 738671706507608084) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 128654404575394) (lf 98966650126366) (lf 128654404575394) (lf 128654404575394)) (node (lf 14295801989) (lf 122606955659306) (lf 14295801989) (lf 14295801989)) (node (lf 7449976939) (lf 1071954578587369522) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 1116992774085738550) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328842870677880846) (lf 11543199788) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 53331750412365) (lf 6936741458422261956616) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 8781713119864653971494) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 774698304637599760) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 16643981370) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 76971183046668) (lf 16711950553) (lf 16711950553)) (lf 3375377))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1116985074618007580) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 1004393986301149204) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564517) (lf 846758097833099284) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 954870333587488792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 112160789856286) (lf 26941055082509) (lf 26941055082509)) (node (lf 118760544960648) (lf 127558314950704) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906726093) (lf 129753110380624) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 13825761358) (lf 1220629) (lf 1220629)) (node (lf 92484965266054652776169490) (lf 1144013269854797876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134704738771093) (lf 1044909887320621064) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131065) (lf 8560136020396645777450) (lf 8121131065) (lf 8121131065))) (node (node (lf 10478020865789331144716) (lf 116557896908816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1107989974220161174) (lf 116561923440716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 9002857861673805905932) (lf 1810587) (lf 1810587)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 105557411708956) (lf 57727112241189) (lf 57727112241189)) (node (lf 1144019871287656606) (lf 130856850292846) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7449927719) (lf 1098968479770247204) (lf 7449927719) (lf 7449927719))) (node (node (lf 43431850270727) (lf 1597468) (lf 43431850270727) (lf 43431850270727)) (node (lf 130304812884139) (lf 7084369471799921393704) (lf 130304812884139) (lf 130304812884139)) (node (lf 42336231399437) (lf 122608700489796) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973843176) (lf 1044925280483147812) (lf 15973843176) (lf 15973843176))) (node (node (lf 117110136316053) (lf 1144050655733727352) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834773) (lf 136351522422836) (lf 33538661834773) (lf 33538661834773)) (node (lf 778311) (lf 801728703997820940) (lf 778311) (lf 778311)) (node (lf 8523800687) (lf 1062952873400696880) (lf 8523800687) (lf 8523800687))) (node (node (lf 8191075032088930599054) (lf 6641539518842936737816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 66524816023605) (lf 139654620758136) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241755165) (lf 747675607227482126) (lf 6241755165) (lf 6241755165)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1204357) (lf 1204357)) (node (lf 1008911880453030032) (lf 8264961083723387158552) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1548349) (lf 1004396184787566604) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 9002866869972572291086) (lf 843877) (lf 843877))) (node (node (lf 92919001325701) (lf 3195253) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 8264898036627138740254) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953551008) (lf 122606955397162) (lf 12953551008) (lf 12953551008)) (node (lf 16712016103) (lf 97867272699952) (lf 16712016103) (lf 16712016103))) (node (node (lf 26939175854089) (lf 13087637548) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449600049) (lf 113260972589096) (lf 7449600049) (lf 7449600049)) (node (lf 100949364644900102929465414) (lf 1098966279136378888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641320629) (lf 801731996895559718) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282224791) (lf 6198817656675055681552) (lf 12282224791) (lf 12282224791)) (node (lf 99517816152213) (lf 954868679756480570) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 6936741460621285212172) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 1062953972912341048) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 136349643374616) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 1004396184921784334) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 765693303735009300) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 9150404802561591132190) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1071979318270083114) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 127554087092280) (lf 15906726059) (lf 15906726059))) (node (node (lf 720655664502898824) (lf 123156241842234) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3288703017) (lf 113261241024556) (lf 3288703017) (lf 3288703017)) (node (lf 696403) (lf 74772159791112) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 882798990016774186) (lf 8523800631) (lf 8523800631))) (node (node (lf 972865490711134356) (lf 8264952072126085890064) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 93696104730989123407855654) (lf 112163071557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711884953) (lf 1098955282677366796) (lf 16711884953) (lf 16711884953)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 819749693805658140) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705567) (lf 1004400583371014164) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241477) (lf 7010609506107596963860) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 13087473688) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416781) (lf 9150593953745941037086) (lf 59926672416781) (lf 59926672416781)) (node (lf 127557845942408) (lf 122607492333618) (lf 127557845942408) (lf 127557845942408)) (node (lf 15906676909) (lf 747687701855387684) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190542357) (lf 14228676692) (lf 46731190542357) (lf 46731190542357)) (node (lf 133602945163411) (lf 9371810779537410097204) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 639588116121894924) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641238745) (lf 8560145027595900534826) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663780156267462668) (lf 136349106503696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558581) (lf 116562057658446) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 9003074034455920082956) (lf 2056403) (lf 2056403)) (lf 3440927))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 139646432919580) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356260913) (lf 122606552743972) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257831) (lf 91270202982438) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301854223) (lf 954870333990141982) (lf 5301854223) (lf 5301854223)) (node (lf 130303739076749) (lf 918826688061063208) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1062977070374420584) (lf 59928551661581) (lf 59928551661581)) (node (lf 1933544) (lf 6936777502612443775012) (lf 1933544) (lf 1933544))) (node (node (lf 954862087250813074) (lf 684626310076760080) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412501) (lf 1008906378532044854) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038938879508502) (lf 1044923083876270092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140204578824383) (lf 1099008059235991600) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140077751713934) (lf 6715371531134182948888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953443865) (lf 1004393985495842824) (lf 35737953443865) (lf 35737953443865)) (node (lf 123160135106764) (lf 6936741461720796839950) (lf 123160135106764) (lf 123160135106764)) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 10201022488) (lf 417827) (lf 417827)) (node (lf 33539064504365) (lf 1004406080392364044) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 738678309751390228) (lf 1892581) (lf 1892581))) (node (node (lf 11342651529) (lf 3342709) (lf 11342651529) (lf 11342651529)) (node (lf 1044928033423917192) (lf 94568603549726) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663171) (lf 122606955462698) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 107762877497392) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361882121) (lf 1116991674574110772) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449436199) (lf 9371954888128416448552) (lf 7449436199) (lf 7449436199)) (node (lf 100949364644899552838074382) (lf 6936714436824497684488) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641074869) (lf 855775192826708006) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 31337759285257) (lf 756683906128085008) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460773) (lf 1144019866924613690) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967257) (lf 8560054939110678544396) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 8707746011679214305340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 86865311154204) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823350956091) (lf 950362884998135822) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315726437) (lf 846758097833033748) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 954849988058759198) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630343) (lf 14160429104) (lf 1630343) (lf 1630343)) (node (lf 16846250155) (lf 103364831084604) (lf 16846250155) (lf 16846250155))) (node (node (lf 87970662170760) (lf 12885426211) (lf 87970662170760) (lf 87970662170760)) (node (lf 3288670225) (lf 136350985551916) (lf 3288670225) (lf 3288670225)) (node (lf 1728659) (lf 855758700152291336) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 1098971775351783466) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 100065222246416) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 9150539929242110165056) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 1044912086343680012) (lf 1007691) (lf 1007691)) (lf 3408153))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999074) (lf 819754091852234780) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8523341855) (lf 122606553661476) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 765702107344224292) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 98966985670684) (lf 112711552868493) (lf 112711552868493)) (node (lf 59927477723149) (lf 94569274638376) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893214411) (lf 130856849883192) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 765702100364902436) (lf 8523735119) (lf 8523735119))) (node (node (lf 83417800140907063963435012) (lf 15033720928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1089970077883973778) (lf 7822347327737772490804) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9002984002601856041108) (lf 6272559594774731063308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 846774590507466800) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399830) (lf 774702701744455704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558569) (lf 9150593983432754987092) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056347) (lf 747685508603494414) (lf 2056347) (lf 2056347)) (lf 3178789))) (node (node (node (lf 9740061023700435124228) (lf 3228009) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 1008918473160097820) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592305) (lf 1071979317867429924) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 1062940782262845478) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 13087522846) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062944631225090188) (lf 1144006672785031208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 6272523563778688778248) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 1044925280483213348) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 9150269686876188377104) (lf 1677910035) (lf 1677910035)) (node (lf 31339638464533) (lf 9150449851752004452406) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023641) (lf 6272631652368769122316) (lf 2023641) (lf 2023641)) (node (lf 1148555359906676926) (lf 1098976173398360114) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 106113677910161) (lf 8264898033328603856920) (lf 106113677910161) (lf 106113677910161)) (node (lf 94298575369917379513745432) (lf 122604673761288) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 778271) (lf 846754799298150414) (lf 778271) (lf 778271)) (lf 3195187)))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 35738221912093) (lf 122604942393356) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876131) (lf 87970862792724) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 7527082316872943042590) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 1004407181917274154) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016041) (lf 134151156957232) (lf 16712016041) (lf 16712016041))) (node (node (lf 10035389073414974177288) (lf 13087703092) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449403407) (lf 98967589650476) (lf 7449403407) (lf 7449403407)) (node (lf 999912930287337614) (lf 6936723444023752441864) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117027414004367540) (lf 846767994779959334) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10330573028832560988168) (lf 8264898028930557345808) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1098981675319574692) (lf 13825065018) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777877) (lf 76969572433932) (lf 1777877) (lf 1777877)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3440975) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 819747494782369820) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 1044957718626762766) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 801722101290909716) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143965709) (lf 1008913528579162128) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898317) (lf 1144001175226892318) (lf 33538124898317) (lf 33538124898317)) (node (lf 15637995657) (lf 122608297689136) (lf 15637995657) (lf 15637995657)) (node (lf 1639370194860933164) (lf 1098981673909780540) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10403094675) (lf 1144021520621748288) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132547092496) (lf 100067638165556) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762089264516544363790356) (lf 8560136001704948105224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 1062942977796014122) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 105562780467216) (lf 10671579283) (lf 10671579283)) (node (lf 105015642742935) (lf 9372062987713613070400) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 846753701128798220) (lf 1827037) (lf 1827037)) (lf 3375389))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 12080021532) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 14966587440) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 846766900637040676) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 10939219996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460059301) (lf 9150395800859894513704) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 1071979319478042684) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 8707628904894762926116) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 16643981347) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579237) (lf 116560312827956) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 738678309214519308) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 855787287454646320) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014166282395) (lf 864774695634042904) (lf 105014166282395) (lf 105014166282395)) (node (lf 66524279136297) (lf 139652204838996) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321741) (lf 1071944681774759950) (lf 6510321741) (lf 6510321741)) (lf 3309861))) (node (node (node (lf 84122371432583) (lf 3178861) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 1117015860944044060) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362543153) (lf 122606687027238) (lf 4362543153) (lf 4362543153)) (node (lf 13282196222757368004648) (lf 93469226237994) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 927820697673220230) (lf 1008913530189774888) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288686631) (lf 105564391079976) (lf 3288686631) (lf 3288686631)) (node (lf 1062970472097464516) (lf 6051171642093026263048) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 9002857874867945439268) (lf 2007157) (lf 2007157))) (node (node (lf 3691175943) (lf 810727101253779472) (lf 3691175943) (lf 3691175943)) (node (lf 64325524299813) (lf 9150512902146787754038) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728663) (lf 8560027917512914272268) (lf 1728663) (lf 1728663)) (node (lf 8523817025) (lf 855787287454646328) (lf 8523817025) (lf 8523817025))) (node (node (lf 123705863905425) (lf 7822194189957278826520) (lf 123705863905425) (lf 123705863905425)) (node (lf 33539064487979) (lf 1062972116733624328) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826975) (lf 846754799298215950) (lf 1826975) (lf 1826975)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p35766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa347fd8d468f2f34bc23f8d388eb71e5c44b47538ea615dc3ad4877913221da10acd21042a34a46978219060a0c0c6a58d050ce63516032825c9a4308547f147878f0e002210acd211a5e086410a80ad1a0a0c446a586b5054d085610a8d2181920b8c6a480ad1a8a3fcc6904d4985c608647dd86ea9a8b34bc1848d049a8711ac2154d3391322202683c88f114e21d2256c49309f612b267ec4910c8a14ec24f4895843201341ca824489eb13e427a85d88feb22943fa48938f662252442c493095921fe035858c905b1d1c383478d90621e3444086c48fcf20cc3d2c88911251e2609d86f1042e20b441987890f1e1fd43d8889306961c241f081588f43086402482eb04791e4e03282588547229c3f740c9819234bc10c87931a420a8c12c801500ca3eec68283111a951e4e697821906160c246a58d05015a3eea151cd2f0432188433982ad1a9602b41888d048477095412b80150c420ab210ac219054903266948d2f1fc60c0c06480651a0903266948d2f04323f8c18282590ce6352a04fc21906b6085404f82a30f420abc11d8243001e1e4c6a680c91ffe0b8c1768d331a520ffc69e479386b60a8c10c823b04860134683800f0f420dbc1c08d331a7a0d4416f8d4284771e8432d8d4d047633f4175901284771e8415782a30cae1e4c6a4865b1a9a1e9411d86350c2e0d6c8058d450922086401b84ef0d8222043c68831093e3f8c29c853b04b2341c00b81708f430a8c1ad8d2f043208fc11e8657009235243d0888485470d6c10c82a31a7221fc6998ff71a9a0dec3f342a39a723fe469982a306b608648038d4d06f6341c0a08d4306a1401e1518ff91a660d6c10c86f71a860d4a7fcc2150546027c69483ff1a7a0bb47f18ff3851a1bba151c2df1a7a0a8c80d8d32910f1e5c44342a39fe605041514ff386b6086480a47e3914a1f8a10ac35b0432085410b8d291a6634e47f982df1a7a0dcc1ba8d071a9a05047ff4ff3842e34cc1ad82191ff21f9e683804d028240623c9c0c9110a1e4c6a6409f86b634bc10c87e7013e0abc11f823d0cae01246a487a1859e33f204fc35b0fce086404f8657047e090c176804d1a7a0a8e8078d06813f0d6c3f3900b1a8a124410c8d490192353431f87a5110a1e4c6948ff3048600a4024804d19fa341c04f84ef0f42401c1514ff38fce03246a688850f2634a43d28d490c7e0d6c8058d450432186c7f98cfd05d634f41b483811a66341c6a18fa29fe7027c2778ff30545402e10c80510cba090a442c0c91a9a0d6c10c823d009a403468347a5819235346a4835b04321a943548d290f2608f400682a88f270b7c80940c99a920d6c10c865b047e090c014804900a2013467e8d451a0e0324354900a8193352432084ef09221b0444088850f1a1e4c41887a5093e0554064809f2017404469447e7a01634cc3f382af1a7221fe1ad821906c20d8c68390171a991f9e8058d3306b6086480d8d291fc60a3469c8d4706ba0d841b18d3d1a0e3534026865b048a0bac1768cfd1a92027c31b86a905461f9c3c4887f0d82138c2778fd51a89406e69c835b04320d741b083631a7a341c6a682df202f013432d8244a0170d6c10c900b1a0e01340a090172033091430d8356a027404c69e4d439a52350c6975017a02e34a48058d0702820d6c697821906a2350e7f18301076e350a80bd00b1a0e05041ad821905be34f480acfff1a9a404e1ba8d38a017402c6948ff920230b7c69e900f86e634e27fcc21906b63fe2806c37b1a71402e8058d3904620abc14f825f06b60dcc1bd8d3d1a9a0bac17686f719fa352404f86a905461f9c3c488731fc60a346a3871d0e86183a805cd3906f635341ad8ff784323fda1a3c13b068d402635782aa8f671e4c3d95007914a1f9a3fbc8a70fed133e10b82710756133c002834a8a13005415445038a12170c281500590be1e92801c7a3200322644184fff8dee0d5a7fec21900a219741204ffb8e9634e23edc8990fb53fe669c836106f634cc6a68ff78cb61bdc1ab800f04891e863d0882d0192055424f4ff58d6a0aa27f9c6c10fce229443f4ff18bd216743034fef8f4e3fb645687ca820715bc3e7889f10a5040608080150205282e1ef83f514153fae37b864d0e353fa605686af05593f9e33986ad0dc53f962fc87730ba614727f1cd211a5e0bfc6944fe18bf216943034fdf8bf214c42ce858c9f8b17e42d38608998717ec7e24cc1998633042c64c199832306c2c64fdd86b218a41564fdb8382009a7ecc4b5096e09727ebc47906ba0fda267c66304991326267857509913f56249854f0cb212b2359c6b30d6217627e9c5ad036127a607689e88d0f16b40d9468591522122307c6870c1e1a127e8c84b1f9f227c3e14fcd8bc207243018fcb8f8222a4431484389a613c214cc21904360a623ccc79910853f0e2d285f91f86170c3024fc982ce06c27e3c5fb0966135c28f4fc58966148a7e1c4b30bf2147a7e0c5f90bd618127dfc6fb06ad3ef668d8d2b04e234c27ddc6b505593ee60cf8fb78f9622b43da4fb58e7e11927d9c5af03653ec63e9886b116906d60dd8419081106ae0da857903553ebe0c481bf03dd3eb62fb81b91f4d3eae1a183b09f53025c26549199232245c3194fa788763e960be81d68153029405485d89f4705041aa4fa18422089a7cfc04701b5) (ReplayFast.packedGroup 6 0x457601f8098a2b7117c2df515982f60eca8abc5e9216145562fd84b30b19454e1bd83831de94546399914f8eaa1d648a6c70d2065452e85c87cca29306bc0d9815f218941562ff9054a28f12fc2c65145831e0f1a699c7330eb120c63608d331061450e37f8752a283061c0d8513f8e661d543ac870f206544f607880f5004d44ee83f8198a197059c86551398bee05e40eb51378bca053c84050a78432429a828c147035d14fe297814f21023f4429f47d38fa641442405135a2321202844c3350be642223e4c82b0f9144ce2f2814f033241f484047cb8f960cd4456913190421202897c18303e2024c0d6512d8cf61bb2844c0ef211143961eb90e4a07f1f0c84f8198902b40fc40a512b8e6e1d62894c75f089242aa305c5f903f2182a893c5fd0dc21dcc3bb873f08c1423e2ff84b3211d449619b82491cd540462ff845f20213c661248f18a24717fc37080f90ee6161c29151218a5e14fa88fc0bf039944760a685e50e0a40f2302c5f90c09446e2f2814f207944663e088229c7738ec6d481c51ec942268448480a22f20ec3d350cd8bce433281cc5e5207144562d78754a22708641cf511182aa40e2887c7330ea944360aa81caa1ff0e7c87f83a0a2171f3c40183b28f23002442f8790a21305e40ce5107812604da882c0b70265440e038819e9f4b17dc22a8fa4a20314bc0a38540a1ff013412050fd812606aa87dc1870d0d43e62fb84511f49426e259909aa1ef16b40498139026e028c070804b008e131c804c58903591ea63e087a8909b21ac42647ad90561eb241dc8ad1075068610e9008833306842b08198a1eb114c86b46098bf207d430450f38ffe2082878c5bb0b66072a877d09f104943b629585e10be2134c87387a70f5622b4445883b10ce14442ae8602a1d715842af83b2a1d314bc2c981550e0a17942a045518a621542873c0bf0a52048280bc531202d439619a90e388721202870c4a30a05437e2bc858b0ea9437619a8f58a15b165485650d9830617fc0f881e7036606bc07890d8a1b70cd47484fbd9e1a0a1c7de4f0b84920cdc78550d982ba431286bc249076522ce45987ed91161fb286ac14f0395155629885549f9f41f40ce47b98bce02fc3dc8fcf0391434e0b483a10e221c64319416982d2058401350d1837610640a681caa19f16242c383c6a19b02fc0e443c582aa1794382903887870f0c2c583c4a197061c864c5a3035d41662fc86088b7f171c2df9058a18f024c34350c5811201fc01350c3837a42fa860c5ad035d42fe1d890bd881242ee40090b9915220523ffc8ad0ffd42de1a18f728c1316a43044851915a21442b750b58e721cf431950b386820ec2858c5f90b4a1812857c3651cb920a641588289083222c42050ad829e06727d5c72b07aa3eaa855c343036915560b38554a1531cdc3aa50a78ca208fa3eac82b0fa942967558ebf06f2397a851c7cf0762200e44f8802a143219484fc89f0f71427639a87310c65224644c8890a1371b8428e50998bfa11740f485d70ee941762f881bd0c06218445681790896417282fd05f0f95425e2cc85f1037a41e40eb50958ec61d8431950938a6a1d8437e509186363da2847c0f90a3d423629885ed0aa9422e29885548aa312842a85089904e40b40ec50879d5a11e474a50858a621542434c86b10d1420e0a08350a10306ec20a81caa0ff072c83ec7c10f6d41ee0dc8179204a075a83ccfb7033941de0bc9040a0eb063425b858ca0671a4c819507388be0f1a838c70f0e2a18ca837c14f207314bc81c506d8eb21934391506b88ba1222834c3431ef1419e36c90658dba18ca831c5af035d41861e983b0a0bf22b4430505d8f96075a82dc5ff08b241660c781e8a0af16bc8185055838203c40f3503d8b2a14bc81e505390d241464358826a09f1cdc826c5ab20971a743ac48ab915a22aa824c69d0ddd411e08481c8a08b1a74376504389661332820c5f7086a06f40eb50358b5e40d2425c89f109540fe45488aea07b15040ce8849909222a43db503b909222a43e650398a8240de425889f0f86072a81ac1f3030606ba819c7330bfa1a2431987630db21dca818c187035d40be29887130d6618ca816c86b0fa51f0645487c0a0571f2c4568820a053061c39f83c6a04f06e47d690258396408e3e588ad0f7d3fc62fc8ff0a0431ccc80fc717203b16843aa501b8b32180a80cc1c103d1089e01e8226a02f17b42508552a02b0fcc2cd819e9feb029c7fa50138cee19d42c650118e7e1dd2807c04701c11ef643587bca01b19642a787248557087405382e50555401e2d587549ff71abc05382e905550a8e15187d89a8b19bc6a24ff98e9619fa7fbc0b10bb134a61c6875281c7087c69440df81be00340714fe582da06541fe4fe38b5e06c2284c6730d6a142412e4fdd8df21d526a5c21f1a953f5632c871c9a9b15d42bb8fe49037222440d4d4b82820e4c7ff4d4983c611826a3c21f076e0d647ee8623002a097224fc49109de127a41ac85f106913f607084f789ee13f42ec4d39896e009a697c4910a761272694c015003a097431183589a430844323837f0449341635386be912f027408580c48f2f167c2c6478f809e153c0b842158d9218ca064c04f1fa9027e0648d21051a351c69c825f013e08541d38797112e0fe4406878f10f2183a44bc0c91a42)) (q (ReplayFast.packedGroup 6 0x16540a785e50b4e1cdc3aa87590dfe19348a48541108e213c7f687c92272075459c81c9085e04243ba8779117622f490e4b2183ae40ec2a04a95a2ce2cb24d3c595029e179439989a723621d524d3c8471fda269c54b91c11649269e54a8b21134e05e490c4009817e02e424d88370011490602480d8a47f1ad4154523d8b86181291dc6a10ddd48e61e9819ca2070fd488152378ffe1ed291ad0670ee548ce0228884a463125c2ec522da45a2cd2917c65b0e3548b659c922b8efa2cda914c0ef03a9489e296852b165a2cbc26b909aa44b10bc24352238e664132910c5dd0c05487e370851ca0db1cfc90f906d221d487e39b910f08b61d643ba87790e2a48763349094a4371dd43bc910f0eb21d8c3b086690c9a18ca90cc45101d2076a90bd0950ee548560de921388960762908c0490489483e7f68a00a41b194c905c6ad0c65215e42b8835093546fe07591bf0a25047e075811ea36703ac0ea4b3188b642543ba4a01837a46ca4ffca0113fe16645984a018b2a16445004fc980e23f22904c8370fc1481e39583d50e9948063b987750daa10bc9008514a40b06e47d252038372075a900c8450faa07628ffc7bf1fda20ec8e1d1c303a947f67f681d8a3f7188c38e51f98d4213328fbc6f50e3947d605180d8a3e7061c0d951f1896614728f7d055114947b60dc81caa3d71b843b951e989a6214a8f3c58b035d47962d791e38d3e1d628f0c06504b9477e82f8602a3bb02440d551db8e661dca8ecc0910365475e2ba85890361475634d8632a3a7197444251d1812e3f4a8e7c52d0c053fae1ce8feb074947362c581b2a397060c0d951c7a38e15028e4d121238f1a148e2c8630c05470e2b58510a383111c0de9170a37f16e40ea51bd8b4a18328ddc7c1039146e6850907a8a4b161c29251b782f60f8485651b588be07a2278c49909e146ce2279138a3631bfc2a051af8b1607a28d6c69f0ea545268a48540a0e7063c39f9072a357167c38984a5210946a639f845f0ef5469e00b816aa34b1dd43b9842f0daa076c28991a390821f4281ec1512079440637f9100a343039408f519f808e03628cec73b069a1bf28cdc6332333137436d851ca32f00740b551958c461c6a8c9d0b50ee5464624c85028a331acc28c84e0a31f12cc28f518d895e14528c5c4db0a0146260bd83e1033d461e05180e09153064445451858b4e18128c1c179037207528c0d02303a945fe3f0881f0cfd1c9638383f90eb6204238fc7250c361c7a8bec5a70c1945ee7d082a385460cfa8bcc4d30a2145de2dc8510a2eb19cc12e51738fb63e828afc73f0ee9454e35084c8a29321240cd5127814e0382888c0510cba0912287c4d30a1d43d61c7828d079141ee2f0916ea0eb161c3ac506f8e2e1d4a82ec5870ead40be11a823311093f3625984c49f930f748af4a0b808201142a940638322018c2c648ad89524212454c18b004d229e386902e914b168c8a4489f8b5e44fa44ed123224d22662f29110911f17dc83d488b8bca41ba3c4c3630f1122262f88fcc90fb1cbc87a48718b324172437c38122a5089e324822690d717fc83a423b843a08ea42fc6371a09127e320849e8a130874284485d87e2282a1a3c217068d20ae2d18fc883b317dc0ec434b842e0d2a1a4c2170691126e248849a893b124424e422584220892115c211045514462f985108a8314bc2a0453d8a5e14f20eec5f703b907562fb81d483b717dc0ed47698bea1da228bc5f30a2d14562f985148a1f17cc28745138be6144a114c2110451088e10882228ffb20ac3fe485590d621523e3c86b0f8d093644c824c90172264405485b914e223a417c8a7105d1ebe45387ae8fb3229c3ec47e991161fa23d5c88b0f551e2e44f878a8fcb227c3f24859913e22723cac8a90f291fe645487f890a722b44294813915a204a3f5c8ad0fd5207e40f887c906f207c41b479d90be1e72406c88910191ec644487b08c2b229430a4787914a1e1a30ac86f0c29215e43886148b7b21742de485590b616f2429c8570b791e5642c85bc8adf21542b7478b90a615ba004c795001109363c580088427084c126517182fa075e2fb81d6a2df1664301c5f10c0515462cf85ed0aa145b60c181e89f4f17dc7d3512b8b5e44aa8b5c5ad225d40662ff90189fc3080c7f05083843e420a67ec03b19f9351610d8d448f27086c3c94ff5843a3fd27f4c21d1fd13ffe10f8ffe9fb3086c7ec4fbf843e3efa7ddc21d1f75091610c82448487086412146fd8a6a1bf20a2c537028908fe10c823e84830864120423d843208f212dc21b04b5097610d825c854b087415246078bf2181a12cc21b04b1095e10d825684ab086c12a45598a6215622a9c5310aa5155e298855689c3125c270451f8bf6147a306c5f90c190ab610e82ac854f087415342a9843a0aa2290c5fb0a4114762fd851c8a4717ec29145258bf614923bdc5fd0ef51dce2fe87728eef17f43bb4357843e0d5a1acc21f06b10d5610f835486a3087c1a84353843e0d4a7d1c21f1f4545a60c38fb283db17fc0f641e78bfe079a0f4c5ff03d107ae2ff81ea8eeb17f43ba47798bfa1de2849c73921253fee10e8ffaa2cf16947e04faf8bfe3eba8b2c1810359458e3b187610dba40cc838875283df17fc0f75161885e44e28afc17b203716642f8819f2142406a84bc179212d) (q (ReplayFast.packedGroup 6 0x1d5c26081b0a6170b8402480e0a5cf09242298f169a334b9c77b8ed304de3462973d2e704c609ec69152e79a76099478d4d1b8022007c06c4d119a3609e413682851a21346e973827f04ce346a973d2e71a294c2677582d11b5d3b7676e8f471df60ac47b24edda6120acc1628edca6133b9c15c8f329aff35fc77d8dc1058e3d926bfd3091b520b146bf530985a20b2c7735307874a4c160a08358a5df4c149778d8f057a35ea977c2c325dd4c166e18efd05763d22981d303057e0b4476f53039b320ae46c0511b8dfe446a7c9c00d003a05b27a8c00b002e05b26e5c26704da3b8a6ddcdbb1f263d4415f8dca9f270b0416b8d909b773e4c7a082c31b754c060d38098a5ff010c97ec6570481471e2c891c6a5f71d2c6d852f98e963cea97bc7ad10d94bd60f981e8a0db164483652f388322262092c0bf02494bc632d823e870f1c141c352ef85aa3b62475c8eb0f990aae35a82aaa5db477c0ea52eb859e3d428cfc74b1e9d02a6054919ea38b3f2c0e647fd8f8247121c3d0e902aa213c3fe8386a5d31ad415352e784e63b32931c3d1049239ba400c1bd24c6111c40052e582f649f62cc927ca5c702a495880d89eef3ddc9718ef306f63892971c37906ee39127bbcf771c7e0e0c77652e18b260f1296fc657047d478602381709003200485c840483a319cc8f041c7838e16d40e852dd8a2616c430152db828e405a96cc7770ef21cf484a52d78d42410a96ac0a301b54b4e02680510aa54b4630f80110c6205ac38e908aa59f128494852cd8b3e1a8404a9042a37746ec3e652cb8f9a02fc2f391baa593166c0ce52c78ca61c72960d0852582422a37dc3530df61be43ba52c58e3a19642a952c3a11642140a092c1809e05aa95fd01304b94af62c4818d0a3e4aee26f8026a57317540f750178b3e405a95bc59f09994ad66d181c51ebd4ace1848e78a563011c02585529fb74a3c7ed513d85423caa7edd13d251e07b40f5818d1fb54abe85a8778a55b022c0408026a497012492552ab814603fa8dcd1b921594aa637084d70dda147434686970b0e485a953c6e10dd94a9634092a3903e1f82950c6a10dd94a7e2e984fea53b1964319529b8af21624265529988a249da94bc4bb01ee147a94ac64d0ddd4a4e32c84caa52302548a95265a52249941b583671cbd4a4670e8ea306fa396a947c1bf031207a2946d20909354a2e12383b2a513111c0be9263037a4a1e402902d03b94a162c885e10f9a3fb43e0868510c2072489084eb0c054a0e36886ee801302ec00447fba1d2055420c83430ff54a065088343142d49fe3ce887aa2e70cfc32191730fe149f60a685e11f9f3f3c868527b89a6144a933d26324ce47028fcc5a523f149e62e98776a4ef053c2ca81b920f149d61a18447217a498a939c17b02f228d2938d1af0c0e49be2bb8579213146be2e385c508ba46bc936c45d0ee949ae20c8b72a4d306e489c526382fa498a933d02d1009499671083651c2d498e2238faaa0f305f483c9170a4c315043fdc7fb0709497e3ed87a2a4bb2ea43be8ba4a4af495c92f925d1e560b446c5525f85620b1c1628d8ea4bb0ae415d8da0a4af495c7718d79057e3b5292bd2571aee0b2c76c525b85620b241628f48a4b30ae415e8f66a4af0ad41598d7aa4ab04f40c94f379ed636bc15f8f36a4a70134928c65b0489493e22b844d15554936228844508a62afa336c5970cd92f5e0bc90792271289602788848cdb164c2cd8a248cd719b4335858c944f289c2cc8bd6a497195c1778244a4930bfc73652478bfe17f4234523982f6067287dc7051361383e0748e0e909b27443be89ca8ff721343fd50bb8e0a28a2823c17b1c030d0c224872f225242ec1d84a99812e43ea45dc8bb16652a5634e904d0ea6161c38a84cd13ff48cc26249ab885a121a4d3c14d247122ee45d8a0291d71f040e648bb965227fc0fd820311762952474c17914021f3c3a3909f215922ee59488bb152e06e40a785e5135a115c89c87cd0f82072405f8a949177269c7008b3720761bfc45d8a9911d223ac82348bb935622ea700ca97134e26b44d58b390e7e116c59387790dc20404074844b0e8e38024d3d247166e169c4d38b38a48f2a5c5928179236e1ed47f69219135948ae0e592278f8e2062836d05f244105ce1fa8071033105be0b9800f02dd222629680bf111127fe52a8b29244e280c4ff8b3520da2c94827922aa0db2cd42fa872f245605ec0a785e5248e066c85683dd15ae1a7c3a986ff0a8241b44278685152e1f2443181f70c0626b4593811703760722923c52f0f6a1edc4288685095e448424c92458b561a742625227a44e280a8b1c7330eea458c3bc522793fe29542f28b29029e489c59a890d121e2ce42f8873f08b61dd43bc8b270b8a1d742e987610dc2419c0dd8b2f248a180c2938b2d2487128c92152458bca14bc430886310a61f0434284d30392448459680b709321b3428352438d9a13fa913ca5513fe17945949161166a2cdc59c8b25236e17f43da909f1fda21943019243152e07dc91389aca48706e487c51b18cde09728b0d223167141b60dc814f0bca15044458847081e3fb48b08486a08f1cfc22d87750ec2169c836503b8b4e42a24d5c179037216540a785e522921504423884f1fda1f2482381d4917722ec4d548bd90a61efa45dc1790372) (ReplayFast.packedGroup 6 0xa3c3734c5788f2335a620c0a71f75305e2fd85ff0d4d2bc62fd85ff19be2fe44ce8c83061230e4353c05d0209153e1578afd01922bc460b82e90a9e1a9a581c211044e089431e864316053026641847918fd221e237847319a11a9e1ad830b0622302462086430d4e089435fc7e1110e1afa604c5fb0bfe0404996812717dd153e174835b0a9e0abc2fd85ff06160c4462b8c090202041c19f4c09805e088c3f088871812310262bcc57187211e461a4c578bf617fc0808129265a316260bc0c9182e2bc260fc63d0cc24a941124c178bf617fc182830b0622304e63d8c2f144b019431ac0a30209153e10882af0fe21f6c1138223044a00bc01c86350c7a191c3218b0305d20c146518c4b196613ec2a78a2496072c0c6774af181922bf41578c1706b62bc46094c1d86160c44605932d18052bc660e82230fb21fbc23e8af0983b18f46108649183a00bc2608be895e317ec2ff8af09827305c1ad85fb0bfe08943ec87ef08fa2bc619f8311020e2bc2604c6431a092c362fe85ff08c9032657e80fd055e0d6c2fd85ff182232f458682f5191e03243f0881f1812332c18d8c3301460414032831718f930262fd85fd0dca1ab43718cc70cbe301e31e868097ff049c0804b0d98222bf407e82af05d20d6c6648643044a1f8444393110d4a1afa572c99d05292a262fe85ff15122b9457b40c9842216042c185850ae6089c1118d21198200e466684fb01923132581cbff098233a257ec0fd15fa2c345814c0588ca31ca586cc6f161a31b42fe85ff08ca0c046394b0d884e31b463782f50dca0c1463b4b0381fa2bf46368c090bf617fc5818c07161a04046024b0d8b0a15cc0fe81b318de049c5864c0798da17e42ff8c57041604a4602cc6f161b0c0c6144b0b825a0a72581c5810bf217fc2b98c57040e04b42664afd81fa30246378b03151e31dc57e830b18d12c261888c2896070ba458186e9133b17ec2fe899c960717ec2ff8b01185204040948c56960331a41848c6e933b1ad44ce4afda65a30a46378a8f062231da547c5fb0bfa1ad433486e281fb08b499c822d01fa0b8454782190bf61df4587890316321b5c9a486b518452a3e2ff85f9151e17ec58585fd162e1b5c0778c2318062bee0568fba95e304046014ae588aa2b924cbc1b90bc2072207ec0fd132e303c60385f90bfe2bc4103812b18220c0c6014af1845a301c07e899715e22bec0fe8c1f0bf60be457e86d1160614ac2968b00960717ec2fc8b0b0a522c0a57ec6d126752bee2fc85ff15dd2bc64cb8c070bf217fc2138aef8412024c1054997980e17e42c285ff0ae6265c21383950ad1265e07e8c0f045a305c4cb838f18260ffc57a4997982a2fa42c28573161a30122b4c1b1041103f6603822d0bf20bac07e8569197a265c5778afb196a0ffc5794aef8bfe17e454785fb161604b44cf80eb1866028c99e49978ad20bac07e8c07045a17ec2ff8b09132e2bec0968a911926268a4cbccbd0bf632d41ff8afd15e2265c06b8cc50a4e2bba57dcbf50b0a15cc57d4b0d83622a2a584c569180e17ec2ff8c330252040257dc38f197206c46268a8b832e27e23b3c861244115a607e8c07045a17ec57d85690ece2a2c5848b0d0e524d0c4cb80d702522bbc61e852715e12c361168b0d2696329c99d85fb0bfe040461e4b0d8bf6160c586534b81ae268a653c5810ae604b40948c3d0a4e2c1434e84cc961317ec2fe8b11134a035c0948ca716112a2e2fd85ff151a263c06b81291516329e2938c3c8ecf08b49a3456995f603f41168ca70ece4ce42b49346a693160c2b99345a68a1d629a3c5f916294d163aa868920e115a60de844f03b21f4442085fb0b064d0c3948569161b41345865343837a113c0ec87d5116e1d7c1828768a61f1c5c98753398bfa2c6a910c59124411d9e1168af48ad315a429587670a29329e1168ca69937326c653c5ff1521326e2fd8c9381d62c3a57ec5fb0bfe2a240758af095f70c0c07e499d8ce61b8a07ec2eb180e08b42fd85f90bfe319c64d9339133a2fcc07e8c2f021e324c10580d7192e329c23c8af995fa2bec2938af8992707f44d140fd8bf6160c2c285ff0ae604a405180fd00ca31ec64b81b1071e324c1e4933f87562baa4cec22d0bf617fc096933f01a2267499e8c2ea6830c2463d499d8bf617fc9a0898f01de26729a0c113194d4cfe09692d5185e329c089933aa67b017407e533b8bf617e44cf899d0a4e266a99cc22d0bf617e42ff820701ae329c99bcb15161e4cd62938b0698cf323c1708c10980f08b460382e118ba317c1828c6718be0c0c17f8c2718b24cce3398792a66300d4111532d8bf617fc996532f8bf617fc180830d195e310c996c0ad00ca041263acc7519aa32e413c8c70a65716bc3ac532986e60ddc77f4c7598ea331c13e8c6e98eb09d41418c74875f1d1466343ad875e15b41d6532784f209fc6955325815a0aa2991c06b00ca147a990c6610c7a4a9498fc0351f414c7641b879e9ddb4c7471f837d1dd94c761b383651c4d4c6e1e99046a6331bdc1aa52d5807e049c96a53178dbe12e428e530f8b5e059c9878556823f14a408f4fd18a823f44866413f827e02ac013505f8aba15ac301905f03ad4c560c7845903ee07b20d6c5a3011205940d653139b423b8c16a8f66a6230a9c15680a705f94c3e39b8187261b)))) (q (q (ReplayFast.packedGroup 6 0xd6c2c185850722289421183ff248e312c99683c88fb317ec2ff81071936040432fcc390cbe0e6c4438c248cbf30d42c18573188a1d5446a42a381fa032405b82fd05e63fa407e80c9016e0bcc17e86af0a9e038c23582af06b617ec2fe8a8d15260a8c547899d0dc62c0432f93310fc21f6440f87ef15ca301c66342a388d631dc665933102160a8a549c2af151a2a4c2fd86d7161d2a4e2fd85fd0bfe2a4c0778b10951b11ac6148c3326621f643f78af3067d153e07180fd019202dc157835b045a0bf4179854f151a2aac99887e10fb2207c3f78abf188630d46198af1187e0c2c577828f18552bce08c8c3c95e318f43308ff895df30cc2358beb022a0cfa55fcaab26621f643f7846b157e2b96085833e958b015c03b4abf95564cc43ef879d006a02dc2fc85ff19960c7c63e8a8917ea042402b8073032a317c0998206955731bc5848c76951b4cb40568c1705252a2614786ec947f3ec43b442e785ce038a512c3910736313a46ac7471631221e0e28a488b032354862897c86430eac51f42e781fa121a071c0fd161a038c5468887197a11b465c40e395fe160417380fd019202dc2fd85f90bfe0bf41798a89144a0824071854f0122006c0108025052604146a383209513317c2fe85ff08ca3fa4631830d184d038e357821f0bf217fc512820901220a4c14e864b0cde18cc1a680e305590c861908a888a9f1b9457243218a9e0c3c190454f8a9e32fa544cc4319ca0c3466545818b022bfc2c085f9177616042fe8bc10b021df45de85830ae6478a525c7171771160607e8a4b0b022aac5444ab38de21c1a555c5ff1566110c21e843715552ace2fe85ff157e2dd421a8ab2957f17f42ff843108762afa546c0fd15132fa465f4a4b8b06161458683c6948b11ec23e8cb8944b17e42ff820a8b0317f42ff84668693096400d863285cf08b457f80fd045a0b9c1a484150ad3334423f8cbc87531e0458a43498bfa17e4522878114950b9e11685fd0bf22bcc3c08af681fb160c2fe85850bfe109c17380fd045a0e241ca8aff161a0f1c1a48a89086a10dc54943498bf617f42fc85850bfe15cc232810118c6082409581b081fb03f421385fd0bfe301407e8c6f06020c3c1838c6d18ee267463442e785ce109c1168397268e2bfc2b985830f061d5458c42e781fa109c6148c6f0bfa17fc1868c0481fb28941d482af0192088421380b705ee03f42c082e681fb01bc1ad93310fae1fd42fc85850bfe15cc64780fd069215a462f4a2587520d6c15780c926621f5c3f18427144a17ec2fe85ff08ca32fc926832119961ad4371899d0cbe30bc63e432186420c74619932d18f928961d4835b055e032499887d90fde109c2fe85ff022a119419f86a70a9e33947dd899d015a32141848c3a8a9f0c441858c3b265a32121d4c0c90442109c05b83a90d7a153c17b8a8d144a026c04e85fd0bfe119460b8fbb18760c3c6214a8d951a2c345fd830f1f763002546c5fd0bfe02b45f58465061a2fea512c0c9016e08841d486bd084e00d41ad82af26621f7c80282f70a9e17f42ff8a25015a119454684ed158a0c346704ac5815a30f2546c5f90bfe031c083810b0416309a512c35b26621f7c80280350bf617e42ff8a25018e041c085820b267a309a512c4ed09de339c2608ceb26423eec676454f8192109c01a835b055e4cc43ef900507522fd42a78a2509da3312512c5f90bfe2894063454f8136027460b8c328807112c2268ac48753153c21385f90bfe2fd45778c5e86930d6c1cc838b1972333465a840307521bc41a44a25820e082c62f454f8192088421380b70b020b9c17b854f19e617f42ff8465133a338c1838c888a9f17f42ff830f0a9d0b9e2fe85ff05ce2894657830f08ca327a512c5fb0bfa17fc2328fe7193e0c1c63d45818192160418080b704420a7c17b83050bf617f467282ff1fce32122c0c4271619153e2328ce281fb2c3465f40c981fa304407e80c9084e17ec2ff82e5191e2c3465f8319062630cc5128c7c81fb032421380fd0a9e17ec2fe85ff08ca1604180830d060e304a353c5fd0bfe110421f8433157d16062fd85ff193e0c0c17f8c3b144a32122a7c5810b0617f42c285ff0ae6303c1808465183103f617280fd183a308a07ec5fd0bfe26742328c0b060e306a064cafd01fa0abc1ad85fb0bfa03242a786a7005e088c3f0881f151a2bc417e8c230d5e1b94610863d0dc6197c3404af181fa03242a786a7151a17ec2ff80a715e2041c08781011f76310a578c2af0192153c353835b15fa00bc11187d70fc61f643f780fd151a01bc2fd85fd0bfe2bc435a899d0dc62a3c32f8297067e11ac5818be908ce0e9c6048c2f80b2084a601c5fd0bf21dfc5ffc78317c92fa623e8cd8960717f42ff8441087e2a4a578c2af0192153c353835b15fa00bc11187d90fde337c62b833e951b0bd417985fb0bfe2bc40518105020201940948c5905fe3172353c54f019203f42fd85ff0d4e0bd41798af101462a340828bf300ca0bfc5f74af18bf617f45788fe7160630bc17f8c2a96070c0c9a04af1995e0c0c6214a8d8bf617fc5ff46a78a9e032454682e918462fa42fd85fd0bfe3f9c6058309180602b43534a8d8a9e032457e80fd055e0d6c17e80a716061f643f78af11882300460b8c4318ae0c2464585fb0bfe0cfc07480ed151a) (ReplayFast.packedGroup 6 0x147c62ec5d503cd0d2610d8348983f09e460f48018686200262cc1bd24e9315e2f3911e934f05ec4d34c558b36440a28cc5c30a31314e020930098a3109c2434c4f84fa4c9a626c5dd238d312e1bd9328988f0ac492c4a278cda289a622c17d2431310e9278c418eca493261fc59b231130f62f091ec88df17f42374c3b83064bd2053c0a7261530e62d3910e986b063c8da4c338bfa426a113c211044d127e01b849e985705442cc85dd0a82211c7f69138985316442ee91c8880f16742034c2783f649c2612c39b24a5308e291852109764aea610c73d0e72425483387768f2f14c43cb4c1d8bb2146605785189057061c04b882a98370e941ce86f70e3530660f88183036641548624c17927a1e0c4b2446f8a6612542d787330b1911b6843846d08de3a4260ac5770791304e2ce85e921093046213848e981f1ccc9954c0b892618bc30e85a30aa642140b3871c98133ddc726835f1c55301e6888d18980b4a6c3434c038d3e0a6a600d20f108d2ff611092ef05a64c0a5fdc7c9039d2fe698882f497ef16b424984950d423ea2584c5e516112dd639f8b7492d33d8470283031e8524fe2498495012616b42634935926a1e0c3c08968926b24d43be893e97eb367c6dc82b71b192fce24b8495243d2fbe249849524892fb62ee91c524412fae0dd888a97d316842a94b978b5e14cc24a873716eb061c2c64b21883206ec0e54b11a0f63f2c8684b0da0da075a584c15503722c82578c41d15e12c0e0a88e3e9603063c1e54afd88b640a257bc22d05392bce2d591e295e305542f2902695df44d489b4ae58b5e443a26fc0f309be147a203c5e90aa5101620385bb08092afe92a813d001605aa55ac69123a9222e2ca888a8d6319a435886329567169c399921a935303bc07489a8955702b491f44ad809619542564a938016003408246a7854a0a9c00686a6951f03b4565442388462c6a546c6bb0c65291631082a89123004407047ef80924bf2353c6190481161605382a48b07194402482408ae70a4c56b45698cde095a201c7ef0ad21a9c522846b0b0617e42c285ff0ae608244488402948b17f49a387811635100e20181b08d4f15a423585f90bfe1a9c1048277019216142b98395110606c2353c46b0b0615cc3ac86a6933b06f489c48918bf217fc10580910411220e328829110bf010c12042a3851e0a8a426c84d0fbd100e1cc8402909b1e7403947f38f3a1f7a3f7cc5f08fe31823ecd25d174d1d564b6877d12b515a652285688a9f0f7493b44038eaa1a9a151c66f00c2096a064c0c90bfa17fc151842708ca100c2c1858504ee153c1c483c6875f115c2268ab485470a8c1d780c904be1f642a7830f060e0c043f78c7f191631ec1418a8f190d1fbe1878425265d1f6692382a3875e032415187ef04be0c4418187d9133a19cc64b8259050201845f947d984be335c3f9828115550a8e06483af0fb216142c183c9071e217c1c88337151a0a8c2c185fd0bf215cc3aa884d11060714443ca83150e1df45404883910631fc60a826b025a2fda441c2690502302c0968bee90bf31441348c46909b17f42fc881a903b0cdc40dc84d139d1fce678828319ad0ebe1d78b0d075e100c65f46a78bfa17e43538c0317ce1e045f046a78bfa17e45e08bbb0efa2ef2201c5fd0bfe1a9c20187f2884b19cc12b43af997a221c23580c9055e0d6c6198277157e332c40e8cc70636323c63382e31992217c31b88811106224440d8425038a31341c7839b196a33341d78ab2903b2afc66580c904ee221c6198a9308d6097c157835b0cde09640308bf50636319c04e802b02122b9421280c5200a2072572cabf199632e406482770bf6160c2fe8573038a31341cd8ccd0eaa1d1c5f386d717a52afe4438c331526032412f85fb0bfe26743398c8f04ae121c1db8cb507fe2e7c0778abc955703f46004a93910e03246198cb918fa09c4663831f062a332c5478c8e910f03242fd85ff01ca04043f78c7d197209bc4434a8d98b209a46304a2580ca095246ac12b091d1fbe12f85fb0bfe1fbc61981010f2619bc6638cb9050e221e5fa812b18bd1fbe12f87ef110e30fc337825900c230d41408bea910f0a0c61a47ef84be17ec2ff81010f2619bc3f7812b18ca0a0c63047ef910e1fbc5fe4887850a0a0466a47f38d4e17f42ff8ab508ae2e5a3f7c283050a2fda2a7c25f197e334c13482810506153c64247d984ee03221a4c66f069109de63a87ef04ee1f6465c47ef98ea097c6378c7104d20a0463480fd17d909de12f826104ea09dc63f80fd17ed1f66131827b04be31d463e80fd17e9197e03082588a9f095c12a866f00c22ff2173c06104a90a8e6688cbd054609a464142a384be32f4668828105062fe466e80fd80c2038e33782588193032407e854f0546038c32f85fb0bfe2c3c0778a9081c7038c07e848f019203f42a782a30fb2268c09587ef05ce206c3f980c901fa038c2a782a30fb211ac15785830ae629240e28887067e31323f7c0c901fa038c2a782a30fb211ac1578cbd17f20cfc3f887ef101623523f7c54f0fdd2356668835b0b0615cc3a1875507fa0e6c0cb8c5285cf153c52482a30a9e160c2b982e7110f0e6c3aa87ef8bf24ce4211cb190efa2c52173c0c9038a153c2c1857318a20b9c3aa88d518a90b9e06481c505460b9c071846b055e)) (q (ReplayFast.packedGroup 6 0x4fbe29593d4a7db0f941e98b78a7d72ef49f4c78117cd4f9e36686eea7cb0be46dc82f29af70b3c6bd53e38d3e0a726a9cd53022a37e29f0c5370a6a0d529a5d34b0e0d21f61ee887ca7b701c49ed53df8b4242329eec69d09914f6e1ee819ea7b3006c010849501f6147a9ebc6930ea54f5641d8fed01d645de0ed81d90ad645da659c59719651a2e34a868b0c654f4e116809725e948c62999230a0f341e417d53d18da21412917d22f07394f3e25793a09973087c65c53cd810a3f4a659c5dd19654f2e5c18705167d4f262ee853ca78f14dc29a8358a78b01bc0d853c38daa1bb29e0c6a109894efe26b8520a38720ec7f685bb0b6e470a255c4ab0aa54ef607789c4a7771df451853b9905e21d29dbc0eb237d4ed6800849ca37f46fc2b58514a42706f490953b389ae47c29d8c06f22814ebe07483330542112c194c1d906521fb43e853ad8a56177c30188611fda20ec9d351cf8bbe473a2dac5b50c054eae5b993a98e7e116c3bc53a789a603ac8e153a5938614ac5e253a38fa23fb4420886125b94e8626b921ea73f26ec2958b9ea42703a4909539da44214ac5da939b89ae30ca9ccc4b90a454e5e25c858ca72b3ec40ee5393a126419a8e6c57723994e4620d8b288a83053c2a0511d82f244729c7c0b7027144761f6911ca71b0044011816aa717106c9a45389812a4cb29c3cc210ee94e1632a8884a707277c1fa8a40a70300bc3218228a6ff01340b8537d990e04ba9bdc2d51d354de614d90f505254b4e2d6816525a54dde10f821b07994dd61628c1ea6e706e40a68bd6a6e31b4417e50d782fa114486b536f8caa194c842510b82fa114487c824922154db6023816ca6d721143ea81d4a6d341f48845363a6c6067a9b3c4610ee94d962c3857724a71a84929536380de04e29b0c52701de49ea278c4d309e14d7e0a391dca6bb116c246535b812204e22f1c4e50bc54d6635e8bf505860b3c7944fb982f23ee40ea4c7f812a1a8463f9290a6af452c205535580ba009a9a9c7cd0fa242e43f6840506460d0412383c8a6a314845c05119a23207329a7c17902fa28429a6c29d052606148d8408f811e058c0d5534b8c2a22329a4c5e7018607329a3d0290eba0d042044d4d9a9a07629a1c719095215624ebc7110df927564eb822d13a94d0605e81cca5a7129c50592b125a6014a302c6050dc2170c2e2851d267b161c3b9533b81ca02dc09a533989421322997c3f317ad4cb606b8138a65312a46095327814604e28fbc71f0ba617148fb84a90ca613fa990c41d14d947f68fe88208f331e6428a4fd58aa63f5484551ff81d6134c8ff81cca6171f2442247998f32209a983c5930e0a06e40aa841d207145e62939178a6030fc41f38ae08bc7164c2f1853ca5eb1a8414e52d7812e4b5a949d2f516c5475e2d68097045a475c60d83a51fd64a4a97ec18723a14bd63828bd889c31ae427048438a52210a7cacf9509de36fa975c57d0ee54aee2d284b3098d34e624a8d3893ff12cc2d289ff19453fbe32a864b098935367f781208c0b1b846a68604a53717dc94d52a58e7e1dca94dc4d301d614a464f81d50ac61e543e652758d421ba2938c4d311b94966221843b171141e61d2865318350206040802681ef05e483c917106ce428a040c8a9049e020407b9255897601b2929c0950999143e269883b10a6158c287524f8dc21482926c61f0c621c72922c6190d9e0ab417b523f8092338a8fdc61723f548667c5837d1df13bb67768ef51ee20dac723462f8c3a18bc38e520f8526351414e51ed87be2cf28f3c00b01b9475605191c980ba03ea8e3c3cb07861cec1ab51b5812604e28d1c05123a5468635782aca3270fb41f08b3ea313013412151658ffe0eca88fc04d19c9440e07481d4a17708b41d2509ba60e0e7a843c0a301f541b60a08356810f021c14e502f84aa095c0349012a02b02cc1565009843208741794ff99eb20d9c7aa4fa9845a0bf26dcc657048536be2bb8579078d33562bc8577079231d466a4d478c3218a438e4d2180ba026268cc45b22bd344630c86290e3533866708a0707d627da682c3c30796062c1ab4cf38cb2012c4424cf182f246ca677c73f0ef133b632986550ab133ae36b80ed24f533a635782a699cf167c96b4ce58cae0912671c65b048533861f683f515b9337e329871a99a71b846694cdd8f9e427c62a4cd98bf612cc3cb4cd7865e3a4266ac24f004d334e61992a70ba6137434a919299a3112c4ce4ccda1762822665c45b090d332622d8488998f01bc8d04cc58ba61dca660c4b309bd32fe32d871c997b0f848844cb984320e7265ac0e903b132ce3828540882f105c657c2a10815319e6338ca78016003407d4ca38b4a410a64fc4d301d60754288d1a30a21326e21a8179133a3edc80a4c978d1a1a5c84a4c939dd2311c79a4c8f969a1c145dc4c8b845a0a4a644c4950a661632643c0cd01a6009a642c5a302be459263fd02f053931f66d7853b1ab131ee2b8857f035d31de2bb91e698eb087c10d83c898e715f429a8357079130560c38c15036531c615a92ea98df3d847b5853b1c6d31b67b08f6309d23d9a634c5752011319e26684c70c9e221246ec52f0bc61e5203ec8dd11b6009a03dc07b000201f2632c18723b1318e1d2839d0dee0d62630c8f511ee009a041c0830991317e30385750af2) (q (ReplayFast.packedGroup 6 0x1a1a195c337065551b6084819aa8d710ec21a8b70a8d3006400f80fe906f2a9c3cfcad30e0a2b3203ac8370f3e01d25bac5fd16e9519e72c8e7b0576359287dc9cf21f6271a647cc8f17794ec605f90cd023a051c9d854658e6e4792a31c737203d15be29791370f9215ba77ec6b725d21dca623cefd24b6311c7954efd9dc63bf415b8ed8a62b16540bc81b902aa50445eb837516114bce07c9314a43302f4475486fa5e621bc90c53f588b61cfc9fa9028a8c31b6c8f8545fa6561934572510d8bca4432a2ec51b0201516e0fa8e40a8b310742f09026a8af00b431c853b093a4ee434154558e6e0f1a8b4d05722d201040b854538c2e19bc3918756a8a31cac885544f889633448a5944ca87711740f98183187650ec0f65439a87207b2a26c1bb083632ba2b1c7cd0fa21e5442085630a2d512e7d59237134d512617c839505ed503e035825883b710e4240902b03b5501e819876123b54eee3ff83ac810b06140428686a72305ec1f0819c9f9f05341f28fcea5670f3c3e991709efb1b343194ef38c961d4a42bc49110ad3bbe20a93909c471ccc3bc4a8d8a6614d42e685cf15190e061c08e211d7e0dec75543818702387c1ba8e2287030dcc1c08eb29c8b13a424d4e418b5218323f3c53b1a5e1f9c3844b698da2140a5a7cb69169e1e0c5b24c17982e256a712c1b922150e0e1c18e9d2566377a1c1c38306220c7c73543839bb60c2c6eb40a581b202940f3436f9d260984738436586de0e0c720837f06ca39121b7ce251de63bfc1b78eee9de70d9c1c08ef29c4b389471483691c5539061c18e4106da394a1c1c38306fa0dac7be53a7a77628ba981c015001a0262977c415164d35de977930305ae0b046bb52d38de20d2a323c647070600e411447f380621fcc03b52658c7a08a2617c3ab185d48e61318228a317063ca0391818bae07ba87bc3d92471076e077817d03b5431637090b5242d34e60fe862721ed32160ff9058982b16b469c8027010a131a5fdc5df0a5a45ba4a9c0f9218924be02e92aa837f06fc0f349279c3e420c750491984024162479c83b1fda06e49d3451181de10fc0ec905f0a21224e04985ad0bda128480b92d3098e057c69c80cf23151c2e175858282b304ec29d86f102b2224c38541578276055a476c02100260372471c017003a03fa46dcbfb109d18b60fe848c8c4f189c0fe893f0c5a06040c28c87236918b60fe90c68c4f189c0fe8093265a187c0088885012616b43438589098d189e0fe8093190a087c10d91b5220e02dc072892f0d0e06aca078c1502ea051c0b386270c5a23d48c088db2512237a316c8ed2302235a313c6310c5a0864313861f043e249c48c88f311c606e40be85e103aa46043e681470f82499420781cc925f07f488380e5012632147f889530436087c0d5940f182a059c4788923122a4a2449754458432086c1494c85927e32123f9c7f3044d32160fe8093190a51146438185218d511e2f38bc8a30306e48c08996a5db06e42cb85e125d951160fe91b4a887165c2f087fd187943f60fe90fc82434bdc0905441853a0a54a09c06104b9389ea098e26985f1f8c3fa8c2f0c260d2a98ec63b00f64c7424d543f9b720be411e543d83e6060c3999098a8774264a1bc577286d50e62d79437836606bc02e8041027d50d602194338ca2090aa18c1f3091950be05682a4a85b47740488895052550ae29b853102e150a63be8b6aa84f07cca1154258dee0d4aa11c459091943160c1905503ce04dc0df90c483bb06f40be844703b946261cd9188a843015c015810900ed507e05682ac9af743a40aa884f0f92071a6bccd7b1af130060fc91bc8aab168c2aa48e98b2a17944748c010a814b161e8824906863c3a244c459091142362d185ed258a423290dc45b0e7e168490d432b84920caaa0ec77d16c5506e00a8258a8331c8c5f4871ca82f0b7c152541584f24c7a989c09d018d3bde7708ef704da3b3a713ce591cba0a0c7304d819c4e0dbc77c4d7b9af6360416282c71b8536066bd8dab05a24c4a6bdc2d305aa0b246d04d799b0235ec6bc82d7262535ee1668d7a9b033ba46c082cb1df9504ea09827904ea3abaa09ce9904fa3a4235bc6b7054d50460a6888ea81f060c0f98686a81b17cc2ef91e8a22f134c29480ed0a26445c873540b8a6214d439154098a5a477c62250d78e560f7c86b450d8ac614343ca54078e7e1dea62fc73f055a1adc3b945c781f2317c0fc85c30b8e147c9f7c58903cd16d629593ef0aba21842da5405876e0742a01c35106a6005ca00c62304b94bce7238e4d06fe389a86cc1bb25e5306686c81bf18314ffe39991e48d731ae415453fd829e2f5a9fdc1fd18c948be91783a0a7f32b9460787750ef21bdc9fbc64d0d614fd67df8774a7e7053c44753c9837a10d40ec53b7830e1cdc63a4699879e1202347c6990d1e42529d1cbb90f022f7a2dac1db03b215842da52e390763fb49db455d8fa24e8c420855d0a2946fe0758fed10764f5421787790daa46fa456c7130b4222b262fc1f918bd14662ea8518a02b16449e448d38d7240522c0c8d30b013f462f28fd0a5a314c4971529987c24a6295ec02325a12a562d58a94a293062495e4b318e7e2cc235dc59522911496292877889b3136435d50758aea41d23b3c52b27de1d9a9b5c0eb26d6144a9f8c6930ead) (ReplayFast.packedGroup 6 0x1a0e2ef86028cfb0ce4267c6d7222d0ef60a6945881ef03dc85f42bd80ae01dc93f860e80670af426782b7006639620acc74b0c1d00ce01984cf056e3a5c4f084cf056e0abc32e80511ffa225412294b704be0d6c1c48e911d3e386c74781591d320a441468d0b1cd6065c0168c2f00b21e6c03c415982761bc431f825f0e920564685828b1cd6198c1d5867f06961fdc43a41598e92065c3078879101a350c1fe4033899e0adc15e80331cb101d602b80310c8239140888074806700cc26782b71d320ef44f084cf05860adc35e94b3055e194444a80310c82012490894b706b60e247488e1b1d3e3a3c0cb8158877b00cc26782b7077a342c15788831d310ef615e84cf056e3962019c9e1099e0b0c15b82bd055e00cc72c8d6500921e84a5b835b072a3a7c70d83bd1d2118de0c390c0877b1d2433e4033899e0af4019803105860adc72c8d0b05162d4418a8e6a8067278426782c3056e0af415780330c26198c72c8d651cd6012414594b71d22342c74f863706b60dec1b192111c363a3c30d81411f460ef40b8816b0b4606ca019c25f13c2190426782c3056e0af415780331cb235945a880491a1652dc7488e9f0e92515c3418e1b10ea0e546b940338c82133c18a89ed10ea21ec417879d0936138c12f84cf056e0af472c8e6b00660a2c0838ac51a1527b612f89ec96a30abc72c8d651bb6010c6b349ed8c821a024f0c4cf056e0b04749467d8076190443987e7106a184c43d867c8c6f1d2432082870e0e341c30744cf9cfe133c7428641057a395c35e82af16a227847468ebb0c6e08f411f804d0086194470c8d09180a3a1c1bd8287032e27b24f0c2af13c2196c31b82410092216a5a8cebb057a395c2678e850c8218dc12f86bd055e3a6ca598049296e3a3490886511d0e1d243078875105e21cc70c8d6d1a12025404b94b90aa205ba439c03b1a5d18de6b7839500763862267c2bd1cae0abc32e80511ffa091412f835b1cfe2d44684888305163a1c73d8e690c6e198c16686811d0221cca5b83890fc61fd47468e7d0de2133a5a8ce7f057a395c02882af16a23a34a5b8eba96a30af472b8051055e19747fe825f0d7a3b24734828d1d3639ec74394b3059a1d24740860f112a21ec70c879d005a065c5a84ec9857a395c02882af0cba09141ad8ffd04be01647648e19005a065c03c879b185e39f41c48eba985f04ec6174ec9857a395c157865d112a3aee74082cd1cf535ce4178d6c9adf0e541cb8e191d1a34bc1cb8e8d0a760e2473e87891cfd35b6018849d000e14e42718171003a403a6b3c12723e90af616482bd1cf5355600a80d89a8f0e9c1ac4b5180f201ec02b810723ea37624f0c2af0cb6484474d94b290b7216c6b58d63058235c224fc53b006e1e2424f496f93c20304061896e93c325d405e89e090b7216c74482bf1d75216e16b82c31d011ec63308eb30e963b22330c7470e8a3aba0add4bb00661984384815b00861ec415a8d09022a2634419c0c313851ec6a5d80330e120abca5c86571ac61b4c35683051ae51c263848d630562357a384c2c7056a395a330c66105960ad474046619ad60acc6b1415b855e52e432b824104be33941ad94bb296e0e240ad8d691aea359c378866123a614e43508d6f0c721d24384860e8cc335d41c48d670cae0abc44a8d551ad235b401d853b0c8a1e24697415ba9720abc6728657112a52dc1208033056a3a3470c86610d5a3a2c0ad85390a7652d2330c2af0cae1b4a0adc033056a39fc1c48e7d1d1a0d6c378825f0d423a1c31c86610e921c243404033a97652e41578e7b1aca0afc15d8e931cb2195c44a8e1b00661b4c3568e9d1a8e3a7c0ad8ffd00a2474c350825f19ca14e474c835b071218e43308e8f1d221a0437887490e1321d442d870882b70abc15f8e930576396432b88951c3600cc3698d471d3e3a5c29d94c1138e02f40608cfd10661ec40ad8b5106f63a420adc35b0712056c09d8e8ea9830aec72c82bf1d260abc32b88950b3e155a6a3c629072e4bc4a5b8d470e46097c02887430d3e14e474b8e990c761274a5fd3b90c1d52f631486d2a9770abc06f54b9855e3a6c06f94b2a96f0e5c92854b5a3a63a1274dce9b059e0b0c73d4e9b9d120ad474d54b39aca35c415b8d629f6702447d9547d829e391a657c413195d48f621a81bd28f945de2d2923d23e120f641e87cd22ed52c62d594af8e6e478a904c649093a482411354ad986a175c80854ab986a175c8d4527788760f6493b54a98bca053c21a8415111d529e39f83caa94b024409754a38b9e476aa50c7810efe2d825a5c77d1695527e20f8331090152760a79120a9371134a2652798bca150281fc14d207e071a292d2790a4952660a785951fa1047e05f88f30f4e047aa4bc71727bd12162138484a92b005406d54938bca053c0e446a38d4651d2a48c6d70ed1210e2f380bf108522f62fa85e50a5e06ec89b875f1179523e7f69202a91b16bc60c548b83fe3902a44c0e92909521e38b8554a90b115c0ec51ff837202fc29491fea90723cc3df5481a42614b48ef547f812206c265ac43f196951f61f2947b82a22f5aa3cc5ab0eb151de22686d70ebe1da2a3ac5ab0999462632d9188a8e7087c10d83c2800f18ec24d4003800e000c1d5834b0c26084aa38c5ed094213faa37c38d071612942ac4687812e))))) (q (q (q (ReplayFast.packedGroup 6 0x33ba528c5c5254a1dcc2bb8b2503ba17ac59685e90c0a2cbc3068a5101be26b429481dd0bd62cb49f98b2929860f6c52a80bf1b69530e3b29161166d29469f98b2903ba522c0fc8a5114a942f60ee90bd28de0772a60c20323794fce0ee93f328df08047204e138e961d1c70953f383ba11ac85e4d4d88e235329e7c21b04320a529afc3e71cad4b962f290d4a52b179c05f81b911d63e9a937cb1d08f635b2919c0ed1be948b60f18100a4573f0459651af898a51d432c9232a2a3169c399904aa1bb0f8c86e514f8372222a862c419037648ac8944c4d82aa3132857c1b9187a408c0eb50859f96315a4cbc1b9017e1cbc902817d08aa1f343e787c11006265c62b836706e60ec240ac72f0ebe44a440a876881fb0a3c07e5015830e3e466a583c89ceb39d413e8e549f1b061c32f81b2921b1cd4344875883bb243448781dd245a3a16826869d0e6a1cc45938752984347948d6869f166b1cd43988b278dde48343764b1f8e2e26ae34e875290fb05ec43e40f787a603da4d4c459090d21ee1e992e48ff73a848578eaa8f63188c3a0878b86ae0f1a3a7c1f709191cf622794108deb07f424745b58e0a0f543fd41dd966a1cf40ee8b29244621ea0eec46b0bba14e42da8b250dea077450188bb0e9e2a5c22e926f164e443c2228b3707c23ab23a7c74f135a14e42ee85b5164a1e2c393872b209a2cda3a7c46b0a72077445d8a030bba1d3c247842f08ba103c54b93f314a9077629c85dd0b6a1bd4592890d121e50ec5728a97166e1cac3c589ad03fa123c59381dd01ca03bc7d18b2e83bb103c0fe81dd0f9a1f3c3e0880314aa435c61e935f15ad1e2e593817d0b2214bc2f88447037a470458687cf0a5614b43c58b2f279e2cb22dac90d121e1cfc22d8b270ef21dd436a86e10bae2cbc3a789ad0a5603b43d8943b152e112c2da47b188d6280c45d887120b62a5a3a7c46b091a18b445d46f58dea194c94a46f5964e2c9429c87b10dfe2434487874f166e1c6c68886230dea1ce4862926d0eea1dcc5978a97085e1b5407781dd0b6a1f343e789ad0d0a200c80a90d709324a4456b474f921a243c89f870f0e9e419c37647b1a4461c7a39ec90f121a2ccc8a78b290e7a4cf43d88719085a332a3d8d14f16521cf4487890d267a1a5439e914f1652116c4d5914f16521cf422d873f0ef2243c599890d0dc22cbc99e87750b8a2c9c59a8a550bc2155450187b1152e21c429386ef0d9a2cb23d8c45b0e7e063c1e3946f090d1cf68a78b29166a2954599890d121e2c944d48a9708ba50ec58f8a0320422cdc7c685770e7a308438c8f910f6207dc4d68e8515ae08d4a204f918c9e1a5c8428ad7235e3a140fb89ac9f1b2434487943b1406408459b83e108ba49b43bc8b270ec2419c22287191d5a3e440fb8745135a3e34742869715ad453e599890d121e21ec39985a1229d2c7e58f8b2514aa2434487943b14060f4c9728b2693532c94599915113522c7c5928a55164e10b420c926706862cdc7518733203a1c341a949a994aa2cd40dc817d0bc22ccc810887b166e2ca44d4848d085e123c901840f0f9a1f3c3e0909f1006072c0e690d7028e02dc56b813923ba01bc61f8a029353408459b817d121a243c4d68cd3165e26a429592eca2a3295459a81b9164a178459994c122a240840b3887b166e2ca42cb81fd135a530c4308fed21f1530e301852d202e2cb28a8cb33164a53042d1890d121e2c7c8a88b3724ce2c9aa60cb27166a280c2cc81d3041229540be85e116662434487844723821f343e787c110b2427c40190d1163e408459b872b07c24b2461f83b10766051ca6094c30682120c1d054c39eb63e44135874515ae1a847c654c18dfe1c64388874d20ce44b2a5cc3d31d4150262ef9408a96b17840dc91df21f152ce1ec94a382f6516689b9457a0fa42b29fec73906a5001e0188006a3b307f48ec53e79eb60bfc78b53db9eb6120c748533d88b633bc36e8b30a4ff1a549f35277803600940c98c88a47b16843ac52318e6616ac3478758a43b3c6c13c8f06a3fb0e9c1248f0f87a20d0c7828f0ea3a7075443085610c05445e0fe935ca1871ccc711921d0ee943063999407265540ae240902b1f5942fe7848df7062a3caa782c5fd084a528c8174e9f84923a7a1ffcf011e120ffc78250bda37a42c42f488ba963b06e42ca93fc81ef1154397817b0ebe0d0c07b47a1963a1e8452650698b32269a807c5991fdf05ec9ed4fb9a17a0eb27d1c6e1249e148c2e9933c9e27201481681dc9d9340b48e04ebb83da07ac2c585d724d93a7e2228f129d33008401281c3246138963958e249d2f10641e24e8da25206ec20c88190f8e4432743c52d1f913a160bd859927b6427c4328bfb165a41ec295939b165d39f6038913a963b053458e4e57a3fa12023e5c7cb03b1386e2f0814d0376106489d4e1980e235ce0de8fb89adf07dc61a48678b3201c419b852b01da048c3d387ab1076219c96e4b3996721dfc59b4d6d8bca4fca6b3c5e723fd2c760a78b1c9a871bec697c43120d134262ca923c9a0f0d0c8614c05a0fa43da07bc1bd01ed2d467f786ee958b06e45eb4a5194062c9454b9277166527b624090532441278688687bf0f821ffc4098823075a101417f848090f72cd43c18b3690eb157c85f482f8e1a419a3fbc5c523b51e860a8814d14a1) (ReplayFast.packedGroup 6 0xd6c1a986bf05be123a35fc6bf06163954736835f1cdd1afe7328ea706be3ac2172c45907063a7c73480ad055a1a94314942f055e3fa459d8a61084e0b94a0b83530d7e0c2c7588ea51d4d1afe73b8d611caa00d432186bf045539a67458e79060a39a2745c30b05fe3a2a74fc3831cd63a7418b8e7b285e30447358e9d062e39ec1c180ad055a18a41a98e8f1d3e3a44752c3ab167d3a7e59d8e93282e3a441af8e589677103c2474a619ce23a4c1858ebc941b29845068b3b02de053420e8e469bbf02447f14dd78b5e07cc8e54cf1a51e0d44752487588320d0c22381bd02fa0f4ca088ac50b6621d2644c2571d3d0d3e4e58a81020e074c1058207174a0d3c7f69212869f06e45d2841906b6255c4ad87bf02a62f642d18c5717920d3c5f08ae524364ffca128b8718c347f458a434f974a0d6c3a19267170e116c81493f5069e41b484641538f7e443420c8ba48177179405d815303912fde077843f03b12c461168fea947f0ad479d48518e5605ec428462f8926004c012816b0c5e155a2a0c5950bca1f343428fa90a8125760dc81d892a311543978a3f2409252e2f581f91f8925260498fd29283162c8f2460b8c1624ca49fc42f240524960779484921f053c87b490b927a1e044b648f982f206e491448ef8bc206e429580eb0aba4b8c8e9460b97de182c4b248bf84063fc2312c5e121a9182e45f895b0c4a182c4a488e711de233c2f081bb0b2e124c24a890b0d061df44a2896d16d24a4447c890307ea243c0e5913b0f8601bc84f84c7221215dc2bc88f703ee4262487c147029e405c4a7490b8bc206ec249849710c2218c7f687c121a21df448f896d1216103c21381cb039a07740a780b72692253c4a285ed0a01242e665892b238223dc0fb906a91f3106c48748ef9186239c312860b12921df42f085970a56180c4308fed119e36045888cf112da23dc48f81dd11a311746284625927e1892463c45d0919189645f895b1292230c31288c711de112c46848ef918e14ac2cb85e10c06218447788f7088e46fc39f892a91df1df44b648c78a56165c47385e10c0621849ea88f68c4b230c30581f3118e23bc30581f3129218ac010862500361164076825d055a03fc3718dd71bb20c5c6ef48efa98e182a463c0210036231a465c45d1875231e22e80ff1d7522fe305946f0c1646f410188f88c174f0449e8bef12921e0c473860b092610540dd88ef118e17944a5892511960f6c2188bf7127e23fc45f833d0902208c3e08c57039a250405b80bd0a061b44485494b8c1623bc46385e5082a004c01280210036252c49f916728b6230c4a291ff18c1252e47788ce918f252c4a89157118d254677c894e929706ec20a89251196252c1ed843117ee24fc47f88bf067a120441187c118ae302c4a048ef91de253c8ab895a91df0fcca2c817b1255182e8e2878309261254473860b0bfa1cfc4ad85a52162322496584c70bd205d403788cf07e6516464d88ee91f3124c00984950036169476d91808c17124c0098495003623e42d28edb0c16460247cc77f12b9182e24984950b4a131c467806f07e61dfc8998c9b12a223e42f4860aa38b14cc24a85ad16ea4712a65c1f10306431aa64c5ad16e94f065f78964a38b1dfc4b6518b886632ba5b4c0d716d1302e2f68c0aa30302642634f778da251c270cc59b07ea386278cc5271e31304e2038c2518253b9622f918a9db7124c24a85a5278138fe22f9011031e46026c0c1bb0bc241ec05e841b238933c60de8cf09aef11743a7436d87a60d0c71f436b86d63ddc1b1836d1b012ff60ee8bfd1aed3646234848c9afb36447728edb056a35f2a63c021003607cc0c180ff03d920f62ef84d30a5617cc0de80eb107a4eb42ad8794a3bf477c901501580260094010801b18c13e362d7873720ae3e3480a90a8a3b316bc8f2858b23b153164579476a987080c8be529b82f24a6aa41c73326cd3ece0f88fb28d07149c34154358b4e3f027d4c6ff18712a5e38b8a969df317a46054c09884e3ea254bc5a3152d0dae7bb8c0906c20dac77c53f3852250d29f3c1f728454f16100848ea59717fc0c78c889b4706e496592028b97173c2e5858c91d706e42f0848d091e10bc20788eb227136466c882c705763cb26c8cda305623642992c6af264904860908602a697106c9a0522b884e07723d3c0eb0f4e439a5ffc5e116212f8e5ff93eb17c540f61f6903c9be74da40e34ded9be61d2c6f64bff97fe2f0210ac6cf0429479e243848f02560c4e0f191c886034f9c18983011e0d478e0b390169f3f3e7c17951b18146479c95551af82ce4322889c1f7091d43fe88990fea2c31b4437550bd852646c414e4fb383063eca830c69f0ddd36d61318f5c967349e4a4e864526952cde39b87ac9667116c39f92310ee92cbe03791f8965b05ec1a19060952f059c2ab4a5582ce525a528d3c502491eb62d391e2823f14a408f41dd83ba1d0c3d68b39217a2ca2501c1f922f921162d38fc11089077659b81dd0b4e48ac271884503b926b60dc9483219921162d390b10d3a41342f487530b0e46ba3d6c76522c22cdc0ee93f316521eb44d6948b1406455c1f98a55166621146008a96908b10fc58e47ad83ba42c49f98b2903ba294419c8605165e03b436a85eb165a14a493d88450f5a439c52a4a5183ba29448584b2588be)) (q (ReplayFast.packedGroup 6 0x3140228ca10a7632c41c680d1183e32b2068c57d0afe07441e381e3194d031601a802904ea0b1c11187df200a000c63c8061043614cc29b80270136031402dc1191949012e014800318f214c42be8571060e31240258bf100b6323413a82a31952034465887570e922d740a78a5c81a30c1c624803900b6316c6468275005208840018c7900962fc41518ca924ca1f7c41a87d70c7a018410d82110b9a14cc29885371c5632ac1648379007e43540968027185a1e8404d80d101ce33cc24e8ca081cf053c0a4897f231e296c07388d90f0d0de67158378854714c41478adb029e28f202dc04b17e20c1c62480390052000c63c85350a62323413a83fb051e13041518adb19420e9c324853b045232c43ee864d101a016c39043fb860e323413a8c49007200a465492650fba20346468ca907271d2c23f83fc85ab32a42be857119621d5c3a48ade80970c1c624827b032e012c65886470fbe1e746468079994a046c03d404b80520c1c624819704f600e40018c791c5632ac9c087df106a1e7416a8c0d009630b402b807900e5012e655821b0a6614dc03280a3004e012c6508e4519490b567158cab044202dc16a837985ee0772183c0290a6205bc0ca853702e201045f8827b009e32843248355181a00d411487df0f3a323408a807a80530d6c1bb8379189232c40148ca904fa0d5460685370f1e0c1c6504355808e50aa183ce2b19560b547de40298c9a502a001c24700060d6c6398c9c8007098c29880290fbe1e7400186490c8618f46508cab195212b42608c0d17e200d402c8d2b00ed01e60878c8c8007000c606802900f20c1c1aa857b0ae2131a1aacc8d061230b475881e318b5000e0148079194200f43ef87dd101a1f5c3fa87e3060e098c108857300060e4c6588355074e11ec3a383f886ab316c2b9821104c60c1c01487df0fae1f8c3fa8079194200f4001840f04420e4c29b853507f632441aa83a5008214c479f43938442098c18380290fae1f8c3fa87df00f2328401e85730422000c1fd8c910a6a14dc6a3822104c60c1c01487d70fc61fd43ef8079194200f42b982110fba203400182d107f6324405b8531072631240e28a4d18b611ec207822107f20fdc3a1819520f222ea526c40f0a6a170452682fb0ca650621c9c5310a6e01041c9817087f7091c29885370afa15fc1a083ab07920fec62480411f5305b467ec1a718b52136020942a87f7103c29b8147038a318c52b40039932000c62d405b8e860fea001c491106a120c3d28c49000621344168cb08007091c2be857f07923244001813b0f22016c6a48c2c909b14d429b838d06ad20b667e84eb19491e96298853700823cfa2b9c02900f2328401e87df0f3a1f743d28263048e14c45f880591a5621340398c49032a15cc0b78399071632c464886f1105915ce05b822119320b4417985729a570454646407980f2303401a8263194a30343f0881f0fbe1e746958681195134ae2608bf100b23ea203cc7e1103e1f7c3ce82630d0232a42608bf1005e016403c8d2b032a3cd462446818cc61a02014c02904c614c43248643194232ac2568c0d26620b1c6464029a47200a4017803917e231248dfd08d18b546062608bf0993b0d6c1af93e119210c1e64e83071919435601f85330a6e028c9aa508d8a6214dc79fc1a702d93cd6298853726d92136132802f06ee065c4269238933713ac350899a9b570acc6e142c39b560b0c6c582c11b410b0e16b82c31e5536ae6d58f35057e3d9a5fad35917ea0ad479f4e2b8ca6502a00dc01b004203ea5f1c74317c6312c3be8bba9c532ef4625cbe30f021dfc5f0486f90de38ac6258e2906f2394a835c77f150d3f4e00b801d01f538ae4378c4b06e20dd47154fb59f6a11827dec4ef1a453ea608b80769ebb0edca014da5828205b263ecc7d1b491c2638494669e4f03a49de45678bca4c52286c5670a193c6e018931c997b166c65e4d23807a348a786c59b2721205622488149d0f177c7434efd807a482277cc187294d3bde0fe94a49dcf1654a4e4edb8e7e3bf2722c6411c893b4e399945e9d9f107c9774ebb858e5052639c53718e53ac609391d49d4f165493c4e9f89ba5182439c64510e539de2f094468fdf125c73b45198b9a1462270c2ef0fdd02ce05984e08d7302cc35c48ad8bda22b25f9cbf30c153a7619c83331651002624880089d17166c997450f8be6143a64fc529193d31ce2bf8c729cf3035c9b84e77a7b2182a43fcddb285e39ea034d24704ba01a443f4e6d851e197a732c7350cde4caa72ac6170c461cd43488e15a47a1c8a16fc2a525d20a9c00a82df0c4209726f5c5e123bd36d620f93409ac305f48574d3b807e47d2392c63f0e8e1c92698cd7905fa0772695c19700f1348e324928d044d347695b84ac94c30b241678d5e895717b425546bf8d7e29847de82830502348a530c6bf1a3a3c1c1428f1a8d7f1afc530826b04da34ea530c6bf1a5609cc7ae46bf84d209c41378d3087071afc1c18ef704d209c477346bf8d7e487413a827d1e191afe7678ecd05063b4a1c1c26104ce36d20e0d42f054a07040f5431d863a3c9c1888dea863b0c2c1848e14861f063c8e342e58c764ed43f842df85be0b9473c8e73061e39aa172c2e5060e0c2c76142e59d2a0c7474e42df8706116474f8e69285e02b4156862905ca) (q (ReplayFast.packedGroup 6 0x32c4646800318d6086403c819717e243546168c5b025a14c429d8057138d000662481590002325403c8c8d000631ac10c819717e2034686a828b01a230b2000c15904be08446248c9102763254235807706b6088c63c83ab07ee201c40487e30fea1ebc1a581570c260004109422382b2097c1088c911892325403b835b191a000c635828b051a2fc4654802d02ae1ecc4078392842305640018c6b00ee08b46248c99192232540ee841b04220eac63c828b051a039a108c00318d601dc116825f192a11ac1ad8c99191a0d1c3fa880707f23f5c3a581971952220c5f841599892325403b8c8d0a6a14c42be857f0ae248bc3ac80c501fa2fc40d88281151503166488c95191a15f42bf8c79079209a499f409b829e285a03cc0c5000631ac03c8c8d1932303416582190a6a14cc64a814905f2056410882690135084603c853102b213046508c95018a303403b8c99000631ac2be857f044631240e28a430a7632c41c882111921088e0018c6b00f2010c8df421181fa31e41e4832082b3000c6358079008614c429b8fa9191a32546548283018a303464c857d0ae231240e287590e96291a0a4cc8d000631ac4418ad7050632a2062c079191a326460682cb00ee000c635857d0ae208b41458291192a32a40628c49038a05241c88cb10eae1d24529414998f232542be857f19220f241d58a4e818b32a463c8c95000631ac2be857f0ae20e6c1c78cb10eae32441e4874907562c8a03ccc8d193230341658077000631ac03c807b845a077203ccc0d17e2323408a807919320b2c03b800318d614c429b857d0ae2031417c8237192a0a040a4839b196201ec65487570e92316c4d081fd02d905265f88c8d192a0a0464c8c0d059601dc0018c6b0afe15c462481b1038a065c4ea407b991a000c63582190dca01ec656830b18f101ee29a853300f503166468ad70502325203ccc8d193230341658077000631ac03c8237165211e464a40798a6214dc03c816d00f2323464c8c0d059601dc0018c6b043217442e685330a6e31240e28c9508f22ca44ef822d032e29045f88c5b04d231e40308027013204ac05a40799932303403c8c49038a32341658077000631ac10c85350a66325423c8b2905f208b4520828304d232a404dcc7900f719bc10a4079981a33f40018c6b00ee323464c82cb192a11e4594822d17e20a0457f40778a6a14dc1ab807700f232546068c911932000c635857d0afe0d741e4807b17e2010c145943e80f332440018c6b0afa15fc02480c50792039c146943280ef14d429b83571922326403b85350a6e0d5c648809b181a32540628bf1000631ac0248149286601e20a4c0c5000631ac073828d1d4a31e2073c57b0ae21332062cc8d1932000c635804904324fcc86a8c2d00ee3254062828b01a30c2463c40c5991a32a4141800318d6338c16a409b8a6a14dc1ab8c911932000c63580b701362fc4021943f051631e464a83ab06ba32644268c49038a295a04dc5350a6e0d5c6488c9900ee01ee0378c99000631ac2bf8571192a01ec62481b1038a065c4ec407b8a6214dc9bf407980de000c635857b0ae2402c265407786ba3252027c00318d601342bd85711ffa090432884ca809701149c240398c7a099c34040298cd201e2002cbe31c51000e64a8221000631e410d8029000a326464682c504ea00e4337804b0fba203403b8c2d062232b402780798a6a14cc325920a80ef19bc64c8c8d08f214c46a28793074e0a3c1fb8bf1032a065c6248c5b1e6a0bcc45d405782263292025cc8d04ea001464c82c50052088c112804b0c8632aa01ccc8d000a326416282210072013e17a81dc8073012c01c8c5a809714c401e8035194212b46064039800631e401c8bf100c2323413a8029000a32641628ca90c7a08943ef9005043614cc2988537009601149c284ad004e32942718c0d01360464063404b80722fc4646800519320b1465482211942012c17981dc809700fc8468c49191a09d4014800519320b1431e82250fbe20d40018c79043614d4299937510e632b46588673241900e66548c8d000a3264162822100de012a002cc5b191a09d40148531000a013c3d2812d189200e402b82af0592037c65584e3095a3284324928d0451015e3d28c490072000c63c82750052088c3f0881f00ae32a414784c115ae32841788d23195613a4652405784ea0562027c005191a09d40148bf100ae013a025c29d005e00a413a82230fbe1e740018c79183e012c65693331859015e0178531055e0b2465584ad1942192411487df106a1e7424d804b09c630b409480de809f2fc401782750052000c63c821b0a6614dc11187df0f3a012c61680650146009c0238c49032e01e2025c057021e01da002cc8d04ea012c014800318f2303401a82c704461f5c3ef87f50f3a013c0628bf1022a508403d8077185a065c0028c4907320e2c6588c9125a60e9c6a240c58cde323460682c70436088429a8533051e2b5c02dc21505ed013e60680350052323413a82c704461f744068ca9072632a464685310a6e15ec2b8819500b62fc40cb8c4902da013c265405b981a000c63c821b0ba2173429985310a6e018406280d11942011401380b50256016c4e340d1981a09d41638efc818b1e946248035005209d416382230fbe4014025800318f2053c44b8c2d0256) (ReplayFast.packedGroup 6 0x26dc3c18b8b0b5e08a41f18759156a2baa114c33903761204410882310261f04a26910d18ae07745c18f7716f508965b981bb07ca08945c381f9136e0ce424088230f8244348ab8b82844b24ac49487610f062e2c111d0330dd9085e3b08353042603442358429044608940688d2f14220f9410b42258ec20d4c69781f1136e10cc19c8f5e84472dcc1e780d108d610a410bcf7f08ee3d62109c0d108d610a42eb8c3504262dcc1e78eaa84271d842eb8c3506a604ec068846b08521d8c1098ea30686085c0f381e90ede3af4a0f8e81060a3a4a10bc175030628441f2927c842704ec0dd87610bae30d41a980d108d610a42e28ea306862e1c7e28b8b07ce2e2c82c8ff1142228349e5888a82af0c7c18b8dfd283e3ce209dc0d108d610a43b08a6d02760d4c532843106863de43b78f7b02ae28e4751821188620d0c7bc81e31bfa0c4418d8699080a0566409882082af29b41a1843101a21d740de840902933b2440c413b88d610a42e281491506055c8c28a6d147206f421980d108d61d7409d80e503b21f3485c8409068205643b78eb5205208220acc75d14da10cc51c81bd01a204ec07281d90f9a42e420588e511ce11ac86089e504120f9475e83051cad04ee51c80d114da10cc47288e708d604ec3b790c113ca08241f28cd11bba3af47f68311226104ee53684330bae174c09d924f14f5055e53680d10866117c23584290ec6175c0c781ef283e3d0415081dd02922a0c47288e70ec233bc81990670d9e1bba0a4c5c50f0642c4540413b9c0603bc51c818f03dd039e69682731ec903462089320818b16bc854407986863dc203bc2af19d101ce15792e880b300547dd4057876e45d2027c28b0cbd00b60f182088053120c6a440038b9e4baa000c00318d60004014802d11064fcc26082eb05da0e5c1ca8389194230346558cb1192a31246488645093d00b60018c6b00020164658802d1942015c6068037195218ec64a8073009e0e541c48c49192214ec3c4882c80e7000c635800100b232c46548c950e92323414185710afa1d5c02b8c0d005a32842e685c10cae32ac28382cf09de2c141188b2a809f000c6358001005201646588ca9192a1d242b8857d0eae015c606802d1942010c2e685c1048a0bb46558507009e13bc648836316a5016629a85310afa15c432d83970eb21c8202bc057000631ac014804300020baca5b8cb1005a328465485310afa15c41aa8c49192a1d5c29d837b0e922d7202bc00318d600a4021800105d652dc6588ca9005a328431d835b072a0e2464a8c4919221d2401d86f10fcd00b6654800318d600a40218001191a08642be857f0ae21974652805705d643549088241296e30b41c4828b012a32c43ab81130059015e298800318d600a4652865d234632a40218001191a17342be857f0b8215c4606850502320bb48888241296e0e24145809519621d5c016cc9519220f2463c8749075626d2014cc9501ce2fc40018c6b0002015c62481970ae215fc0d88c8d050208642e685350a6614c42e0865100523034016828d0cde27d43198059072e32c429d8ca123463ff4365850480b33034000800318d617342e090a720160bb46508507195613bc4f940578a6214dc026839502e100b663c80590056323408a8281032e01cc3cd802d009e32441b08c2e809f14d429b8356805b32341408001000631ac1ad8389185e3242014c00318d619445f88c8d050200042be857f0ae20124175870b048a2254146835b071231240d88c79079232440168197185e01641d5879b100e27f4039833b07ed0006646800318d6086464c807706b601e4000839b071e32c46488c950de211e401482ef045a08e465580c5009e2fc409d8281195219bc5468425074e1c92027c079000631ac0008049237d00a60018c6b00ee00041cd8cb1192a1d1c014804f00ae32640ee841b150500a6027800318d601dc000839b196201e429880d1095a32843228491071e3244378821706b6086429a85330afa15c43a18757156a1c1c14680290d4a223463c8cad0cce1852068cc99191a32ac16681dc809f000c6358001192a01e464c8c8d09c2013c65582cd0291015e0018c6b00ee00041c78c91192a15f42bf8057051a43d463c83ab16e5015e12f8c99191a000c63580770002325423c839b19620e3c64886f100f201241ad85310a6e32a431c87490e0e1d6c4088fe48003000403c8077193232340018c6b01a232ac1668c9508f22ca41168c8d000631ac10c85330a6e2bfc134828118f22fc403090d5190e30b402b89be827719ec07340d180f2000c63584e1000201dc64c8c8d0afa15fc64a847901a20e44648813b051631e41e483ab16f104ee62480011932323464a84790afe15c45f881b1032e2872068cc99191a325423c80790a6212b4650800318d613840008c490afe15c4658813b0a7628640d88079191a000c635821901a10006624800318d601dc0008391196211ac64a813b02ae328429d8079043214c42bf8571145206c463d81f303fa435456689c701d230b20abc00318d601dc1c88cb100f20d6c64c8c8d0a6a14c429b91a3095a138c65582cd0c7e1b14440880b06b20e9c1fb828305024604654413b9962325403c8c8d000631ac10c857d0ae2065c5f88c5b21aa04b4616813b194213046548757194a1d2408989ce8277)))) (q (q (ReplayFast.packedGroup 6 0x419c0ce8bd3161e46b43498b26833b02d42f0813b031a43443df8fed19a204ec05a837b0eca063493e83ed0bc243443c288b910ee0fa45ff860f0dc2182c295876f10f6127c25885270ec2419c3df81bb083217c43b1875d033a142c42983f70e9e0fea1fbc4290d16336a0cec18d0dc21dbc2eb819d097207bc561418d8dc2182c5cf818d0a4e11e21bdc0e506f61b840cec7610c1606742668bb5173e27144a3887b20ce0fdc5c044cd833a05d40c6860b0bc21dbc293847921a206ec43d927d0f7e0fb47f681d5093e12c425c8b79031e2b0a25cc60b0ede21ec24f876120ce1d3c1fb8ab0896348c44e7449fa8e624a223cc76112622e6c93f9066831b182c2cc814d20f62ffc4328931172a427c834818c86f7039436a85d706f61b8423c907b17fe21844328b95173e26ec7f6883b213e145428990690ad616e45b981d51ade2af223cc60b06f61d842e985c508f223044e290670a4e490c4e144798c161d8423c8931173e419c293927f173511e6305876110f611e45c089290a4e419c93f8b7a88f30394305876b0ede1d849bb906707ee2ed4293927f175d0fde2f090d10f7e06ec2f885d70eba35bc1fb856502f2214c56584d307f749fc56343f78bc243443df8fed0376182c93e81d507da2ccc569437b81ca1b840cec6d50ec2174c2e2860b033a14ac2968947178a0c069219066833b182c2cc814d20f62ffc430886512622e545cf883b213e1454834856b031b2dcc599819d07da2e9a05ac13b0bae1d742fe8b451236297c5a6891f123a06ec1fd837b154e30ec6138a0916c6178424f89b1016a1cfc0c781ef01ca063436a8b3316ce0c045ad852b20f62184431883b0a1e1f0434285150a2612bc25884d50f2e2d7c05d8ea71dce1c0438188568603174c619418da75202d64d885d7187628246138b630bc21d842e28b3f016a388c0c6909f10ca2fec8b78b550a564ecc5ad418d96ce3c348db8478816b2cfc4d88b45088a175c61d8a09184e2d8c2f08b450376247448f85d30eba0c040f78faf0af216240c683f720f6218443188130f82121c207840b0396073462b8625053e051c05b8b5516be02d4255802687ef14ac28f8b5a8603074457d85d71876282448e891f07ee464c1808f3c893f0fec09d8b4d0bae0dec5538b450ec607dc6b781eb167e507c2228e831d2a0c1417f8ec303a239ca24ec5870ef10dee2e290b106f512460fe8187218d11e60a38b5f08e7167c7ea437b968a112c09d8b4d16c60dec1fd848686f7297c2f083fb123a247c09d8b4d0ec21714207842d08e626c43168a091ada223c5af81470b3e3f54711868f06f511ce5a281bb0ba6173c2e28473133a47044ae81d714122cfc07581750b5a1cfc8aa8b5a88e717843e687c118ae07345aa80b727a10fee3b7891d123e1d843b1868b0dd904ee09d83cd16c6247448f878307ef48c45b343cd8b8a42c21cdd01300d10e4e3268758844b1ccc3b087630b9e17142fe816f271a1684112901d0e2618cc3ac866b2186078455f438fa0ca4aba1bdc7610b8a419c67686ee86f310bc67743578ec21cfc1aa818726ee173c2fe85af172e2acc68281b10416404c048865e86ab061c83683c686971d8482b8347a0da40a2190c5a31fa908960128013092605ac5f442139ace2e02108c14d1d1504ee108876f02750846108821708d610a4068821308fe3d7a10bc43f08662af209dc46b08520344108821308fe04ec3b087630eda085ca0f8f691e560c5c7848f5d1eae0d8c1b0835f1ed638dc7718c25197e08c41468e14842f118421487610ec63da46fb831b063e3cac784821d18be0a9c1db825100423d5c319835f04623b8a109c7631eb20b547c4876f08ee3dfa09dc2110276034423584290426437454842138372084c21a8763042e0cd41128f7f0ede3e2416ac30506223ceca0f8dfe844b2404481876107ca08944fc85af054740cc699421784261d8410b83e307ca0894481890113f21ccc2d78759222a4fdc8604217886a1d747bf8e5709021dbc4108f8910260c6c2054213a1ba2bd2108c46b08521d843b185d70426084439f818f08be07bc10b8601283e0a8c10780f90252182c17682d5287e003c1ab83cd060f4ccc67742d58e7e1d843b182d485db0bcc175d25703b90b569bb83cb078e0944836863304e60be40ee8dbb058611cc5fa42a38422117c2eb818f03de1cfc23584290ec20a8c1e3906d25f90a8e39f87610b9e17f41e583c700ca09647df906d0c2e404c00782430b5e47ec437429185ea311c0ee42738cae194c437422587c64c0458c422387c60cf47ac4217842e084422f818f0e7e084c09d80d108d610a43b08433174a07d450b83e5029a0f1c8368e46842f084422f85d7031e07bc39f9377042604ec068846b08521d843b185c5042e088c7df906d004a393c0a68155145a28a40fc859d1fbe154c84588e309724a72111d0730421085e22f85d7031e07bc39f81f503e20f1c39f87611f7e41b44718e4f02aa33645ec4211842604ec068846b08521d841a98217085e1dbc3b68225044608445d281f503f2285c4dd814d06721a6441187c1038e02fc114d1671735088e068813b0426085c217876f0eda08943b0835308d610a43c18211126624c41118ba684230d0c1088f7a844b1d843b185d30eba2dcc494892b044a28440fa81f1170e) (ReplayFast.packedGroup 6 0x54c2178e2308f232f43da8fed03aa46cc0728525068d054e0bc8152844b0d3c09e93a900f202d40c6814d0bfa0b543998e230b4e120c93b82250eb2391c1e98929280d0b5610193a9029a1d7423c859b07da0b543bc8385037205e488487b51fda07540728525068e46cc25c89ba870b0fb42cd814d0ec623d447b8abd1562265485a81bb0686269c2da87b7159a1f043fc8c57070a2b1c37f932885ab1d8c2418f8905aa3d6223cc14d174e2b4c43a8b8a869f04f49d48079031a02d42e28fc51fe2181c0b7871f0aee163c3bc842f069e0fb41e98b8a869f0534562879f1c9907a603c80b5031a04f409d8bbb158617140f49185177907a65ca814d10ea2de42cd83ed06f22b1203cc18d027a02d409d81e908522e5420c8b25172a1d841a98b7927da01e20f4c18d184e04ec05a813d03d211741a7435798ae2f221a7cba51c462f8423c8bd90832255c4ad814d0ec6174c2e293a90ef24abc5c3857726de3c343db87c121a2071c73b80b70952141a0f4c5e1069e1f048688b9503d2219484f9069275507a622e85d70ba641ec3bc858b0b0e07a428e81f7273d0d3e3db886320d241ec1a78b2516f10d3e2eb85d308ba4ea43bc858b0b0e07a428e81f704532e0429589b6831b04f405a813b143a06344f58c27145a17841148a11069e218c6138a2d08ba388c51785970bae174c30187790b16161c0f4851d03ee288c2958978869f285c0c689eb08ba388c51785b51452309c51685e1037610643b085c50f82072c0a38fd50aee1de2114c13b143a04f49d4418d942e1d749d48a110293111c0a490aa827b02d42e9875d0daa04f41e68229142e28b420c81bb031a28bc2cb834f13d60f1451486e1144603bc22581d90f9a157485c8527082e287c7bb81dc869f04f41e68229145a06345178597142e06ec05a84190ec217141a7906d078a11cc514434f845204f43b5876f016a45145089281045204f40c68a2f142e02d43b7819d87aa06720c6c229027a2334467876b0bfa06341a5c5d70b8a168480e87590cd2229a0c6c229027a02d40c683cd145a0d2c9408a110ec20d4c50b876f02de28a40aa84451c850d2e50b81bb08322334467876b0ede1d843b1921b1a0a28a433981550c66164481c86ff27ad08a60c683cd0ede02d43b085d70b8a17f461d822915ca303c76986690e460d2c1a788a71262255c47a821906ae13569db892886af10641d383530686111c0be8f73215e0ddc778434f892611bc0d18be886971dbc2464229816a0f343b7818d04521232180cba515a22f841808b8684531dbc2eb8c3b03fa08a41a78ad0845307f43b785d718761b541a583570452055456684cd91de12c2114c3570daa08a426684d517422b3420c8c3c89ab0d5c36a8229099a0fdc26a90d90dc22e7a26ac79f0e0a30f420c8ba6899b1f0c42584b119661b845e944b18dc22f3a1fbc5970b222f721abc9bb138e16441fb434b8ed61dbc3b0875d0b8a0c840a38355069626ec4ca89cf060226da1a5c6d50eba08a43708347973e2f4c5c08acb0603106462c42298bc214ac4778abd15a610640dd85970ffa072a0c6c3cd027a1dac3b786d5016a04ec3b085d70b9e17142fe8b951776287420c81bb0bc20634561818322da07bc0f880e5137e08a45de8597078a2ee42d1832119b216340a38bb5095e072c295930b0a2908a649e89390ed61d843b185cf0b8a17f42d7858d0ce2146c319868f23562ed43a88bb90a561bfc626418d816a04ec5ca8419027a28741e68bbb08521dbc3b081d3031a08a41ab834a84531d843b78b95083206340dd85c5177a165c1e28bb9068e0c820c6cb9506a62de41a184471ef104f609e818d174a04ec5ca8c27157a24c4499876f016a08a45598ba6845305e40dc814d223a127c5d087b5117e3fb488189ba82a7368c114413d831a0f344ab895b02762eec05a876f0ec204f40a98bd924360d4c5c383d3068606762228f7282a7255c4ad81bb08321dac3b787610bae1654886815311161f0c7f686ff213e33444d38ad1170e063c0f787531a0a1ac434d9332827b063409d83cd177606ec05a84190ede2f842cd83c517b204f40ce84b115a106764e585d7033a35bc5c38343088a33c209ec3cd031a04f43708bd0827b0f340c681bb17c2166c05a8419078a2f64180814d032a1b543ae850509aa2f24568859f0ed61dbc36a87610ba6173c2e285fd1faa13349b784a90a0e02dc95881c702d61efc09e8faf10761634072918c8a0b06ec2f3850f0f7e434226ac17903764b8c9b587bf0b624342266c5c5257a18bc3b587610e3a42549608671027a172a25cc875136d12c64ab895b029a05e443a8cd1170e1f3c90d909f17c2127e1f692c888f316541fdc1bb1d2d0c060c680b5029a06543b7813b0b8a1b841808bb517a2309c7f0915715960404793816f0896374a1fbc1bb0832273c1e289c686f71bbc32784fe86032fcc36e818d0ede04ec3b0876306f60f344ab830120ce1a2c29489cb0dde085432a865703ba10b497484c924ae04b4245430197e61d842e985c512ae0c045e4437b8b8a42c45dd419d984e07dc4e5418d8ede02d409d87610bae174c3ae85c50bc20dec370860b031a05d42b2817903de23d45658abd20ce43440dd87bf281a490c563418d827602d436e86e10c161dbc3b0818d10f649f41f683e9093e)) (q (ReplayFast.packedGroup 6 0x8f22d8c3ed029a166c6f943938236043c6a943818c2e46521bfc45b1df10dde1fa8b8a86eb1ccca3c426784ce39d4737426784ce3abc1318e6084cf099c1388e5c86e30fd458e436982f216646f54367835e06046314363a9564ccc0f6435f86be0d8c1bf8d4b06ed0d8e1c0835f86ce0d7c751839306e20dd472d91891d510d7e1af836306ba0d8475f8e5f231238821b3ceab1d421fec1b383691c3e462475943939d423a8c1b98e1c86fb46249f9875286ef0df47558e5f06ee38821bec3931cba0df470f439386e20dcc70b437fa14a0e4c1bf83751cb90e4e75983711ccd0e062d883811ffe003c1c945b1809a41b430d82428aff0f5485b434f869e457a2aec55d15c10c3e947818f03da0c3c3d887928afb1ccc03c87748af707f404481aa8ae706149e6457183e6060ca1c916c8acb1d4c86f83a107461a4c7f1842710bd15765248af515222c54575841910f605f40a4844713f21d7c8578b1b02aa2c4c48189010aa7303c8a68ae48a6f07f4048942d0526194414d453389821bba292c51d0a3e1b5407293950ed1146e1a994250df2445228ac14f0f7242b2119c00b046642f2287c0f90269142e0be8dea8a0b03a454744cba232120225cd1351b6911e623c841d082229aa23cca5d082a2d0a239d46b155e10c455d440d82de36941cf43c58b56443a1cdd1ad166a1d621c9c39119c50e3e320803709350e1605680fe86f318f413f8fa086ab289c33685910b2a28aa1a7c7610e7e34149d4867304b2005c0c8878a833b0d0c0ce434b8ec21d8c1c743478f7e1584a47415387a20d0c0a942258016469a0c6c0e91c31062e0a683e91cf9054e22282491f7104f60dd9025242504ee12883ca816b00348cb407980f2089405a871f0b8a1d8409d8a75027a054c0c6873f11ca239c68293a90ce62cc432c864d031641b4239418b878e433c2bc818b1faa05ac50584ca816b01e41128a83031a1cfc0a9813d13ca02d42e28347078e15e40c592c102de0c0453e434780f21d8405a813d13ca089454185c520da0c0453e859f25850c061f681510e0a3932112c18d00f22394473813b166629d20dac393215106360a98079027a279453680b50ec20d4c53283d3068606d40c68e230e66239447385fd069506d605a8079027a1d841a98a6d14ca0d0c0da859f00f229b43b0835314ca02d41a1813d13ca2a0c0da872b02f617147ea8147093e1ed43ff8445165906d64f28a6507a606360b78b0314f9055e9338a3882a701e43ae80b514da04f44f2842f0ede1d8409d8a7508b60d4c532845d147206f41a183d322721f343e790b9100610341d683171ee904f603c88e511ce29b409d8a75016a1d843b185d7119628e409e845b06a629949338a83181e16bc55a91fd149104f609d807914ea239c47281530bae232c51c80b502ae04f42464157950629b49338a6482a71d847118c0f1da61ac209ec079027629d40fe85c50bae232c47288e714da02d43b0873f27ea0d5481493f915060c8438f8a7d0e0a263451c8fd30896383a03cc5d700f2054c46580b502762e5420c842900f2054c0c1813d0ec21d8c3ae85cf0bfa2c941a98b7906863dec0c6842f0eda06d40ab88171e22200c1cd83ad0b5e0f545de418d816a04ec5ca813d02a62c945bc83430ec20d4c20c84291c462ef41ea8f7082a7054c09d80b5027a01e40c682251776171464289bf0b522e5420c81b924261f343e08c571f822eba112c7610ec61d742e293a912320d4c1808b87174a256c4ab8c0f0b5e2ad4630418d8b8a2b0c48c8ad082a701e409e80b502761d840a98ac3031a116c1a98abd0eba10bc22d8ab12156205c401834311ee23d48608ad307aa0eb47ba81e986163d520c6c0b502a62af447b88f500f204f43b185c51c462b4c0c68ab10b6a0894566418d9c462b4c2cb8abd037610643b085c50e7e061c1e3906d06420f14566415380f204f405a81532752063471185d30eba07a43df87c11fda218c1a787790b0e14741a386830ba61de42c3851d0c161d8c3ae8385029224c41bc8b9a870b174c3bc85870a3a182c3b1892916f60de693f92ae869f15842cb920305ab2e9c2238b8a83d3388c3b0875d0b8a07a420c8b7308a217143ae87611c4607a420c8b73174e24c449981b90ec645c43e6868521d22e84112c5a305aa4aba0c6c7610ba61d742e2842f08b60634112834f125224ac860434f8eba05244998931218108960dc81e908322e9c5b9859707aa05f439591710f9e216440183b106d244b490341e9837230f4886814706422f745d08c59170506360dc87bf1fda25748b880e501de4d420a9c1b90bc217c403c813d016a04ec3b085d30eba17145ca8939127a10640a9842f21822ef42cb83c517720c840a38c3d288642bc3df85651fda214c4ae850b01ca14845da415382761d7405a8b9502922de409e8cee80f304f405a813b031a01e40a985e103d22e54561841910f650441bc8b7883d3054c03c818d027a02d411293a903d1089611285e1069e10642259410869f388c3b185c5126624c45d3911d17421de4957857705ab4dbc37542258b3217840a6842f08b607a4562888f07a649aa0f4cabd03ab21ec558415380f202d40c6814d027a07a40a98ba515a221d49d48b8682a701e405a818d029a04f43ae93a9069e080c1128419157a2dcc4dd81b902f2) (q (ReplayFast.packedGroup 6 0x2b322e5c45d090d0b7e5e38ba10052488c5c189c7037617843f181dd083602f40e687bf10262f7c3af8449289900a616f8a290c121dac3fd8d77159a2e0c0ee841b0376178436591c10f9a1f3c3e0909f039a02dc5ee83e1187e0a8403781390266172c014942f1e751fee3688b6901ae109c17c853305851dae3048a291aee1dac5ee8179232649f45af47f9a4da2a8216fc2df0fcf488c5ef45818b022d7a3f1c6d1209116065c1887b14510b7e3af8a2917064c6c224872f16be16040fb8c1103ba0b7c150944d1cf642e419788af16261da434f93c28b0316045c147e180f2476a363c6c71ef91ee604b86a28f6710745af46f396d2402c73c46df866a4aca365c451170518265ef877d17b9171e0bc843f240516065148a7d129e253456692050f9e200c43e8b130a471a7c2d5839a89bb427482644bb8a562f3a1aec0bd038d0b065ee878317710a668b1857c84e71a7c1cd41eb9f5648dc24f41318b4e44fa044c1f522b61822041c93111ca105449c407d83ce2d3200cc0f90e160064044807d0582020c25d852306ba04c495681eb0dca0a720f5c0f902661c2c9df85211846137406982730da504c610e81eb02620a6434f924c86bb03e438582c101060d74291c21924964ab4099435d810603e403e81f70e16171c1ae821b255a0a7434f87f90f710d7614a82930d3e4ab448b89130f062452041c0f9058201f40fb808900321c2c04184bb0a461b9421287e706ba2b8443787e326323bb225dc16b0c2a011c099435d843212ec6dc4131825a0bb2041c019011201f40fb82c1010603e41ae85c70262148c37086e50f661f9c12c865f001636e40f3858107de28222c0cf85189e3bd2291c0f919850d7636f939882630064044807d03ee0b0404180f9031e1c2c2e384b30a46147c37086e50baa07bc1ae87e70262160459386f30d950d7612c83b7001605ac6dc835d08fe3bb225dd2df00861f82041c07d058207dc07c8cc301f21b7c3728aff0fce096432f84bb0266347404147e787061afc0218db886cb010c9f242c180fa006437782c10dd60d9407c81330f5e1b6c5fc87e703b91ebe024943286cb04b49f98d3085831bbc03e81f70112006407c870b058204b430a92ad27e635e417e821f06ca231459483e51dd90b0603e81f70032171c3d78219043a1fe416082f5122224243c08b288f5f03e409986ef0d2e1c2c3d7828d0fc248423fcc0f90ff11ebe07c87af0ff31b842918ee5097642f23f3c2af05821ae47fa85208f5f1bbc34f807d03ee171c0024365825a4ab46bc82fd120d07ae10f821906c9079e52f8415168904c63a9800480fb03e43f380f9003201f42c4851f0baa063c1b686e10f5e07aa03ec0f90e1601f41b686e10032079c2ea851f0b0e07b463a87ae8113006407c870b03e2060c1b681e703da175428f808900fa123c2ea851f0b0e1b8463a8462811302240d6813123c231a23f3c137007e04d21d4caff07522c6a3f1c7e307ca0f3c4f747e395ce0f4c4f847e181f204cc0698c87229249523eec78116d5135e94b84d70f3d006600c84288faf1f5c6fa83151e0d1f5e17f83031bcd1ee65a794a116962d223d9cae315b21e0456e47b18f021e0c4b3458191f624143c088fc803303e438581f7026e04d401f807d06da1b8400c436d81f2148429185d527dd01f607c80272292317494b40198daa03e40fb8135026e00fc979810706da024400c89291262247440a896a8033086c00c835111ae01f42c092c511bd0db607c81f7026a04dc01f816b25e60d4447288cd12522474498814d06d91ebe24784628f4b1e943d782c5058e371a3d7d3091ed51e9677f8eeb0596360a3d0c1fd23b904be51282e7025d1e7e005801501c11e76096848e857334b415c8d248f37378c77183031db11e3e7a583111bdd1e2e6ac8cf9032e367a15ec03105791c2e24b870a8f130c2c78147879cbe3a04158c2b11d25147624a84970a3a182a169c1dd0583311c16982c105660b3476f42c19dd20b0476a42d3988e496c1698c92856f0adc0ee4785868652e23bcc4c50a391db62ba905c898b2aac35c851e8097012c26242ab8dd62aac15581348ed72ab4550887b156d1d6e0bc8ea7108e121c7f6893e8eaf166c9b947498e923bd479d82b11eb11d263a48f29058a3b5a3a4c2b905663b82392c6eb0cd21bba390cecb1d9a0acc768471d8e3a3c0c1588f088e3b0b1415c8f008e17125428f860a8e0306e40bc945729251bf600f889086e717cc93843619e6e0d846e382b51e990d8616582b31b390d761b0835d1c690d867fc835d86ba0dcc1b08f5686bb38dc1ae8e32858704cc57d86ea856f0b0c15b86fd056a36aa37ec2b71e920b2c6cc42b7859a0b3c15b8d8e8df3007400780e08d973ffc1e446b186123c0a352c70903b91a6e0a688748d1f0f041db86fd069118d61a09454810b46d488380850c691a060aa85e511b643a233dd47325e6182c7ed403380663a22336c5850cd719ac5308e63058e35c2335ce5926f63592333c0f90a41029601f8d3b01491976152942f016302c40f34659a40a06e490c46478086220c92887528b97172c6748f3c8c87113c6b6463f8b5e1bfc8544639803a003c06c462fa6923f2c3414615834e01040b54613830e5152303c1bd26ae47022e5cf5b1f1e077416782b71b66161479e45b98086) (ReplayFast.packedGroup 6 0xf2a480c079202123ee1eb83cf15b917462e891a91dca173c80987928ba3117c0c18673266609640f7806b0ba22dd246dc3ad05fe101246cc46b083a01f246bc415174923460a7859507b243dc84f882521c5232e4dd94b3136d225620a89ba85132e94a598b86845708ac144483d8bde3072403c415142d16fe20e8b628acb134c07792010ad646921b9cbf706e61f32242cabd29662ac2108cbdd14520214242857b0aca16fc40388950c0a0fcc0478ba1159a2f3c64d821101de01bc5af8e57066a0cc4589889103b9202636786970ddd201e219843f156d15965ee8a290af615940478c01138e2e8419c83f3037610cc24088230f82315c8b38bc68f530f949b946098f52315a2dfc77f17bd15ee0428bb88acb0214242c2c117b1023e20a8ba080db07c4632857523ba02440c39055011e05747ed8cd5004e0edc07a806c863306ec20a81cc85b70c6416d4085810a29f215dc69f045a51020b8d327026d02165d08485010a07cc15d85650b7e15ec81a8dd700822e0c24781710d3a0e643a9457b8b7e121404282bb0c11058e0b1857a8b7f121404281f31c822f622b8c2a10666362a2b2c485010a0aec2ff845928e615943048b970ae115960f984590b7e41645ec42bb919611742eb87770dc2182c4a6943a810b2e84242946f112a15945e385e7010a271c15d8807159a2f7c5ec85f7089e14b441e8bcf10122e0c416817d12a21f546f586d50ab616f41fbc4d123e10aee04289c7112a15945e385e7090a253c4a68bd9057616bc59993ff113e2e0c782855d11a22d7a15dc52d159a0fdc9d68603096221849d48fed1059021624281fd010a201c5668bd90c1221345c1814905762d7a042c48503fa2fcc4a68cd30109234628d92c4918b07f46084485890a29f245fc4b50dc522ee36786950ddd22e60059494912f106439e4485890a225c453c1fb2379225e2b28bc70bce121444a8a2917422b340bc88972986271c4538bcf0c0a2f7c2278da3029a2a545af48a782f2134c94d852926d61d7440386d523b5225e0bc85e717ba53044e38897179e18145ef88071402113c39487cd0f9e1f546d187c1213e22dc0a3814d18ae207c62a876916be103c0ee8b130daa2c44376489797ba05e4075811f193e386403784af23f22c4a244c427091122560dc81bb156d20d63028d67179d1606397910a890b29f45d08bd9090a20d48278580906b159454a448594fa2e8441a8bd90b022f6441a8565178e179c5ee8a29170605ec1f08485138e14b47e48d8120362c4c0ee806f11231a8457b44858c1221dc83d886110c63fb43e0882d101611740fb848503b921de4a6894f0a4e334c5e748759fde48dc43e487380de091c645483586aa15945e38bd9106a182442fc0791a3120d630481bb08b64ea462884b103ba106c317448983ee1222405c1bb27151fe63df881329351dae3e1909f02e51ba60de875f089e14922b2d16709c615945ec46c787be442a2dcc2a10c0d0d2e1a593868acb00a453e415982b232ba06ac821068609249dd4029805203544054029974203542b2802885471b445b480d703e20a8ca24916a8acb1b1c5c193a30582253c9ff8bb908622534589889f07ae43941248b5f10420d0c9dd44cd801a0ab225dc6d101ae1bcc17c809124ea2bec09942a3827204d42608afb0dd103560148ba101aa2f1a11ec81f2046484a06ac83501aa060c0f99099129a161c9d0860b28750356151883501aa2b3411e845b19de445c36a84cd138d08f656681bb105a1f343e0823d138e2e0c5ee817d01d24bb49cd84ba847b17840fe8c11091e07742078c3d039a051c05b87a10af604d4a178e9b0e121b3412040d5906a01e468c8835159a1fe403c81bb0bc220b43e687c1187a07340a380b701aa271c40f81dd0da215942bb858b18ee06c42dc8483047a1dda2dcc48705fa1dc49f986e68acb1dcc11ec6d5099903563d081fd0aca035c06a858503ba10b411e87868acb04d409c853303ba50bc2dc87088a671b442998b68854720d42b28ae50e1e16bc5f9894d0545159641a943d0e664ffc7698ae50b5e180403c857d0e46476c8f5845b0dee1b542ae8565138e217c477876b23fa2ab242fcb7d23fa2d5a2b2c6f50fc610b215dd1c10f9a42e43e08447037617842478c11081e07743038c3d039a102440f82bb056a051c1a089c71cb21e841cb8564906b20d4304403383ba19741508032906b20d40f981830bc240d46eb884d028e01044038b8302e2217c4e38c1103ba197405280bd0542358a42fc1bb0dea304420781dd0396489c16f4171900e051c2f08b5f02e22c8494787bf085e215e40990aa906b18248278834909b44ac34f85af121a3e3241ac469100e2e0c566814923822d7c3e68c5121720b7c0ee482d97064704566481f83764d2a1bdc207091d00a6014837b178d204622f834b2021203e1038c1086f70dec405d04f05811b1e20a8bb886f7202439f845b19de25343ba86e10dba17142e987610c162cc4363837a9013413c30448078ebe2f7a3fcc41916bd1dae03c87f880532e845e3802905822e0c9d18a2910f62d7c4a787e303ba11143b590b910462ee43fdc3d9293d1dae16f875d129a476c36e86d920e20f12365c2c305ed0b7e222944c80532e845e382df0b0200a43048a29138e17849cd8bcf0a56360443881dd11a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec20a91370f7e204c20586ab1116102437887c3109622ac2f285950a7e19142fa87071672223439687f50ed24b4c33281770add0226144808917cd295e2f991e8837f06fc00c49e193c20e7a526c1b903762aea46dc5ad25ad1496044828908db11ac6254289908a0a221a3c4d10a490a2652688db051211b452e8781088616fc52b834716c5295e52b8b6288db2114827846c95171d9c5cf446d949a022446d828915422a2c235820b08d6119c2364a8b8512236c5268aa11d9e2974545878103722e1c58a872f07ae442a550ca5d0bca1e042358b871f5a409c7f68147104225048728b1495171a7c5454a95882a2ea2547c09122812a3684e9344928325042d7947f0416418a545c09115ed298639a8731042929763c08ad094b728c40c2c14f0309295e5788b868f73161c3dc48fb91f62ba41f18b3c91b70a24a2d88da94a707d48be48db851202245298a570f0216445b58ba921b210cc46d86ff018a2e3252bc5e514ae2f945d28b63086e05547468b870e6e0ce451383e323ca2c5252bd4cb1395294e5268781149a0a242d780890bca11045298ba50ebe295c0ee904f08d62e1c231890d05762c5412b83d725cd295e0dd881f244e32ba529c28912b6255ca4689ca949b413c5264a4f816e4642526c2890b5e02242358ba9171a10c4231890d149a2c6c12b83d704923c5a526c69f20ea1ee2523d1911851290e5e68781179128f65c48249162d0a26422828894571a747e64a27882a44d459042898112289c3c08089144e235c1448a2d174a1cdc0a78595037640e437f9006944f289c8278b8c944f0e9c51382898f020a22513cba9296628c250cc0f9277d28365c68a0b8f022e1a4fec781145927ee1ec83d713f527de12489f3996e18fe8178f06868f18fc1a349ed802a0972238c90f079106ce20a841d168d06169378471037217940e587c3213e16544478475221101fe0c2807f0365066e0cd811729252786880839c921f1634809940e920f1cbc2fa920502fa040a288c595121d11e64f583ef152111de732865e8113144423b948b120e488c044847900f214e44f08ad3037227b4886873f0f7e1dd47f6842f13e527860448079202227824f9ccb521f60d1a4f6caf124462e2a4f0d223120e2e9c4b388db1715241e911808916cd236e1a181bb079e10744f0464f96421efc3ff881311b5144604492230bca1444505864f16ce055420e8ad3027a2e9a327c08900f240442888a0b0112488c5b3841d067227dc4368b8b12ce0f3c4f64511811201e4911846b0a22193c5698b6703721074886889d0f7e3fb4483464f81122402288c089244614445698b6715e22e2a288d4cb08ed0a8e0ee82a113e5022623b82a30a2202242d4922308e6193c7e0860515a603a40dc89fd27921f343e08c57179527f65ce8d671731144632784770546488c2f28473174e06ec2198be10b2221b430188611fda204c9098ad308be4d1c808436389a6149c288406d830e1cfc63a845f123607c40f6836301f2182c036464fa446193c5058ba703762b4c4fe87bf1fda4f245fb80e51f462f4a4fed22308ee0a8c5d381bb13f9282e91189ce93fb11cc0c385e50396051c4a4490797ee2f4a327c4770546488ca5681f1139d0a8e911847324462e2c23b82a30b52488c3278907139e2b4c7e092951795241ea2d84768c9f0a8ca45847688e710545d342a393ee11cc91182a308d6305c5c58ad312c206e47d6817d08763fb4586886110da273c4fe8bcb0da22da4377864f120d27f64b0846b182e164434189f599a62f4a239d2230546077420f847308d610ac23089f11ebd27be29680bf17d90a8e911847713de27dc4b38591030617945c58ba7082a0a8c4e7833910da180c4f6886307ae1f0458c9081028e4742436c52b0a5a27d45e942a3a4462e9c20a81bb12ca25842c884770a5e07c41518bcb12a62f4c341886110c621b4a0687c1105243c4872814723ba2c624fbd22317c127be9118be103ba107c23b8183244611ac5d3842b03760a844f981f1139e27bc05e8bed0a5a27d69cd8bca93e7197474049f1866207724f7c9cf17a62e9c05e852b03762fb24efc6170d2e51024ecc06f048e0a4a4b3c43308722dc232ac2b5039911de9118a2f244619544b38477079b0f3480849d583f252b24b3d22313aa28ba32acad329522e9a23bd223145e19549118477085e49bc569447788d608244b3847692ff10fc6b64655a44628bc911865508be25fa32ad22308d6275439f818f164a4044a569377182e1b742eb9095041e07bc09586950dde195426449d5a44625fe4bf89b587b22e2a4bfd2231716528c5d3496788fe11d474a44779d2211dc756495d841e52b2424c5e5215a2124773494785520034120493f80ba0e1248dc73f08be2c0248cc42b1eb1245e6fb90911e55245604590bc80eb34d47c38f811f0601d46ff40b19f762bec058491381da0caa349c6931d55244617a923f05f10b4e17a82d292132fcc47a889e8fef1b943fb9184920f11841a5469388fe3a4a0b6c16d141d076e19a81da8d131d4c3448693206642548ce43a38e66063c22f9377164a0a64370860a85130a24516416d87ae27da011c21f0022008c10c816d0745241687b90ef21c9121624289ea868f06e41a34899a6220a421a3d10d068e2262481c415157917460c185fd0ba2) (ReplayFast.packedGroup 6 0x2e0a06ac43b205502c682783e5011e03541af83bd0162110421b843d08cd10de0dc81b3088610dc5f24441811e03541f2835f077a11048f284678f0206e447d8b150b022e1a220c3e503720d7c04780d5016206cc220844388861f74506843b0dbe2c6a221d25917122d9436f8b168883023c06a835f23ca0ef221ec7810d3e4f3c8d6895b166910de2c585e11bbe051c8138a0c8807168438993f087cb023c06a80b115a21e040478ad4877b02c41de8403086e10f43c0843d036628c42cc87dd029a0f949b48c3c887b2f9451684430b7e49a43e7909f12962d8c0a694110332110473b44038162100a21bc5a1295d0ef62358209086e100c1de846b0b7e23ec2148eaa886f100c21b83bd8f021f7450683bd146110de2df9259145a2d8ca0892cf1ced100e21e8ad086bf0354a31816d81aa05b411fc717086d05b606a8717011e02c42d0816d047e1e0450691ad146210ec0be8fad13f616643e78fed158a427c4308147033e525c0378bcd0d061a748218bd4847f02c421e416d811e11ac10480d50e2e100c05885a10a622b440dc925908ce28348d6902f02da39cc51e872f22162c520b6c23f02d902c62d08bf32042149405893b7018a453489540b191b211ac21494af0afa10bc3f086e1041219f42f080b103720d7c5708a090aae2d6a058c9eb154e2a4455e8479016119f6235842911b20824a57842f15a206e41af8a0715ba2d642abc3ef211114962359021095701e4a4141db91f62cf456e81db16b105960b284aa89631074a08443d8f022b5221bd0df086d0356047808908d610f45ec85e100524e8c06a87e0887b023c044904f08d62f642f0802917424e8c4a7882d129a3fb444f8861145221dc8b743d784720bda06acacd01aa12c21abd071235903560dc8362811f035452980d506ae023a058c3350aad023e04480b101aa023c4e38a29174206ec19c8433286a2f1c2f380bf09960f641f78b83166e2c4a1abc5e92309088e4718fae81ab03543c080890162035444685a10eca11ac46b835707ae10a44e58a0d295e2d8c1118b1487af0d5ca318a0a86af235c3b2846b074e0d5c23183d708522e945b1851b1a5d0f5e1eb835791ae0e9c21e89cb0a4a1c5c51683d9174a46b40dd8b15067a120441187c10aa20d5a292c9051459129636b891287af060c21b43a3879e10c434c8a27104216cc42b40d5816211ac25285a101aa2a541d183d70a4a19f42148a0d13a21f74a578223163519f69878a0c8a4b0f5c0c184a501aa2a5423583a7086e2ea45b5842906860f3c28d8f70886f1c5c21b43d78746178425280d5152a168405883d713a2283451894af28c62ea45b58b1b07c706ec0c543d78746129406a80b113a228c45d4887b16d6149438b91ad179a3a1c58d43a3894a2f9406ac5a10a6202c42ff87330cfa1bc40c1858d0de612bc46c807901aa0e8c9ff91db0afa1b54370842f136e2cfc5758b8106720f8c29580ed0f32120206ac7330de2060c379807911b211ac21485a10a6217fc2c684af0bc20e9c9ff91db0afa3c1436a86e1085e03541eb81bb0fce0d0c1e783390d32289c2658821028e02fc3ff83ad202e1c1a3f3cae116b609240768e7103c637a21ebcaf5173e439429580ed0f31035646c89bb134626c41eb80d521c91bc6235895d204201e48ed86e10c161bc233ed0210cf91bce2d0871702ce4c3454b44a581121f9a21bc167152e3f8c2608752882f03b487640b1940602c40448417111a1d942ff843713fa060c0f89055094a1fd450644a583e2236423584290eca0e9c21e84631d6910de44684a513f9105e04480b1082e1e0446b44178f0222342d0846b117a10a44828ba516c606ec3af8437029a0f94a578b15066a120451388211cee204c379841703b9252e1f283ef15b924163b28a0d174a2d8c1ec9046917b2234a3188bc896b48ec92984b50429006626f8018917b223438b8765141a46b458a887d21e64392446c76508d6209e9d18bd88163280c91180b1011211ac73b888d152a2f94485896b179a2ea445e8a310b32209c3ee8bff10f63f3c2938a0d02ea2f5439b8cd8904f28c42d094630e2e28348d68827163522f60c181f123dd209e2cc90e5120a209c0a3886921161a0c2e1908f17a922369d18bda8feb4edc5cb88a48e5b3a0417f8e928e0f2dec1248b068de3168488787130e0d19f65f985a1221e1c4c33e4557829a289a252c18303e2059c831423f87b20fbc5744177894a155a058c08909c6252c058817708d62a542928429047e1f745d486f11462060c0f884bb05451bc61f28e1b088301bc22045258e2e154211fc94b17c902c623583a317e61494456902100f210a446c91db0de21c1c0c18fb303e212ec11f80b105633a0472f82b103b91c1e03c91db0b42443c3869067123a24c4466887b12511bc64a59021115a2fcc33ec07923b61684887870d12ae419a292c94b09c60a22220c69d26710a260148bd882ef00a45ed40898a4a11042d48fc10512522c0bb85390112273c5698bcb03720ce4074867d017e32d45e987d10f560474332cfc3096601bc633456fa89a489c405444182ee0a242b78ad282ef1494332808928b60a2422085e5139e2e9c0bb8a2f02aa0f9419c8a268d571b440ee4665980214920bbc289174e28bc4af896302ed15be0c28a2e82ef52cc45e84370ebe)) (q (ReplayFast.packedGroup 6 0x28c419c8cb501d216a43e88fc10f562f3405f90e7023a19945ea438781d60e1c288833912062af40dd864f0b523f0423e8609158d193e083846b040a46f2288c33928b611ac327840f082a3b3c04188d9100e24cc2888b7308be33bc40886d90ccf1b3c11c8bf88a2314443dd87ab0b4a1072327c64f079a02245b98a1108660fcc577464f8bca02241ed88d1142e10cc0dd84cb017e193a20ec6051f822e7c20e8b9a8c9f459c50f447d8c0a3f045658ac7083b03b4873438795aa0e1ca2d8a30870f022407583f3175244cc21d806f00e212648a98b1a81d7455c047821101d6522c4e340eba2ae023c10885a9070e06e47e08bdf178e181405f8bcf1ace03ac294847d1a990e1e8ab808f070e08421b5d15706d61464044808f0422522c4e3877f22ae023c1b58519042216a420e8fc117be20d45e344f1a91627421b5c36b01120f9c20e835b22ae023c235871f085213c43828f8a89e3455c1c3d45b15990dae04483e7083a455c04782110b2617940aa8705070e49841a0822106b605bc38f836a880f13c420345fb8a5226b22e8c1b9193d079e2ef948081a303440f341b58e6e06d221dc5e50875172629488f28b030e2c8414379805e0de21c7c4ef071d155e2f28ee68a7f00c472245258c7a3aea28cd3070111136e0428a7082cb168c0b244d18b921462258c7830111023e3a1808e89571b7436c86e10c1618ca23cc6e10cce174c1b681f7113911ce2238d0688cf188ca294443815a479a220c59528f510f62cd88508877165429f44038e8620da1f2c74106790c8637b832087af405c1cc855086c7074414a433d8b0e1cec8cd42139562084c5bd42fd8efe0222058d11118250226044808f01622f72160c17d21463eb211ac73926cd06ce602908083630bf417986c9055906b607480f581da2b22058d157011e2f84047808908d60b041f2808f08d64fac0dd841501ea02c40c185a3035a023c0d881b310da0ce411a8bcb18ae1f143d58a50846b06c480b41b3811e273a0d8c08f0362178407a814702ce2d9c0d98b8a836311ac04780f5016206c49f541db874651c2058c08f174e02c407a81db02ce023c0d680b108e62b4c5c589cf252a405c5e541db88d6023c0d6820b27d611cc214807908d64fac11a936727fa3a8a058c08f08e611ac0d6820b01ea168c29890cb0852100c39f8b7500f22b4c3b989cf28ba02c20d6c3d7011e2e9c07a81db03e2060c8d7846b011e06b407a81db03e211cc2d1912f0852420c751823596ce0d0c5c541db81ea168c1f2833d08062fcc0478473149a11ac0d684610bc203d45c589611f4e409c1a58fed028e20848728b190122076ca3f82352699076e23584291a862d9a0d6c08f0112076c07a818706c607c40d6843b17e61cfc22f93771fb510ee07a836303e2061c82a808f08d624d43d888a486c7023c56980f5030e0d8c0b3894886c7023c07a8403149a178403c846b113a25845e9836311262f2a201c08f27d10f960478ba687af022404781da879f13442de43bd8bf61d049cb43a389b6405c250815f18290cf60478ad2842f12bc36a851683b711ac16040f581ea023c236415983760564a4f40f5811e28bc0ed85990112023c10880f517e60f3c526846b041217845698961067a085c0bc87cd0f9e3fb41d187c1213e208443081cd016e0ef424083ef16320f945e986e1113a325c37643bd88fe4d8a19ecba720ee2b4a07ac3bd0e7e0224047821108d6117c0c79377182e2044a568b2520222e9c10785d700f210cc0f780f501e204a457d816907ae0cf471c842b25690ef6047896708060e8c2018bf308d6082404781db12ce17845698961145e2e2c1de81b902f249a42cc87cf1fda427c410819f0ff601bc0ee813901ae2f2c1b189f4886f14b46c0440383b6100c0478967086e11cc4e78a2f077a21b4240905320f510de0478339139d100e04781db12ce0f3c20185e1011e2e9c5178b8b077a06ec2cc817b0902132c41280b7213e067c03783bd026604e40f18f5a88070cd4044808f04222fcc0ed85e112c22e9c5178b190b320f5c1a5840301f2078c5e983e510c61f0418c8095271d100e0ed808f145e16642f080890422100c1f28bd3249e174c891440390c61f0418c809522090f9634192cf17950f5e19a89f110122c621e7c08f08e50ef64da8a2e8747076c0478ad3145e273c4368368867b1b3c1eb41db811e2f820d9c343079e10cc20a864f074506c6480873f030e117c2d181670362025c2e841998942140a0b6c73308061c5c386816c811f2114047416d8e6601e491a408fa09e023a058c0e91bb9023e058808f011205b40d98199083a1ecc48f891d0fba1ccc3f083bd078906660d985e107ca06e40cc846b03b61e043ee8a0d13a210ec81392b3028e0cf44a08b1a83b711ac25541b387ca06e40cc85bf0366496450689cb16c60ce495941b3a7fe1f842be88fb0dc210bc0ed81b306720d7e0748e56836726cc36f899e83330d7c1f281990bc21e0421b8b8d03661f74518843b282110de2be8437085e247425888cc8333272c0cc8a0d124610da0ccc5bf08763eb43e687cf1fda1f0484f8821145a0f645b18481029a071c08a8198886f16842fe87330fc2443c93b83bc87cb0d7c56885a10f022b5480a88f50e661f8488783bd880620ba1afc7b3159a271c5ec8029252a) (q (ReplayFast.packedGroup 6 0x22a466c40d589620352078c65f0265035606a800901120fcc0ca80eb011e11ac14f84150456092c39f8c1701e2255c219820915a225fc2e38c9b04223fb4037882109020cd458a822d19163ab414e83b7192e1a5c4eb84ab254903c639f8b2508be063c80894ad0dc24ddc2eb820f0c160d2c0f78129047203c4922422b80120a7c17e80d50112166c075822b00f240445b184330f522b4214fc0eb1749035614f808901d61e0c5c3843112ae023c2358c17000a06ec00483f3032a0d3418c820908c22b44762834b01aa1d1434b8ec08633023c23580eb01121e0c14f8b8706762d8c004819529660844298843112ae305c20a83f306e6120487283390632272c2cf86a106d50dce1a6846b011e03ac00480890f060a7c5c3833b16c610c40bd872b12ae305c00283f3104220943ff909f07620ecc61f8341048e0924037909306320b043468697042a12ac375436ba6ca025425a886b28020b021a6c0eb01121e0c14f8b8706762d8c004843102f61cac20a859b07e61bfc1a6874d1136228445187ff0f7a20a41d98c3f21ca091c0378c8b06310d36047846b01d60014044878312ae0a7c5c3833b16c600240ca94b304221c4438c84ab22590cee218800902f602242cd944a863303ac58a42c1845a0a5a14fc08901d61e0c5d242938462277a004c4b10011085e64b869709561dea004c0890efe002407588d681ab2c54a288b8680130a7c004821701d6092c06a829313960cc419a81dd162a08b404892f48527085c39f80eb011211ac1a681b9139610fc5d28293162a024444882a38856077476d913c85270fc472b80e501de2f4492786e11989035614f8009042e03ac04480d5069a10fc4e58b8706620cd439583db02fa3eb40ee8b150f9e08b4048880325160a4a06ac0eb01a90a7e004829f049503561a680d5170d0a7e075829f069a272c15181b900f2085c075846b16c61464198833517b2077458a85a3151e051c21484bb1cee072c3df889d1fda2fdc5e842a3837201e4075808908d62d8c1f3843f1cae03bc44e8bd0853f0d3404480eb067610fc5c3872b05822d8c1a18ba4801303ac46b834d06d60024075846b020e082c10b82a3030e432c04480eb03722f945d2843f17b20ce465a80e90e7e17943e68e5726a61f041f8829f0542315c18c8b1503ba2f2405b822d0da20bda151c0eb05462e1a1b5c08901d60d340dc85bf16c610fc19c80e926bd0d36075800915a10a8e19c80d480a708dc029400981121dfc00441f18c1603e438541859a5a04246fb40098962002410b8185030607c407582af083e11ac21582a3174906161258009055e11ac0c2842b08be0cc420f837308ea3d7a1a2d2fb1b8106160758331083e02241a68185136626e41a283db037605642d984ca830b0614075836b01110d36075834c86e70cc420f82af08d624621b5c3db170d0d3605e89ca868b10e44d94185883e03ac5c38ba5086206ec0ac85b303090a2606f85ed25a10026258800880db08b414a400980120a24125821708be40a41a69473123601b40c180eb011e11ac0ee8c17164a404440886dd0dc2175c11c81ef15f6019430592ab00b50a260048901045703ac5f24009842e060c00481f1011203ac5c383db0d0e436c58a4009842e03ac1258b8706d602241ed80eb011e11ac46b8c17174a272c4ab843903760ce42408821104620943ff87c10d0a21643f28c571792002458a8e911eb64aa40f1923317a1002604480eb17920f6c21c872b02fe0ce40dd895912aa0d6c12490eb075a0d148f182890bca02ec18c80b90f221f7c00487450e0608aa004c5e50e5614f43a6863b00110dae07585bf01120f6c047846b182e2d8c5d289cb12ae10e41a181bb0672120441088230ffe204c41d87c11f560eb4855840518ae15ac1248315062e16dc5e48b150a2e4aa45e8433b87ce0f6c59e424b81d6023c236417f849605fa10bc0eb01121e0c516417f82fe0eca0ecc5e50bce2f1a06ac08907b603520c2c33b097103ae044877f06d6522c0c289bb070e10fc1b584f1037216a407586051f823c9c4e289c303b2134c1b987cd0fa21d743e088412162202c2e081dd083a4a9410b94c8883b230446181d308d6118445d834a870f0dac0c2948b28b626521b5c0eb070e10fc93780eb070e296c302843f030a10740dc836b22ae02245048807144603bc8b38c7f13f20fc43e5441d92f252a44dd438781d60dac8ab8089070e107423d89d513d62a9c55e890307e644dc21d84330f821264411949f0902077419a8b6918fe2a4223dc41d01d63004242441d870e0614075808912f2230c46089bb132a22541f988cb226644dc219806f0f82208ca4f848103ba0cd480888111346325c118829c870f06144e88c0115a90d7e9c986ec84271b4429980d70d9506161c380eb08fa0ce4044843f0bca084c0c281b903a6041c2c9836b08d618140808f2703b21f343e887c10d0a1eac6da81dd06be097c6ed82050b524ec47e08df516aa1d1c116853d1a4637821afc1070c0a3c9c0dc843f03b21f443d587cd0f8211ec2d48fc106be105420e435f837202241af8c5707e22c1a23dc08913f2201c21f83f106bd084e0e9810708d618140808f271bb608142d48fc1042611ec6fa4213887e074c044835f07b6084a1afc1b906bd11f61c380eb030a06e40e9810722ae) (ReplayFast.packedGroup 6 0x12d41848487091e1b849168d0286d7160c17082ff1a4d0a0e1858d4084db09b43328283062b0b0c15b42838076160c1708f2b0996123c09483151bed09b6696866500761bac7b184cb090e123c1368da1022e268a136c58305c242fc91686e1084509ae017917284d32c644d18b150b2e046c2f0877d0c062c6c4308ccb08ba3fb45758c451521098679082831e29039e13682691f090276073826d04d634fa01dc6ef06d600ec130836f020e11ec6c48f231e3e13b415b8883055e11f426084431e3a37a401b838f013a0f9a23dc12d1ce10dbe6988ed1025a0dba1b5c26104e33c2423d8d1e84c309d401d826104e209b41348f851dea220c1b582b70d6a11f21b5c2e1024e13fa138c261020e3d9c7718f5904e23d9444182af06d6123c095812d1bee36847b1809d09da13047b08037071e0f9e80180c686d70f9c23e42638efa2f3201dc03b1e123c541418f210d3a098c01d836b1a3e3c5478482831e4213a42438c811906010c02f86eb098612fc2c68771103913a61fc8f0886d700ec23d8f0880770dac1318275007613a413482b70d6b110c1848dfe89d3368436f8f6711060abc7b184c109da3d84320878d071d00ee1b5827504c600ec13682691f0a160c17082ff1e7500ee36f8f670b060b8479586a9055e010c2478f6309823d8432084e90d8222048008315093637dc01d8d21034e38da1b5c27506d611f606580090dde130435a8503175d0dae13182750dde13042c182af05c211f41348f831e763e1c7c086a90c8213a475586c1041e069c4408e4720020daa23ec6ef0b060b8415787af00860cec7b38f631ec23cac32084e90d521b044409001062a126c6fb803b0146348471b815d182a2fcc2b543f19a5a3d8c6d0811708d909d613a826b08f909d6696826f1eb1098e1318f091da209d478a426384c20fc4771426184c609847ac46a38b5651d482188be854b19d44f682a48cc719cc2e6438580ca0e121bcd0750d4509fe6a88de91c1219fc6f1427d8cc60de213dc27b1df6345c1438ef484f709fc13d827d1a7d09fe7c2827f1a691ad635a8f990e26370a33fc6630c7a19fc951931e84ab095412b801514891ade35b87728e831adc3bb4725921a09721bcc63d04fe45fc1bc471389d63e5a17dc2fb17f91ad67ca84ed09d236f2358c6b11491032e06586b51ece19947b1916709623d842748a788e0f41ac5414703937e273c3bf89d08d6b1ad437746f384123a4a35ac69d0d691bc6a5883fc830b06146d046b58cca48ec33c80cb06761bac44386e10c162924378933d084a1ad2378c6510cb63d947b5874515051b7e7b286cb84e23d6235acf090d6309245324699822237da33ecdd1061238b2266cce3099a244219dc219043a0a42065d0490195064e386901c816702cc19d40cb819619f4a60867d2476032c33286eb110e1b646bb8487091e332c3b881fd084a1a3415b8afb055a005400e81930dde2fcc36c85fd04321a2c09984c30a6a451a346c5190d0f04a427f467da4762924242c337131911fe2198484819748ec33c86650dd619f4083948b0e4a455c8de85a522ce468c34380cb08fe4e0c53946878a3204b409484c7281e13fa33ec67d0672263233eca41066e261233cca7515061e0c540466995062a1c3bf8a748ccb1bac327c2910d6a2262189c29b090e0c4c247427984f209841368efa84f33b4413c8f208c773d1417f8f1e8c7339543a9460993e23a744df45cd8d6a506c15645c79c0a0c2478e45c1843241c491f45bfa0e224422b5c90b12b514661708ff48a2f0ccc236c46d137d142676d85088a233ae41368e7089ff13fc6f782ff1bd113fe18186b08867046c08a8dbe87630ec469e81131a050ff614a867328810fe61fc833508650fe64df833709950e4643c880d04be0d6c1c883fd07f23d5c0cb83ab1a5a0a2c78444f191520f22277ca43175d132e2198afe84a31d8c84a92af04a2118225dcad30efa2b52239c17d08e506962ba85770cf2485a02fc05f0132069424744b994ea2a043c08a8687b70f6c79283091c1512d64d089a50efa267a258d1572345032e6d88f8701963e02242ccfb0232027a087c10f19f6042c68142b785f20ada087c10f022a3542142c28504d63c8223ec2691a6911ee1408f14886710cc58c44759a4e0bfc68f446d939e1e0c4e5443b887634fc1408f8488770a141418d3488671e0c58a441f9a4e0c0c681441d8f1e0c141818e0a882b3d9413e8f5887e309a477a43e7825a3a4a01cc649007a126c9dc803887b70c2c1888de88763046c0878e06870f04a424742c99da23c241648f2286e719a4736436b8076126a065c037059e13bc1c790030195016602c9174869b27a44b8433d81d203bc4c3433b9fee0ab2190c0bd10650c6600485e7175d02a694f850309fe173405442fd8c724db2163c2c71cbd0a8e157842c84ef09dc487429f8c3652f20edc16503b5092e22b85668037006c53086ee8473168c190908a845f035c09a41b387c22a6a0acc147029e4f7c04240eb801608bc48a40d5867a3362047c1fb091502263828be68013035404480eb011e077420f800903ba1e0c2358005174a0cc4151400981aa077420f80890f0600242cd83f3032a03ac0478ba5170e0cc40dd8159086652cc2d982110366132c0a380c3202e2f2209dc7410275056621981588457)))) (q (q (ReplayFast.packedGroup 6 0xd94176427d84760274021824280bb036400082750dca108c04e805d0256039e2888e9280bb000413a802f0dca108c04e80d900ba039c01c402f81b2000401082af007211ac13a86e509c20ba411d84230e8609fc083812704fa11d414882ff1da200bc79042919db23d1c017c63d005e45ea13ecf091dc63d9413e8d2c84ff000401086d101b200e42478291090d0376628848f0ea648b40f1870f262e1fbc31940d98002008423f800100420abc01c846b04ea1b9411d84230e86036413f80dd082a0dcc19f87f106121f6c76885251e41037611d827f08e20f6a06cc00100420ba40ba40218072000413a86ad03ba037424780d9004204ac1538261882a42fc15a8f03061237ba010c00104ea1ab4010865701b200e406e804304823394243848f04320774189805d03c603ec91687ef015e4c5c1ab881b066609846d04313800209d435682a702e9036601c800104ea008432b80dd00860904372879d062611f2010c00104ea1b9414a800104ea0774010925715561c2c10e86e504761ab42118a4901b21b3426e40d98476077458380c308290086010800104ea1b9414a4021800209d435686e501ba08ec1f386cd03ba108c010812d1ff61e1a010c03f1a36008406c43e78da60a5432987530845037600082750dca0a6c06e42719e8e0ad46e040dd800209d435680dd0cae1b9401c83e70692086404e92df0482108c4d1848702c6004c84e81330272078c13840dd800209d4372809d03ba0a5c06e925707222aac09989a281bb09d400086e501ba13ec264447d80020c7e7fd817481bb000413a86ad0da61b9414b809d050e108a01cc001007200142b5831f04322984826403988fa000413a86e50d5a2aac25a80390432195c0218ce5000a15ac2d58a8c807307741768edd0146049c01f80dd0c12138c27d8f091dc600e47b044b5800209d4372809d05360ea21f8c3f11b4111f6000831f08fa11fe171817488fb000418f8657043209d438586ad000a42740ba82a9128e00348f28ce5235a407c61288270972002450e814f08f90c7e00082750dca0a5418f447d8cfa38da21dc5a10e1a1d421edc43b1aa10c7e13a80010dca08ec1d4427584ea00047f483db063d11ee6fb810d1ec511c60858372887736840898dbe8867044c6ee41a185c6195c0d0431f9e123da418f8df686e708ec7848ee30cfe3d92010c02106e64c0a0d0c241001a068201acee307e237dc7b08035044e497c989441d8232042c70344159b4236241848d5087230e4420a8f63086634f220ac117023234b21c8cda1086633ea13cc25f1eca3d6471b83910c1d09d613a827884e3300c243842f04e20fe680f89f9149202146b68a90850b010c32b8219048216ac5308758813b02741428f0887e33d842758f6287cf0a6c2704285813a0a121e0c2b51a4d0a161428d1e84eb09d479282ff1e950ec66ad8dbd0a76371a13ac3050f1109c613a827084c302f444340e7910e123c62983b101ce09821d8cf090d9638ea1a4c47f1a5a368408b8f62854b1bb400082b10a3a1b241528679001224e219dd2d5052d0c5634f86ec854b42d418a429183c622e484342878ca63bca13ccf091e560c5c7b4423b84f23c246e58f64809f04a402740fd854a1ada066cb0b091d032e331823a80eb107448b404f80ca078c843403b88763d947ac82871a5900c620a8ee2800300ec375867300620004698804f1fe64ccc09940018dd600ec0008ff30c9d000601d82910dd600c432793330e1619cc065821b091e121c377812d03fa07dc21283c1077e0edc32885830f5e038c6658519055e033406b80c9002e01ac1b781c3000203f41a486e32646174c34789d7231216fc04291a308460cec140947d00e90cee636833a81fb18a435980fd28c617ba000cc3719760c0c00040fd8f2e3d44917403181fa1bba015c031005636f207ec66500761bac339828d0b9a0adc332803b051a160c3d780c90dd60a442478487084a03f422d845907820efc1db820707623f8c8c491148763108c40d85ad066e32ec238423ba75208ea148c2910ddd0e3e7718d2d0fe63d8215ecd2d1bee3d647b08f650e960af21b9d09d26550a4601d86eb05220a3432742918dd6032c004803b26660a441b98133071d0a4601d86eb266619cc10d83b10db22fcc07185690cbe198c005806b1c7e0a44a198651212a12ac8ce85350b82532410486f3026e0fe21d8c69d000909a61d882691a590e3e08789be86df107c696436b80163552189c0a30625061636186110d89043e087818486773d9c7b18f611e56190429f86a910610c5664b877285c30fc423f846c85930c246f1403b8dde1a8401d42838ee6136485a42698d323d8a003d4bf000d00ee377869d007505d627f90be807700ec377405f8086338a01dc26900760cec06586eb09820a0c2fe86e10db22fcc265864f0086194444184ab069642d425f84c30a6a11742c68a9102ea017c58c8b15161e03bc9768b6926690a0e01d842284d309a4377426d80122bfa135c45b08ba2a4458c8b1515d605f497642698d3a032c004803b04d2347c78486eb1e3e046c13584cb1346123c346831484d73c2479182c904d63b42134c69d04d20c54134826d0cca00ec2c182e109961a1c2474269850609b401d80cb099609a4243428384da199401d80cb00120a0c1b5847f1332) (ReplayFast.packedGroup 6 0xe400280750006317ca6493028073006c0158035007100c600d802b006a197c339806101c60b9c00b8001275200e4211881b00ea0cdc0d080308073197c33a806101c651e201ac02b00360a3c376802b00360a2c147801707fa00d401c846d000a38fc04b805c8073006c015828f05160ff400b848f135209f201ac01b00560a3c14586f0805f185c02b402b805e006c0008017005609a44d180750d5e068413d80e3002a0ab2017c02b002e00043728269005d00ae000802b1ff601d4000802b002e006c01a803904d211b43728ccb053a45d4177836a807309a440d4035803619cc00086ad0056086c372870b06ae492c378402b802e006c000810f005600d4236881b275201d401e80fd05c60a7201ac3150057043c01580010d5a000400b870b08da006c10d80388057043c00b801b0002015440d86e5005607742848035139e1d2c97d8a3f1eb100ae370860b0dca11ac33986ad021e097c10d82af0d9e085457b834b216a4cf429a806900b2500c01a836f27261c7c29c8545057a25a401582e5067d015600086e506f100d601a8f64807b19bc146825d05da00548d0403b8cae0bbc3694039850e1372017c03b1345005e00b802f00720002010c26d1491005e3858001002e00bc270801b043619cc37284250cbe096413d80210846132c99e86cf0d9a1e7a010c0010dca005c00d86730cbe04dc212912b004238fc6658208804300040178017003619cc32f86e504b201ac68e805509c209ec7fd81071fce0ea42358021055e135a017c02f002e006c01e86ec80af18843694045878233ea01ec66f01e100be00b801b0ce603c200bc001005e005c01ccffb00e900be00b801b151204ca010c79b12d200f4010838e802f00043728017012a0a72010c64922f5005e000801b0042005c2fe86e50ce61ab4385825f020e086c32b828b005e12ac1a59095026604dc11685351fea1b4c27184fb09ee25a415e81df083e08240ca8f1b006b38241818f46802f17f43728673043635dc2438ccb0ede510412e8657051600bc0058015002e12ac099822d038614d427e402180021b9400d86730d5a1c2c10d8fe7006a00141ab91ad050e427483a8759265600bc59386f70e1a147c26f8579053a175401092ac806b000401a8ffb01b900d62478487085e07f40fb801b00023f9c37286730d5a1c2c12f810704361af401a82210cae0a2c0178133045a0d5c05b81dd0da6135c44384e3019e13ec02b90d312d20af4042841f007235b40a781c70f861f1442587e91d4e0b7437f8303054237fc7098aba807328bc78d925d05423d1a01ac0cd05d900be145924b026500860b781448037000413a801b0dc20084017803500721b3c36691b08073006c13a86e1005e00d4000802128d23fec5f98045069500d6000831f005f008400d82750dc200bc01a82ed127e000413a80350dca08ec06c8295016500d600d8219000209d45f986570696027401086e10202117491686ad216a1b94a3c803503ba145c7494035800209d400d86e1004208645f986570696027491686930202117457d86d1006a2ebc01c85290a5a2ec204ec00104ea11fc0ee92e904c100be00082750dca0e4404e802f052e02ce01089a2805f000413a802100362fcc37082190cae0d2c0178afb008b48b40a1403584322fcc32b834b0dc204040f2845d095614d435690b50dba425437285fd0da211b421d883c805f000432b82750d5a09fc0ba82e3128d00860008035024e09d401782c9004200041488035003609d45f986e5005e0a1409580e7099500be01082910036000413a86e5048608ec1ba84ca804300d446a8035020e006c00082750d5a090c17682a705da0874372823b08d62fcc36e86e10bfa1ab415786cf0da2089c0108b31212a42d40598045097a22142a587970a920e9401793928487000401a82910cae010c23f8240806b0a4400d82750dc20004372809d006a13847fd8243025209ac01c82b10da22be40048a4884d700d412181290146006c13a80010dca1b84245845d020a019c68e84c88487000418f8035800209d4372809d0522006c5f986dd0dc21ab409981390592039410c8657216a42541a581e31526090412186d1006a132c838868926cd00d621781fd1662292401a933704d5049e093831e85932bec1764291812a09fe00082750dca0a6a113cc81186e0c2465d420d824e24ba0a1c72d1ce101761068eb708663a4a01cc63b1ec500d61fc855c805f050c1a84021806a105200dc27500021b9401c8021005e01742478295279e121c3a9822d1caa006c13f81f70e16298410a839b0dee15e41e48468803700043728487279e123c11381e300362bca113c00108fe0a5202ec02f000200e413a86e500ba089c13fc48f02560a6a113c00104ea008401c802f00ba089c247848703c6206c1c8827d812e081a113c6d10dca0bbc19d405d805e017406c881b01bb02540994035806a0cfc2e387f10fb6089c1648ed081b30f6c20e847a80bb00bc000802104ea1b941778294805f000401086d10d9e00e413a86e501b20394017805d01ba1bd413e89f90522304409c8afb04fd0a460fb8a491cee2a448c181b90f9a1f040e5814d029e2b84837808484fb027413e812b1821037602e800104ea008401790090da2036426886cf00721b9435680dd04fa268c1c8844304ff)) (q (ReplayFast.packedGroup 6 0x40f2095c12b29820832095c003044e08340958a830afa120c8be42278256000c1068605044e297c536822b067a4a22115cc271471089e03c8d1914c90836214812b825646f2060c0c11319070e9748740825704ac10181ff000645440e19157000618148b3840f14da2a0c53d8a7513ca06f422580ef07e6395c63f81df866a2922095d0b10b8a000c30281c303be04aa0f2d0b10b8a000c8ab85a50c0a182c100848300461dd41a585870d2a2d420efc1d30202000c5368a7b131a3c9c0de85290896159470684831f69070e8de81c303f228e20e1c1c303a34544001412381da14a41f08c3f0f6a1eec3ff883b0f5600b493d830b0245016e00186050c16246c8088b251c7e086c3398065070a1e4c3b092ab045a016a0e1c003081e263451c8a8314da309c0fa8a7513ca0fcc85885c50bd2404453e8a650a5e10c430280e70be60ce42408821104a1ffc21e909f005a12bc61f8b2f0d6106de8ab8084834b29e45bd8b5526362e6a0a1c0bd0285068640c87c7103d050e1998d6481572bfc1ee8b7880c30f24147847680a31ffc5964003908a000a027c75f14d9000e02794c1000601444e7404f8006050c004804f22ae2eda027c1430012000c02889bd2916286c0018143001201444de840f18020184560400380065304028804f22ae271a027c539237a000c0a18051040202ac4bc40038286002402887032916455c001840f009e28720a2c16f0e3e0c02027cc01009d050e028866929822632093ca2f15a62f9c5e58b67174e179c39e40558b3605341f68ac480a3455c093946f024e01445418085024e103c5f388a700d50146093946f0286014405f8211081e01540b78145042235ec5044145817e103c0a781c71af61f0c84f884b02e63a9c57087450e8e1a84725405580aa05145184055824e109c0ee8051028605148de8a170ebe07ec02a856e828b049c21381dd22ce041c02880df028602fc108840f029e071c3e1884b1d4e1d1c01a840f00a208440a180bf029e071c3e1884b1d4e1d1c0188745213e05cc09381fb15221a846db4051950e049c0428143024e01442fa810722ce109c4f28a6d01be07743af80c1237a07ec2418a391402113c0de87cd1b9236cc46e86850e8e178a0a1d167179a04ac8b38bc7081e050c50f86431735050e8b38127114e2b1a095d16714f1049e04b8bc1012e049c8b3840f14ea2ebca2d8ac31ace06e45da8c571f861efc0728fed2909049e04b8127177e2e4c3af9167175a103c53981bb18ae1efc3e187c50f92212c3d58a730bea286c08780bf0bce14bc2ab85bd14ae12642728bb31f86331c95d4127812e287404b9167081e2f0453a8319172a2ebc3af81bb18ae1efc3e1909f1096043c53a81bb0a5e053c2ab8a5702e612640738aff0b4a1a847e6410fa2ae000a081c5f702fa1cac08191c0820b002450e40a38146453a079c00304221c1a078ca8300122ef2073ca7b00122ed2071cac301bb002451c40cf842229f2027c66900122b0c0278747229d033612881a48167453c04240698e3e2824666806902aa3932057caa7232600c2055c085081e07ec4e889950c8626ea051c7470061014638f816f00a102764088b251c7e246c4049332812f002438340818ebe102a03ad0ef187d01a68c9806880d72e9c517864315a501a650483d5142101865df8643172501760ca885d07ba2dda011c61f0c621c6c011405994be2a0c1ea8a6480af0ebc5e04055942e113c4f5405194be0c044f2404f943a00c45614045998208aa01ec3d7175d00e62078147027900d60ca80bd1ad20bf470f403182f206e42f2814f20fe42b2016c72b22b100ae1c583c68037044c08c8cf4802f045c6a7400783762e52001c21109b5000600d800300024ccc03280e30dd9000600d80030436000401a80070516005c7f482ed041a001460b92a925a9001e01a801b0006019410d8001000e00ac0168fe905da421c9558005182e1b84592825d0c2e4b640278e811d260c1475e402d8056001c00d800300ca00c401690868063001c0018039000100ae00380350006006c00080311fd20bb40518129000a00ac376864b054900ae032802b03a100c67f4838705d900b64d4920e800f00d400d800300020a3400382ef01464904051806502521bb424781d1000a00aea5686e10209001e01a800705c2001c00d8003051a00d42478487245a1bb437083911035001e00d828d0dda00d401e80050036086c0008657182e0d2c2fe8107000600c4146825f00ca1ab40e894050dc212ac3b79393027220440828535015e02ac2ec804503ba1b4c01584e309ea001c0168271032a3c6c6de82b51e850116116871f0a861534547802c807b000400d800300620a3401a806501ca086c123846b091e121c0fe81f7085e1bb436a86ad0ce60744a02845b077e221c7f380f3007a077494884930932014488890d3010202141aa80551eca3d64022874b184a09e202ac5e503ba09c402286ff184a14f40a28847109e06dc3f587c90caa0cb2022c5e506c20e843a28147149a40dc890403d8cae1b44948849301aa468a003cf651eb21d2c00340358036000c03285ab006900e67f482ec806b52bc392403185c64c92015c0451a59001e6968f65000e3d8200bc4870886123c02782ec800f0fc400340038056005c00d80350cbe0b9c33986770062) (q (ReplayFast.packedGroup 6 0x2394473943b1472032c5328447081e47043e687d121721fb4150833301d20c8c20283ab27b5032e0de91172752263436a93ae8053008c21380cb01fa00a46bb81fd0c5a04dc09a8af502ee2dca09ac427026a2ac41508a9107be0cbc12481959e520954783417787be335a09ac1bb085e07f42f08427081e04dc0bb91c102fa1f3485787c1028e07340d580b7026a50bc38492ff1d3505de1508176826f07f43d08091072a483c09b417795d60cbc73d8ce90b0a1a9c33540298bc2103c0548029137624cc4988b73157a02f40be81b9039a1efc7f691b301bf334c5cf40298152165c2f08029132a207c3e088630c0602be296852b158e4e6c56540298152178420780af085e120c01491c102fa1f3485790b9028e31dc15082df0eba47ac3b981011e4e4ba46ec4029805226da057c1bb0386037c8e084470f9a1f049a4881f138602bc1508f27020237c206fc0df136d032e011842700062e944ab895b28762b440bb89cb03fa445c5c382a101961e84048853707160e641ca91cd217a424c4ef82530956485a065cb1507be0cbc1248f0701963ca20bbc003174a05dc5c391c10f9a1f0485c881f0b660b7a0bbc003174a116c0e180df85420ccc06f40fd8b5a17f457e873f06fe061c68c838b0b9e474448740f587fa1bb2054c45d2861008e21381dd004602a451c89e5150635dc4c688e714721174472834b0c3629b421381c305420ccc07e8f2914ca1d2c1fa873f1e66085c52440a980462794011840f150629b40de82a119a2112c3e687cf2172427c401840b0eba346453283e10e56442c61f802d149201bc12386a1053500a6150833301d221fa011c42703ba00a42138023145e02a46bb89ea8153285c0dd8003145a178420780a90542112c07a845b142247043e687cf0f82200c0e690d7016e27e404a813881eb070c74140a9919e233450b84830696070c150844b1e7a1d1c3a58f530c9a3d3a011c029084e03d401180a9091a116c22e8ad3157a2ac415083e1006a39fa054cbf3084e23ac05b8139026a50bc74d870904320e5c1c4865711060d7a011c02917e603d4207848303ee02a455e817700462b1a0bbc1bb11ea1664317813199a62b2a054c4270052103c07a848303862fcc01181b917e616640988b9b015218bc35e8b9f0dc21baa098c1b90bc233443e687c1269207344a180b70542112c1a58f2d1afa195c638412b9ada028c2258ba681eb000c5f080f51aee2b4207ac42701ea000c5d281bb081e513c66885b30f9a1f3c3e0909f039a02dc246813908b601bc61f8b8681eb000c5d282a112b6255c24181f701ea070c1a58ad1065e112c58a8f3d0d2e467a07ec3e1088a3cf207ac003174a120c0fb81c315a2037e2258f2c8153030c0dc93490f7e1f147f687e924d2460c18682da806b33a41554029884e077401a8a2f006a00a42f38003145a25e450b85970a5a1ff440540358052000c01a89cf17c210dc5d340358052000c207859b006a272c46189bb118206ec317805b99a6271201ac0c3081e016c2968bfb1b02218c49989310f82315c0e381b9028e053c55e808508ba0d2c38c803480b7030c21384e301be000c4ab895b0152016c99e8b8707c235a202dc05b010a1c646ba87471ad1016e0018ba50376016a054c003084e120c5d281c30ae1016e207888b0e8e1d1434a8db68053109c01481dc806b167c0bb4029805225e40148a1f145e00d42f08597142e207c3e088630c0614ac9cd8a22806b000c5164029806a270c07a805b139e109c4dd802908b611744db899505420f844758e7f1d220b3c67492e9285e03f418e4029937606ec46088c3081e0d2c05480290d2a198444540a98bda109c2fe834b0d9a1c6425480a90ab101a62f6934280b7000c4e5403580b601a407a80350bc202f420783d7273600a40a781c70f82218c8b7852b17a500d605e8427081e0f5c014814f038e1f0c4258ea70e8e00d207ac483015e182c01140af8dc212749d0402387ae49fc011834a80d3016c5cd8943128a36042958cd31789016e001805b17c201a40018ba50376103c1eb80850bca053c972813d0f862b4484f94ad236e2e1a034c0030906255c4ad927f0695016e0018bc8806326c44dd85b5136d000e001946f00b5000e8ab805b298204ac018816f00b6021403481d1000601e468c8c270c0a103c05780f504d225dc6b38a2081eb2a940aa81010e3e264c41b80f51ba902be02d812b010a459c0ec8069000600c4613840f158e08ec502897502aa04f450a4069800604ac018805b081e455c03c8d19184e181404294c10e8605bc0988069223a02ba098c1010e861c7c0b7840302620d344f381551ba904c63a1814f028a06cc726405b885200c60f2922b025600240188939026100c6078812b001207945948003081e016c018819504ba08aa018c00922ae084450e86050c1600246b68031085e0fd449c810f8696202457f405b80b6516c071405b82560024087812b0012287411580e3180204ac00481e51652016c0958009172a06ec5bc8243137d09a616a8d6c83cb07941514145832a14e40a241e58006454413081e523790986157842a84bb181400480e7143a359c128d48b137d090e0bd83e10a2908ee0dc8605229e1bfc97287bf18723fb447c8bc28263000c302860b026108ae0958009044f459c5d7420d8e0a) (ReplayFast.packedGroup 6 0x7cc8d780850bba109c0ee800700061d7c0a1814b0342206a0a1c75f006607cc21381dd000e000c0f8877d110e25845c5949b12a61cbc85c94c517a501960308065014b1df407840658066060c0f9845920b6028c0a1901903da17540d5806480c300cc03080a51729018603080330b5e001c0ac81dd084e24f449c8b7908c6523422689bf121a0aec12b8f0b15fd056601982af085607cc0d9406180c200ce3c0803281771df45c540ab8efa2e9a019c17f006629d42f080070006001450e8b7902f602ac34f91ad0dfe1c5c1cb80bb177102ae5bc817b15fe02ac43e88050f7a1a748568a4b0ea500ce207842703ba00cc6218159038629b455e85e1037244e46b6877d111e1f340428ba7028e1f04a4b93491735070e207842703ba00cc0ac8c430ebe1df40e381c3289e2b4a0e3ca390542071a0e1c75f084e07742078029235a526ca27881715622a44401887c82b3310c50b89eb14221d7c2dc4033884e0774003800300661f64207875f029617840dd877d1716526c397881921721f1c457881f039a51dc4e780b717a607dc287414b8006221a019c42703ba07642cc803316e605644dd8875029505665b9842703ba07dc066814b82962bd2019c42703ba07642cc815914ca11241508033131a0ccc43a8a49235a1a7c0e1839709060ff47968ce90dcd00ce21381dd054207dc01981c3072e0cbc524869f01e9056621381dd081e17840dd8029006607940e681cb02b20c820f2c75f0ff100ce0fb82a10065076650b8a1113ca11343af872f05be178440c90b90f8e22bca3b876914461b54405881f143e28644bc41d18efa28ba0e3c1bd2272452c040417fa09e1df40788a2f1506109c2f08ba703ba1d7c22682a12936513c40c8ad30f8e116440f817f03ee273a0e1c2af1cf605dc1cb91ad0d4d026e04d8a6c8383432c6c84061830601820d0c1a12935043e087884c8117022c11941b38d3a4cac3a9839918ed06ae98b8a990f25050e1e183cb071631da032c60b01fe01940a14185805226aa0bfc1c11d0505de1578e7b19d219b2019d1ad0ea6437c2b4865d00661b947348e7a829746b434f839701e90186062912b0e6e0e641c680611fc5050ea399437079502966eb85af030607cc21381dd14da24c44998c19137602940a141358376202c0e581591799043e24180cb818a0e3430940a388b2058c33d40298dfe1c5c5f58084800f488c003800908d6032a003c007244600a2003c0a3000e2fcc49c889e804738f47b6853b1edd001e0039223004503361ee8cd680570cbc7944007800e1cfc015904d177902e629885a1121d001e0018bbb143a028c05c840f01562de453a817b20422ee400381aa817302e40668023021e116c39f87530eb20e346d7410f82ee033608780a3026a46b49e78d330e1e1c545f984ab019904d6051810f017234a4839410f8d3e028a05cc003081e02e40a58023204202140bb87530dfe0e5c087813511e223848a788c8826b008c0bb81350ea505de34f8022819b03348ed414b836602e605c80230d3e46b49e781358e1e1c5425586ec821f1ccc3ac857924da11742eb8e2306c607ba05cc0b9014640845c78a1316da05ec34f91ad0dfe0e5c2ee8a6701770a740a7806f0d7502e60518a1d204246b437f8a75081e06ec4458bb881472ef4015c743005205dc015409d95f60bda01cc59f007100ae0018743005200ac5dd403d848e0b0201cc09524a61a847ec82c080571e0c3a1802914ea178409a81dd172a000c01580e3007a02745bc80a3041626fc01c863681471d0c014840f026a29d40ee802b01c600f404e8b79030e24e449e894919a6051c1ca821301ce510c2938bae813b2e5449c893d074e470423087cf1006435c087403d8e8600a45ca802b01c629d40dd85e10b2e000c2078a1d0412028c6688179019e1f343e787c1213e073405b809d137e079c01e409d8b2e04e4037819f07ea025457f402b8e8600a404e818301722de422f891b0e7e00ac39f81830bfa16b497e8573121e09642e78673235102e604e8743005229d409a8b950376103c0e189bf038e2ee44f78baf273a07744df8a75037627bc5d786d1088a1cac0c185e1126e24e449d893d10c2218c3ff87c10396073405d8147029602dc05c91d115fe0f7c0bf824d110206149cd850301ce128c076852b069638440f18ec6838f165c0e391cf0079071e53a8b950376103c43187c118ae00f20e1d4cb013b1d0c0148a75172a06ec001840f143a02744df820f295a2de40bd83e10356033c1eb8baf18ae3f2c5fd409d8e8600a449c893d026a077423c80e7038602745bc41c38e8600a450e8a75172a06ec2f08597081e11140bd83e10356033c0e8814703862bfc124802d100a21a40e341d1a0fe3c320e1c5970e8600a40e181c78d06405c5d741c38e8604d40ee822d07c205ec0148b95088a1cac43088650ffe427c1d989d9187d06560ca8bba8367000c5dd41aba15a41f4312419580122a020bbc009019504d6014826081fb117c9bb88108197000c33c406982ce01a2014c42703ba008c014896112ca032ca1d8ad2819700a40658b8b15062e9c0018be10bc2008c20791c102fa111c3e690af0f82051c40f90fd139d032e07e80228053008c213802911ca239c536943b1472032c5328135131a04dc15086b114920f7c1978194826b))))) (q (q (q (ReplayFast.packedGroup 6 0x41540df405d8e5e114ca48403da05e095c298810e806b00d407a805d0c02083c07e94ad0476002400380010bc2305c2368253010603c4082859707c205ec5ca81bb049a0844222824f175e473c2968e8710c2406c26587ff00de1a8401e802c849f1b442a88f770e221c642e988d309560a0a126c17b07c200248db85150f6e2ebc119c6d1046508ee91180fd8c0200143008009041e28744df904f0fc613bc5fd80bf10c61a1407e8ea727461c5c8d68d75075222e48ae80711a1d03f630086ff235a2de474383a880bb03d412e8bf301fa093c12684790476180401a85ff00122ebc02e82110a62094c07883e10b3e00e45da84cb205e3c6207ec18f0e7e074407e405d801218041268baf08f22fcc00380010a720744041881104a605ec63f84cb00ba46e42938bb484bb093c01a86010009093e911824e84ab00245dc424d800e0932127c0f5006a093a0e0c69d03820854377425380122de2127c0091272242c2d5869d11761bbc3648a8c849b1b4406b853305860be211ec4a116d108ee0048035143903d600480351652001c30080010137002420d8b94806b00d404d822d00661a8407a41d985761cd4579409b800e172c30081dd04ba07640ee8035000e1784019824f235a1a7c37f8717047a41d40428b73013605ec35d806f28e907660ee80070b9607645184035806a09340e8823b18a210bc22c845d16362e34124824313a2403c74387b5179a1ffc3689049005a2f9a121c007222508ee51888cd119e11741a541d1800e1864333419f8d9e2fe201ac035049a097c217845903a2166411d877d04aa067c0f18c1084772bd45b988751375067e3af819f13462bac39787e3160e2fec43088ab28ee1da41328b0e833f16640cf823b00e221d419b824317023f1c5bd419f936e094c0bd872f07ba201440187bd1162067ca3b85ab0d3a01bc82189c483a3097c22c842f006a093450b89f912f20744508875f066e1cbc60881e30fc6287c2968417144609a49108b1f010909a643088ab0ed2099636a8cc284c310942b486e6806b00d4126425f98a2093212ec0291751093e3be8601049d09565c589cf10ea2c62129c9a310fa26da126c1dd03860934129800708b211745c68b1b17520f74197841b1eb1094e22e8a30849b077412981c308b2001c1268007222608f44dd425383ba07660e1845903b1093e0148ba6849b166411e8b7310ea2bd2121cbfb25ee049211ec601005108ee36b886684671a143e09493149e155a092c52d024908ae22e891b060e38fa110c6910c7104de24b8136842f001c84d41f1800e318a0f7c00721fd00b61f0802c80bb0fbc02e41ed800e0a8a0f2c007217507360038cca838f000c24741c3800e121a0e0c7310875064e39881928367001c1d241ab800e0e7a0d0c00707390616003842c82ff001c2144177800e32e20b8d03106cd057608b899a82b3097c644414b800e2c420a1c00723ad04de0b283a2826b001c4f0412b88b60d3a087c73508cd03360038fea8197001c60d40ab88a61292052c71d0e41028e72a91fa80c3001c11b83a5008e0bca01ac1f7182100ce00389a88053106c0004007800600a4003819480571d7c50081bd0f9a42e48c540078006001c0148be5174a1d7c540842703ba1134a4d88190f8e00ac4e5856f103e2f242f283d7010900ae001800700522f945d2875f084e0774540949b217222bc40c902d054211340158ad1289e48549018a2d0ada028c1888768805707dc001800700522f945d2875f084e0774540949b217222bc01587290e5e2f848278b86805711343af876928ee1b541b68bd08053001c0198035000e00cc0158ad51782109c5d481dd150e1784014823d13a100a600380331782001c0198029084e07745d4896d12d60a840308a3102c607f4051832f16361e8429b8137012205741278171004d028e0fe8e7b02ee50bc2c28ef70d4d01860038033175200ac56a842703ba2a1c2078cd102561f3404287c110160f5c5e64029800e00cc0158a870bc2109c0ee840f150e2ea456a80651462334401487cd0f8204d2015c007006600ac02bcbc1006b0024543402b8066001c20784271752077454385e10056274405e881f0f7e1f143e087eb0f561fa4431803517ce165c30191cf0a562f345ea93b31f8e1b5407282a106660c9c08e82d9048e08841328b1b0d420a5201ac00700662a1c5d4840f0d3a16ac82681850ea6162c518839903e606ba015c0070066109c0ee8ba903ee0a8402b8be7005628c49f38035171a0f8473f402b800e2ea421381dd054207dc0c180a3026e19745c68b1b07be00aa02bc0070066109c0fb8a8703ba2ea44b6896b081e5234a118a31171a00a406691ad163500ce3c08061006617c40038003014a29d45ca8ac300ae11942f0875f0376001411f80cb17722de429785910e5e05f47d2890712a21f34257850d0f2a0d1c07340a5800e109c0ee80a50156052c00185e10efa206c5d3823d15a502ae052842703ba00cc207810f047e310c04285dd0156013c5368a390b722992055cc4301562af44dd865916e502ae3af82a1293620643e3881f132a181c4db40a5884e0774019800703fa01940e08003081e02142ee877d110e2e9c5698a4d089a1d7ca2688190f8e40b40e6933b242901960fe884d08d218b2030c06100ca029405580330306) (ReplayFast.packedGroup 6 0x53c003875b0e8e489484b4163800e0194042803502c6070c37a8994838700d44ca81bb006a18040e6802903ba2b4c4f58ab1236e0f840bd88490f6e46e424c87c116d2524c2758ac682c70194090c03509750196911812102c602142c8806521b2069637f89aa80cb00d403289b08243488c0b18121010a06944d889790832190c4e841a5810a04840b18601034a000420c841b141200745b541a5837616442f0840f030a0abc0d2815521b2443437f87bf0f861f048d6909f1096218c890922109322da40e18a31163605e41f490ac838706ec29785e10be21d7c00e885309ca287a0d2ca090c862daa0b8c46918a1058e911904f006a11a40e14137840e085a090c0850242488c09b80350b22058c0dd852f0bc217c456a8995154e2ac43af86f502aa10648948815030a205c40c86d510961f1c42a91612242073c2738ac682c7213406281fd0dfe43644c84137a09e00da090d223021f00d4300802903ba31448278468818f10840ee40a19422434459f4037806a2a9c0ea89ea804b001c0b181fd118a1e841208170803b1d7c0dd852f0bc217c40a78a010f9a4a143e086850f2a524c2ab80a1006e031c3d190011d4e191424d400f8b5e07f403f93fb276e45a439b9057003a003c012814109e2043c12c40eda3c604da01ac081001200d45ca40a38a5603b436b922110c220ec45585130b6e017201ac035010218040d280070106000201ac601010206940e280a30c02020401a81830bc200240b3823f182e03c42cb81c908da405c8e88baf099602fc09041c9847e305c2d18c18838b00d405186010102069411f80048147180404080a3034902ae84291ce8147028c2cb8743010218040dd8035030617840048bb9182e00140e5846d01562ebc05f8889028e4744265812199a604845da40ab8c020204002800700023bbc0dd803503061784004939b0da22ed4295860310c61f0405581c9028e474426581218a5603b419b8120815702dc0e28a468147028c040803503060024078893d0b5e1a74827904d04be24343a98b790f722f048388aff0ebe3a7c5da80ab11660172051c0810c02001c00080350012028c4df41378b5a17b42508551026e14048fb8f770511097e237889e814700240788083083216bc5a6893d1831020601a81f3118e00d404080a302d616bc6eb890d2826097c5a281f312662dcc931822315e9097e0f98007091d0206300803503e60974051818301021d0ca1480bb06860f542da80850b464144493408184be2f9c12f803503e618040408419091a10bc12e80a30bc216bc81a8dd70a3624340a3941316421efc4098265068610149248e8e84cb375c81a81f3125624b4610869d06fa389c576425f8102028c01a81f30306178412f80bb218a3a340a390c90109097e300803503e6097404080a30bc216bc81a8dd7121a051ca0990c512561354610837d15d61a7413341cba99600d2040c03503e6180412e81bb0146178407a891d0b5e40d46eb890d028e123ca09848d081e10bc0e587bf102622ac04089211682532c4d88c21224a2b82040c75f01022cfc3978769062e0c14735425d98220972111c69f279e308210bc007182200040ee820f883626ea0b5c6010fb103fe10f861f043218c438d81aa81f3188c1c082168147509c01ac601014600d40d240a3806a028c22e857d00f2083c2cc80f91a3249b43bb873902d6088c370825f028a021407f826516e62e6c4d390a117f509965ff887b0451097e5d38bff10f614ac5bf4223937621ec4db416b8daa01e468c860113621b845a2891d16b600a4255886703ba0a4c57040ff84461ce42c585770bda097c9608225016a05ac80692c701fe4ac495c850684bf15dc39c8fd484bb00a40ee423b88b20c3a014c1ed005102ee05d8b8c84231df45e940a3841e166407c80a3029a08ec126904f04ba2dcc4d387b7213e1f04432821117f607743f18b9a84bb17840dd887b083224ac494818b0a462baa126c14d0bc21804126877d24ba0fb40dd8bff083244ec970852b031601bc0428bd519ce108a126c14d0b3217843008ba703761064444800103162f2c0c284230d424a0a11dc5e10c02206c4dd89d10376434443d84190ebe11343df89b7102611640c786350811028e107859901f200d44d880f516d6247c48e904f167e21d4570869f235a028ca20865b04761684139423b8e461cc4826421188420d72107ca17042200d403c845d1a321bec2be820f145e06745084211942e083c11d8211146203e420c81bb0bc225e4508912910321f1c5908c57028e405c50f423b84224e9c05cc18f08b217fc2d08737295e02e41e54211942e4e9c107808501f2180420c8001037605542c88979030a22243f18a1e841f00d450440f9841e35dc07c820f806a18040d241bf884200020d2c00902fe000403e80fd88322e5207cc03527ce03e407e81a5171a21ec5d441a583ee00643be81a5174e4c6c5c541a5829a16640d289a70e5e21ec3da87b7173e22ac3e084530dae1da459d90f0834b18045b98b8117fe10642938001034a06263f1818481fb03e49f38a31006a07dc00c8a23142e284436b881481f300d45b5803527ce07dc00c8b5b168a1d7c59f8a090b32017445788b1116a42e4401886905be21f434181dd15c24e245aa40f5a8522d9a00cc0f50b12062400c40f581f2)) (q (ReplayFast.packedGroup 6 0x265c83489bb142e07f404991cd209901a600785a10e6e412a00ec00f0b4218048278069013a08fc00e890d015e25ac4b681c0815f003c2d0890d03261d7c0578149125624a40e040af923a247c59f821512a21b5434e86e6813b01a4827810f013a2dac518869b171902769a785e1089e1d7c90187cd0f8202844a886d5208901a6827800f0b4200d43008ad511ea23dc5588069047e064c486801d154e085440a86d50dd501a60078b1f006d009600780350bda009403480af037203b404e80c70bfa01e474c8b4512622e9c2cb8d1916e61cac1ea94b5221614ac57a92a9173d03b60578069004a027406380791a3203b45b38b3f0b2e52d49cd852b16b503b600785e125b604f2063c09d00d200940078601003a03d4368824d274e302c0ed924d0aa102be01a8abd00d2009400785ed006a17845538419013a12ec56980791a32165c01b8ab1015e11141a183d50c06218443187ff10261f041d6840516420bfc0a382391ea9027630080690fc60072034c025020e003c01a8601013a040c498816b0bfa03b401280c70206003c3008035020e02740b58ba70b2e06e41038a1700d20582081c00f23c600943008035020e070a063c0250c0200d40078107013a019425d88f511ee093a04ec5ed0206521c4074069800e3322012c00f006a031c0128069132a26ec46088c31362027403c8d190aa626dc93389ce813b01a4063800f0c0200944dd89b10832000401a899502ca168c298881b13a21d7c0c98149136e061c8958737295e21344d19433090609dc68240698c02009400e80c703fa035c3688b6922c208bc9ad900b0139009600780c70b4617b43008a5500d215540b380250e2205dc40d84ab137600a409bd16103b9031e2f080c7026e058c4dd89791362225c34d89d110be26da0b1c601003a08f4007401d830a00740b14137818e00d430081370372003c300823d03ba00a450b8599020605ac5d381cd02c32dcc22883e125b62f5a081c8ad28c61c5ca4b91ad03de064c0b08358818f00d44ca800f047a0192044c52d0a1500760638000801f021400e815506b6003c2c880350bc2040c0c480791a32066c09e808883370d6c41b90d915790626042800f003a040c0aa80350bc205ac09e84ba8207021400e815506b6003c2f08103031201e4399857d23d610bc09e8a8a8313040c042801d02aa003c2c880350bc2413c09e8ba916e6310434e817d22862c2209ec4190279040e042801d02aa003c2c880350c022af40dd8419111200040c48ac681ff03a462294b508a250243e8852b16aa1fb45ad88db2766066c570401d801e02142c88035003a2d1455380ff00f2346459f844b28121d9c5aa939b16b503fe48f891d1d0a03d2051c2631795022e1088bd4803b03fc081800f010a1644051801d16e61144a04876717364e6c5cf401d81462fcc07f81030116003c08380850b221784300802903ba314421787672426079c3e687cf1fda1a144018861003a488444f8cd304522f4c5e290d70da248ec58740a381fe040c045800f010a164429780350c0211a462881dd005224cc498816b17522dcc2d7890701461a7448684af173e1d4c8cc907083371b5419540ff8206003c30080ff08b64ea436a88ef18a21b840ee8029173d03fe04581870206003c08380850b2200d4300904f02d603fc01481e7089607743b381d10fde16b40d4877d179a066c5ea41a997962f4c0cdc6d107ca3a7c37791550a6a1a2a081c08b001e00d40328103156205c40cd8ad3034b03242d693d315220f7c0d1c33713ed066e01a89088207040c01a904f0975040e22d8c508117003c0428591020606e40458a0902f2048483d819b01d2460a0cdc14f0f9a1f3c3e0909f0335058e0ee802916890486432909f10c61f044308fed0372053c0bc918328da524a081c035154e022e035800e80632b4c4f58031156205ec3da872b04924592035c0070c0200d4083837a80cb00d430081dd00522af2018cad302e627aa00ec21f043204d2007c085003a00c4007806500f2346403580898b222d145d38b730e0a05f42288b0880d7488c0074065801e021400e803100ca26ec00381cd0dea2e9c50b929916e5003e00e816b00d6007401889bb010a2d140aa8ba90496285c37a800f0c5a103c5b9842f1ac101ae00e816b00cb021400e80311376001c37a8a17034a1d6a018c03515790076045801d00ca02142c8871f00d601e468c808900620fec03c8bf31a321804014891d167e07748e087cf213e200c8db90d714122b840fe80910f4220248e6908327261dca044cb671716055420c84451ac101ae0dd8591006a180407a881b08324364970800101120614313806a811700740328085006a048403c8d1901162a9c2da8ab0811700d4569401d803a058c0038065037602142c8852f0bc2180404585fd0dea097401481dd03a2273c0e689b721f2040c3e687cf095e1a1440190d7134608b409a80cb278e06a40d193050e721632045c01d00ca180440d860103fa097200ec16300ca021401a8601003a022c0e1c20704b9022e04285910bc218040e6802903ba070c0e6934f000e0214243842f03a2480c3e687cf0d0a427c40181c51422435c4fc808b045a04d46d280ca838b053c3ad87472591070e0dd8a2f1716053c8e087cd250a08cc5e5401d8c0200a49d3801d17ce) (q (ReplayFast.packedGroup 6 0x28b4827881b00b62b4204ec08900a6123c001904f110d02269ae805280b3073442f4053838e04f402c808900a600f405580bb182228b41ee809d00e2343434e8e2700be1d4a04ec09d137102ee54080ab807a003c4c689e507ba049a02dc07100b50226911805380a601665c3800f14c9014e01e8053011a221c516808b18222f9498d8b6280a7231c01e8c11091a10bc02c800f1396014c09280bb03762b4407a80ec80a7014c567403d838e04f40e38089109a022401e848f001e2e940dd8b87000e2d8c5d2840f0b5e09240a9875f17ca146c787403d94ca02242d7848f000e297c53683d10686146c9628ccf007902a61e880aa81130224054848d08b6071c2114089838e02a4044848d08b604c444340898152123422d8089001e2e944e58be5066e097474883eb283902a60e3810301522a44524800f11fe23f4a1d8422815302a40078b870152003c5f080a902060f7c007848d248e055c568845d10360cdc124825d13e6168c38f92931d65055e92e845d157102a60818887015228e2081c1030293071c09ecb15001e2922081c1c7020504c60078be08207040c029c131001e2e1402989c88263262c0298a628207040c0078c1113960494093c3371d2104961f591ec821f1cac36341039822016624280591d2103de5f080f7174903fe30c8231033d0146028900e81ef499c5c340f582f231547db81d681db283c0be90d701d24a1a06fd0d701d23c4a06dcb850d362b3a069ca6d1506055c53240ab8ebe02aa02ec8b100b9031e5d180bb96de389455c40af800e003411b80d3036102ae3978472811f16645328a8701ee28e2016c2490059007e001808e8023007c0088219043a402406d86d105e9028e500817919b9023e22c808e81432e945f28b8716c64c6c516409d92f227344d7931b136501463da84490e5e0142046c00f110d022e92e8ba28113116c443406b910e01e437d87770dba2994536815914da0d0c52f4069800201965d2841916c5018e5d28445170d016e19b80e91a16376c98191c880a703a48928337144a376a01bca49147227945328a8708aa21f43978803221622c42dd869d27861da2012c45726e500762cd8b8708a24dca007c00f006a007401b809d00a62a9c20c8ad30b2e009456381bb1a7202ac4ca403780a6003c04e801d006a023401b405380b600d400780531562001c00e8ad30b2e0094563809d0dea26548e788630f82202c0d281dc80b700d40078053156200745698025158e02744f5877d15aa1114032859711ee23d402d86830261016e43088650ffe427c0168c3f048e09240378c8b1521014e0078035003a073425d400f813a0094029800f00b602bc2cb806300d2022c93380ff136101a60128053003a34e2031cb5524ce2dea02dc00f013a06ec012885f00c6165c3be8b6b179a106402d80ab13a1018e007885f013a06ec00e80250c022f2c5b38be70832113c02d881b18ae1efc3e08fed10c6480c2b091ce80b71244029400f80a6027400e8025001e1804003816702ee018c01486f503ba314421780690b2e1df40358bf30112022c0be8deb0a4e14b402d408b83ce26da044cbf316f652d466993a480d702ec5e6808913a101a60298601013a00a40ee8c51085e001c37a8063001e059c0bb81bb003a00942f085f112ca2f2c5c589cf238205f429687d51bd6417c2ad855f0ba22f4c66984b317ce1ba43af83ce80c7014c00781670b46027400e80250c02432c031914103fa01bc40d92130fa21eac4158423066e04940514053813a0074012805301161d9442f8bf30142031c2cb806900d61a0c9338b5b123a334a034c06916f5031e5178b6710f62e2a050c5e110c2218c7f687c123820282045c03501ea4e9c20c817924fa0fb40934053813a00d43008053038501ae2f08a1110e2149c06340538116180404e802903ba014c9a7806b0efa165c003800f006a123c243842f240637ac3e785271006031c2348bf3000e00e406f8cd31f4604a480440dfa1ae2c3a063c92912562e346698b808117180404e802903ba014c035802516f6287c22391c10f9e427c40190d7187e00b44398b0680a7027401a860103860274035877d0b2e001c00e8025001e18040e68bcd12d625b451881790052121c0ee842f1bd607442938053011501ae04e801d004a003c300896512c22f2c517859902f2031c5c58029088e47040ee8deb0f9e01ac2938803139e2f4c669803917ce21f458c40c7803a28bc0128bcb000e027401a8601018e081c4e78cc90a5a2f9c2278368818f007451781790b3200945e5896112ca02740078601039a2f9c22780291bd6077429388bb17a6014e1f28052815f02740dd801d004a2f2c5c58b67238210643e687c11016315c0ee8627139d027600e8025006a2af4499893117362e9c2cb809d16e61df45d494b50a4e037a04ec09d003a217c0b5409d803a2e9c2cb8035157a00945cd8007015e02745b986f5281226ea057c01d174e165c01a8abd037200945cd800f142e02745b9872b07c25024a5a910b1376149c57a92cd173d027600e81cd02d5023642f84ba80a733646608045032205a404684a701a6014a031c1670b4645040c385310bfa1cfc1bf8063202620ac12c401da4460072034cb550d36287a00ec025001e00d400e8abd17522e6c0348b73240a1f3c84f8b1f168a) (ReplayFast.packedGroup 6 0xc01881c703f6121c01e8b3708d100f60138051006301a4013803d011a007c0188a0916ce2d14553885f01022daa018c027011a007c034803115a62af40dd80aa8063009c0348003006202d40a68179090e10bc2b392691b4602143e7859d213e3f0424f8bca816b01a40dc8027007a28bc50b80ab88324b840db4031807a01a44e7897907da00c43ab408d807a01a4013808d14122cfc5b38b450156229c55340ab87c2111c58e81b6811b02340018487091e10bc0fd89eb15622b4c55e814d02f607aa046c003269e02ac243842f24061f3c84f80b5029a368c24f808c816b28445179267142d02ae4bc89b70d3626ea034c0270006004452f8a6d28de279403481c703f6121c51c842f133a1f3c40180ab166e2992055cb2d0e4e2bca046d167179501a65418a5f004e00f44f28145036d00f6a37802780220234a5880ab01762a040328b63007a28b45f28ba5011a00445f083ed00d21164246818f02762d8c5408a2d029a256c4e58957089a3d6c72480b5044a009c0a083c70e76085491d4027804e18540238d37022a36ca05dc08d002252c400780ab110d01a651683ed0b362a044e5820715a23a442d88115021635ca01ec08d0022061c05580bb1502272c03480cd0e6e03142d7803c819b2a04032942715a22e945f28be10e52113c3af81bb24261f343ea87c1116e315c3b48bc90daa458205dc00f28ca221a055c85f011b004405580bb0142003c0468a65150e297c53689e506861cbc027844907a6023c59691ad1006509445887851ee63d543b481e3062237ea050c0a1150102ee008808b017202ec22e86fb019a003c5c38be1174a018c2bf40cd94ca2a0c0ce8a6c8157004405580cd001e256c11140cd819a02ae0558887001e2d8c5c38be1174a01a45f280bb0b6a0f541a19129089220540f98183010a205c2d18803035e0eb42c081e8819b16bc00888e511ce09ca055c01127fe02e405588c7017702ec07b8ad08177003c05440b994be003c5b140ab83e602a40078ad101ee2d8a054ca651506297c51c926714d9028e5408567145901867c982ad1f3d00b611681b3005a3e4c206936d00c246846044041836606ac20683bb07720edc020937881171ccc5794089802208b407c86a128810146028801080bf0d4ca128fdc80a31ccc3d6403da25600f424186130796352c1479140807b061c8f99031051e3e42016c1b3028206aa008c03d00220144016820103f627e4548805916362bd402f8a49010323a40db4051802200f45248aeb005a000c10081fb090e27e4548842f02f6480c3e7909f00a2017e4228b1880a329248db81b6805b04f4008c03d00a20044001820103f600b42438059085e455c042916700be02044ca8abd158e06ec05f8089108a2b4a040c14f000606e4934875b163a1f3437f87470f8240ec4e790cd1795017e4f589791462287c0dc948901d20cdc05f84cf0f9a1f4451187c10f56433408e814702aa282403788450b4a410c95d91a3019900c622589ba805b00440018487007a07ec23480110006121c217803d03f608042fc8051005a455c042814f00be2ac44ca83dd0346169c018405fa4d22c742a7854106ed00b601e80110006121c302922d03f608042fc8a17142227ac4bc8f27066e037c1248c31145e37942d3902e8023014401e8011040e0204016805f08b2121c628840f017202142f28a2d13962e941f18b6280bf00b4028803d0022081c04085ff145a2e1c4e583dd00be2f9419b8249017621d202fc95b12ae00f4103845d053100b6028803d0022081c040802d08b228b44e58be100e20fd45d281bb04562f94628941d00ca062c81f92e11cee02dc04286d1033100b6028803d0022081c0408a2d170e272c5f080710e5630fc3da87ff00be3144217802c80bf2e945c38b6300c62cb2008c05f209e014402f800f030e004401e81f31036022c0dd895712b62f945688be10bea113c3af87290146074490987cd0faa22dc3b494770daa2f4405480850a62168c1de80d4815314bc2f283f70f29028e0078be517c207cc568808b089e206c0348b6309060fac19b8f5a80bf004401e81f300a2003c5d28b8717ca2b448e087cd217244a40b88b6280a71d4c35f805f0705004601e81f300a201640078bf300a616bc0518001002244fc0324053801e272c5c38ba517c2037c568405180a62114028405b83260852028c05b00a600f4055840f000e413c52f898d015207cc4f28a6d150e2a040288a648153297c5438a3914da02a453240bb8b1e27ca055c053002201ae4738e8480b70164029873300d6169c3ac8c39007a07ec10080a30bfa49dc00890330fee44fc314805a80d700f4029806b0147001c241857c80d700f4035809d8b96081a035c05315ca303c0088bf32066501c44f86290dca016e2668bf880a700f40298887040207ec4f28a8314da263451c80a300b5014e02c806b007a07ec1008053013a10bc0558605245a02ec0768a63035a0f7419b8df481db49cc62a87b51fda1ffc4ce802d146902ee5358a3707ea0cdc0748df4815727744f189db01be274a04ec06b0006121a035c03d00b20274003848300d5027602c85cb00a628e45418a6d01be2992044c14f0ed6524a02dca3b150a06345374053930625ec4c0898b037a043a01ec14900a600f4044809d001e123c001848d08b2)))) (q (q (ReplayFast.packedGroup 6 0x4c61579186825f0abc37c412b855e1bf2093c2af0f3d049629981dc823b0abc262410f855e1de2085c2af054d040e157864681ff0abc88840f9855e4bc207bc2af0d7103d6157925081db050c0ee40eb855e3392070c2af223d037e157888281b70abc2c140d7855e2aaa06ac2af25bd034e1578ff4819b0abc7fe40cb855e0912064c2af0481031e36481dc818b0abc36940bb855e038205ac2af055102ce36781dc8157035c0ee40a98ebe15ba051c4010651028621a87d3208100de01b800f1505027604e808f811e0b2c1598cf6813b028416582bf013902863c582b31b1a065c6ab409d9e52065c71740919b520afc799408f99f20afc69240379746106c53f4023811e008c16582cd1b9a373c29d8d5c80630d840188c6f07620ad4718853b1e85008e01182d718f900c6018803718f9023e63783b1059e39447cb853b1f39004e0098e84811b004c1a5408980261a2a043c01319a5020600992a880ff004c838407980264252036c0130c6501ae0fe8063802207740f6848e80bf0acc689405d80221a9202dc0110da5016649c800911c9015610e821920120baa029cb4d00a3002452f401380a224f400881dd00a6000c009862b0c3a01547f082030e1614742f5918715561b4c42d4055927a004402980030c16125c31584950c3a459c3bc86d311da0ada029cbef0c16125c24a8965243e1d52028c00911cd013e1749126808b2eac0048a76806f0acc6ab853b1b2500c616582bf1c5e14ec797401d801e0072016c487004f00440c2401d8c02413c01340199aca35ac1628d5e8023023400e895712b63a14046801d00222f844ad895715020064003802d00b212245f28ad10e5206e422b8ba503a202bc4628a2d00a202045e88bd907ca0112016c011011a00745f08a8100322e1c3958ba500c606ec4628c11145a07dc0bd859b07c22b448858bd719a22c540a3802c804f0164443401d80320044121800f003a0096472806a803b0064003808d0022003c5368a39150606f42cb8887118a121c0e689e5269e10bc532913907c21cac3e78bd72216200c0a3803114910066013808d16c6009c04680111502007456881f71aee00642468be517a22e9422c86d7102a2e1a00ec027011a2a0400e8037004a46b402794af0dfe28b42d080650165009601b8027011a00440128be5150206e400e8be1174a01942278055145a07f49fd85a3010a1a0405b935a806f009c046802517ca256c4ab8a81003a2e1c22a80370442013c051906100b62f62027d1d9002100de0be8027011a2f945f083d51c022e92012c027011a2a0402c8025174a2e1c34d8a2c804f009c019c00f14bd009e013801d001e29b40198a87006e01b44f28a39037a113c3be8a83235a52bc37f85a11856021201bc011001e00cc543804f004e27945368a65011e1cbc22481f700322cb453d880300b900ce008800f11ce239401389e514da00746bb805914722994069844b037a0f4c8d6844102da0212013c011001e00740fe8091239a47940468887004b007400881fd012247348f29445265a1e842fe8bf3222e01e42478773052603ac2c0942b27261c7c2a6854702be01fc9be813f1839007600e904f004a02345b18027004a02345408a2d170e028404680111aee2b4434d8ba4804f009400e808d002207f42d7884d00be00cc5b18b15170e4b145d24025801e004400e802703ee1d3c247845901520092013c01d209e021c013801d1492297c0298036810f488c00e405387d20f444ed4027802200740fe85af121a003c4268257004b292434e8052803b021c0468011013a00740138be116c62f945168ce10b3602ac012808915a102ae04680a0804f189c008401d813a021c04680111aee04ac09e80270156031c0dd80b5145a007406d40b5804e2a8c59e910b0e562d82055c12b011a02740088d77010e04f4013806503fa1bd40548be116c62e1c5d28ad110024a2407287d681530984178812e813b003c043c087011b5304008408983ee08ea043c887025600446bb80a881031d6c3a38b1c80db4f9c0084069837246ec934401d803a2b42030c98f12fa1d6c4b94051a8ee3ec449240419eb21d2c7b2403d8b261c140aa8fd08067399412b4031845a0202016c7cf045a0232013c12516c20f445c24011802200b40188b37006200b400880ab004d00c6034802d804e00440168033006231448ab800701fe08b40209167019634440304033805a009c8ab80888063009c028802d804e00b40188032805b00f40088027045a03240368c1118a2081c00781e117c22e1c516817b07c200b429886a10b3e0a5404392be805b001c042911b005901b601e8011004e08b46088c5103e610bc0078ba517c22e1c568817d23821f343e78685100601b40b381f103024742036c72b045a02142f28593026a0d041da824700da322c0d3814a807b00f4422803d004e004404e80aba8ca00ca04ec03d00d3009c0ec8010807b29b40138a83007a01a400f8a3928de2794628842f08b6267454387d5009e1ca445b876928ee1b548bb8a7a80d300f45418a6d0022009c1168a650e5601a44f2859b07c205ec6088c5103f610bc51c81bd133a2f5c3e78147011b200c040d0b3034101a6a37803c80a308046084033982200cc103403d804e001c0188887013a3042018c02727a60042013c011004e) (ReplayFast.packedGroup 6 0x5e47280110d42021c9508a7b00e614ac0778017131a04a46f640658ec208d2030c0272975017e0ac82d280bb05648ab8000804f0564013400f8022003c0a94037806e0042023c07d01a2011a026c1590099016e0ac82b680a70564000404781fa29d201ec0d70dd500be01780c500f21b643b9401f806a29d2001cb4d14ea03f491180f122ae2ee400f80e714ea2d340aa8c8f0e3e000c7cd8e5302de09442948226803f181453a801f0372038ca2d8046803f459c5d78743169a29d400f81451439007ea45803d003d011e0048a1d169a455c5dc8595172a43644228c8e807714a401d40438dfe04fa01dc5e7017e17ec2e481471072101a019c5a9228100a62e9931700f1009e8b38000803f2704013801f00121e044c440278056007e4df8765004e007c40d4027908a0564008898d041e000200fc01f139d00665bc83e11439002e14680da800f002c0088033000e002c02380190076004403582030052030c01382ed0cae032c0218011015a00040df809d140900a600881ed00760064023800b0052080c03582ed0cae016c356805c805300640038047007600440f6820300d6004417680ad0206000404e89e4800f002c02380190076004400382ed00a6017c03582030052018400089e50dda1a7c06f8041013901860148019008e002c029800700be080c035805d80220004443805d27522a0c53283e113c900a600c800b0022017c10180c3002200a45cd405f8066004202ec2cb057e3ca2029c03b008e001c176865700a20042005c01100a6002c028c6ad0189002e95080530022014406480d5000e00bc023803b0022002c12c805f00ba0c5c6c382b31b11017602e8dac80bf366c6c5830b1b0901761598dc480a7195c028c0470076013e0ac82ec806700cc1908a78808f01dc0084019802207b402386af0022031432b803b0031011e247804700760172023c0070076004407580430272056a01dc011007652ec09680628077011c270803b0d5a4a82023c011297601ac0958159024e02dca60802f0296011c3a4804f091e4f8c243800103ee10bc028805304b6029413789f91492065c73b80691521014e008801d162a096402f404f82b20044095802f0296011ca5d94c100c2332c02940478d5e013c03680470ca60132030c011005e52ec0ac812700221d24a60800100a242f412c813d00bf09bc052405380220004443841b0fb1014607b82c500be3452026c1b310de0032020c657009a0322019c3210181007e00f81c68047052c66f401f803e004403b9157003e080c8b380112976080400182ed2346008c37280df008201444b780531ec63d647b080331a59014e15a8f3b1e863d14693828102b901466d08dc5060a363a020c20322ce0044a5d800305da008c06f801f0dca455c8d181b7090e07ec100808f008201441598d8d1b2a1d1c140811b0d420182028c00305da037c8b391a31b1636b418d8d4f257648b2020c2cb057e25bc7978f311e5200ce1fa815c8047008c00bc01705960afc048874b1e51008e0208345056a4be47a34017802e367c1598d8c802f005c3a582b31b51007e101801ba2ce0044a5d8003056e004403986ea802f1d2c6cb401580a22962006c05300c600cc8b3801f00a60044032810702b20804a5d801b1a620bb400b8023001a00543579167002202644ef80c4802f014c04f815900ca041c0199167002252ec00d82ed03f6019c91680d9002e1414070401b80ca041c019916700a60044a5d809f04020564058816f003603ac006804300460d2404e8a0880471abc04b401b84020044058816f010a03fc0839167297607ec15b802300ce03d49168043003500ce0ac803300a5027e0168052803f014c04f801d003e2d8a04fc05302b202e49e280a900ca03a405c80b514be0194083916700a60044a5d833302b202f485885e9036e1c7c0b780f90202027c63e80ff05d903e60328053002202f46a740b98172014a05ac15900ca041c02980b5017300745b140b58022459c59b85a7207652ec0da80f922ae1c8c314814b016a0bea054c0530152007455140a982b2014c6658aa90022459c54f8487085e2a740548a3280cb014c4d894c1017100ce000803300c903ee8b394ba81bb4c4416940c78012053205ac10b0021025e05a80108097211404b402b80122634a45846b01f6169c50191570012459c02589e501c629f4536802b1a12297c0a480af110a28aa025c0dd0eca522c2d391570012459c02589e5005629b2025c69d20921bb406386e30ce2012c35140dd9406037207dc765012d03de15c8d1481c3042468040ad856e038492b409f802203dc259810e80cf019c7e1401b802e027c00d810c80cf02b407d80672332507a0b1c009131904360868d00822700240ef4109858a33fa00bc109002d0066089801905960b1a089c0191d260b4472c41118d5e192c062401b80360e4c04f401b8726006a086c113021a33e2084c1110211005e6a9811b002d05862f9856282bf00245324159804e05fa084c3931aa604246d3415797220024534406580ca2a020a0c09b02ad0496092814082af053453a415388362e920a6c41314d9052e157829e815f02bc0ee401180220772017c2af005d05260e881dc807300e40ee40b1855e02c20a1c2c103b9050699681dc827f07940ee413b8426077209ac8bb03b9)) (q (ReplayFast.packedGroup 6 0x17242fd811f00761efc41c814700de15eca4988430a5e164c03e84990b5200cc26380a5095e241a005c0050012001c00d800322ce01ac01b80bb003e14a405f84d3016e021402b800b0bd215ec8de81f500fa003427986bd001e20fc675400f829e007c84f817324760082006c0050012001c00d800322ce01ac01b80bb0a52015c41c883b19d5002e0028009000e42c400d40038002002c00f9223010a001400480590006459ca458c0122ae01ac03e8019013215ec3808b1d018610bc09a808c80170014004800b001a01e2005c0050012002c1e680a48017516c002800900fa05ec1d39223010a00648b3806b22ae15ec28a81bb00f100160028007237a2a02002c00500da001c54081ff03ea007c04c833901d200dc8b380bb020229e42948df8800f180400040058002003c003800522ce29e401b80bb24460214005806d000e299421c89e502f607e400f90b122ae048c03885db14fa01bc010820d0d4247e400a8fd90285002e0368331000e299421c89e507b2003c063922300161204042806f00e9003e025806c800f0004036804b079a02640e980a9015a2794536806d087e041c0de91670056001c02b8113244602148ab8c7f1d1629f40a88014800f041c0bc806d00b200dc8b3802b017629e402b84d32446021453690b100220fcc21a81bd20ee028407785db0daa028c0b04005815202b4083806d22ce00ac02b9223000a455c2d2809524a61a8494884b70dda468c8ba8062800b01b404289e507e6001465b85f90b4a1ac431f4005822601b2000c07f001e00140038085017200042cb80350bc2007c059808100f2484c7f68861010e180c295809c800f003c0474001800a005c003800f017200240428053010601fc04880c50002004c2cb8099017601e40be84471bd6149c022813701561aac87084aa802f003c05c8009010a000c00240138dc24a9c05a86eb0c9600a2008d2a50dda1d843b18088801f488c002c07f000a004c059878112d5002e007801100160174256400b801e014c8b384c9002e012400580a7026201a200bc00f00a6005c008915722ce04bca45936d27ba008c026401780c2003a008c00f00c21bac007805f001e004491d80cc8023132494880da801f004402d800f007a04ca008c027002e00440278657001e01540a5805322ae522c258869d0d4200e438d8041005e00c407940178022013c32b8051099213e400b40118022003c09980d70dd9005e85880528023009c088400f803e003c00b802d022e004200bc11b022a0092007c00f002e046400e40398aee161c263400da2ce01ac0368081001a041c6b385fb0076051c05e8009003e074c01c80b100fe14b4910859110c204847f6807d238216b481880a4807302f4023809b0376211401c802101da03040219498807300dc05d83370115007e0b1809e8007000c01f80ba801b00dc05d40038006275400f400380da01e40dd808108960034040806d0e86138c01c948b0006455c03e80cf18fe0dc4010403980da179c00d8597007100360359167001a006a01fc6e123e2174c05a40398d062184431883b0a4e03bc9b0917923861432006c601001a02b4029809102490036300809300a6024435580ab0586016a003c03f02be0024600800d00ca00e446f8006807300e40038021043e086c10e83350492019a003c00900e6001c05c4039829202bc948807b007204ec44240738012411405c4065801229b46008076801b0034911808518021e0c03980c8807f300400f4037a2ee00fc03286db006d019603290b10b8600fc8c7809723e101968b390b10bd2468c2e1918f25aa4aea000c00100c9000e0008002802b000400a40578002015a064c00102ad0316000825281830004082409b8002026a05ec00104a902ee00080e68173000433c40b780020c62041c0010105011e0008046816b000444e40b3800224e2058c001041502b600082088153000410240a580022de204fc001137d02760008bb4812f2bec02d403f807e1b948bb403f807e328a031cc07052e008201fc063012e00fc8b380b301f604b430680bb0aea137a031d16700c602cc8ab89fe80d700045d7406380c6459c028c0510dd9018e37686530cae013c031806b023a1d143b68084813300040714097a2ae459c4ff4045800202140228783175d017e069805e80b3000402c409180020502047c001001219e2045c5c90f4d00160008004810b0004078408180022b0a03fc0010329007e000801f177501f60008a1c80f300045ca40778826014a039c41100a50066000801880db000453a40218002008200dc0011775001e1e286dd0db201fa000c0012982000400d800722ce0002018c159006101560ac805480d705643d2406982b205d2033c15907fd018e0ac8d7e806f056406e402d82b23d8a012c1591b7d00760ac8cfa802f056469e401182b23682007c1591a5900060ac80010022003c536401182b2005c000801108362a04524801d14ca0094016842f08ba28e435891c105420cbc3e787d110061fb486b8323064a00dc07280ef0daa29ec8ed85d30a4100960ac80010022106c0128886802f056400080110836239400b8013110d005e0ac80010022018c20d802d1502007453288e508ba28e48e082a10fa23fb44208861011600dc2cb80170c06177c53c808114f603bc96e86d52541) (q (ReplayFast.packedGroup 1 0x1400480070036000c8ab857b00ae0214a45807d1802026447480788017007c00580050012001c00d800322ce01ac05f80370176021402b80990372) (ReplayFast.packedGroup 0 0x88450016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35766 : (runProg 6 (evenMask 217) (s35766,get4 s35766 0) p35766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h100 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z822,Z4961,Z822,Z822⟩,⟨Z1475,Z6020,Z1475,Z1475⟩,⟨Z2435,(R Z7129 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z173,Z3813,Z173,Z173⟩,⟨Z1006,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1006,Z1006⟩,⟨(R Z1646 u16 16),Z6366,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R Z2651 u36 36) u56 56),(R Z7323 u16 16),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4306 u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1150 23),Z5390,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z1991 u104 104),(R Z6736 u88 88),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2949,(R Z7489 u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z542 107),(R Z4756 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1326,(R (R Z5691 u62 62) u126 126),Z1326,Z1326⟩,⟨(R u107 Z2235 107),Z6942,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3274 64),(R Z7734 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z5039,Z883,Z883⟩,⟨Z1536,Z6084,Z1536,Z1536⟩,⟨(R u113 Z2511 113),(R Z7179 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1044 23),Z5241,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u100 Z1768 100),Z6422,(R u100 Z1768 100),(R u100 Z1768 100)⟩,⟨(R u120 (R u100 Z2673 100) 120),(R (R Z7343 u16 16) u92 92),(R u120 (R u100 Z2673 100) 120),(R u120 (R u100 Z2673 100) 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4468,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1168 23),(R Z5443 u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2046 u104 104),(R Z6800 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2996,Z7534,Z2996,Z2996⟩⟩,⟨⟨(R Z591 u16 16),Z4796,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1356 u92 92),(R (R (R Z5741 u62 62) u93 93) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2271 107),(R Z6973 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R Z5078 u78 78),Z932,Z932⟩,⟨(R u23 Z1581 23),Z6156,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2528 49),Z7239,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,(R (R Z4042 u62 62) u126 126),Z263,Z263⟩,⟨Z1104,Z5274,Z1104,Z1104⟩,⟨(R u100 Z1879 100),(R Z6466 u88 88),(R u100 Z1879 100),(R u100 Z1879 100)⟩,⟨(R Z2757 u56 56),(R Z7372 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,Z5597,Z1254,Z1254⟩,⟨Z2178,Z6853,Z2178,Z2178⟩,⟨(R u107 Z3045 107),Z7597,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4867,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1404,(R (R Z5788 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z7004,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R Z5132 u78 78),Z990,Z990⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z6256 u16 16) u92 92),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2576 49),(R Z7302 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4170 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1127,(R (R Z5350 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1939,(R Z6608 u104 104),Z1939,Z1939⟩,⟨(R u120 Z2821 120),(R (R Z7424 u88 88) u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z495,(R (R Z4722 u62 62) u126 126),Z495,Z495⟩,⟨Z1310,Z5644,Z1310,Z1310⟩,⟨(R u43 Z2214 43),(R Z6918 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3143 109),(R Z7653 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z756,(R Z4913 u78 78),Z756,Z756⟩,⟨Z1423,(R (R Z5866 u62 62) u126 126),Z1423,Z1423⟩,⟨(R u45 Z2333 45),(R Z7070 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z826 u78 78),(R (R Z4989 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1489,Z6044,Z1489,Z1489⟩,⟨(R Z2484 u128 128),Z7140,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z178,Z3823,Z178,Z178⟩,⟨Z1011,(R Z5197 u93 93),Z1011,Z1011⟩,⟨(R (R Z1674 u92 92) u128 128),Z6388,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u120 Z2659 120),(R Z7328 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z354,Z4350,Z354,Z354⟩,⟨(R u23 Z1154 23),Z5396,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z1995 u104 104),(R Z6766 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2970,(R Z7503 u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u107 Z551 107),(R Z4763 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1338,Z5701,Z1338,Z1338⟩,⟨(R u107 Z2239 107),Z6950,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,(R Z7738 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z907,(R (R Z5045 u62 62) u126 126),Z907,Z907⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),Z6112,(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2515 113),Z7193,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),Z5246,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1774,Z6430,Z1774,Z1774⟩,⟨(R u49 Z2688 49),(R Z7351 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z381,(R (R Z4506 u62 62) u126 126),Z381,Z381⟩,⟨(R u23 Z1172 23),(R (R Z5471 u62 62) u126 126),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2053,(R Z6812 u104 104),Z2053,Z2053⟩,⟨(R u43 Z3005 43),(R (R Z7568 u88 88) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z604,Z4806,Z604,Z604⟩,⟨Z1361,(R (R (R Z5752 u62 62) u93 93) u126 126),Z1361,Z1361⟩,⟨(R u107 Z2275 107),(R Z6977 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z941 23),(R (R (R Z5086 u62 62) u78 78) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1585,Z6182,Z1585,Z1585⟩,⟨(R u49 Z2532 49),(R Z7249 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z272,Z4102,Z272,Z272⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨(R (R u100 Z1886 100) u104 104),(R Z6480 u88 88),(R (R u100 Z1886 100) u104 104),(R (R u100 Z1886 100) u104 104)⟩,⟨(R u120 Z2764 120),(R Z7390 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z463,(R (R Z4668 u62 62) u126 126),Z463,Z463⟩,⟨Z1276,Z5612,Z1276,Z1276⟩,⟨Z2198,(R Z6870 u104 104),Z2198,Z2198⟩,⟨Z3067,Z7601,Z3067,Z3067⟩⟩,⟨⟨(R Z693 u16 16),Z4895,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5830 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z7010 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z994,(R (R Z5143 u78 78) u93 93),Z994,Z994⟩,⟨(R (R Z1624 u87 87) u93 93),Z6296,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2602 113),(R Z7307 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4194,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1131,Z5358,Z1131,Z1131⟩,⟨Z1955,Z6640,Z1955,Z1955⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7430 u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z505,Z4728,Z505,Z505⟩,⟨Z1314,Z5651,Z1314,Z1314⟩,⟨(R u43 Z2222 43),(R (R Z6922 u16 16) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3237,(R Z7657 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z773,Z4930,Z773,Z773⟩,⟨Z1427,Z5956,Z1427,Z1427⟩,⟨(R u109 Z2356 109),Z7086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3587,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5000 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1520,(R Z6056 u88 88),Z1520,Z1520⟩,⟨(R u49 Z2491 49),(R Z7159 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z184,Z3845,Z184,Z184⟩,⟨Z1031,(R (R Z5206 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6406,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2663,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z360,Z4366,Z360,Z360⟩,⟨(R u23 Z1158 23),Z5402,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2018,Z6779,Z2018,Z2018⟩,⟨Z2982,Z7513,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z558 107),Z4771,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1342,(R Z5712 u93 93),Z1342,Z1342⟩,⟨(R u43 Z2243 43),Z6963,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3325,(R Z7746 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R (R Z5056 u62 62) u126 126),Z922,Z922⟩,⟨Z1573,(R Z6122 u88 88),Z1573,Z1573⟩,⟨(R u113 Z2519 113),Z7218,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R (R Z5256 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u43 Z1801 43),Z6442,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2718 113),(R (R Z7359 u16 16) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4546 u62 62) u93 93) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u23 Z1203 23),Z5494,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6824 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3028 107),(R (R Z7572 u88 88) u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4836 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1383,Z5769,Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R Z6992 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,(R Z5096 u78 78),Z971,Z971⟩,⟨(R u23 Z1589 23),(R Z6196 u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2552 113),Z7261,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,(R Z4124 u78 78),Z283,Z283⟩,⟨Z1112,(R (R Z5305 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1890,(R Z6536 u92 92),Z1890,Z1890⟩,⟨(R u120 Z2776 120),Z7402,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z475,Z4692,Z475,Z475⟩,⟨(R Z1301 u93 93),Z5626,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2202,Z6892,Z2202,Z2202⟩,⟨(R Z3099 u128 128),Z7608,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4903 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1415,(R (R Z5845 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z7044,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3464⟩⟩,⟨⟨⟨Z158,Z3773,Z158,Z158⟩,⟨Z998,(R Z5151 u78 78),Z998,Z998⟩,⟨(R u64 Z1629 64),(R Z6312 u92 92),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2613 113),(R Z7311 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z4234,Z328,Z328⟩,⟨Z1141,(R Z5366 u93 93),Z1141,Z1141⟩,⟨Z1965,Z6680,Z1965,Z1965⟩,⟨(R u49 Z2902 49),Z7436,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4734,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1318,(R Z5660 u93 93),Z1318,Z1318⟩,⟨(R u107 Z2226 107),(R Z6928 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3255,(R Z7688 u92 92),Z3255,Z3255⟩⟩,⟨⟨Z808,Z4942,Z808,Z808⟩,⟨Z1431,Z5978,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7099,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5015,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1525,Z6070,Z1525,Z1525⟩,⟨(R u113 Z2507 113),(R Z7175 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3854,Z188,Z188⟩,⟨(R Z1039 u92 92),Z5221,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1731,Z6414,Z1731,Z1731⟩,⟨(R u100 Z2668 100),(R (R Z7338 u16 16) u88 88),(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨Z369,Z4460,Z369,Z369⟩,⟨(R u23 Z1162 23),(R (R Z5415 u62 62) u126 126),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2038,Z6788,Z2038,Z2038⟩,⟨Z2992,(R (R Z7525 u92 92) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z586 u16 16),Z4789,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1352,(R Z5729 u93 93),Z1352,Z1352⟩,⟨(R u43 Z2249 43),Z6967,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3337,(R Z7783 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R (R Z5071 u62 62) u78 78) u126 126),Z927,Z927⟩,⟨(R u23 Z1577 23),Z6136,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2524 49),(R Z7230 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z249,Z3889,Z249,Z249⟩,⟨Z1100,(R Z5263 u93 93),Z1100,Z1100⟩,⟨(R u107 Z1827 107),(R (R Z6456 u88 88) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R Z7365 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4582 u62 62) u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u23 Z1209 23),(R (R Z5508 u62 62) u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2155,(R (R Z6842 u92 92) u104 104),Z2155,Z2155⟩,⟨(R u107 Z3037 107),Z7579,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4854 u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1398,(R (R Z5777 u62 62) u126 126),Z1398,Z1398⟩,⟨(R u45 Z2310 45),(R Z6997 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),(R Z5117 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1604,(R Z6240 u16 16),Z1604,Z1604⟩,⟨(R u113 Z2556 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4139 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1116,Z5342,Z1116,Z1116⟩,⟨(R u109 Z1924 109),Z6572,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2815 120),Z7414,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z483,(R (R Z4703 u62 62) u126 126),Z483,Z483⟩,⟨(R Z1306 u93 93),Z5633,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2206,(R Z6905 u88 88),Z2206,Z2206⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7643 u88 88) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4908 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R (R Z5855 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2328 109),(R Z7055 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3489⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3797,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1002,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1002,Z1002⟩,⟨Z1636,Z6350,Z1636,Z1636⟩,⟨Z2626,(R Z7317 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z335,Z4252,Z335,Z335⟩,⟨(R Z1145 u88 88),Z5374,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1986,(R Z6719 u88 88),Z1986,Z1986⟩,⟨(R u113 Z2934 113),(R Z7451 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4749 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1322,(R (R Z5670 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u107 Z2230 107),(R Z6934 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3262 u128 128),Z7697,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z812,(R (R Z4950 u62 62) u126 126),Z812,Z812⟩,⟨Z1435,Z5996,Z1435,Z1435⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7112 u88 88) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z823,(R (R Z4964 u62 62) u126 126),Z823,Z823⟩,⟨Z1477,Z6032,Z1477,Z1477⟩,⟨(R Z2457 u16 16),Z7137,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u100 Z174 100),Z3814,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1007,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1007,Z1007⟩,⟨Z1654,Z6368,Z1654,Z1654⟩,⟨(R Z2652 u36 36),(R Z7324 u16 16),(R Z2652 u36 36),(R Z2652 u36 36)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4308 u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1151 23),Z5392,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z1992 u104 104),Z6739,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2960,Z7492,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4757 u78 78) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1327,(R (R Z5696 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u107 Z2236 107),Z6944,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3283 64),(R (R Z7735 u92 92) u104 104),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,(R (R Z5040 u62 62) u126 126),Z904,Z904⟩,⟨(R Z1541 u62 62),Z6092,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u113 Z2512 113),(R Z7186 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1067,Z5242,Z1067,Z1067⟩,⟨(R u100 Z1769 100),Z6424,(R u100 Z1769 100),(R u100 Z1769 100)⟩,⟨(R u100 Z2674 100),(R Z7344 u16 16),(R u100 Z2674 100),(R u100 Z2674 100)⟩⟩,⟨⟨(R Z378 u16 16),Z4494,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1169 23),Z5451,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R Z2047 u104 104),Z6801,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2997 u126 126),Z7535,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z592,(R (R Z4797 u62 62) u126 126),Z592,Z592⟩,⟨(R Z1357 u92 92),(R Z5744 u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6974 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R Z5082 u78 78),Z933,Z933⟩,⟨Z1582,Z6160,Z1582,Z1582⟩,⟨(R u49 Z2529 49),Z7240,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,(R (R Z4044 u62 62) u126 126),Z267,Z267⟩,⟨Z1105,(R (R Z5275 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u100 Z1883 100),(R Z6468 u88 88),(R u100 Z1883 100),(R u100 Z1883 100)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7374 u16 16),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4642 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1255,(R Z5605 u93 93),Z1255,Z1255⟩,⟨Z2193,(R Z6857 u104 104),Z2193,Z2193⟩,⟨Z3052,Z7598,Z3052,Z3052⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4881 u62 62) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1407 u92 92),Z5820,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),Z7005,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,(R Z5135 u78 78),Z991,Z991⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z6264 u16 16),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2579 49),(R Z7303 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4178 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1128,Z5351,Z1128,Z1128⟩,⟨Z1943,Z6616,Z1943,Z1943⟩,⟨(R Z2839 u87 87),(R Z7425 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z499,(R (R Z4723 u62 62) u126 126),Z499,Z499⟩,⟨Z1311,(R (R Z5645 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u43 Z2216 43),(R Z6919 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3145 109),(R (R Z7654 u88 88) u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z758,(R Z4918 u78 78),Z758,Z758⟩,⟨Z1424,Z5867,Z1424,Z1424⟩,⟨(R u45 Z2334 45),Z7073,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3583,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z827 u78 78),Z4992,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1490,Z6048,Z1490,Z1490⟩,⟨(R (R Z2485 u104 104) u128 128),Z7142,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z179,Z3830,Z179,Z179⟩,⟨Z1018,Z5200,Z1018,Z1018⟩,⟨(R (R Z1675 u88 88) u128 128),Z6392,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u120 (R u100 Z2660 100) 120),(R Z7329 u16 16),(R u120 (R u100 Z2660 100) 120),(R u120 (R u100 Z2660 100) 120)⟩⟩,⟨⟨Z356,Z4352,Z356,Z356⟩,⟨(R u23 Z1155 23),Z5398,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2000,(R (R Z6767 u16 16) u88 88),Z2000,Z2000⟩,⟨(R Z2971 u62 62),(R Z7504 u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4765 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1339,(R (R Z5705 u62 62) u126 126),Z1339,Z1339⟩,⟨(R u107 Z2240 107),(R Z6959 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3321,(R Z7739 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z5048,Z908,Z908⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),Z6116,(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2516 113),Z7200,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1093 u93 93),(R Z5247 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1775,Z6434,Z1775,Z1775⟩,⟨(R u49 Z2700 49),(R (R Z7353 u16 16) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z384,(R (R Z4508 u62 62) u126 126),Z384,Z384⟩,⟨(R u23 Z1173 23),Z5485,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2058,(R (R Z6819 u88 88) u92 92),Z2058,Z2058⟩,⟨(R u43 Z3009 43),(R Z7569 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z612 u92 92),Z4810,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1362,Z5763,Z1362,Z1362⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6978 u88 88),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z953 23),(R Z5087 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u23 Z1586 23),Z6184,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2549 113),(R Z7252 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z273,Z4104,Z273,Z273⟩,⟨Z1109,(R (R Z5296 u62 62) u126 126),Z1109,Z1109⟩,⟨(R u100 Z1887 100),(R Z6484 u88 88),(R u100 Z1887 100),(R u100 Z1887 100)⟩,⟨Z2770,Z7398,Z2770,Z2770⟩⟩,⟨⟨Z466,Z4676,Z466,Z466⟩,⟨Z1278,Z5614,Z1278,Z1278⟩,⟨Z2199,(R Z6871 u104 104),Z2199,Z2199⟩,⟨(R u64 Z3070 64),Z7602,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4896 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1411 u92 92),(R (R Z5835 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),Z7012,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,(R (R Z5145 u78 78) u93 93),Z995,Z995⟩,⟨Z1625,Z6298,Z1625,Z1625⟩,⟨(R u113 Z2603 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z4196,Z309,Z309⟩,⟨Z1138,(R (R Z5361 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1956,(R Z6656 u104 104),Z1956,Z1956⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z7432 u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4730 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1315,(R (R Z5652 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u43 Z2223 43),(R Z6923 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3248,(R Z7658 u88 88),Z3248,Z3248⟩⟩,⟨⟨Z774,(R (R Z4935 u62 62) u126 126),Z774,Z774⟩,⟨Z1428,Z5960,Z1428,Z1428⟩,⟨(R u109 Z2357 109),Z7091,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5002 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1521,Z6060,Z1521,Z1521⟩,⟨(R u49 Z2496 49),Z7165,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3847,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5207,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6408,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2665 120),(R (R Z7334 u16 16) u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z363,Z4430,Z363,Z363⟩,⟨(R u23 Z1159 23),(R (R Z5406 u62 62) u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2020,Z6780,Z2020,Z2020⟩,⟨Z2986,Z7514,Z2986,Z2986⟩⟩,⟨⟨Z559,Z4781,Z559,Z559⟩,⟨Z1343,(R Z5714 u93 93),Z1343,Z1343⟩,⟨(R u43 Z2245 43),Z6964,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3326,Z7772,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,(R Z5060 u78 78),Z923,Z923⟩,⟨(R u23 Z1574 23),(R Z6124 u88 88),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2521 113),(R Z7227 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1097,Z5257,Z1097,Z1097⟩,⟨(R u107 (R u100 Z1815 100) 107),Z6444,(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨(R u113 Z2719 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4548 u62 62) u93 93) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u23 Z1204 23),(R (R Z5497 u62 62) u126 126),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6833 u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3031 107),(R Z7573 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z616 u92 92),Z4844,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1385,Z5771,Z1385,Z1385⟩,⟨(R u45 Z2300 45),(R Z6993 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3418⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨Z972,(R Z5099 u78 78),Z972,Z972⟩,⟨(R u23 Z1590 23),Z6200,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2553 113),Z7263,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,(R Z4126 u78 78),Z285,Z285⟩,⟨Z1113,(R (R Z5310 u62 62) u126 126),Z1113,Z1113⟩,⟨(R u45 Z1892 45),(R Z6540 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2785 u126 126),Z7406,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z477,Z4698,Z477,Z477⟩,⟨(R Z1302 u93 93),Z5629,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2203,(R Z6895 u104 104),Z2203,Z2203⟩,⟨(R (R Z3100 u92 92) u128 128),Z7610,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z724,(R Z4904 u78 78),Z724,Z724⟩,⟨Z1416,(R (R Z5850 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z7045,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3465⟩⟩,⟨⟨⟨Z162,Z3793,Z162,Z162⟩,⟨Z999,(R Z5154 u78 78),Z999,Z999⟩,⟨Z1630,Z6320,Z1630,Z1630⟩,⟨(R u113 Z2614 113),(R Z7312 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z330,Z4242,Z330,Z330⟩,⟨(R Z1142 u88 88),(R Z5368 u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z6692,Z1967,Z1967⟩,⟨(R u113 Z2921 113),Z7442,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4735,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1319,(R (R (R Z5661 u62 62) u93 93) u126 126),Z1319,Z1319⟩,⟨(R u107 Z2227 107),(R Z6929 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3258 u128 128),(R Z7689 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z809,Z4944,Z809,Z809⟩,⟨Z1432,Z5980,Z1432,Z1432⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7102,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5018,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1527,Z6072,Z1527,Z1527⟩,⟨(R u113 Z2508 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R (R Z1040 u88 88) u92 92),Z5235,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1754 u36 36),Z6416,(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨Z2669,(R (R Z7339 u16 16) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z372,(R (R Z4461 u62 62) u126 126),Z372,Z372⟩,⟨(R u23 Z1164 23),(R (R Z5417 u62 62) u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2041,(R Z6794 u88 88),Z2041,Z2041⟩,⟨(R Z2993 u126 126),(R Z7526 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4791,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1353,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1353,Z1353⟩,⟨(R u43 Z2252 43),Z6968,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3351,(R Z7785 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R Z5072 u78 78),Z928,Z928⟩,⟨Z1578,Z6140,Z1578,Z1578⟩,⟨(R u49 Z2525 49),(R Z7233 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z258,Z3990,Z258,Z258⟩,⟨Z1101,(R Z5265 u93 93),Z1101,Z1101⟩,⟨(R u107 Z1828 107),(R Z6458 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2731,(R Z7366 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4583 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1215,Z5592,Z1215,Z1215⟩,⟨Z2175,(R Z6843 u92 92),Z2175,Z2175⟩,⟨(R u107 Z3041 107),(R Z7588 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4857 u62 62) u93 93) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1399,(R (R Z5781 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u45 Z2311 45),Z7001,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,(R Z5120 u78 78),Z986,Z986⟩,⟨Z1605,(R Z6242 u16 16),Z1605,Z1605⟩,⟨(R u113 Z2557 113),(R Z7296 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4142 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1119,Z5346,Z1119,Z1119⟩,⟨(R u109 Z1925 109),Z6581,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2816 120),Z7415,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z484,(R (R Z4704 u62 62) u126 126),Z484,Z484⟩,⟨Z1307,(R (R Z5636 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u43 Z2210 43),Z6908,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7644 u88 88) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4909 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1420,Z5856,Z1420,Z1420⟩,⟨Z2329,(R (R Z7056 u16 16) u88 88),Z2329,Z2329⟩,Z3491⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3799,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1003,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1003,Z1003⟩,⟨(R u64 Z1638 64),Z6352,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2628,(R (R Z7320 u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z347 u87 87),Z4274,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1146,Z5375,Z1146,Z1146⟩,⟨Z1988,Z6722,Z1988,Z1988⟩,⟨(R u113 Z2937 113),Z7456,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4751 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1323,(R (R Z5685 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u107 Z2232 107),Z6937,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3263,Z7702,Z3263,Z3263⟩⟩,⟨⟨Z813,Z4951,Z813,Z813⟩,⟨Z1437,Z6000,Z1437,Z1437⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7118 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z824 u78 78),Z4983,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1487,Z6036,Z1487,Z1487⟩,⟨(R (R Z2482 u104 104) u128 128),Z7138,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u100 Z176 100),Z3816,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1008,(R Z5191 u78 78),Z1008,Z1008⟩,⟨(R (R Z1672 u88 88) u92 92),Z6372,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R (R Z2653 u36 36) u56 56),(R Z7325 u16 16),(R (R Z2653 u36 36) u56 56),(R (R Z2653 u36 36) u56 56)⟩⟩,⟨⟨(R Z352 u87 87),Z4310,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1152 23),Z5394,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z1993 u104 104),(R Z6742 u104 104),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2962,(R Z7501 u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z547 107),(R Z4758 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1330,Z5699,Z1330,Z1330⟩,⟨(R u107 Z2237 107),Z6946,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7736 u92 92),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z5042,Z905,Z905⟩,⟨(R Z1545 u62 62),Z6104,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u113 Z2513 113),Z7191,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5244,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u100 Z1771 100),(R Z6426 u104 104),(R u100 Z1771 100),(R u100 Z1771 100)⟩,⟨Z2681,(R Z7345 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),Z4496,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1170 23),(R (R Z5452 u62 62) u126 126),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2048,(R Z6806 u88 88),Z2048,Z2048⟩,⟨(R Z2998 u126 126),Z7536,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z596,Z4798,Z596,Z596⟩,⟨(R Z1359 u92 92),(R (R (R Z5745 u62 62) u93 93) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z6975 u88 88),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R Z5083 u78 78),Z934,Z934⟩,⟨(R u23 Z1583 23),Z6164,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2530 49),Z7246,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z268,Z4062,Z268,Z268⟩,⟨Z1106,Z5276,Z1106,Z1106⟩,⟨(R (R u100 Z1884 100) u104 104),(R (R Z6472 u88 88) u104 104),(R (R u100 Z1884 100) u104 104),(R (R u100 Z1884 100) u104 104)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7375 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z455,(R (R Z4644 u62 62) u126 126),Z455,Z455⟩,⟨Z1266,(R (R (R Z5606 u62 62) u93 93) u126 126),Z1266,Z1266⟩,⟨Z2195,(R Z6863 u104 104),Z2195,Z2195⟩,⟨(R u64 Z3063 64),(R Z7599 u104 104),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z688,(R (R Z4887 u62 62) u126 126),Z688,Z688⟩,⟨(R Z1408 u92 92),(R (R Z5821 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z7006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R (R (R Z5136 u62 62) u78 78) u126 126),Z992,Z992⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6276 u16 16),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2587 49),(R Z7304 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,(R (R (R Z4182 u62 62) u78 78) u126 126),Z300,Z300⟩,⟨Z1129,(R Z5352 u93 93),Z1129,Z1129⟩,⟨Z1944,Z6620,Z1944,Z1944⟩,⟨(R u120 Z2867 120),(R Z7426 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z500,(R (R Z4724 u62 62) u126 126),Z500,Z500⟩,⟨Z1312,Z5646,Z1312,Z1312⟩,⟨(R u43 Z2218 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3211,(R Z7655 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z764,(R (R (R Z4919 u62 62) u78 78) u126 126),Z764,Z764⟩,⟨Z1425,(R (R Z5868 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2336 45),(R Z7083 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z828,Z4996,Z828,Z828⟩,⟨Z1492,Z6050,Z1492,Z1492⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7146 u104 104),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨(R u100 Z180 100),Z3842,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1019,Z5201,Z1019,Z1019⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z6402 u88 88),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u120 Z2661 120),(R Z7330 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z357,(R (R Z4362 u62 62) u126 126),Z357,Z357⟩,⟨(R u23 Z1156 23),Z5400,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2008,(R (R Z6769 u16 16) u92 92),Z2008,Z2008⟩,⟨Z2975,(R Z7507 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1340,(R (R Z5707 u62 62) u126 126),Z1340,Z1340⟩,⟨(R u107 Z2241 107),(R Z6961 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,(R Z7743 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,(R (R Z5049 u62 62) u126 126),Z920,Z920⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),Z6118,(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2517 113),Z7206,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5252,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1782,Z6438,Z1782,Z1782⟩,⟨(R u113 Z2708 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z390,Z4510,Z390,Z390⟩,⟨(R u23 Z1174 23),(R (R Z5486 u62 62) u126 126),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2064,(R Z6820 u88 88),Z2064,Z2064⟩,⟨(R u43 Z3016 43),(R Z7570 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z613,(R (R Z4811 u62 62) u126 126),Z613,Z613⟩,⟨Z1381,Z5765,Z1381,Z1381⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z6979 u88 88),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R Z5089 u78 78),Z960,Z960⟩,⟨(R u23 Z1587 23),(R Z6188 u88 88),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u113 Z2550 113),(R Z7255 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,(R (R Z4114 u62 62) u126 126),Z276,Z276⟩,⟨Z1110,(R (R Z5301 u62 62) u126 126),Z1110,Z1110⟩,⟨(R (R u100 Z1888 100) u104 104),(R Z6488 u88 88),(R (R u100 Z1888 100) u104 104),(R (R u100 Z1888 100) u104 104)⟩,⟨(R u120 Z2772 120),(R Z7399 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z471,(R (R Z4686 u62 62) u126 126),Z471,Z471⟩,⟨Z1284,(R (R Z5615 u62 62) u126 126),Z1284,Z1284⟩,⟨Z2200,(R Z6872 u104 104),Z2200,Z2200⟩,⟨Z3076,Z7603,Z3076,Z3076⟩⟩,⟨⟨(R Z695 u16 16),Z4897,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1412,(R (R Z5837 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z7018,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3462⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨Z996,(R (R (R (R Z5146 u62 62) u78 78) u93 93) u126 126),Z996,Z996⟩,⟨Z1626,Z6300,Z1626,Z1626⟩,⟨(R u113 Z2604 113),(R Z7309 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4202,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1139,Z5362,Z1139,Z1139⟩,⟨Z1959,(R Z6664 u104 104),Z1959,Z1959⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z7434 u92 92),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4732 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1316,(R Z5653 u93 93),Z1316,Z1316⟩,⟨(R u43 Z2224 43),(R Z6925 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3250,(R Z7669 u88 88),Z3250,Z3250⟩⟩,⟨⟨Z775,Z4939,Z775,Z775⟩,⟨Z1429,Z5972,Z1429,Z1429⟩,⟨(R u109 Z2360 109),(R Z7097 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5004 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1522,(R Z6064 u92 92),Z1522,Z1522⟩,⟨(R u49 Z2505 49),Z7167,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3848,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5211 u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6410 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 (R u100 Z2666 100) 120),(R (R Z7335 u16 16) u88 88),(R u120 (R u100 Z2666 100) 120),(R u120 (R u100 Z2666 100) 120)⟩⟩,⟨⟨Z365,Z4450,Z365,Z365⟩,⟨(R u23 Z1160 23),(R (R Z5410 u62 62) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2021,(R Z6781 u88 88),Z2021,Z2021⟩,⟨Z2987,(R Z7522 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z565,(R (R Z4782 u62 62) u126 126),Z565,Z565⟩,⟨Z1350,(R (R (R Z5715 u62 62) u93 93) u126 126),Z1350,Z1350⟩,⟨(R u43 Z2246 43),(R Z6965 u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3327,(R Z7776 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,(R Z5061 u78 78),Z924,Z924⟩,⟨Z1575,(R Z6132 u92 92),Z1575,Z1575⟩,⟨Z2522,(R (R Z7228 u88 88) u92 92),Z2522,Z2522⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨Z1098,(R Z5258 u93 93),Z1098,Z1098⟩,⟨(R u107 (R u100 Z1818 100) 107),(R Z6452 u88 88),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨(R u113 Z2720 113),(R Z7362 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4580,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u23 Z1206 23),(R (R Z5501 u62 62) u126 126),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6839 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3033 107),(R Z7574 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z617 u92 92),Z4846,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1386,(R (R Z5772 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u45 Z2301 45),(R (R Z6995 u92 92) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3432⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨(R Z983 u87 87),(R (R (R Z5100 u62 62) u78 78) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1591,Z6228,Z1591,Z1591⟩,⟨(R u113 Z2554 113),(R Z7293 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,(R Z4128 u78 78),Z286,Z286⟩,⟨Z1114,(R (R Z5312 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u45 Z1904 45),(R Z6552 u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2787,(R Z7411 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z478,(R (R Z4701 u62 62) u126 126),Z478,Z478⟩,⟨Z1304,(R (R Z5630 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2204,(R Z6901 u16 16),Z2204,Z2204⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7633 u88 88) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4905 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1417,(R (R Z5852 u62 62) u126 126),Z1417,Z1417⟩,⟨(R u109 Z2326 109),Z7051,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3467⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3794,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1000,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1000,Z1000⟩,⟨(R u64 Z1632 64),Z6332,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2616 113),(R Z7315 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,(R (R Z4246 u62 62) u126 126),Z331,Z331⟩,⟨(R Z1143 u88 88),(R (R (R Z5371 u62 62) u93 93) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,Z6713,Z1975,Z1975⟩,⟨(R u113 Z2924 113),(R Z7444 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z512,Z4743,Z512,Z512⟩,⟨Z1320,(R Z5662 u93 93),Z1320,Z1320⟩,⟨(R u107 Z2228 107),(R Z6930 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3260 u128 128),(R Z7694 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z810,Z4946,Z810,Z810⟩,⟨Z1433,(R Z5984 u88 88),Z1433,Z1433⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7108 u88 88) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3603,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5019 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1531,Z6076,Z1531,Z1531⟩,⟨(R u113 Z2509 113),(R Z7177 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5236 u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1755 u36 36),Z6418,(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u120 (R u100 Z2671 100) 120),(R (R Z7340 u16 16) u88 88),(R u120 (R u100 Z2671 100) 120),(R u120 (R u100 Z2671 100) 120)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4462 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1166 23),Z5437,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2043 u104 104),(R Z6796 u92 92),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2994 u126 126),Z7532,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4792,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1354 u92 92),(R Z5735 u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2269 107),Z6969,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3357,Z7792,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R Z5075 u78 78),Z930,Z930⟩,⟨Z1579,(R Z6148 u104 104),Z1579,Z1579⟩,⟨(R u49 Z2526 49),(R Z7234 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z261,Z3992,Z261,Z261⟩,⟨Z1102,(R (R (R Z5266 u62 62) u93 93) u126 126),Z1102,Z1102⟩,⟨(R u100 Z1867 100),(R Z6460 u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2734,(R Z7367 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4584 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1218,Z5593,Z1218,Z1218⟩,⟨Z2176,(R Z6850 u104 104),Z2176,Z2176⟩,⟨(R u107 Z3042 107),(R Z7589 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4865,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1400,(R (R Z5786 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u45 Z2312 45),Z7002,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u87 87),(R Z5124 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1608,(R Z6244 u16 16),Z1608,Z1608⟩,⟨(R u113 Z2558 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,(R Z4144 u78 78),Z296,Z296⟩,⟨Z1120,Z5347,Z1120,Z1120⟩,⟨(R u109 Z1930 109),Z6584,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2818 120),Z7418,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z488,Z4708,Z488,Z488⟩,⟨Z1308,Z5640,Z1308,Z1308⟩,⟨(R u43 Z2212 43),Z6913,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,(R (R Z7647 u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z750,(R (R Z4910 u78 78) u93 93),Z750,Z750⟩,⟨Z1421,(R (R Z5860 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u45 Z2330 45),(R Z7059 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3493⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3800,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1004,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1004,Z1004⟩,⟨(R u64 Z1640 64),(R Z6356 u88 88),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R (R Z2649 u36 36) u56 56),(R Z7321 u16 16),(R (R Z2649 u36 36) u56 56),(R (R Z2649 u36 36) u56 56)⟩⟩,⟨⟨Z348,Z4294,Z348,Z348⟩,⟨(R Z1147 u88 88),Z5377,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1989,(R Z6725 u104 104),Z1989,Z1989⟩,⟨Z2942,Z7457,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),(R Z4752 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1324,Z5687,Z1324,Z1324⟩,⟨(R u107 Z2233 107),Z6938,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3270 64),Z7703,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z820,Z4954,Z820,Z820⟩,⟨Z1439,Z6012,Z1439,Z1439⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7119,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z825 u78 78),Z4986,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1488,(R Z6040 u16 16),Z1488,Z1488⟩,⟨(R Z2483 u104 104),(R Z7139 u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u100 Z177 100),Z3817,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1009,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1009,Z1009⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z6384,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2654 u36 36) u56 56),(R Z7327 u16 16),(R (R Z2654 u36 36) u56 56),(R (R Z2654 u36 36) u56 56)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨(R u23 Z1153 23),(R (R Z5395 u62 62) u126 126),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1994,(R Z6758 u104 104),Z1994,Z1994⟩,⟨(R Z2968 u62 62),(R (R Z7502 u88 88) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4761 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1333,(R (R Z5700 u62 62) u126 126),Z1333,Z1333⟩,⟨(R u107 Z2238 107),(R Z6947 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R Z7737 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z5044,Z906,Z906⟩,⟨Z1556,(R Z6108 u16 16),Z1556,Z1556⟩,⟨(R u113 Z2514 113),(R Z7192 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5245 u62 62) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u100 Z1772 100),(R Z6428 u104 104),(R u100 Z1772 100),(R u100 Z1772 100)⟩,⟨(R u49 Z2682 49),(R Z7350 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z4502,Z380,Z380⟩,⟨(R u23 Z1171 23),(R (R (R Z5462 u62 62) u93 93) u126 126),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2051,Z6809,Z2051,Z2051⟩,⟨Z2999,Z7561,Z2999,Z2999⟩⟩,⟨⟨Z602,(R Z4802 u93 93),Z602,Z602⟩,⟨Z1360,(R (R (R Z5750 u62 62) u93 93) u126 126),Z1360,Z1360⟩,⟨(R u107 Z2274 107),(R (R Z6976 u88 88) u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R Z5085 u78 78),Z936,Z936⟩,⟨Z1584,Z6180,Z1584,Z1584⟩,⟨(R u49 Z2531 49),(R Z7248 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,Z4100,Z270,Z270⟩,⟨Z1107,(R (R Z5290 u62 62) u126 126),Z1107,Z1107⟩,⟨(R (R u100 Z1885 100) u104 104),(R Z6476 u88 88),(R (R u100 Z1885 100) u104 104),(R (R u100 Z1885 100) u104 104)⟩,⟨(R u120 Z2763 120),(R (R Z7384 u16 16) u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z459,(R (R Z4666 u62 62) u126 126),Z459,Z459⟩,⟨Z1275,(R Z5607 u93 93),Z1275,Z1275⟩,⟨Z2197,(R Z6869 u104 104),Z2197,Z2197⟩,⟨(R u64 Z3065 64),Z7600,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4892 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z5826 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),Z7007,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R (R Z5138 u78 78) u93 93),Z993,Z993⟩,⟨(R Z1623 u87 87),(R Z6284 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2588 49),(R Z7305 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z307,(R (R (R Z4184 u62 62) u78 78) u126 126),Z307,Z307⟩,⟨Z1130,Z5353,Z1130,Z1130⟩,⟨Z1950,(R Z6632 u104 104),Z1950,Z1950⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7429 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z501,Z4726,Z501,Z501⟩,⟨Z1313,(R (R Z5650 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u43 Z2219 43),(R Z6921 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u64 Z3216 64),(R Z7656 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z772,Z4924,Z772,Z772⟩,⟨Z1426,(R (R Z5872 u62 62) u126 126),Z1426,Z1426⟩,⟨(R u45 Z2338 45),(R Z7085 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u78 78),Z4997,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1519,Z6052,Z1519,Z1519⟩,⟨(R u49 Z2490 49),Z7150,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z181,Z3843,Z181,Z181⟩,⟨Z1025,Z5203,Z1025,Z1025⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z6404 u88 88),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u100 Z2662 100),(R (R Z7332 u16 16) u88 88),(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨Z359,(R (R Z4364 u62 62) u126 126),Z359,Z359⟩,⟨(R u23 Z1157 23),(R (R Z5401 u62 62) u126 126),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2017,(R Z6777 u16 16),Z2017,Z2017⟩,⟨Z2976,(R Z7512 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u107 Z557 107),Z4768,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1341,(R Z5711 u93 93),Z1341,Z1341⟩,⟨Z2242,Z6962,Z2242,Z2242⟩,⟨Z3324,(R Z7744 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,(R (R Z5054 u62 62) u126 126),Z921,Z921⟩,⟨Z1572,Z6120,Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z7215 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5255,Z1095,Z1095⟩,⟨Z1784,Z6440,Z1784,Z1784⟩,⟨(R u113 Z2714 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4534 u93 93),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u23 Z1202 23),(R (R Z5492 u62 62) u126 126),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6823 u88 88) u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z7571 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z614 u92 92),Z4833,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1382,(R (R Z5766 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u107 Z2278 107),(R Z6980 u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R Z5090 u78 78),Z970,Z970⟩,⟨Z1588,Z6192,Z1588,Z1588⟩,⟨(R u113 Z2551 113),Z7257,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,(R (R Z4116 u62 62) u126 126),Z277,Z277⟩,⟨Z1111,Z5304,Z1111,Z1111⟩,⟨(R (R u100 Z1889 100) u104 104),(R Z6496 u92 92),(R (R u100 Z1889 100) u104 104),(R (R u100 Z1889 100) u104 104)⟩,⟨(R u120 Z2773 120),(R Z7401 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z472,(R (R Z4688 u62 62) u126 126),Z472,Z472⟩,⟨Z1296,Z5616,Z1296,Z1296⟩,⟨Z2201,(R Z6889 u88 88),Z2201,Z2201⟩,⟨Z3092,Z7607,Z3092,Z3092⟩⟩,⟨⟨Z696,(R (R Z4901 u62 62) u126 126),Z696,Z696⟩,⟨Z1414,(R (R Z5841 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z7032,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3463⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z997,(R (R Z5147 u78 78) u93 93),Z997,Z997⟩,⟨Z1627,(R Z6304 u88 88),Z1627,Z1627⟩,⟨(R u113 Z2605 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4232,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1140,(R Z5365 u93 93),Z1140,Z1140⟩,⟨Z1962,Z6676,Z1962,Z1962⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z7435,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4733 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1317,(R Z5658 u93 93),Z1317,Z1317⟩,⟨(R u43 Z2225 43),(R Z6927 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3252,(R Z7683 u88 88),Z3252,Z3252⟩⟩,⟨⟨Z776,Z4940,Z776,Z776⟩,⟨Z1430,Z5976,Z1430,Z1430⟩,⟨(R (R Z2381 u78 78) u126 126),Z7098,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5010 u62 62) u93 93) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1524,Z6068,Z1524,Z1524⟩,⟨(R u113 Z2506 113),(R Z7173 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3849,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1038 u88 88),(R (R Z5220 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6412 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2667 120),(R (R Z7336 u16 16) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z366,Z4458,Z366,Z366⟩,⟨(R u23 Z1161 23),Z5411,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2022,Z6784,Z2022,Z2022⟩,⟨Z2988,(R Z7523 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z579,(R Z4788 u93 93),Z579,Z579⟩,⟨Z1351,(R Z5716 u93 93),Z1351,Z1351⟩,⟨(R u43 Z2248 43),Z6966,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3328,Z7778,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5062 u78 78) u93 93),Z926,Z926⟩,⟨Z1576,Z6134,Z1576,Z1576⟩,⟨(R u49 Z2523 49),(R Z7229 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1099,(R Z5262 u93 93),Z1099,Z1099⟩,⟨(R u107 (R u100 Z1819 100) 107),(R (R Z6454 u88 88) u92 92),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨(R u113 Z2725 113),(R (R Z7364 u16 16) u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4581 u62 62) u126 126),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u23 Z1207 23),(R (R Z5506 u62 62) u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6840 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3035 107),(R Z7576 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z618,(R (R Z4847 u62 62) u126 126),Z618,Z618⟩,⟨Z1397,Z5776,Z1397,Z1397⟩,⟨(R u45 Z2309 45),(R Z6996 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),(R Z5115 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1592 23),(R Z6236 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2555 113),(R Z7294 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,(R Z4138 u78 78),Z289,Z289⟩,⟨Z1115,(R (R Z5325 u62 62) u126 126),Z1115,Z1115⟩,⟨(R u109 Z1918 109),(R Z6560 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u23 Z2807 23),(R Z7413 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z480,(R (R Z4702 u62 62) u126 126),Z480,Z480⟩,⟨(R Z1305 u93 93),Z5632,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2205,Z6904,Z2205,Z2205⟩,⟨(R Z3102 u92 92),(R Z7634 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4906 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1418,Z5854,Z1418,Z1418⟩,⟨(R u109 Z2327 109),(R Z7054 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3488⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3795,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1001,(R Z5167 u78 78),Z1001,Z1001⟩,⟨(R u64 Z1634 64),Z6340,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2617 113),(R Z7316 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,(R (R Z4248 u62 62) u126 126),Z333,Z333⟩,⟨(R Z1144 u88 88),(R Z5372 u93 93),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1979,Z6718,Z1979,Z1979⟩,⟨(R u113 Z2928 113),(R Z7448 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4748,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1321,Z5669,Z1321,Z1321⟩,⟨(R u107 Z2229 107),Z6933,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3261 u128 128),(R Z7695 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z811,Z4947,Z811,Z811⟩,⟨Z1434,(R Z5992 u92 92),Z1434,Z1434⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7109 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5034 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1533,(R Z6080 u104 104),Z1533,Z1533⟩,⟨(R u113 Z2510 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,Z5239,Z1042,Z1042⟩,⟨Z1756,Z6420,Z1756,Z1756⟩,⟨(R u120 Z2672 120),(R (R Z7341 u16 16) u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4464 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1167 23),(R (R Z5441 u62 62) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2044 u104 104),Z6797,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2995 u126 126),(R Z7533 u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4794,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1355 u92 92),(R (R (R Z5736 u62 62) u93 93) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R Z6972 u88 88) u92 92),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R Z5076 u78 78),Z931,Z931⟩,⟨(R u23 Z1580 23),Z6152,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2527 49),(R Z7238 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z262,Z4032,Z262,Z262⟩,⟨Z1103,(R Z5267 u93 93),Z1103,Z1103⟩,⟨(R u100 Z1873 100),(R Z6464 u88 88),(R u100 Z1873 100),(R u100 Z1873 100)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7368 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z437 65),Z4588,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1227 u56 56),(R (R Z5596 u62 62) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2177,Z6851,Z2177,Z2177⟩,⟨(R u107 Z3044 107),(R Z7593 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4866 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1403,Z5787,Z1403,Z1403⟩,⟨(R u109 Z2313 109),(R Z7003 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R (R Z5125 u62 62) u78 78) u126 126),Z989,Z989⟩,⟨Z1617,(R (R Z6248 u16 16) u88 88),Z1617,Z1617⟩,⟨Z2575,(R Z7298 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4146 u78 78) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1126,Z5349,Z1126,Z1126⟩,⟨(R u109 Z1931 109),Z6592,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2819 120),Z7419,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z489,(R (R Z4721 u62 62) u126 126),Z489,Z489⟩,⟨Z1309,(R (R Z5641 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u43 Z2213 43),(R Z6917 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R Z7652 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z753,(R Z4911 u78 78),Z753,Z753⟩,⟨Z1422,(R (R Z5862 u62 62) u126 126),Z1422,Z1422⟩,⟨(R u45 Z2331 45),(R Z7065 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3495⟩⟩,⟨⟨⟨Z172,Z3810,Z172,Z172⟩,⟨Z1005,(R Z5184 u78 78),Z1005,Z1005⟩,⟨(R u64 Z1643 64),(R Z6364 u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2650 u56 56),(R (R Z7322 u16 16) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),Z4296,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1149 23),(R (R Z5380 u62 62) u126 126),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z1990 u104 104),Z6733,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2946,Z7459,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z532 43),(R Z4755 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1325,Z5690,Z1325,Z1325⟩,⟨(R u107 Z2234 107),Z6941,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3271 64),(R Z7733 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z821,Z4960,Z821,Z821⟩,⟨Z1471,Z6016,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7128 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35766 ok35766)
